import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s39375 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 6125057705276382412822) (lf 57349)) (node (lf 15772000427) (lf 1144031961552699459) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 138550679928886) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 1130531062973005892) (lf 7986798663) (lf 7986798663))) (node (node (lf 598025) (lf 3178861) (lf 1044925280483409956) (lf 598025)) (node (lf 16308936883) (lf 1135007169977434140) (lf 16308936883) (lf 16308936883)) (node (lf 130856783495310) (lf 137997836484616) (lf 130856783495310) (lf 130856783495310)) (node (lf 1957999) (lf 7305541231908302716936) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 900809546275553310) (lf 972878680488017976) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 7527082324569524437036) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 1044920335231418382) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980596) (lf 1153040260990173192) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 15033958558) (lf 12080930868) (lf 1153049062452035672) (lf 15033958558)) (node (lf 17114325175) (lf 9371909855430677545006) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 1130537657895387172) (lf 17114587295) (lf 17114587295)) (node (lf 1157564759124345024) (lf 738668407435853838) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 1597587) (lf 3211591) (lf 7969822184643240591382) (lf 1597587)) (node (lf 130304812884133) (lf 16912769148) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906181) (lf 117661166649416) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960349040712) (lf 1062958374113345606) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 24740957888523) (lf 3162487) (lf 882796791798988838) (lf 24740957888523)) (node (lf 93091568025198314593337364) (lf 1080981565829988380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1130534357481406472) (lf 14430134419) (lf 14430134419)) (node (lf 17114718443) (lf 666607517010395144) (lf 17114718443) (lf 17114718443))) (node (node (lf 100615985488007) (lf 1144021518340046878) (lf 972885277557784644) (lf 100615985488007)) (node (lf 1548459) (lf 7527172396562072010796) (lf 1548459) (lf 1548459)) (node (lf 761883) (lf 882790749048438804) (lf 761883) (lf 761883)) (node (lf 1144050111280234678) (lf 7305586270103599759372) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10773348923200854310916) (lf 1135007169977540662) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231151800) (lf 7527136372163099492404) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942181) (lf 1062940781927301158) (lf 942181) (lf 942181)) (node (lf 3326223) (lf 140747018207246) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221568645) (lf 3162451) (lf 9076861016248450646038) (lf 13221568645)) (node (lf 91277957943850287122169894) (lf 783720896249823260) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663115) (lf 9371954907919625748556) (lf 1663115) (lf 1663115)) (node (lf 16040943819) (lf 135250333057104) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154370575) (lf 3441023) (lf 891820483057057840) (lf 3154370575)) (node (lf 9002857885867424645268) (lf 9297933719155262193694) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443285653) (lf 1130504670935449612) (lf 16443285653) (lf 16443285653)) (node (lf 62129454063665) (lf 828737101985349640) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825377289) (lf 11543273516) (lf 1062958370958999622) (lf 3825377289)) (node (lf 4362575917) (lf 123156845821996) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 137998776008726) (lf 2056395) (lf 2056395)) (node (lf 141304224719085) (lf 76971183046668) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10847144912192639614982) (lf 918844288233209928) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15369576645) (lf 8855401024664405458996) (lf 15369576645) (lf 15369576645)) (node (lf 1597603) (lf 138003205521456) (lf 1597603) (lf 1597603)) (node (lf 3359007) (lf 1153049057485979662) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 1098968476816900132) (lf 2617434119)) (node (lf 35737416622125) (lf 1080959575597105180) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886822541) (lf 138554572243056) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091621) (lf 1130538761970434152) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3288440841) (lf 109955995164700) (lf 17180524592) (lf 3288440841)) (node (lf 135802505322647) (lf 7896125284738862252062) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748119) (lf 140747891376140) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662515) (lf 7969885227341442498568) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478164998020038606868) (lf 11677491246) (lf 1098997064119550032) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 7896026214343152943150) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 1130494776941264932) (lf 1826911) (lf 1826911)) (node (lf 141304358887647) (lf 1153030365653811212) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12416491657) (lf 1080976073842098252) (lf 12416491657) (lf 12416491657)) (node (lf 15503909063) (lf 109963377180726) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 101165472284728) (lf 15638241445) (lf 15638241445)) (node (lf 3309863) (lf 1098959680723877908) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 8560027923010472411158) (lf 1138821)) (node (lf 1417261) (lf 15033720928) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 109964048269376) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 1130534361507938372) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3244399) (lf 1107975676206120996) (lf 1138699)) (node (lf 8929043885775664726162) (lf 918844280247222300) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192781) (lf 1130511267736879112) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332567834670) (lf 5460875831733246869512) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12147925139) (lf 963857187447791646) (lf 1098979471933440056) (lf 12147925139)) (node (lf 499763) (lf 98967589650476) (lf 499763) (lf 499763)) (node (lf 5973401673) (lf 1071941932995690510) (lf 5973401673) (lf 5973401673)) (node (lf 69826975162423) (lf 1153052355618258952) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1335331) (lf 1144013269854871604) (lf 9076870070726705397868) (lf 1335331)) (node (lf 1581121) (lf 9371954891426951331886) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 137999849750566) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195139) (lf 738668409583337486) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3408201) (lf 1153029266813255702) (lf 1409359877)) (node (lf 1062944631225090188) (lf 17046683715) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044953874296258756) (lf 9298239987019668127816) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175145191) (lf 1130538759688732742) (lf 16175145191) (lf 16175145191))) (node (node (lf 42334217805837) (lf 3449251) (lf 1062940778772955174) (lf 42334217805837)) (node (lf 134702322573477) (lf 15033171996) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564352149) (lf 1130538755527983112) (lf 14564352149) (lf 14564352149)) (node (lf 17114718383) (lf 675614714117668872) (lf 17114718383) (lf 17114718383))) (node (node (lf 819742003734659206) (lf 864785697394393132) (lf 1098986069003206724) (lf 819742003734659206)) (node (lf 1564843) (lf 109962706092076) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 137998642053140) (lf 1827037) (lf 1827037)) (node (lf 1024123) (lf 6125057699778824273932) (lf 1024123) (lf 1024123))) (node (node (lf 11611185285) (lf 918839882200670272) (lf 11611185285) (lf 11611185285)) (node (lf 680003) (lf 8265042163909842763828) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 1130537658029604902) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 882783597659455502) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 7305658340891777351716) (lf 11074183301)) (node (lf 96218744414351) (lf 963864884028997660) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162573) (lf 139651667968076) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930667) (lf 1044953871208480856) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222795) (lf 109962102112323) (lf 1071964470836232240) (lf 11745222795)) (node (lf 65424767508503) (lf 7895990176750040891422) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098997070428668052) (lf 1130512367516958732) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 141303419363565) (lf 972852292208689160) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1261038683465875464) (lf 1144008871808360492) (lf 140750776565830) (lf 1261038683465875464)) (node (lf 4094074909) (lf 138550008840236) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 1130512368188047382) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345131228) (lf 1107962482066325516) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15503581351) (lf 1080973874818842696) (lf 15503581351) (lf 15503581351)) (node (lf 13758931077) (lf 123157382692916) (lf 13758931077) (lf 13758931077)) (node (lf 7852597349) (lf 138004547862576) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 675621313334919188) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 8560118002699601379364) (lf 10134560903)) (node (lf 62126769446959) (lf 819754091852234780) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854107422429315212) (lf 698134917183275016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091565) (lf 1130537662727225452) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1225005487863463944) (lf 131952334995484) (lf 140753058463792) (lf 1225005487863463944)) (node (lf 9076653869361651925142) (lf 117658348077086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415303) (lf 1130493675953225742) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 9002902895471056437256) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960965571011592206) (lf 1144009971319988270) (lf 1108013059601662032) (lf 10551960965571011592206)) (node (lf 4228309039) (lf 7527136368864564609070) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 882795697320525860) (lf 8523604055) (lf 8523604055)) (node (lf 9408965512754617893054) (lf 140746884251660) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 101166211170440) (lf 1135019267223158860) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535120453701) (lf 112162400469046) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 1130533261190987832) (lf 16443547845) (lf 16443547845)) (node (lf 3457325) (lf 882786896194338836) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 882787994900496406) (lf 1138823)) (node (lf 59926672416805) (lf 1135030264486920288) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135164195684672269221896) (lf 123158187999296) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 140750642700356) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3375473) (lf 1153049058962374692) (lf 11476770955)) (node (lf 29140480991253) (lf 1135017065582231580) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965257) (lf 137997836746760) (lf 7583965257) (lf 7583965257)) (node (lf 16175194347) (lf 7305550239107557474312) (lf 16175194347) (lf 16175194347))) (node (node (lf 2080563219) (lf 10940039198) (lf 9076861034940148318264) (lf 2080563219)) (node (lf 516147) (lf 7527091331768779194412) (lf 516147) (lf 516147)) (node (lf 14564384969) (lf 140754333843470) (lf 14564384969) (lf 14564384969)) (node (lf 140204310421687) (lf 639588116121894924) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 417827) (lf 918834384642531382) (lf 417827) (lf 417827)) (node (lf 1441187619047702576) (lf 139649654702126) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101321433) (lf 891803996086911014) (lf 15101321433) (lf 15101321433)) (node (lf 3350935) (lf 8781388847497343172622) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 972859988790345750) (lf 2483134469)) (node (lf 1433647) (lf 1144052856904466556) (lf 1433647) (lf 1433647)) (node (lf 1044953874296258696) (lf 9372081006510169096264) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638241481) (lf 138003205521488) (lf 15638241481) (lf 15638241481))) (node (node (lf 112159649513604) (lf 3391869) (lf 1153049059096592422) (lf 112159649513604)) (node (lf 134702591025317) (lf 16912449564) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482329) (lf 698139315498287116) (lf 16443482329) (lf 16443482329)) (node (lf 62129856946257) (lf 7969669054559328321544) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963870386419851398) (lf 918841537910636588) (lf 8707836088069808390212) (lf 963870386419851398)) (node (lf 1466523) (lf 8265060173910305767468) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 1130537656821645332) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 738667310071709708) (lf 2056435) (lf 2056435))) (node (node (lf 15369281669) (lf 1080969471201927232) (lf 15369281669) (lf 15369281669)) (node (lf 1728707) (lf 9371846808334429126708) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 138001057775664) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 7969885230639977381902) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3277145) (lf 828752495148138532) (lf 1105927)) (node (lf 131403384938639) (lf 1135001672419213340) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 9372026971011221946454) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792233005) (lf 1130537661385048152) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745353871) (lf 107212987154460) (lf 1062958370958917680) (lf 11745353871)) (node (lf 93696104730989123407855638) (lf 9297969747952281223198) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 1130522263121756172) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507124990184) (lf 7969822176946659196936) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1261056277933621256) (lf 864786790463569966) (lf 9003056051943247773766) (lf 1261056277933621256)) (node (lf 8389107741) (lf 7379508373079091216430) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 1130531059885998102) (lf 6241755165) (lf 6241755165)) (node (lf 9335178535360133824700) (lf 9076626823570268815372) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 127005875364007) (lf 1135017065582231619) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504451858498) (lf 9298239976024551850036) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693637) (lf 138005084799024) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 738671708118220820) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3228003) (lf 8560172045895129923620) (lf 11208351879)) (node (lf 7583703085) (lf 1080962874132037660) (lf 7583703085) (lf 7583703085)) (node (lf 16040681615) (lf 698139315229851656) (lf 16040681615) (lf 16040681615)) (node (lf 130307497500845) (lf 1130538762775740532) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1225023082331209736) (lf 138551552344092) (lf 140753998102576) (lf 1225023082331209736)) (node (lf 1515577) (lf 139648580960286) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 137998239137806) (lf 118211661586583) (lf 118211661586583)) (node (lf 1675403390463279156) (lf 1044909887320621064) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 12819095703) (lf 900827139937992756) (lf 140753326932048) (lf 12819095703)) (node (lf 8523341871) (lf 7527172397661583638574) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 90170356006948) (lf 1843423) (lf 1843423)) (node (lf 141304358904033) (lf 9076861010750892507148) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 127555698213000) (lf 1144026468625399884) (lf 127555698213000) (lf 127555698213000)) (node (lf 48933703852103) (lf 117659958689846) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 140754334187576) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 1153030366190682132) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 140747555078166) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 1135039058432458864) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 110514274869385) (lf 8855355999663247949896) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 972886381565771846) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 3195253) (lf 91264834207782) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 13690830876) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761491) (lf 1130531058946473992) (lf 1761491) (lf 1761491)) (node (lf 132507192058031) (lf 5534689829625983565832) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47832447049751) (lf 1134993975838007326) (lf 7969885260326791331908) (lf 47832447049751)) (node (lf 417835) (lf 7527136367765052981292) (lf 417835) (lf 417835)) (node (lf 778333) (lf 1130494775867523092) (lf 778333) (lf 778333)) (node (lf 140204310192311) (lf 666609716033650700) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1466531) (lf 12215148598) (lf 1466531) (lf 1466531)) (node (lf 17248559295) (lf 8264961099116549947444) (lf 17248559295) (lf 17248559295)) (node (lf 17248821465) (lf 972868789379727398) (lf 17248821465) (lf 17248821465)) (node (lf 3514795) (lf 747675608838094862) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 1107967979624726550) (lf 4630814725)) (node (lf 61026184060943) (lf 918821190502694940) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679563) (lf 9371909871923351961676) (lf 1679563) (lf 1679563)) (node (lf 7449976939) (lf 138004547862608) (lf 7449976939) (lf 7449976939))) (node (node (lf 112161729912964) (lf 3539325) (lf 101160438923312) (lf 112161729912964)) (node (lf 9002857885867424759972) (lf 7527046288075924013086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443449493) (lf 76969035390988) (lf 16443449493) (lf 16443449493)) (node (lf 62129856716849) (lf 738665111048454152) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5972877333) (lf 1080958479508570156) (lf 1153049061109858372) (lf 5972877333)) (node (lf 2056347) (lf 8855401020266358947884) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 1130493676490096662) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675347516) (lf 8781388846397831544844) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1368103) (lf 1135012667535679552) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 112162266251316) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925315) (lf 138001997414448) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 1044913185855504398) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 972867685371478052) (lf 4764803079)) (node (lf 1071952929991475342) (lf 864786790262095900) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871749) (lf 9298240000213807661152) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873069) (lf 1062977065811017832) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5435940877) (lf 95662008287260) (lf 127550328799280) (lf 5435940877)) (node (lf 100617327796375) (lf 7896107270340352737310) (lf 100617327796375) (lf 100617327796375)) (node (lf 103366625961301253300994070) (lf 1130533258238197772) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1990771) (lf 8560172030501967134728) (lf 1990771) (lf 1990771))) (node (node (lf 1269907) (lf 1080959579020197934) (lf 1153056757825585222) (lf 1269907)) (node (lf 12685058221) (lf 98967723868206) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 1130538756467507222) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902398014) (lf 1153029266142167052) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15637733541) (lf 963882476215304259) (lf 15637733541) (lf 15637733541)) (node (lf 14430052551) (lf 9372080995515052818484) (lf 14430052551) (lf 14430052551)) (node (lf 6778560549) (lf 17181925424) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 891794094777827348) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 8707755005684329529380) (lf 13356032135)) (node (lf 3691421747) (lf 918834384642424860) (lf 3691421747) (lf 3691421747)) (node (lf 130856783528134) (lf 1130493675550572552) (lf 130856783528134) (lf 130856783528134)) (node (lf 8855504637150434525356) (lf 5460866824533992112136) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161191059) (lf 783715955963707422) (lf 1153029269094957112) (lf 14161191059)) (node (lf 4362543157) (lf 8264925065921484406828) (lf 4362543157) (lf 4362543157)) (node (lf 8191327264458147414166) (lf 891797947900542990) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549861) (lf 1107960283043332104) (lf 16980549861) (lf 16980549861))) (node (node (lf 8191210140077751713934) (lf 963869287243235380) (lf 140753863868496) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 112161863598126) (lf 12953575583) (lf 12953575583)) (node (lf 17114587351) (lf 1130531060825522212) (lf 17114587351) (lf 17114587351)) (node (lf 141304224686273) (lf 1153002877996924942) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 3020251147) (lf 14362632278) (lf 3020251147) (lf 3020251147)) (node (lf 48933166964745) (lf 123157516910646) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 138001863278660) (lf 7047274535) (lf 7047274535)) (node (lf 3506485) (lf 1153040261795479572) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 548871) (lf 3391803) (lf 738672805482364950) (lf 548871)) (node (lf 11745452171) (lf 1144031966183538774) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 139650191573046) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 1062957274601717828) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490004103) (lf 3195245) (lf 1062939679261327396) (lf 13490004103)) (node (lf 12282388627) (lf 918839882200645660) (lf 12282388627) (lf 12282388627)) (node (lf 1071978770662473870) (lf 828747552714588168) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826572574767) (lf 630578719991365640) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1220629) (lf 900806791725080606) (lf 1044936275599687736) (lf 1220629)) (node (lf 12953526453) (lf 7896017206044386557996) (lf 12953526453) (lf 12953526453)) (node (lf 1777753) (lf 1130531059349127182) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 9003056017858387312648) (lf 2023543) (lf 2023543))) (node (node (lf 15033958558) (lf 12080144436) (lf 9076861052532334362712) (lf 15033958558)) (node (lf 12819226783) (lf 8855446057362144362542) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 1130538757407031332) (lf 1843297) (lf 1843297)) (node (lf 1157564759124213952) (lf 6789140487533087719438) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 1153022669743390742) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 16912449603) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502109321) (lf 9371909869724328706120) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621353597059760200) (lf 1130533262130511942) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3020136461) (lf 3252619) (lf 891803991053746214) (lf 3020136461)) (node (lf 93091568025196665124454420) (lf 14362001436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309182611) (lf 1098963530357309448) (lf 16309182611) (lf 16309182611)) (node (lf 16040943791) (lf 7969660047360073564168) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532423) (lf 783720904101576748) (lf 1044942872669454404) (lf 118208171532423)) (node (lf 1548443) (lf 7896107278036934131756) (lf 1548443) (lf 1548443)) (node (lf 778315) (lf 1130511268542185492) (lf 778315) (lf 778315)) (node (lf 1112522164304265398) (lf 675616915288408076) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10773348927598900822020) (lf 1144014371850010678) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 565315) (lf 105565196386356) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1130533259983028262) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 7231952417295469838350) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000375941) (lf 3277139) (lf 1153052356557783062) (lf 10000375941)) (node (lf 91277957880799342247591950) (lf 810742494416699420) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1679437) (lf 131955086458956) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 138005219033168) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448981879698046982) (lf 3473791) (lf 107757508788272) (lf 9961448981879698046982)) (node (lf 1499191) (lf 9371720695450234617886) (lf 1499191) (lf 1499191)) (node (lf 1098999269854691524) (lf 882790748511567884) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 13577312605488510795824) (lf 882780298319101960) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972860937) (lf 1135014320024813612) (lf 1071965570347958342) (lf 5972860937)) (node (lf 4362575901) (lf 9298167914032467279916) (lf 4362575901) (lf 4362575901)) (node (lf 1663131) (lf 1130504671606538262) (lf 1663131) (lf 1663131)) (node (lf 141304224719069) (lf 972854491231944716) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88859811120685952352403462) (lf 963880277192015939) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495621) (lf 117659824472116) (lf 13490495621) (lf 13490495621)) (node (lf 8929278100447367282850) (lf 127553751547952) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 9076861011850404134926) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764917767) (lf 3440993) (lf 1107975676205858852) (lf 4764917767)) (node (lf 3288719405) (lf 11677319196) (lf 3288719405) (lf 3288719405)) (node (lf 1062970472097464516) (lf 139654083887216) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057823949) (lf 140754334580840) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5435924489) (lf 109964249595932) (lf 1044953867785797680) (lf 5435924489)) (node (lf 135801968320663) (lf 8855355976573503766558) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881991) (lf 140754333827084) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880275) (lf 8560181037701221892104) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478164998020038606860) (lf 1135002774548742190) (lf 1108004263508508752) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 8264961095818015064110) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 90170355744804) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099734106334) (lf 972854491232206860) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15637880997) (lf 13691543628) (lf 15637880997) (lf 15637880997)) (node (lf 14430036103) (lf 7896125297933001785398) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 138001057972280) (lf 16443613413) (lf 16443613413)) (node (lf 3326247) (lf 140747420860436) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 747680004737122326) (lf 1204357)) (node (lf 26941055131685) (lf 15033172035) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852041) (lf 7896125303430559924288) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257863) (lf 1130537660042870852) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 3285391) (lf 140748494864420) (lf 1006739467)) (node (lf 1482805) (lf 963880277192015900) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 891797947497889800) (lf 6510223437) (lf 6510223437)) (node (lf 13503521126143666995246) (lf 5534662808028219293704) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12147925125) (lf 1080953531370700830) (lf 1107986671322398776) (lf 12147925125)) (node (lf 499755) (lf 9297969755648862617644) (lf 499755) (lf 499755)) (node (lf 6510288969) (lf 1130534357884059662) (lf 6510288969) (lf 6510288969)) (node (lf 69826975031351) (lf 1153055654153191432) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 303139) (lf 864791194952532022) (lf 9076897092324469669996) (lf 303139)) (node (lf 35738222010417) (lf 131953073193006) (lf 35738222010417) (lf 35738222010417)) (node (lf 1585320401457348688) (lf 1130504672680280102) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293443) (lf 7969732108252646506510) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3424585) (lf 891795194960723990) (lf 2483101701)) (node (lf 1062952877763674252) (lf 17047249022) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 972888033719779464) (lf 9372026963314640552008) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15638257865) (lf 140750777180230) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552835723) (lf 3187075) (lf 1071947978161913894) (lf 112711552835723)) (node (lf 134702322573461) (lf 1144037459110920220) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443400389) (lf 140747891343368) (lf 16443400389) (lf 16443400389)) (node (lf 9372026984762366017710) (lf 6789077433839769534472) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963857191810515078) (lf 900814494413422636) (lf 1107993268392165444) (lf 963857191810515078)) (node (lf 1564827) (lf 9298059827641410191404) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 1130522263658627092) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 738667307924226060) (lf 1040507) (lf 1040507))) (node (node (lf 15369347237) (lf 918841539252813888) (lf 15369347237) (lf 15369347237)) (node (lf 1614019) (lf 8855337974269622157364) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 1130538757541249062) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 9076680867865308987406) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3473751) (lf 747687703466000420) (lf 13221666949)) (node (lf 131403384971431) (lf 1008900880973791260) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 8855446079352376918102) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 1130531064315183192) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96217938911367) (lf 1335363) (lf 140750642249776) (lf 96217938911367)) (node (lf 65424633258023) (lf 95668115193886) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269451923604) (lf 85221547048972) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 141303419363561) (lf 140746615554056) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1261056275651919880) (lf 810743601377476654) (lf 8560262136579375169606) (lf 1261056275651919880)) (node (lf 8389107765) (lf 139649520484396) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 85222218137622) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131196) (lf 140746883989516) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12282290311) (lf 13423108168) (lf 12282290311) (lf 12282290311)) (node (lf 15369543813) (lf 9298167918430513791028) (lf 15369543813) (lf 15369543813)) (node (lf 7047258181) (lf 130852286480432) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 7969669061156398088212) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 7305793448880598712356) (lf 11208302727)) (node (lf 7583703087) (lf 918833285130780700) (lf 7583703087) (lf 7583703087)) (node (lf 1062970472097415308) (lf 1130480481410842632) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057627309) (lf 140754334613612) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1225023080049508360) (lf 131954482479132) (lf 1108015258624950320) (lf 1225023080049508360)) (node (lf 9076626847213796245654) (lf 9371909846634584522782) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441649815) (lf 747682759824424974) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 9076689871766028861448) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 819754099167117364) (lf 140753058463824) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 7896071250339426730030) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 1130511269615927332) (lf 6376054815) (lf 6376054815)) (node (lf 141304359002353) (lf 8560262104693537964044) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 127555698213028) (lf 1135019264605519939) (lf 127555698213028) (lf 127555698213028)) (node (lf 48933166964805) (lf 9298077847537477845046) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 1130534360702631992) (lf 16443547813) (lf 16443547813)) (node (lf 3522861) (lf 1153029266679037972) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 82468741185558) (lf 1204359)) (node (lf 59926672416781) (lf 16107462768) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485877768) (lf 131954281152576) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 140754334285892) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3408241) (lf 9076861023945032040484) (lf 13624254603)) (node (lf 64324987412517) (lf 963882476215304220) (lf 64324987412517) (lf 64324987412517)) (node (lf 7584096337) (lf 972862740790706184) (lf 7584096337) (lf 7584096337)) (node (lf 132507192090799) (lf 639585919246123016) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3691241495) (lf 10603749406) (lf 1153052358839484472) (lf 3691241495)) (node (lf 516139) (lf 7896026213243641315372) (lf 516139) (lf 516139)) (node (lf 123709622509769) (lf 1130485979774369812) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805995245751) (lf 639588118269378572) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351843) (lf 963870381587324982) (lf 1351843) (lf 1351843)) (node (lf 1441187619047669808) (lf 7379517383576880857140) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 17248821471) (lf 1130512369261789222) (lf 17248821471) (lf 17248821471)) (node (lf 3416479) (lf 9002749776382260445198) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 1044917583902015510) (lf 4630618117)) (node (lf 61026184060971) (lf 783713199668314140) (lf 61026184060971) (lf 61026184060971)) (node (lf 1044953874296242312) (lf 8265105227498765598796) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175145161) (lf 127553751547984) (lf 16175145161) (lf 16175145161))) (node (node (lf 918828891447050372) (lf 3416479) (lf 9076861025044543668262) (lf 918828891447050372)) (node (lf 134702591025301) (lf 17046683676) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832836757) (lf 738675560435449868) (lf 14832836757) (lf 14832836757)) (node (lf 62129856946225) (lf 8559964864919107715080) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7896026205551422750854) (lf 963864889196724268) (lf 9002983993249698086980) (lf 7896026205551422750854)) (node (lf 2056371) (lf 8855355984270085161004) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 1130538756333289492) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 7969732107153134878732) (lf 2056427) (lf 2056427))) (node (node (lf 99517413499013) (lf 12886237248) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 7896125296833490157620) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 107762541953072) (lf 1892547) (lf 1892547)) (node (lf 3522841) (lf 8560181040999756775438) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 882795691481890852) (lf 1006706695)) (node (lf 131404458745999) (lf 1144008871808172060) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114947084) (lf 138552827412566) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016382146554406048989228) (lf 1130538760896692312) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 783713206178758790) (lf 94568939094044) (lf 1071965570347876400) (lf 783713206178758790)) (node (lf 101717107859607) (lf 7379517371482252951582) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1044920335097200652) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753663541484) (lf 7305793433487435923464) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 237595) (lf 900827139535339566) (lf 1153049061244076102) (lf 237595)) (node (lf 12953559221) (lf 7527082325669036064814) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 1130533258909286422) (lf 8389369885) (lf 8389369885)) (node (lf 2089087) (lf 882782498147827724) (lf 2089087) (lf 2089087))) (node (node (lf 8486322024707295297670) (lf 1135017070347386952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736542807803314182) (lf 9372026952319524274228) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693605) (lf 135250333057072) (lf 7315693605) (lf 7315693605)) (node (lf 3260709) (lf 747678905225494548) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3260771) (lf 1153029267752779812) (lf 13355835527)) (node (lf 7583834161) (lf 12080021532) (lf 7583834161) (lf 7583834161)) (node (lf 16040845511) (lf 698140414741495816) (lf 16040845511) (lf 16040845511)) (node (lf 139104127393965) (lf 140754334679156) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1204243) (lf 139648916504604) (lf 882806687403638840) (lf 1204243)) (node (lf 35737953558581) (lf 9372080983420424912926) (lf 35737953558581) (lf 35737953558581)) (node (lf 122609976533143) (lf 1130504671069667342) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549875) (lf 1062924286098538504) (lf 16980549875) (lf 16980549875))) (node (node (lf 14966579351) (lf 918833285130780707) (lf 1099009158747635792) (lf 14966579351)) (node (lf 8523341855) (lf 109962840309806) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 137999715794980) (lf 17114603743) (lf 17114603743)) (node (lf 141304358904001) (lf 9076870017950147264524) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 127555698196616) (lf 1080981569252753494) (lf 127555698196616) (lf 127555698196616)) (node (lf 57729796874311) (lf 9298122883533751631926) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 891820488761327684) (lf 7449944167) (lf 7449944167)) (node (lf 3178801) (lf 972858889278717972) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335435) (lf 3293509) (lf 7231952421693516349462) (lf 1335435)) (node (lf 95119232770189) (lf 1135039060579942512) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906183) (lf 112163608428616) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 1130522267014070342) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3277173) (lf 1107976775717486630) (lf 1155085)) (node (lf 64324987297813) (lf 1135019264605519900) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990867) (lf 1062934733338279944) (lf 1990867) (lf 1990867)) (node (lf 17114734831) (lf 666607514862911496) (lf 17114734831) (lf 17114734831))) (node (node (lf 84023517546408279781031942) (lf 1135014319085289502) (lf 8560181070686570725444) (lf 84023517546408279781031942)) (node (lf 94905178124558540946620442) (lf 7896071249239915102252) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761939) (lf 85222083657748) (lf 761939) (lf 761939)) (node (lf 135805189939383) (lf 8707529812508821061644) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351717) (lf 12214362166) (lf 1351717) (lf 1351717)) (node (lf 12953559225) (lf 100067638165556) (lf 12953559225) (lf 12953559225)) (node (lf 1153045214564942040) (lf 1130522264866586662) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3547567) (lf 1153012773601722382) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 140747555340310) (lf 9463472261)) (node (lf 61026049810447) (lf 963857187447488540) (lf 61026049810447) (lf 61026049810447)) (node (lf 15772262603) (lf 8855446073854818779212) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 130852286480464) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3359103) (lf 972878680487821360) (lf 1171471)) (node (lf 9002857885867424759956) (lf 7895981169550786134046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443482309) (lf 85221546786828) (lf 16443482309) (lf 16443482309)) (node (lf 62129722695761) (lf 7305658325498614562824) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825393673) (lf 1080958476085649452) (lf 9076861041537218084932) (lf 3825393673)) (node (lf 9224227824150015983770) (lf 117659287601196) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 747682760361295894) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675216444) (lf 1153011673955860492) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10846928735012479320070) (lf 1144019869408149568) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953940561512599404548) (lf 9298077846437966217268) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925283) (lf 10402529328) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 1071934784022380558) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543626759) (lf 3539291) (lf 1044925280483147812) (lf 1543626759)) (node (lf 1071961176664260750) (lf 918829986595848220) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 112713566560397) (lf 9372026976508780085344) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639757) (lf 1130533264412213352) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3288457225) (lf 107214061027356) (lf 129749620490288) (lf 3288457225)) (node (lf 135801968418983) (lf 8855337962174994251806) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 1071941932861472780) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913395) (lf 9002893888271801679880) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269899) (lf 1080959575597277230) (lf 1044953867785797712) (lf 1269899)) (node (lf 16980091061) (lf 9297969756748374245422) (lf 16980091061) (lf 16980091061)) (node (lf 1810637) (lf 140747891458070) (lf 1810637) (lf 1810637)) (node (lf 14093884496544365527102) (lf 891789697402585100) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12416508041) (lf 1008918477656555596) (lf 12416508041) (lf 12416508041)) (node (lf 15503794375) (lf 7527136373262611120182) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 882806692436803640) (lf 15906709733) (lf 15906709733)) (node (lf 3211559) (lf 81369229557780) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7305658333200028598407) (lf 3260777) (lf 9076689887159191650340) (lf 7305658333200028598407)) (node (lf 7717953587) (lf 963870381587218460) (lf 7717953587) (lf 7717953587)) (node (lf 122059348295822) (lf 747682759421771784) (lf 122059348295822) (lf 122059348295822)) (node (lf 9298240007368015970476) (lf 630578717843881992) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12013723795) (lf 819744752982736926) (lf 891813886658396216) (lf 12013723795)) (node (lf 1405158271937331252) (lf 8855220876281263800364) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9076798002144061571222) (lf 1130512367651176462) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461493) (lf 140746615816200) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15101075615) (lf 1008905283517022260) (lf 140753998102608) (lf 15101075615)) (node (lf 17114341567) (lf 9298077843139431333934) (lf 17114341567) (lf 17114341567)) (node (lf 14967038111) (lf 1062939682415673380) (lf 14967038111) (lf 14967038111)) (node (lf 141304224555201) (lf 6051207674188580175886) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 7181017131) (lf 14362001475) (lf 7181017131) (lf 7181017131)) (node (lf 57729259986953) (lf 9371954895824997842998) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 972885282054144068) (lf 7986864231) (lf 7986864231)) (node (lf 3359031) (lf 1153049057888632852) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 7305649325995941199894) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 1080987066810892384) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 9372080996614564446262) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 1130533261996294212) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490004101) (lf 3244397) (lf 1071946878650286116) (lf 13490004101)) (node (lf 16308953267) (lf 963875879145439260) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 1130504670667014152) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324271) (lf 7969624018563054534664) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1946329107) (lf 918821190502998046) (lf 1062950674377605176) (lf 1946329107)) (node (lf 105565532897460) (lf 8264952087519248678956) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287348809) (lf 1062934733740933134) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975260759) (lf 1153049057083326472) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15033958558) (lf 13087703092) (lf 9076861061328427384936) (lf 15033958558)) (node (lf 17114325167) (lf 123156980039726) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600517712) (lf 140754334023716) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1157564758318907584) (lf 7231862345302922264590) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1089541) (lf 3293511) (lf 882787995705966614) (lf 1089541)) (node (lf 846771849111306380) (lf 16913031292) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595131529) (lf 123158724870216) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621357445551800392) (lf 1130534361642156102) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 5167620109) (lf 3277175) (lf 1153030367398641702) (lf 5167620109)) (node (lf 101716973740181) (lf 1144031961552699420) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564352197) (lf 1130537656016338952) (lf 14564352197) (lf 14564352197)) (node (lf 17114718439) (lf 8559955857719852957704) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782210711) (lf 878297596391964716) (lf 1062957271447371844) (lf 118209782210711)) (node (lf 2056381) (lf 8265042159511796252716) (lf 2056381) (lf 2056381)) (node (lf 778267) (lf 1130512368053829652) (lf 778267) (lf 778267)) (node (lf 1144050110474928310) (lf 9076473701182937939980) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 88255274414894044026257412) (lf 1144014369366499382) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 9371810779537410097204) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 1071947981182058534) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 828740402130911246) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 747687701318516772) (lf 11074117765)) (node (lf 91277957943850287122169870) (lf 819749693805658140) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162629) (lf 9298239989218691383372) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 17181139024) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911371) (lf 3506559) (lf 972885277557686320) (lf 96217938911371)) (node (lf 31339772698647) (lf 6715398556030482104350) (lf 31339772698647) (lf 31339772698647)) (node (lf 990910679371776148) (lf 1130511268005314572) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 13577312604388730732592) (lf 891787497708060680) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5973155861) (lf 1144008871808172067) (lf 1098987168514834502) (lf 5973155861)) (node (lf 8389140541) (lf 131952938975276) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956932425629850) (lf 882790749182656534) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224653533) (lf 1062926485121531916) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12282355879) (lf 963880284506996808) (lf 12282355879) (lf 12282355879)) (node (lf 125907571875973) (lf 9371909858729212428340) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 138004279394352) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 675621311187435540) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 140748494602276) (lf 4765048839)) (node (lf 62125695688749) (lf 1135002771930857500) (lf 62125695688749) (lf 62125695688749)) (node (lf 990904631520952460) (lf 9372081028500401651824) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057823917) (lf 1071986464089030764) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5436219405) (lf 112163272884252) (lf 1062968266563715120) (lf 5436219405)) (node (lf 7010591510958326464662) (lf 112160789856286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653084887) (lf 1130485979371716622) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577880243) (lf 8707754990291166740488) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302559) (lf 1135002771931029550) (lf 140751984590928) (lf 1302559)) (node (lf 4362592287) (lf 100067235512366) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 137999715532836) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099733975230) (lf 1044912086343876620) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15637717129) (lf 13690830915) (lf 15637717129) (lf 15637717129)) (node (lf 8486466154191170060422) (lf 8265060179407863906358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 1130522266074546232) (lf 15906676933) (lf 15906676933)) (node (lf 3375405) (lf 828743700665794580) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 7305658333195195957270) (lf 1335429)) (node (lf 59926403964965) (lf 15033983072) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 112163071557696) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 1130538759554515012) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033271307) (lf 3309935) (lf 8560262117887677497380) (lf 5033271307)) (node (lf 31339638579237) (lf 1080973869248479260) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965261) (lf 1130512367248523272) (lf 7583965261) (lf 7583965261)) (node (lf 13503584176538450182190) (lf 639585917098639368) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 98966046916740) (lf 1080950779504255006) (lf 140749837041720) (lf 98966046916740)) (node (lf 499739) (lf 9371756731943835041836) (lf 499739) (lf 499739)) (node (lf 1549291054346977352) (lf 1130537656418992142) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 13798700558169410289718) (lf 1153056753664835592) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 319523) (lf 900819991971561526) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 9372026949020989390894) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457315920) (lf 882796796832153638) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3318163) (lf 8560027918612425900046) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 8560181045397803286550) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 1144052854756982908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044945627757707400) (lf 138551887888456) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789388489) (lf 140754334302278) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552835717) (lf 3219847) (lf 1098969576328790054) (lf 112711552835717)) (node (lf 103916265447573) (lf 16107044892) (lf 103916265447573) (lf 103916265447573)) (node (lf 14161584277) (lf 140754333794312) (lf 14161584277) (lf 14161584277)) (node (lf 1974385) (lf 7305586267904576503816) (lf 1974385) (lf 1974385))) (node (node (lf 963870386419851410) (lf 900827139401121836) (lf 140750642348100) (lf 963870386419851410)) (node (lf 2056383) (lf 9371846803936382615596) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 1130531059751780372) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 7231862344203410636812) (lf 2072827) (lf 2072827))) (node (node (lf 12148056197) (lf 963875879145463872) (lf 12148056197) (lf 12148056197)) (node (lf 1630403) (lf 109963242962996) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 140754334040102) (lf 1876131) (lf 1876131)) (node (lf 3277079) (lf 1153029266276384782) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 7969741127546529169444) (lf 13221798021)) (node (lf 131403384971407) (lf 1080958476085461020) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947140) (lf 123159664394326) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930605) (lf 1130533263338471512) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671480967) (lf 89620801110044) (lf 108857020432432) (lf 10671480967)) (node (lf 65424633159703) (lf 7527082316872943042590) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854576788) (lf 137998105182220) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 141303419347177) (lf 7305739390291907379208) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1261056277933637652) (lf 819750800632234030) (lf 8707836089169320017990) (lf 1261056277933637652)) (node (lf 4094009373) (lf 9372080991117006307372) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 137998776270870) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345000124) (lf 828739302619283468) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15503646887) (lf 13422362691) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 9371954894725486215220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 138004682096688) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 6125057704176870785044) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 882795692287361060) (lf 13355786375)) (node (lf 4362477613) (lf 963869282075574300) (lf 4362477613) (lf 4362477613)) (node (lf 16040681671) (lf 698136016694919176) (lf 16040681671) (lf 16040681671)) (node (lf 139104127590605) (lf 1130538762373087342) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1225023082331226124) (lf 1335324) (lf 1108016358136594480) (lf 1225023082331226124)) (node (lf 9076653869361651826838) (lf 131951999451166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 1130494775464869902) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415221) (lf 1153030365385375752) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10551960982613777399822) (lf 864790095440904244) (lf 1099008059235991632) (lf 10551960982613777399822)) (node (lf 8523341879) (lf 8265006131814288850990) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 891802896575283236) (lf 8523603999) (lf 8523603999)) (node (lf 141304359002337) (lf 8707836057283482812428) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 127554490237064) (lf 1135019269370642508) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729259987013) (lf 9371864823832450269238) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 1130537659237564472) (lf 15369543845) (lf 15369543845)) (node (lf 3359023) (lf 891794095449096212) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 972859988790083606) (lf 1335431)) (node (lf 59926403915789) (lf 16107044931) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 138551351017536) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781959) (lf 108862053679174) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 3457393) (lf 828753594659766310) (lf 11476787339)) (node (lf 31339638464533) (lf 1008918473160097820) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 1130522262853320712) (lf 1728595) (lf 1728595)) (node (lf 140203907735783) (lf 7969633025762309292040) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5838725143) (lf 13087522846) (lf 1153055657374416952) (lf 5838725143)) (node (lf 516123) (lf 100067101294636) (lf 516123) (lf 516123)) (node (lf 15101272265) (lf 1130493676355878932) (lf 15101272265) (lf 15101272265)) (node (lf 140204310323415) (lf 1152999579327774732) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1368227) (lf 963877534855512118) (lf 1368227) (lf 1368227)) (node (lf 1441187618913452080) (lf 7527091336166825705524) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15101305049) (lf 91269867634726) (lf 15101305049) (lf 15101305049)) (node (lf 3449251) (lf 9076536752677232869390) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3342667) (lf 1062931982679932950) (lf 2483200005)) (node (lf 26941189316623) (lf 810734797835190300) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 8855401037858544992332) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 138004279394384) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112161729912970) (lf 3473789) (lf 882806686598234160) (lf 112161729912970)) (node (lf 134702322458773) (lf 1144052852273938460) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443449541) (lf 1130493675819008012) (lf 16443449541) (lf 16443449541)) (node (lf 62129856913489) (lf 1153003977105915912) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1543675913) (lf 963864884029186092) (lf 1153040265016705092) (lf 1543675913)) (node (lf 1400987) (lf 112161729380396) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 140747891441684) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 8560027917512914272268) (lf 2072701) (lf 2072701))) (node (node (lf 125906229502117) (lf 12885450816) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940561512800755778) (lf 8265060178308352278580) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892515) (lf 138001863180336) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 1153030365788028942) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 891802890870849572) (lf 1543577607)) (node (lf 855780147877691534) (lf 810743593928343580) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939107644646129676) (lf 139652339056726) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091627) (lf 140751984877656) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1006739465) (lf 107213926793244) (lf 140750776483888) (lf 1006739465)) (node (lf 135802102669479) (lf 7527091324072197799966) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 1130531059214909452) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753663541480) (lf 882780299124572168) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 253979) (lf 918841538044854318) (lf 9076861042636729712710) (lf 253979)) (node (lf 12953559213) (lf 7896017207143898185774) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 1130534358420930582) (lf 1843421) (lf 1843421)) (node (lf 14093884496544902529118) (lf 7969876222341210996748) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416508069) (lf 1144024264971190339) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821732469624815622) (lf 138550545711156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 138005219033136) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 828743699055116308) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 891802891542118436) (lf 11208417415)) (node (lf 11216124835161333678124) (lf 1135006070465789980) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14966907023) (lf 1130485978969063432) (lf 14966907023) (lf 14966907023)) (node (lf 9298240007368016167116) (lf 140754334695542) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1543675923) (lf 139651063988252) (lf 7969876246530466807864) (lf 1543675923)) (node (lf 3825655861) (lf 7379481350381815316524) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 882790748645785614) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 1071931485487497224) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12819095695) (lf 918833285130903604) (lf 140753461166160) (lf 12819095695)) (node (lf 12953575607) (lf 7896125293534955274286) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 1130522264732368932) (lf 15101321375) (lf 15101321375)) (node (lf 141304358772929) (lf 6051198666989325418510) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1400875) (lf 1080981565829988419) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 9371909859828724056118) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 1130512371275055172) (lf 7986815079) (lf 7986815079)) (node (lf 3375413) (lf 1044916484390387732) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597579) (lf 3342661) (lf 7305739397988488773654) (lf 1597579)) (node (lf 130303739125925) (lf 1144046255204073539) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125705) (lf 9298077857433082495048) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282160193960349040712) (lf 1044943975603830854) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1946263563) (lf 3309941) (lf 140748628820006) (lf 1946263563)) (node (lf 93089501971846011145191444) (lf 1144026463994478620) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728659) (lf 1130533257969762312) (lf 1728659) (lf 1728659)) (node (lf 140203907735727) (lf 6789068426640514777096) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985488019) (lf 1144003926154002462) (lf 9002902928456405270596) (lf 100615985488019)) (node (lf 1564861) (lf 8265006130714777223212) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 137998641790996) (lf 761931) (lf 761931)) (node (lf 1144050111280365782) (lf 1153002877862707212) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10773132750418740527108) (lf 13087719478) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17248559293) (lf 9297978767246163886132) (lf 17248559293) (lf 17248559293)) (node (lf 843877) (lf 1044926383417786406) (lf 843877) (lf 843877)) (node (lf 3383707) (lf 78070694674446) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 1153040261929697302) (lf 10000343173)) (node (lf 61026049777679) (lf 1080950779503951900) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 123158993305676) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 138004682096720) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080497675) (lf 3383707) (lf 1107986671322202160) (lf 2080497675)) (node (lf 9002839869819446395028) (lf 8855211861385427648542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832672917) (lf 137998104920076) (lf 14832672917) (lf 14832672917)) (node (lf 62129722695729) (lf 747672310303211528) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5972877321) (lf 11543085091) (lf 972886377069412422) (lf 5972877321)) (node (lf 1548349) (lf 9371909854331165917228) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 1130494776001740822) (lf 2056403) (lf 2056403)) (node (lf 14020088513050138345532) (lf 828739301008605196) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10847144912193109418018) (lf 1144019866924638272) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13758963909) (lf 9371864822732938641460) (lf 13758963909) (lf 13758963909)) (node (lf 1990851) (lf 16844980272) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 140747018469390) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 1062939679261065252) (lf 2617368583)) (node (lf 1071961176664227982) (lf 963865983540641820) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306960629957) (lf 138553498501216) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 1130534363923857512) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5435940873) (lf 105557613084700) (lf 130849266335792) (lf 5435940873)) (node (lf 135801968418967) (lf 109961766567966) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038389123694614) (lf 1130534357749841932) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577896691) (lf 1153029265873731592) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478020865789331144716) (lf 1080971124630487086) (lf 1062968266563715152) (lf 10478020865789331144716)) (node (lf 16980091053) (lf 7379517380278345973806) (lf 16980091053) (lf 16980091053)) (node (lf 2072797) (lf 140754333909014) (lf 2072797) (lf 2072797)) (node (lf 115457101795695841518534718) (lf 7969885229540465754124) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15637880999) (lf 1008918479804039244) (lf 15637880999) (lf 15637880999)) (node (lf 13490512007) (lf 105565330604086) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 1130511270958104632) (lf 16443580645) (lf 16443580645)) (node (lf 3227943) (lf 972858889278455828) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3309929) (lf 1153030367264423972) (lf 1122313)) (node (lf 12282405043) (lf 1008906378532012060) (lf 12282405043) (lf 12282405043)) (node (lf 130855441318030) (lf 1130494775062216712) (lf 130855441318030) (lf 130855441318030)) (node (lf 9298226494919463764140) (lf 6789032397843495747592) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161207443) (lf 864777994370547742) (lf 7969885253729721565240) (lf 14161207443)) (node (lf 106115288719541) (lf 95669054717996) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076770979996205891734) (lf 85221681266702) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549813) (lf 8560262102494514708488) (lf 16980549813) (lf 16980549813))) (node (node (lf 1573022) (lf 1008913530995081268) (lf 8707908156658962727000) (lf 1573022)) (node (lf 12819292335) (lf 8855401021365870575662) (lf 12819292335) (lf 12819292335)) (node (lf 2089183) (lf 1130533259848810532) (lf 2089183) (lf 2089183)) (node (lf 141303419248833) (lf 9076473702282449567758) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 11745468587) (lf 14362894422) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 131953610063926) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 1130522266879852612) (lf 7449927751) (lf 7449927751)) (node (lf 3424567) (lf 9076861015148939018260) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 1106053) (lf 3350935) (lf 738672807629848598) (lf 1106053)) (node (lf 8633859947400709554314) (lf 1080987068958376032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 7896107289032050409536) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 1071964473856475204) (lf 16040927463) (lf 16040927463))) (node (node (lf 109960357789828) (lf 3162479) (lf 1098968476817162276) (lf 109960357789828)) (node (lf 16308920467) (lf 12885426204) (lf 16308920467) (lf 16308920467)) (node (lf 5436448841) (lf 882790748243132424) (lf 5436448841) (lf 5436448841)) (node (lf 69826438291503) (lf 1152998479547695112) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3557007381) (lf 918841536971112478) (lf 1071957873766563896) (lf 3557007381)) (node (lf 516157) (lf 8855247897879028072492) (lf 516157) (lf 516157)) (node (lf 6510288983) (lf 1130533258372415502) (lf 6510288983) (lf 6510288983)) (node (lf 69826975162455) (lf 9076861008551869251592) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1835200) (lf 1135006070465912884) (lf 1153055660595642472) (lf 1835200)) (node (lf 17114325151) (lf 9298167915131978907694) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 91269867372582) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3187075) (lf 7305649321597894688782) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3342663) (lf 8560172038198548529174) (lf 872488965)) (node (lf 1062952877763674276) (lf 17046986878) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906121) (lf 131954818023496) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621357445551784008) (lf 1130537660177088582) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 5167751181) (lf 3342711) (lf 972868784883367974) (lf 5167751181)) (node (lf 99517816152213) (lf 1080987063388209180) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443449555) (lf 1107970729612066824) (lf 16443449555) (lf 16443449555)) (node (lf 16040911023) (lf 6124994647185017716744) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145159) (lf 819749701120606252) (lf 1071964470836330564) (lf 118209782145159)) (node (lf 1564851) (lf 8855337969871575646252) (lf 1564851) (lf 1564851)) (node (lf 104576584825608356753915930) (lf 85222083919892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372058511608756486326) (lf 1153003977374351372) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12148121765) (lf 900827140743299136) (lf 12148121765) (lf 12148121765)) (node (lf 614467) (lf 7896107282434980642868) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1130534359494672422) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 1153022669206519822) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 6789149506826970382372) (lf 13221601413)) (node (lf 91277957943850287122137102) (lf 918828887084204060) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388872717) (lf 138552156323916) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 17181925456) (lf 1941613) (lf 1941613))) (node (node (lf 10671480971) (lf 3539327) (lf 1044942872669356080) (lf 10671480971)) (node (lf 65424767508519) (lf 7527055295275178770462) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269854691476) (lf 891797947766325260) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 132507192107241) (lf 74772159791112) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5973155849) (lf 1144008874291871788) (lf 1107994367903793222) (lf 5973155849)) (node (lf 4094074925) (lf 9372026947921477763116) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 1130511268676403222) (lf 1810525) (lf 1810525)) (node (lf 141304224653501) (lf 1098955282677366796) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11745419399) (lf 1080973869248479299) (lf 11745419399) (lf 11745419399)) (node (lf 15369609413) (lf 8855446060660679245876) (lf 15369609413) (lf 15369609413)) (node (lf 7315726437) (lf 129752774836272) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 6789077440436839301140) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 828752496758816804) (lf 9597689991)) (node (lf 4362477615) (lf 1144009971319816220) (lf 4362477615) (lf 4362477615)) (node (lf 1062970472097464460) (lf 139654889193596) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091597) (lf 1130534364192292972) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5436219401) (lf 117653516083228) (lf 1071984262045827120) (lf 5436219401)) (node (lf 9076653869361651925158) (lf 8855401012569777553438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881943) (lf 738675560569667598) (lf 122610110881943) (lf 122610110881943)) (node (lf 16309182643) (lf 8781541966586139164680) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551816850382935736334) (lf 1135014320159031342) (lf 1099005860212703312) (lf 10551816850382935736334)) (node (lf 8523358271) (lf 9297978763947629002798) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 1130504672546062372) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099197104318) (lf 1062926485121794060) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15637880969) (lf 13691805772) (lf 15637880969) (lf 15637880969)) (node (lf 1646665) (lf 8855355989767643299894) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1130531062167699512) (lf 15906676901) (lf 15906676901)) (node (lf 3391789) (lf 7969822183543728963604) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 828744798566744086) (lf 1597573)) (node (lf 26941055082509) (lf 1135030262339436640) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745161) (lf 117660629778496) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 140750642962500) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 3342703) (lf 8707836070477622345764) (lf 9597722763)) (node (lf 64325255864371) (lf 13422362652) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223433) (lf 85221278613512) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735787) (lf 6789041405042750504968) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237015) (lf 1080971123556745246) (lf 1153040264211398712) (lf 1237015)) (node (lf 1007677) (lf 7379517379178834346028) (lf 1007677) (lf 1007677)) (node (lf 15101272279) (lf 1130538755930636302) (lf 15101272279) (lf 15101272279)) (node (lf 140204310421719) (lf 6051171644292049518604) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 352291) (lf 900827140072210486) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 138550143057966) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401323098192) (lf 1130511269750145062) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326211) (lf 8707601871202370748430) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3539273) (lf 1153030366324899862) (lf 1409392645)) (node (lf 1062952877763625100) (lf 1144052852273938499) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560262138234951729288) (lf 139651399532616) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145189) (lf 118757658394704) (lf 16175145189) (lf 16175145189))) (node (node (lf 94567463469188) (lf 3375485) (lf 140748629082150) (lf 94567463469188)) (node (lf 134702859493557) (lf 1135039055815114780) (lf 134702859493557) (lf 134702859493557)) (node (lf 16443400341) (lf 698136016963354636) (lf 16443400341) (lf 16443400341)) (node (lf 62129856946281) (lf 675614716265152520) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870385950048390) (lf 918828892922937388) (lf 8560262135479863541828) (lf 963870385950048390)) (node (lf 1466539) (lf 7896125292435443646508) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 1062934734143586324) (lf 2056413) (lf 2056413)) (node (lf 2089211) (lf 7305649320498383061004) (lf 2089211) (lf 2089211))) (node (node (lf 15369412773) (lf 1080969474624847936) (lf 15369412773) (lf 15369412773)) (node (lf 1663171) (lf 9298059832039456702516) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 101165472088112) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 891790796914212878) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7231862348606289805445) (lf 3539287) (lf 1153012775078117412) (lf 7231862348606289805445)) (node (lf 105015105872015) (lf 11543085084) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344237589254090412032012) (lf 131955757547606) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722466349) (lf 1130534362850115672) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745222791) (lf 86865915133980) (lf 972886377069330480) (lf 11745222791)) (node (lf 93694038668630720082395158) (lf 98966650126366) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 972862741059141644) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837160) (lf 828737103596027912) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1261056277933637640) (lf 864786796906020910) (lf 1153040265150922822) (lf 1261056277933637640)) (node (lf 8389107757) (lf 7084360467899201519662) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 1130522263792844822) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513899808129212) (lf 8707691942095406694412) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100617059360903) (lf 13423370312) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 131953475846196) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 134150821412912) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 738671705970737172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3195235) (lf 7969876235535350530084) (lf 10134610055)) (node (lf 62126769446957) (lf 1008905279020367900) (lf 62126769446957) (lf 62126769446957)) (node (lf 13624729743) (lf 1130481580922486792) (lf 13624729743) (lf 13624729743)) (node (lf 139104127590573) (lf 140754334629998) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225023082331226120) (lf 548892) (lf 140753461166128) (lf 1225023082331226120)) (node (lf 9076653868811560468630) (lf 138549069316126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 85221681004558) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329300533) (lf 972852292208951304) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10671546511) (lf 864790088998453300) (lf 1108015258624950352) (lf 10671546511)) (node (lf 4228243487) (lf 105564793733166) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 1130512369127571492) (lf 15101321431) (lf 15101321431)) (node (lf 141304359002305) (lf 1153049057351761932) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1044936279761125512) (lf 1144026463994478659) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 40136939708425) (lf 8855401025763917086774) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 1130538758749208632) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457327) (lf 8560181044298291658772) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1107967979624464406) (lf 1597575)) (node (lf 90671650296583557193433100) (lf 16107724912) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147973) (lf 139650862661696) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 138001997496390) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3482023) (lf 882796790993518630) (lf 13624270987)) (node (lf 64325255864357) (lf 1080976068271767580) (lf 64325255864357) (lf 64325255864357)) (node (lf 12470512451469747699730) (lf 1044920334828765192) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175194343) (lf 1152999579059339272) (lf 16175194343) (lf 16175194343))) (node (node (lf 5838921751) (lf 1134996726899245086) (lf 891820483728162884) (lf 5838921751)) (node (lf 1007679) (lf 9297978762848117375020) (lf 1007679) (lf 1007679)) (node (lf 123159866687688) (lf 747682760227078164) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310323383) (lf 666609713886167052) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1400995) (lf 1080963977066709046) (lf 1400995) (lf 1400995)) (node (lf 12953575609) (lf 7896026217641687826484) (lf 12953575609) (lf 12953575609)) (node (lf 17248821469) (lf 137999850012710) (lf 17248821469) (lf 17248821469)) (node (lf 3482023) (lf 1153011674090078222) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 1098960780235767830) (lf 4630683653)) (node (lf 61026184060967) (lf 819741997224149020) (lf 61026184060967) (lf 61026184060967)) (node (lf 12175328511995280900106) (lf 117661435084876) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1925227) (lf 129752774836304) (lf 1925227) (lf 1925227))) (node (node (lf 918828891447050372) (lf 3506557) (lf 891813885987192880) (lf 918828891447050372)) (node (lf 6936804533563976614036) (lf 6420241643651337650206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564237461) (lf 747682759690207244) (lf 14564237461) (lf 14564237461)) (node (lf 62129856913457) (lf 7305649318299359805448) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3825393685) (lf 1008913530458210348) (lf 9003056050843736145988) (lf 3825393685)) (node (lf 2056363) (lf 9298077842039919706156) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 140754333892628) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675347548) (lf 8707601870102859120652) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412526040113556504708) (lf 13087801408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 8855355988668131672116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 108862053597232) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 972855590743834638) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 90165322580004) (lf 2617319431)) (node (lf 1071961176664260774) (lf 819750793317302300) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939109294114897932) (lf 131956428636256) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873101) (lf 140754334449752) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3288457229) (lf 95668450738204) (lf 118753162035248) (lf 3288457229)) (node (lf 135802102669463) (lf 100066161770526) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 1062934733606715404) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753663525096) (lf 7969876220142187741192) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1302683) (lf 963865983540813870) (lf 1153055658313941062) (lf 1302683)) (node (lf 16980123837) (lf 8264952088618760306734) (lf 16980123837) (lf 16980123837)) (node (lf 15101305037) (lf 1130537656955863062) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902529086) (lf 8707745985290935238668) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11208532105) (lf 1144024269602144328) (lf 11208532105) (lf 11208532105)) (node (lf 12027736550504384708614) (lf 139650057355316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564517) (lf 17181138992) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 882786895388868628) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 7969885242734605287460) (lf 13355901063)) (node (lf 1466419) (lf 1144013269854748700) (lf 1466419) (lf 1466419)) (node (lf 16040648847) (lf 738675560167014408) (lf 16040648847) (lf 16040648847)) (node (lf 9298240007368016167084) (lf 5239505895649074839560) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10134659219) (lf 774708756708950046) (lf 9076680890955053170744) (lf 10134659219)) (node (lf 4362543159) (lf 7895990184446622285868) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571270) (lf 1130511268139532302) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662517) (lf 1098953083654373384) (lf 16443662517) (lf 16443662517))) (node (node (lf 14966579343) (lf 918841538447507508) (lf 1108019656671526992) (lf 14966579343)) (node (lf 12953575599) (lf 8265060175009817395246) (lf 12953575599) (lf 12953575599)) (node (lf 1827031) (lf 1044925283906158628) (lf 1827031) (lf 1827031)) (node (lf 141304224686305) (lf 666610813397794830) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 3154485291) (lf 1080981571400237142) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 8855446061760190873654) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 107762542051396) (lf 7047274567) (lf 7047274567)) (node (lf 3424565) (lf 140747421122580) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335443) (lf 3162439) (lf 828744800177422358) (lf 1335443)) (node (lf 130303739125901) (lf 1144046259834699888) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 8855401035659521736776) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621357445551800420) (lf 1130531063107223622) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 3020005387) (lf 3342709) (lf 1153022670817132582) (lf 3020005387)) (node (lf 93091568025198314593337380) (lf 1008923970718318620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 1071941932593037320) (lf 16309215443) (lf 16309215443)) (node (lf 16175194287) (lf 7305577260705321746440) (lf 16175194287) (lf 16175194287))) (node (node (lf 118208171532435) (lf 1144001175226966046) (lf 1153030369411907652) (lf 118208171532435)) (node (lf 1548467) (lf 105564659515436) (lf 1548467) (lf 1548467)) (node (lf 1007709) (lf 1130504671472320532) (lf 1007709) (lf 1007709)) (node (lf 1144050111280365750) (lf 7231799293808627335180) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10773348927599370608674) (lf 1135007172595253302) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 17248559289) (lf 9371765743541136310324) (lf 17248559289) (lf 17248559289)) (node (lf 876645) (lf 1130531060959739942) (lf 876645) (lf 876645)) (node (lf 3162383) (lf 972855590743572494) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074084997) (lf 3539277) (lf 1153049058022850582) (lf 11074084997)) (node (lf 91276186993368266130636814) (lf 10603446300) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1925323) (lf 9298167931624653324364) (lf 1925323) (lf 1925323)) (node (lf 15906726059) (lf 138005084799056) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154239495) (lf 3408255) (lf 140749836845104) (lf 3154239495)) (node (lf 9002857884217955877012) (lf 94568603549726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443482261) (lf 828747552983023628) (lf 16443482261) (lf 16443482261)) (node (lf 62129722499121) (lf 1153012773199069192) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5973155863) (lf 11544059948) (lf 1044943972181082182) (lf 5973155863)) (node (lf 4362575925) (lf 8855446056262632734764) (lf 4362575925) (lf 4362575925)) (node (lf 1728667) (lf 85222217875478) (lf 1728667) (lf 1728667)) (node (lf 114852565098911132447113276) (lf 891789696731316236) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10847144907794593103878) (lf 1144021520621748288) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840344261) (lf 8265105214304626065460) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 118757658394672) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 8560262105793049591822) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 1071946878650023972) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 1008901980485435420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 139653010145376) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 1130537662458789992) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5436219407) (lf 109962102112284) (lf 134148203872304) (lf 5436219407)) (node (lf 135802505322663) (lf 9298059819944828796958) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 1130537656284774412) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662547) (lf 891787498379329544) (lf 16443662547) (lf 16443662547))) (node (node (lf 10478164980977407000588) (lf 11678277678) (lf 1071975465952673872) (lf 10478164980977407000588)) (node (lf 1564735) (lf 7527091332868290822190) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 747687708499165220) (lf 16980353229) (lf 16980353229)) (node (lf 141304358953199) (lf 8707754992490189996044) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15637733513) (lf 1080976068271767619) (lf 15637733513) (lf 15637733513)) (node (lf 127008023060679) (lf 7896107283534492270646) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 1130512370469748792) (lf 15638241477) (lf 15638241477)) (node (lf 3260711) (lf 1044916484390125588) (lf 3260711) (lf 3260711)))) (node (node (node (lf 73735) (lf 3342697) (lf 972867685371740196) (lf 73735)) (node (lf 12148170899) (lf 12214255644) (lf 12148170899) (lf 12148170899)) (node (lf 130856783528078) (lf 85221278351368) (lf 130856783528078) (lf 130856783528078)) (node (lf 9298240007367613317292) (lf 7231754255613330292744) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161436819) (lf 878307491057238046) (lf 1153030368606601272) (lf 14161436819)) (node (lf 12416639157) (lf 7379508371979579588652) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061472918) (lf 137998239399950) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443547829) (lf 8707836055084459556872) (lf 16443547829) (lf 16443547829))) (node (node (lf 1835166) (lf 12080021539) (lf 9003056061838852423768) (lf 1835166)) (node (lf 12819292319) (lf 117659421818926) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 1130534359360454692) (lf 1826975) (lf 1826975)) (node (lf 1157564759124345056) (lf 6125057700878335901710) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 11611234443) (lf 1135024762163740739) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 9298239977124063477814) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 1044942876092203076) (lf 7449927719) (lf 7449927719)) (node (lf 3277113) (lf 1153052356423565332) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p39375 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16dc35544e78b8e188a270c4e709c2151298ed3170c454c6e311931987a64c5e9458876a62b08dc0df5313874617541dc5311900e209c1e9530f828e41fa27fc75f2115060e82b80db1f124aec128824925b6118422d822708f20d542b8818289fb13f429984fea61b126427d530b8dba17a42e1530988ee4212983c02d076e110c06d80e11f124aec7985305902e0ee2981c04325754c0616682c0a5ff201c43f861ea5fb0f9c20a86230b9641b297dc60109ae0f5297cc17325a90bb630a806d07c90bae175832705d94bde01d92c8a5eb016c0458004a4fb062c93e42c1831a0b02979c7410cea10e42588464a5e304bc0058086a5df063416381c125361892976c4eb07c94bae005800702514ba6003812a858317e403081c0857b0b0418f82bca5cf15dc1ec84f6a3ff15f434d876282630e148ff412d8262004c09652e5887211ea33fc0f7021919ee33f85a70cf54b8e394854f014e49b43288219116a1fa644b87e88fd7204c3f552e18bee188a96fc81f25594b760fb8244895b12b42a252db811e02ba96cc5e90e014b5e1be82e4a5ab03dc09552d38b4a169c35552d1814e2a52967c8ab103e0f4a966c5f70bf2428a0d0c18b006208540d052cb811e034a964c08f01654b1e07b808f00451c96397872d0f051c8639085b10e494b160ca92c38c2e074a960c3772409230616888c10ffb22a43fe52bf8c1e1d7c38f52bd8e3e1c7417184f8a577023c05852b982b602c295bc49b0dd122664568898a56b065c0ff8022a5671d7c35552b1858e0702957c0150b854ab630283d3874a0f4a955c3a500ca0f52954c7d3254f222c44d52a584fa0cea951c1950c26170a950c57108f54a7e310929d837e4a6e40888768fe722ac3f95299881a0fcc646529783fa095294acded052a34c28d6c72923594a4e35480d308f54a462e187310dc61512458c4210c691e4e458879310c2162239cc3450e714a3e1d183b6a51b0e941e8528b9156207a944c5310a861192943c18b03411ce63948738a50b01a4043528383d607cc0e380868e6f1ca439b46df8e621b7a940c3a30b960ffc1db47618ec249fe25585448dbf1b7c2a2527d852a173401a81a2a4f7172c2018622a4f307f404a80d2a4ef1bf43a640b98b020e1c3b340b5816a002405c5267a4ce162293ac55b077a1192939c72f0af21c643b2527182aa0dac089816aa48b0d8c922526f8df21bcc2e1526d869e194439e526b8b16499e1c8874f90ce21a4407451d8e5e0dec2b987750eca183c1ab85590e9e18ec92e44578ae6499a228c4510a3a115a934c54f0c9646b2933c72f0eea49961bd8766a4c7136c3cac7950f8949862af874ea4bf10fc399857d0d421d9c1948644a4bb1cb43a6874f0dba178c2e1525b8b161d6c92cd1a110bd1ec645487b0a4af0e143b452558d6e17cc31252538b9a0682928c4e907c9493e25584bb0a89493617187d6a457025412480d28b431c342d086228007000c000922aa4970a1419d52498ab6119a923c27d05cd490e0b7924301a549161a28390a48700640955241915621da91fc599030948f61ca8a992477029c527523981ee04ba3b4c72f0ed148de1d58193009a008a44ec55b0a89221e45588868f1b1e3444e52359a1634242a252338f9e21e2918c5ed009a0f32917c85d103548b60b781290032034a3e7c8ad0f9d1f5e36e87228f231e443eb409982b60262915c5cb0c4648a68f483b8a44f02940538a4c90a3222c42850ed8be617d487652258c22186412b52238aae488621c8464a41306a401147c1a4121f0290fc68104b51e763e0879d10be162a90ec5e70cf1486e80c839f201d486639781d30c26185c3b452178d52483a90ac19503a5484e07d8128a42303dc094520f887211fa906c6a92417034412d5209917a217a903c0d1240b07f412d52038ab61312900c84d0b1547fe397857d0d521d9a8fec1950c32074a8fdc55708c922164518884a3f31cb43a751f7915a205a422c8bd108947d63db88608fcf22cc3f3484da3562182424c86910991e563ca8848a3e7206c42e87d4a3e3157c23451ef86aa47528f6c7f711521ee28f5c0030002172c1db862323d3205c4568878a3cf18ec33b489191221b0a8f2c1fd04ad478e3048634a3c307f433881ab044d477e2578544a3bb1e6445b51db8136191c8ea48bb8c1e1c7a448c8bb117a224244ac10b079213323cbc797112946fe1a691bea3b30cbc12f51d7832e066419d51d583fa08aa8e9c43d0a894746396835d0ce61d428dac7292369473e8db838ea39b1e5c3d480eca397202c3dbc8b30f6d47260d391c786b208928e2c3af076215128e1c1030dd6131a8e0c64d043146fe2a9864d0e7946f613e91bb83fa0d6419d51b982a6154c0b051b7a356202a8dac5530e7521b63e6881191561f623cdc79b10211e1e3c3886d0b451fbe44b87eea367091444887ed917a1fb28d8c0f7004546be24c84c6a35b1b0c39e8893235722cc45851a982aa09cc1b2839102da469e40491a5917a1f028d1c8c50f9321a43e451a1917a22ea8cfc359044d46761c8919b917622f440447998f321ef28ccc1530146058c8cbc0ed232b1edc45987a4872b028c0528b3487270e541838392a327054c2a6834302c1163e0aa856706ca05aa2c6c58f0a3216328c8c2f706c20e4a8c7c645066a15128c6c43f08f1) (ReplayFast.packedGroup 6 0x3ae403d937b20ad4e261ac82bea6f701bc9a8c0db1f114d26842863921054c3e0c6934880f73ae4803813d20fe4d4409a8fd1261e01ec83a904b0c0a06342728051000e004c97d9057211203847989389096e0434836830326f6061c9aa81bf0a1e145408b8267180d4dce2b8859aa64f1b7438e530f83ba139296fd38f1041139683a930f20ce01a4803937300d6412c0338f8900d2401c83383a500a2001c0088d731ae204dc7e892fb25be415c84488ab01ae205479884e520da02c49bb844307694c3e83390751d724c9c987445b89a6116a993d06700a24c9c03a904b26a20e940a08fd125be22ac40a9324a71f22b440b9324a6a7176c31d86c70cf14c969bb935288b70e94302932503870b149aa407fa10201fc75c81c303ce107c833845b25da4e3683f938f010d116e8039067083e4e420e1c07f1d7242040f3907520ce4e5480383a503be412c82b818d00ca18140e18087084e4e3422d83d5104a21743f09355037e0b0c11a934d2421116e267904b00ca03dc22d812ea71b419c9c6907e83871814032818d0012002c01d8f3101ae3e240b780d302524ab411882c3038620929cac063074a077c8258605058a4d543f18807104e0f54269907f084e4e469c88086a72700f40435391807a133609b8fd08993132429584cca6d701949b5538f807a4e360a28fd0a68701949a192b0a6e704fc83f536f86aa0892992d33f07a9070e99281c2a6af14ec29a84f6a697205c456806526dd1fce3f987d8a68300ec0434183a696421203fd0812682060c9b4906700fe4d5c80392ed20fe050c7e88043271a4dcc843538d8b9e1754841938320d94d5e0c1905701b64d5c7c4538b858a07029c0c3ab008e4e020c1d0750306415a9bbc4b709724ddc83653899ae635c49c4418381c23cc406d8f89030641fc0a38143027a419c7e89007008605bc33f9385860605f20c1c0e11e62036c7c4807f1ae635c49c2906703ba412c0c190892713139483685d5210e12e47e88135200e05bc9c3c4ed05ae04b29c2c13b0282401c7e8816f01ee04ac287817e854b0ab4152833aa6d74cec99f92b1831a4ac29b4c13b028e401c976907ea6b318e43294177899e1c8203fc07f02ee4d0679880e120ad05de0bb8f8903a7036c82b4177a0ae05dc83a81d321124d048258603031a0eb46b98d7126ae401c0b792cb046211bc23a81bf0fb622b440b92ed20fe4d840a1906d1fa2177c0238417079a117c25652ed8c160eb497653578c160eb46b98d71027a04d483f8fd108361a241f2843908ea137c2598544a68305dc83a860b075a4d640ee9067028e41fc976c41b25d94c1e2d985b5004505de0bb930720954bee1d282cd25f64d5499fd32510494c1e0e990890306415a22dc2c326864d520c1c18d0c02016406d8f89260e209442e87e126aa06fc16182cd046248b4803417783a642240ca8059079e35cc6b8905701b603847c48f31011e4c1c41088ad102e4cfc012802d005241b47e883ab0d12008c22f845b01f215140bb818325954cfe1d2933f26d64d5a983c60107a5074e0e9905701b603847c48f31260e41d49a0904b031a015c9b4938320da4d8440d885d0fc206fc2ff9308a7070eb42ed8047082e4e0623083cca6834c1c83a925120fe036c7c4934105c613d49be5307a60e4d5c06d8f89261e04ec80382e309da4df29bfc45f08b615120e9d05701b63e240e9907524a241fc99e813d200e13d416b937d82de04b29bcc5770a89074e0e9930720ad4dae0a0936aa60f412c03e80db01c207a47c48f31260e41fc3028057031a4de411881bf26874d0c3f15379a59605bc9a0530781c23cc406d8f890c0a015c0c68d731ae24d44272906d26f24dec0df8231260d4dee1d293050fb54c1e1d28057245a401c956813510423f444568043102e4c1a9bcc3a500ae0b0c16b9355200e1f6c4568817260e04d40218fd089cb0eac2ef8421008e0f3422f845b094a151427293638b22145a0e9c1d320ea494499f534787460ee2928c3ad0c12106c9285327a64e419a446c5fd07a51a2602180db25763e220e9c1dd20ce415c06d8f8903a64c3a124c0430161074e82b81dd20ce420c30486890dca422c0ca8d731ae216649b181d30492093c19d839d030d1a268458059032a4d8c0e993470e3e4afc11888250ea6421442e86390d6617f44468688a6234c443f153778baa421a9bac05926750b7e370833a85b70b6c16f833aa6e70acc33f5371915a21bc2d1478d8f1a206a450c8ab11414dbe41092aca6db04f483f536ba6a63f429b4d057046e08d484284771f114ac630192b0a6cf133c161812ea6cb082433c536385c64c9a9b0c3a3005a0ee29afc20506754d760169312a6b7063430182cd03814d66803813b26af07748335355831a18140e05353896e0ee48365351805a00a47e8934f896e41b29a6c16f1f114d2e365908aa69308d40df5347874a1c8c95f84cf210a17f41ea5345904a4c940df5343900e209c956533f83ba4cfa9a0c13d200d4cfe83f933d828e419a99dc3a50c0213441ea52cda09606349669057046a1af499cd2ff037d4cde24c8500a66b422c27493338b32145a97fd2ff0fc54cc625b8fd0a65f4c8c28b532d82863f42995c11707a94ca68fb8820a60b22b498253278276401a992c85d0fc14c8e2cc908aa643183c3af92bf263f)) (q (ReplayFast.packedGroup 6 0x8f49a252c3a10e172c25a906ca4231d7c38e4eb980ea065417192c28d1317dc1e945a190fe229c2d0424fa5be3ae412792fd099e4cf483a807b0c3607b403c813d200e0b4c0a18fd10d12484299ec07b081e0e942fb805907aa209442e8147027a050c43e9067200e3f4407b8875210e0acc0708f31265f010c086532d8982421a064c0c900454c962308674a5fb01ec75c824f0c364b7c97e81eca62b15542cd52fda65a04f4803807505a648e2976c4d307a94b7e75c933d049d496e30c86112096421492bc18d262948ae2fc930ea453172c2f986b70c41093e127907e90eb1724970481b8bee4c621dbc63d0a89093e03d861b03e60edc80381ed1d720b4c03a8d731ae2036c7c4816f245a484c915824f06760e6c0be468982de4d421dbc07b0c3607cc0f68eb9026a3f4443a80790c32495c1f3841520da206c27490890bea4bf4016807b0b960e8c43c88ad102e0edc22180e10d123cc240dc0790c32495c20a906d005a0f9c914908900f617d420a906d07460f9c992881b10ba21f497e5229832a01ec16a872125861aa484285f30d6e48a292bc3ad00f635cc6b884b307ca15dc27484df211215142fa846d210a1adc25b9229080e41b2914c07b096e4ddc836862121030e8c016922890eb3ae409a8fd100aa01ec30d8875096e10b243ad32f210201ec83a85f7074a0fec43a5081805a4d3a43ac4cf25be0f52266d1e925c1074e354925683071af4310407ba10213349d190810306182c1d6807b07ce35cc6b881d3200e01dc1f292ed0aee13c483f840520da177c92d41d383a64da4166908926da4dec82b486f8fc6168c403887483a7060c03d908120ae074c2ef906d080a41fc4379007266b01dc976486f80f6420482b81d30bbe41b4202907f0746176c84185dd210e17149b48057031a060c6b98d71273601cc7c4823503761f6c456886f026a3f4425993352112180c36d85a30c724214239846d095312a42a25335830642040e985df20da01ec202907f07ce4cd29cdc07b2102074c2ef906d080a41fc1d185db2106177484385c526d2015c0c681830c160eb41f38d731ae20f94928857709be422430186db03821f6c456813510de3f442d184b30c721514236908483a742040c1860b075a01ec1f38d731ae2074c83f840520da04f4803807707ca15dc278925ba4b64cb29cbc4750a89074e9b4818d00ae4e5c844860303821f6c456886f00f60f9c84081830c1618d40e98077200e04d47e884b9096e421c83686db0baa0e8c9d241d3a6d2063402b93972112180c0e087e3100e223c03d83e72102060c30586350d5a0eb46b98d7107ca4bb42bb84df200e04d47e884b30a8a11bc2368f89210a08d40e9539780f60f9c84081830c164e3c803937b26d94e3e1d6807709ea0f929bdd081030649440399350a6d3412c26681dd21014d262ad84c6899b419c0c184cd00da4d2483f8145274200f47e85349a102060c266806d25da4e5a92dc04b079a12f424044cd899a07a236cc56524b5133684081df1d7242040c1807926d2419a0e9d3490d15060e840937b1d72079c83a81d326f63ae4035904b0c0a01a48038051074a420483381c30fc6201c41384cd20fe060c304938e899b074c034813f200d060e0e9937b1d7201a4803906720ae060c83684b7099913fe1c4817c8307074c9bd8eb900d6412c034900720ce41d43028051074a070c3f18807104e4e3c0e9805120ea4dec75c8069200e01ac82581c30fc6201c447882700ce3e2411a86052102060c2ed90830db2421427f85a9074a4e6c38e46d98c721acc345418383a64dec75c805120ea01a4803806b2096070c3f18807111e1f6c456886f00ce3e2411a8605031a005400b83a500f60f9c840863503061b6436e90870baa4e962d19349a1161b2c366934883071ab42e186370d16060a9bdd07500f60fbc83683f920fe074c25b8fd120ae04d49bd9006910722b444144818872151223ec47d0a6a1202270c5d50de1074e83a807b2102074c270907f07f24e8e0f38eb8a733222c41183d69113228c44444e1a102079c840807b1d720fbc83685df0756415c1f38d731ae24e640708f31008e0f342ad84a5087213849b18544a73301ec1f7906d096e3f4409a900683a741d40e99398a74301ec9cec3e7010d4e6603d83e720fe0fac83683f910023ae20e9c1d320e911ae34582e18fc6201c44741d380f60f9c82b81d31d724e740e98eb900f60f9c9c9908105c2177484385df0b8a4e64235904b20ce019403d83e71fa20a649d0908925621b6c44fc7e30de2201c44f53a189da145c2aa84cb093a4e7e0b7812a85c3074c75c905700f60f9c170939da6623e22170c1d31d7201ec1f3939308d6074c75c93992096419c032807b07ce42046b9880105c2422495887e3100e209c043800b02de181403283a502564e6e26783d685c3182427686350a2e155417086dd0dc6132a170c7230e3a0b843b885730ece1a74921539983a63ae49cbd06700f60f9c9c89006a72b4e4c7e8538fa112135c1eb533181ae4d0479848018082021a0e9c07b07de41b40e9906688d72004235907e900301ec84083f903be3ae2235d08120ce11ac03d44e5917a200418d446b83be3ae41f7906d03a70504998407f8ab611aa03dc07f00f601cc7c4806d03a63ae203dc07f210213940f3908100fe) (q (ReplayFast.packedGroup 6 0xf4603c91fc87730eac918411b8abe474207ac05f00ca3dfa044c32f06520b9a03dc11b07ce022483a83a500f617dc07a84cf07a2209442e887d0aee0ee4032904b032a017c7c48d7120ae12ec31284e724aa17142e485cb0d5a420c842908720da422c3a0861308e218ec1d586750b86117436f40f5811241d41dc80652096017c7c4824f01ea01a40b79243038a04b208dc11b0aee133c0449075049e03d4034807b08d641fc96184bb07da200483644bb8bee0e9498e83d088d7133c07a808920ea0ee402f8f8900ca412c82b807b0bee0e9428183f707a2209442e887d24aa42141288eb905f7126427b411b81ea022483a83b900ca412c127806925e2071412780f5011241d41dc805f1f1201a49214089849e03d403483ad0236076c833846b083a41fc0a28fd101ee065401e8023011201ec20c906d0b960f9c1ec9323025e4b5484482c302ca05bc2fa8f890c4621dc43d88ab11161e7c3ff84bb05f6415a25dc07b049e03d408d81db20ce11ac20e907f028a3f4403483d9264642242fa83e70832000c83642fb849e00f407a80c304ce0bec145867e88d7093c07a81db20ce18641d6806907ca13ac9c641c18db61bc208dc07b049e11ac20c906d083a41fc1f3904b0bf203d4982927b1fa221dc07b88ab0fb201ec2fc818d049e03d403483d9023604ac0e0816f00ba3e22235d04b00f617e40c683ad049e03d4034846b20fe4b0c27583e525e21844161908525e6415a235c07b0bf211ac23b9085273641b4201927b10f222b440b900720ae000494e446b80f617e412780f500d23e2423584f109e612ec8368403260a4e52235cf8900ba01ec2fc83ad049e03d403483e51ae6184482b859f210a08d435b846b24b512ee02e84bb00f617e40c69057046a1eb499c52f588064c12979c2370d6e4bfc0de4d73849e03d403483ad07ca1844842807b0bf23e2402e90570d6e4bfc92d44bb9ae2093c03d8d730b92172c84384bb20d9401e9a2807a845f17e40c6936d0381046e127841920da107483f83e707b201ec2fc82c3049e03d4034812f01ee4c147e840f5849e401c07a806b0236419c09b8fd1045e4e4a91fc5e325e508be08d9067200e04fc83f824f07ce1074995806320e908a61148321045d21fe296847e897701041d685e9079a12ec25584808fc71a7c36847ad849e01041d68d7100f635cc35e86b7210642142f2846d113a0f3208dc24f03b603d6803904b25ea03d483f81391fa201ec03083b920ae03d483f85f9031a1eb47c48235037e1f8c403887f0236093c03d841924f641b23d6c3b9049e00f4036807b0bf2415c04383e7083241b42e5929f2611046e1278061077201b499840f5849e01841dc806d00f610749669089059a415c16087e30fbe201c445887f0f5a4e44845939501ea046c0b2839f247d4e4603d824f083a4b0c03683ad0bf2133c1f28611210a4e0635b861ea5eb401c825806127020f9c833824f2096018497a83b8a7034cac83f9007027e419a9bbc69f0da94d3e01b9344a69b0434996c019015d4cae803932b049e0ee49669089258601ec996933d8bea4db4980532d849e076c825532b8772401c833824f083a4bd60369390a59b10741d684e905d9490631d86749e6305940c24789808210a23b0c5f72756490497043b980f641d43c4907f07ee0ee42fb8d731ae2415c94e9085259a3f44982814520da419c79888ab10ee188c31284e710ea422c2e286ad2106421c3a0839f0c7619d43c0845d08b21d82798c78920fe0ee403d90571e62401c83a83f7031a17dc1d2934ca59b093c1dc807b1e62401c03490750bee1e2483f83f701ee4eac455887726793cc603d90750f1241fc1fb83b90272207c7e885c90b964cb23c4d05726561e247e8489b8bca4e023c4c89b07ce093c03d907507da41b40209285200e03d41dc807b049e41d444d83ed20da01041f392c3037206342fb83a5010e019c7c48235259a06fc84187db0bca4e044568f310f1200bc97a532b80f641d444d83ed269d207e0c685f7074a4b8443b88ab0fb2207c99581c0a37b0df48de489b80f64b0c9d143b987720f9c127904b00f641d41f6906d03b6419c2fb83f720fe12dc7e88137200e12d4843829925860e9484585990a2e133c27690890db61bc49cc889a8f7b1ef418d886910090ee6127904b0772076c7e8907520ce4ddc83f813f200e03dc9d3882510ba21f49d4807aa6ef3f449bb807b27474e8c83a532381ee4e921dcc24f2096076c833814520fe4b0c99183b8a5874b0c03d43b980f641d42fb83a5049e4b8443c8877115a22ac40b881f07aa133c28b842320da00dc1dc53af900e1f8a9d6c75f0e414eae0c683a50fb2207c0e0936707a94ea62fb933ca74f093c035807b07ee17dc1d283d52676133c84493a585c604ba9d1c5f726354a760c69255046e4a729d0c43908cd4e6e12780412717019c04352118c1e484294fc18d046e1adc94f537ba53618828c6c63b23194c462fb9310a69b1f6440f81c1037e0f541618235099e4d32982c037260a49ea9b6d29b0c454da698b8620a6a310e423c534da69a04b29a2c3a30b960ee299ed27b10ea4cb6996906ca5db472c1c644bd874a4bb2256c4bd095916862fa85a0a60b21e41d185cb26094bf60c681c0a5bf06342fc938aa5871724961424f849e415a446c18d111a) (ReplayFast.packedGroup 6 0xf542698f8b26823c3c0198f85026e12dc7ba4bdf8b3e077c5ef5005a3ee0eea5efc07b1e523e4c2cf8bdf00b601ac83681db257a037c828813f20b641642fb934107a63cac410928b23ee21dc0199053096a4184800c5c90c4500ce01991989f1f1b749084bdf80d641b4802805f20112b660bd8c0895a70dd41d0831f05c9167e569859f20e63e1c7bf8f291ef63e4c0f391fc95a7167c7c98f2900f6079c569900115b2411c09f904d2666413a56cc05f21064adc8284ad3a0e64af23ebc7d715b2044c5ef47d7822e0454569459f8fae3ca47bf8f931f1a3e042cf807a911347a41da47dda5fa4cfc1ea459f9ef61b042cf8f870bf21ffc072928b1e1e21dc91686211f0a171c44d8f8e8b3f01b42fc806105da48647ca8f91260208dc45e87dd0b3e22228fed2b71f051f5e8fe8f931e5201ec961805b01be416c82a9045111a47043ff887120be0b0c945906310ee183c3eb906110ea41349999064a3ff0b0c8e051fd80f601b49328086a0d715fc1bf81789f2701ec9398f931efe01ac83681df23fd3e4e79492731ef601ec8358f9320e6496c25b8f7503ce04dc7c14f93a3fe3e348fe806d05da48642fc84b51f2a3e447c982cd0d6a172497f82c0a6470104985c5df07994c2634f847ca4e741ac03d933301be41928e8c27d057141ae03d906b23a23e2c83983f11f0d41ae03d906b01be49ca982c11507ad41ae83592fb80824bce0368086a5e300dc98952bd81be4152800c05f257a4002804d00920064bbe2fb86c125c70f4c98b8624a587400402e9005257b420c80152b7858a4702956c47f253f10e494ec093016149de3658634a4e741641f89054a4db1824993508d8ab641c6262906f8a761192835d06b00da419c838906f07fe4232313c8770c4b189c2ce8624a4d317949d0507380da419a79cc58102f110f621e80989adb35b46b785449e6b0cbc1774005a5fa00143f04f299e52077c9428069001604bc161907320ce00ec03d8f3523823ce47bf4f359e6a3e1a839c0691e52419c942804100f641ac999807b20fa0fa4839525b9f0e0fa47c24f29a50a00ec020802500f6496c79492691f1a3e1c7878f850bee46648fb8879245a1b047c0526980f64a14932c03b1e73037c06c8f2a9e6b03647974f2980f601a494280410076002c097925b004a0f9483692190be23ca47c68f0f1f223e1435a91991e5b47a49164f298586496c06c8f351e523ce4796805d25fa1ad4930d29b2459496e8fe80d91e6a0ffc796507188120ff48385253a45a172c01b80f590f203ce8fb93468117411404591c11f9a0b0c91c408b81ea0e947c090451e5606343ff91c1011600bc41382c30f1e03cc097524381ee4be4011844108fd48ae02e922aa46317e40df522d8b96188290cc61107c947fe7c683f31f0d47f67c683ff1f0947467c584091f1947063ff91bfa67e22b28dac5db0c6946662239280a09b03d47c59059210641328c7c05f210541de83b87fea117172431350898bca0f32843c5f70d82189443b928b07a64a3402f8f8b09a23e52842c5330a7611ea7e6c0f51f9e3dd47e690838ffe181483fc23520ef209c9d781bea0d741ac83b83e920dd41ae1fe83f120d5415e2949056a0eb15c4972488991121a2a836c61907c9419e30583e4a0af14b423d504b8c2e4af2803c06f25e13f462fc92ee9f131ca49344d73869a46626b8c043269922f62fc929e8307171c0c148b38bf24a72446c5fd1119116e032845a91630d3c97148ab80de48b2454c06f248522960ca921891471ccc8c74897869e470244ac075264521d61fb88749117015c987487387564c2a438c06525f5070e03281c290d3062c92948678e5249b242ec72d24ed147628e845690b7177c45848598ab622520b0c15302c1059e0aa816682db05540b6473f8e521cfa0cfc18b033d06960c581a4833b062c0ce41a38316068a0b1c15302c505760a9815c82bf054c0af43b587460ed21ddc3a3077505ae0aa816a82d305540b441bb831a06ea1eac3a507a906fe0c681be837b06340de47578e561d5a3aec72b0eb91d6639587588eab1cac3aa48578e5246fa39dc7290e750f5e1d283d68e7b1ca439e475b8e561d6a409c403269d1f2e40987ca8f7f204c3df47b390261eca3d5c8130f5520d64348834907b21a4433480790d220f23c7c8070f1d1e8640387a0800b2174002482590ba209241dc897107520b644b882c8f53225c3d4482b915220aa3fbc8a90fed20ce45988328f1722cc3c54839916620e2420c8bd10811fee45e87fa9063222c418485591162292402c8a31009125e4558496900722ac40145a390e6168a429c8710b45149e42d85269087215c293484190a6149a41ac8590a4d20ce42a8526892f210424b48319086125a21bc835086d20164198436900720c421b431b900a0c6a3c5c803063500163c580048f1f1e3c00248ad80ca4d52176c3ad05d921f61fc937490f71cc495b41a18ba6068240bc72f23fd1ffe03292ac8fb31cb493047ad8e5e4992080c15902011ba639886e8840f065c10347638e5e1d8a3b2c72f0ec91d9e3978766836f064c0db46458e6619123a6c72d0e991d2e396874a8e931cb43a443e5875a0f92144c199051105e60ab81788ea31cb43a8479f86a246d21e6c3ab0799074e2be81d289e718549c7446b870249ca05cc72f0171)))) (q (q (ReplayFast.packedGroup 6 0x19430288ad26ce0f527c5c06923ee3dd47c0cf8122753e1e0348f81884a021a7bdd0930bee0fdc2e68f7b2222188c43c887723ee1f3c945927d1ffa3dd489d8f81052e13048c54f81834600041e94f7b8b9a0fdc2fb90eb03b642cc8b786c1209a1882273c59f22aa460c0f2918509ce075c85944e787ee43ac273916e8b3f460c875859f004a010401f803b2276424c7b8820f25f24c922cfc05b2306167c7e183ad00d243ac7bd90b3250a0f9c20c841f227646148b785cb0bf21b04310862710f23dc48fb808f1f1a204c8498ffd032646c27bdc069010e06541d6806921d60f9c20c841f227646148b786c10c4a21e48fb881300663ff49638f708b3f016c87580bb250a0f9c20c841f227646148b785cb1f021b04859862510f247dc0eb8f7a80b7477c7b8803b00b64554036859f230a107c043459f80b64554036859f23be3dc401d8f872166021c7c0c3e71f013e1e820924d2305016e820859f1f86016c8c184d31f1642cc0ef918503ae17dc1fb909307aa17347c34f8b80b643ac302907f25be45ba2cfd1df1ee241048c1927321264cac1f38f8b2166076c0ef91850b9a167c8aa806309a617dc1ea8f87a62e4b822cfc19507ce023c033803b075a10647c3913b1f1a17cc8c4889904a2167a7c5c3e724e6424c7c591550832107c89d91851f0e17e47c64f8ba4e6424c3029087208e079c43b91850b9a18847c5916ea657477c7b8806726814b7e26983f107a949de3039276a4e7078484351dfa082460c9398fc325be477a993c03f010d477e03391dea64b1764943931da3e64d1a97cc3fd22dd4b7e8c183e7208243ac92690b3027e44440f081e721264614018820f0b9a17e443487cf10f2188495ec6c122dd49ce06b90eaa49b076c843524383ce44428efc087007a04e47fe4f8188323e028ccc80125be01a48205087827e44427cac3ff22dd3e3601c85cd0c4221e48fb87cf251e4a1c221820925ed3e2e36090ea9f0f45bc35a8f8588ee46227c0d16f22763f0c79690ea9ef7424c7bac039268d3cb62fc91989e1f1814032823720ed33a633586d0899b172c26680329133094443ac6132429208e0e280d10259189e79680328b3f008c069828306fe0ba2254c4b30951022e03d859f0116189c4118f8710ea3dec20e8f8b03b6226243ac41f1f1a10740ed84191f0a3e2c6748ce700d60f9c0428f8101ca1b04787862510f247dc7ca881308863dd407b92f9253e04bc33f80b523be0b641ac82b89047189c045859f07ce01ec0ef81db1f1a3e042fb86c10c4a21dc94588751f1612f44118f7a897b018c25e48239f160f9c411908690eb167c313808b10ea01ea82dc617249921d60ef8f8d08463e141f38f810d82189443b928b0bee0f9c43a4f958b960ed244cc13f1f0521d600183d290473e0c44a8f948c4f022c0ef889900f6167c1f38823084621d43134091843e18fc04850538b1220cc430487580be17dc1e9928b10ee21d4794c6c10c4921d680490529047226402f807b0b3e0f9c06f905b20b217dc1e988232516214443b862510ea124c79484d10a1922662cf8899083a4af403d48998116076c44c5063850a21ea44cc07b11324af2830c2050b853f3e299853b08fd22662cf8085011601ac20c807b1132037c82c4f3187123cc244cc07b1132037c9394899875a065403d80df20b6414c6b28d630b96490c2368473263a418c2fa92f524f63f3c43c80f723be2264830810d0db60a2c3785243a486417c7e785f325e9477e25f91dea63b0b8c75c86a90e414bfe29c854308f54bbe11c868aa5c716bc33a52c38afe05e2048c091040d18768f4861ca56f1b04826922ca4e7400c09f9050a4cb141c6275261888a4a0292dc55b23ff10e423151fd87020cea8cdc58302fd41ee2ac8748a0bb415c9b950498f6e464a7e6d19b0eb53e5e03092de9eff0acc26148b390821ed2045c59f07ce020c0458427083e079c03d88b323fa3dfa459c07b11663e0c7c58f871f2e04fc7bd4f97a3fe3e2c09780f71f2b05147ba48b381be415482c9051256e470480182c3025e03dc0a28fcc811701ec04588b29f23155426248b39f1a189e06f905a8117167c03d808b07ce22cc82e805b0c4e411497790488c4f016c313905510e222348e0907b20be0b0c92d48b387ce107420c92611efe3e047c280611166172c7c8933d045e3e5416193ad1f2d49868fe805b0bf2189c82c90530b9649ec99e822f10ee418c1618811037e08f482f925ba75a4192045c59f011601ea83dc05d20f6420c8315199a4561b049304f298d6a1b0482f906320c23e3c832408b81060f9c794808b20bb3dfc7c08f8709cf1b04826862481174b0c045904520921b0402f85f725c5022e02e85f90c4e41543ff888d01164a2c82f88770c4a188c27386ad0b8a17242e5905d20ca4184829863b0e824c92794c08307ce107420c91991ef63dfc7c58f850bf23ca28ccd19923fb037c82251998c4e41648cc90528c4f48ac36088110c4d46662fc805d0b9649ec97a822f10ee0b0c408922b200648e47e7504f87a61ad49b4504d90ee411e94587fe9e534bd47ba80f7025e0b0c0018f28a01317dc1e985cb26393e4e2e586229e53172c1174bdf887249d22cfc07b1e523e4c2cf8bdf1ef601ac8368f8700c6077c0ed8f8d1f063e042fb86c10c4a21e443b91f72516) (q (ReplayFast.packedGroup 6 0x31a4669802d080e1af42fb80f50c4150ae66d8cd70b8e0c8c19a822b19760564195815b196e095c11b8925042232cc0c992370046330c1d68cc700ca0fb445e492582b2056c4928923004550a61088cb290bb15741ad885ca84f02a40b146578cae198c2e1542587620eb427c54238bca178c261530987b2034498454218e6619063208544a83f065c0ca8254a83b15349cd541b823e048c01154198aca1cac0a9854d1065505e24c851109895056101825aa8270eac1d78462a8231bd437d85c2a81f1534a00527fa4fe118aa06c54d280247d42c4540b8a9a5004a04d1f50b151eae3d5886aa80f14ec29a84faa80b05b43e0c7c10b11500e8d091a506e64f740b686810176120aa00c34d0146058a9ffd1231de20fbc89f4ecd87d2100476653fd88020ffc78253fba25a3b742069138a7f3071412c53f78b4a16bc33e86d0a7eb137c23d53f1868209849f853f38bd606da12ec6a904b309741948258a7e307dc10c53ef8c8e47e29f6c66708c54fae0e282eaa7d31dc49f2c69d27c90bce5d682f317c14f9e0448256a7cb0e143b353db8ab24f6a9f1c1f704c622c29f0c35723f14f7e279906d05cd4f761b9856d0eb502662208098a76b040c9da53db8ef647e298fc5b1263d4f662a7873ca43f02ec90f4c318e561ca461847f18f921fc29ebc1c504ad4f563f6824484cb07dc132821890cf153c433429f8632082c14f53d3838e008a9e8c6810eb54ea633286590b85224e1b387589093212426d489191221b0c29193a911254eae1ae93aaa79f069c15b53cd8d061d6a9e5c27d0575072e0e582e4a79346dc39e53c7898e201e29d8466889b201c22653ab8ab24eaa9e2d1a10eb54f0e24e8100a7571ddc9d553c186a2154c323873ca77f069c9dd93bd8e82089a9ddc1a705714ee624c84f8a76f0f842e153b58dd60aea9d9c07100454ec63418890a36316a48d853ad891a3e229d5c66923f12246448875aa75320e422953a786e61d649d2d1a302d94e8e3858c4ea737041c0b05399857e4e5e1978226a72b02ec96053918652089a9c7c52308a54e363288aaea6eb129c2a2536d8e161d629b4c44f10761eea424c8491189201e40388b6916b22d441d8452a6cf08941008674a6ab131c9a7c4c3269b012c84451b18b6e19d28b7c1c504a940363d487c69d4f40348b7806500c63a9a8b7d00d1d760184756500d80aa015c02c900ca1d717648035073883e41ca783c06f2361016e02d8f0721d645ba99ec605037d22660388898a67317e42e686c10c414be624692f88fbb133c16187dca6630a2c0d1532b8bf249ea994c3d9025d4c6e27287e50431067614a819ca5f34d2c9474f758bb23dd2964c6e105114af62e69006a4e7081c19d52578c86081a26fc4e309be1512921c0430cfe0a2c2739346895b08f4918447588de11d425650eb81ce43aa827c5f3209d477e2ec928f250e110c10492c8a30b4b3c3e6515588de4e5a89dc5ff24ad3f0e14b8fc2a223177431a50b38bb24a3a7e1c5d703453e5621d86449f0b09f41744f718462034a266c82507a5016e02d8f71099a4554036841d268113367c29111099a17dc7ca44cd9f0a44442668f9583ce4612266d0eb24861334035806721663f0c915881110ee477a266cf710076021c921805b21d60f9c211916f2276462c2668f9510ed477e8b7918b8d820fcc3105189873e1b4a7b8cf7121d603948b7509380ba21b49875041899e145a7fec44307a64ca49474f95a08e42ca266c3ff099a43aa7c2d0eb1f2a42cc7c286050bfe45548c484771f86037c8b74f859f0a3ff2803c031041e4a1a7c2c05b1f0a424c2eb85d923bd3e167c281e523093ff67c291851f2a42cc803904123321f6c3e78ffd03ca424a7fec05b257a44ec25a84b723163ff414c9272a57b4be402d50079f0a46148758f952166016c99a915500ca401c7e1930f0fb61f3c95e913b03ca424c97cd2c700723ff40d182970972462a963c037052a068a95ecf85230a016c25a84b723163ff40f28299212649ce01a81a2a00f3e148c2805b266a45542138f952166019403490eb010e009401f803b21263dc410792870f9a204494588ad0586401c926c4cf07ad466603082c525f93e168758f952166016c2fc919922aa107495e92430c3e21dc408922b1f0a3f0c0308477208246242758237037a0b0c803524380b6172c2e491dfa27612d48c54f858bf248ac0df8fc3046e3e128ccd19907e645ba8ccc05b23be44ec25a918b0b92108c7ca90b300ca17e43118877102246628efcf95216601942fc85cb07da4c6a7cac05b21d6077c8c28f9507ce1074211915522de44ec2fb84cd8d8213347b8900900be3f0c7c691de9f2b016c0eb90931f2a0a5c14a918b09723ff27cac1df230a3e5403580869f2b010401f913b1f2a424a8efc1d721253e562e590eb0072068c3e792bd10f23e54312518380720fb40d1923325c13e2e1ac91d49f0f1f3c43c86209f0312649bc4f7b8ab64e822cfc0390bb24d1c14a84e7903a1e440d1405ba30643ac2cf915509ce424c02d8025008200ec89d8f7107d6083c992405b80b601a49ce918300b6167c8aa84e71ef6461484980691f0e17647c04f879ef646148498f871f1644ec07b80391ffa4d1c40e879103460a54921508780ca181492b507fa08e1f327c5c0691f161f6c41081df2166) (ReplayFast.packedGroup 6 0x56c9838023032606542d685bb044a361c2fc942b0326358c1918331096e12d468d82bf1b9e0a6c4c0542b9b7632ec2a185311b6611941ff86270d5a19e2983cdbb1976150c29883ab1b66119422389e691a732ec266854302b214c40ad88d3260e008c1d583ad1b6636dc6dd8465088e0fa44e0942b1b7e109ca1c542b875616e42ed85310a7e140c6eb86cd0cea1d042615405828e31fa983ccbb03260c8c19a82250b76234c3c384cd0bb64c1c31986791b764a242129438a60f176ca154e59858622b23c3c15902b64c1a31bc6370f0d234e65d88d32869380e0a18d1a91a7234c70185310a7e50b2469ccbb066a0cac46986070c1a095c72c8c7f280a36ea469ccbb11a600f4a1a543981c631fa469ccbb11a600fca1acc7f01c636ea469ce03099a176c02784270c6a234c2665405866a0cac0ad815703be095c06980d919dd380e26685db0082012c7018421280a50ae4698634a853176c3638634a80b346c63f81570be218343058d871b6e015c09a8d3f124a133c97582c3115a4b3e3f0882507ad39660ad815701aa4b3a492c15902ae04aa469c6cd1bad133626688d3124a36cc72c8e028d5f1abc30f4e59809a012c65d8dc71ac6085468d8323066a08ac2a185310662119c6dd8449096a373c15f829b1601380e0258d1b0082396463f492591a632ec6e384cd0ba2112c49282151ac600fc0248c7f1a36380c72cc1431b7d380e01f8c7f004a34bc94788151022012468d803f18fe05640ab8135028234fc6d792eb0256075416184eb1b0e22b46db4d2f880236ea492c5310a860ecc23488d31976371c22584cd06460cd41158925007e012463f8d1b1a5e35ee0a08dae9a5f34bc68d82b128562c02697c3b3280924964698cbb1b8e13340128d63089617441dd881d0f2206820d2c1a5124a1f52497c53908f5234e46984cd2872326c01f8d7b285250d47018025264a24bc72c83ff1c6d24be46984cd2872326c01f8323066a08aca1a8e0319ae50a401e8d2f1c6e14c42a18469088e24baa1cc8d301c2335aa1accd7008250d2a1bc041285b00f426248d386460cd411584cd1cca234c84188d3285a01040728df6a85b14c42a1804108d2084c2258b34a70b291c01e803f06460cc40ab810716024e1415b492f948e00f401f83230662079c15b892e91a7150c2988c69008200fc234942911a62cd2a15c107148d5016298853f0995420e0728c8e9ccb039c0708cca9bb735146ed8e2185a64baa6d2c5672809368602b913a925f041c5804925a45e0eea266c323066a08ac2a18159065614c40ad84cd1b4a064c0cd92371c42008c23483ad124a24bc109942d19b6330c6638cb72856095c359823719a625740f2863318d20fbc4a9492f8a62150c23483350656335c732943704ae368411b89550152236a492c323066a08ac6d2815b02b2064c01185310a8648dc234892f11aa50f41918335045614c42a1815b02b2369491b84690326008c710819b099a0caca168257124936962668323066a08ac0ac832b02b6420ca1c9429125e369412b819500460eac469942911aa50f60528cd69b4b50a4492c925285e150c0ac853902b636940ca802328770eb42415429a87650a466b5439a106133419183350456150c0ac832b0a62056c23483ab0046065412b942f1b4a2494a1d943919ad50ee10782131af53696a1d8239046a3692a1dc5430a7214c429f8ceb046e48d2a17c15b02ae034a841c4cd06460cd4115854302b20cac298815b02ae371c65d8dcb1ac6420c10a84690756008c0ca82571b0e249411e92cf81a633ba266c323066a08ac2a18531099a371c65d8e2108ce420e6b18215125e11246dd4e219976371c19183350456150c0ac853102b6064c91b802308d236cc225893101462392266c323066a08ac2a18159065614c40ad942f099a4b3c12a8e21032648dc0118469075a50ec65b8caf1986331c02e908307da0fbc66981e518d150ee109943b124938861958323066a08aca1792cf04aa13342a181590a62056ca1c82131c42249401183ab08d250ee497844b1b1a08d467a5439996e32bc659823504222492710c4cd04260c8c19a822b099a4b3ca1785ad0a8614e4298846708f624bc71088d2a59f13341918335045650bc2a1853108ce11dc0ac815b2872084c49788d308920eac91b8d951c2a008c03d860500ca16b40d083cd0f9a0f9c967543982b2056c0ab8ccb0d7e50ec6598211125e234c1d58023287224e2a1dc15902b6055c0c992370046234c4f094398d3e034aa18c365071d24be0ac815b125e24c401148d391a611242228cc291a7332c2258df6899b0c8c19a822b02b2056c266802319ae064c6bd820f11a650c4052892ea863150c29884669c43150c2988e2108ce0f32710c419082e07b2266c323066a08aca178cd70a8614c41d584691c0613346bd820f1262111c71b44cd899a39640f29434899b36841d68e2100ca18141d58e0307da1334032860502b6055c3f0922b037e3dc4682542f8a860564298815b032a008c1d584692862335ca178d7b286f075ca1ac0e1193550be107942ea86314c42a183ab08d250c4a164f879f0e21a2a18c5310a860eac2348211126250c46618445199550ce0a38ccea8630eac22584491bed50b61d683ab285a084ca17c931014a2352a16ccc3198e32cc2e881d703b2))) (q (ReplayFast.packedGroup 6 0x38526c8c15b02ae016402b80531b2233e412880d29ffb3ff46db5459888611846dd92811b6550ae2668209044621a46b140b782b602da7fec059099a056c05b84cd02b63ff405880af088611846dd8209044636cc9408d63103a46163c888689ffb17dc0228d63230a011c6d9942b0bee3ff28c2c0b5041246144345457a57251562308df6816f0094016802b1b66358c2308223016d514ea29944f24b9514e29c832b066214fc37487410ec951462e5928e91171814445544f8c761d7c36486aaa86b071c12a5201a4021cf29c2c2cd26a713545f8534b8e8232aa3c6c71905dd13863c684e0a67305640ad85b90b76008a71bc5430a7232de0338cb6899b133471b528980724136859881d0f224a1a803c3350646056c05880b5008a089a732d34b2165335e0ac815b032a01e40114c9ba87e4a1a266cc9b099a335c19a83231b8f089c682c5430a62056c05a80af008e118a64dc4cd19ae150c0ac853102b601147328d050a8614e423d8dc700ce039c64d4d0580da01cc64d80dd1a09399691b84632571133626680e31935133606c8d050136019c266462787fe189a66dc56d02d9334e2e386209997154c1a8873c998f469c1c74cc382ae05f265bc06d08f531a60ab817e925f32bc4978cb71cca31a265fc3f908b532de657892f01ca03846474cb38c0a0f5a657c92f000a019c6598caf01ca33f2659c0d701be332a497c005197624bc67780d91b7524be033943491bf00e42ec8cb321d503d646f80f507da100c70c48df9be637fc1fb8dfa81eb38741f58e48800b237c49780f5000a077c719400591be24bc0ca904d01ea37dc2e58ccb099a336c31d85430a621194002833502b20c8c0ad81db03ae089465b807b200e1f3c43c8cbf00460eb42d58e150cf20fb42fb86ad245932fe03d8de106460cc401e8d27056e4e1414a80a5148503d600280e501e932ce8f9928e81eb237c4978195209a330c66d8005099a0c8c195833102ae077c0ed81d719a632fc65986c107fe03d401e808519620adc14a8bab02fa1b241d040f58072172c1ff815902b6008c1d68cc70bee03d48c54cdb91be24bc0ca904d000a4a240eb933926a632cc6698cdb198650f601c85cd07fe03d49145353800a237c4978195209a4a240eb80e52673332c6fb8e3b1c6601ec87585f30d6e172c84152b7875a11e2944c8df03be24ba65bcccb041e01ea497ccb7125e50f4002944d289d32dea1e800501ca32da826c15902b60eac0208022996f50f400280df195d24be4978323066a5144112943d11be001426680e5079e150c29c8cb719664adc944904d19a61094a028478a09b0fcc8269338a56f05640ad92b71986179402083cd00460f9c2dd8f0f0cf2336c3648ce0a56f18141f48f0f19b64d4c95b8cd2925f24bc2dc8323066a514411284cd0b56150c29883ab08ca19e4195942f0d3e095a497c543079e24baa28c8df0a86056429c815b032600fc01183ad08f650f40ad8159246e064c46f803f0046514400280e5198632dc1f4860500ca056c0ab80d3046241daa28c3ad000a513e0728cc6a87b50f470a8ccb000a513406b8cfca89b0cd4195815b02ae034ca25c47704ad50f66ca8ccb11be00142a1853902b6055c1e780650c0a035c67e80d308f21a9c34f8231289601ec0df87db0fc21f3c41292bd200e1ffc71985c52879512e302806502b2056c91b8df7037e1f840f288251c660fb43ff5449879e2a22a02c5db0d8e5012a23d4471bf610047175447880a102c6fb544582ae0602a21c2250cf550cea198cbea74f15b49d34d99a66a04d46a54d3b86560cc4928933505d1345e68b8135028634ec99a8d98a883009c0168cc2a87f21b40df543d87ce18d2a16c02b004e32caa02c6070c694d9664583ed190d4c1e9838407081a37da983cc8f07fe321a841c7cf10f2187a7bfc44326c9237e0028e6511bd3dc61288d5e9a8b50b409a8d449513150c29c84789203019445e48df98d2420c00248d3809619fa464c6c100f5207e02c83d48b4318ec9514005951200146d7940511a600142d08813832606540f545a191a6370c54480051b5e51042d0850302b2056c01183ab075a10a44698dc3151200146d79441010e1686020803f007a36cc6b1859f1a3510be1d583ad085d001654488d31b8605640ab8005025604a416182d305ae361c6e985a1287e50ac117943900ae21e463f91f71025168629f85030a7213dc1d68dd30bf2133c0ac815b02ae510401181931ac6173411785a100ba4ebc6778f7103790016544815902b634fc983881f0756001401181951b0d207e281943d01430564298853f1efe0432002cd3f00c2234c6e185f915124c1ca208cbb066a0564191815b075648dc01182251ac600c42e68005027a31fc20c881f1b6d0016030818d02ae232446f892b120202840888113000951062048dbaa60f4c1c544543f881e100c63f80411b654c1e69f9307007a50f609c8d1aa60f4c1c69f54398bea188a983c13d18fd204e020803d1b66204c68d4a8991a6370c9838a89287231fc2068dbaa87301046d983ff1b7550b60ac815709d604aa544c8d31b864c1ca1580251976150c298942d008200fc01e8db31ac6346c6dd84650066111c40e87910346041c0428a88a85b50d465d542b8b9617346d9804d1ac54c1e6df88d31b86133419a81590646) (q (ReplayFast.packedGroup 6 0xe441044e7816e13344978d910859093e989829b09cd02de26685430a7202dc3638478816f009c05b84270842321c6458c7f07ce13342ed860118f6093c31d863703c631dc01c90470f9a20546588f7f216518de266863b004e109c2108c87125e0f9c0ad87870c6e088c02280ae8f0f24bc2ed81e904464d2c33b4601804e02dc2138421190e322c1f385430a7207640ee86010c6e11e436e8cab0a22484231bcc8318ee00e42ec8ca3263a3f0a300c1dd074a109c0138ca70c02109c0138421190e13340ec8c7700721764306819507ce176c64186371eea20743c88e41097231c231bcc83194e31dc0c58323066214fc15c8ca30dd21b6c14b8fc3130a1f3431b85c2816f13342ed888d016e1334a0280270a8614e45448787124a32ea675cdf701be33d2673c07b01be339a65dc027099a24bc44d824e996300e42ec92868f0f009c2668a89000a226c3c3803b049d1e1e266888d0bb61e1c31a4a898a8614e463f8e3b0a8614e4492c0670905223626686c71511093e6458c8f193e321c63d83e91e1d02860ad80af005319ac0584027899a093c01383e7280a00a454440278142009c7fe8029911a0eb466b8029289a32ec0504029814201cc65d4027849e2494013802919d65104a168cb1096e078ca194ceb899a2234492802b005a33f46758d6899fb13344468cf982b6263611180ae924b512449783cf0142133412785db0a7218ec36389250cea19dc2218223131a4b9467780e71b2a3994a2a4cef82b6055c128807101a532ee0738cfc931b01f4a2d4925911a24bc266815b016219cc05745fd802e4aba05bc60d0c69028612784cd014236dc4c68dbb0bfa372c05b80051a4e34ba05bc4cd124a02dc44680a11b6e263444d8db3104313340ad80b1015e110c10482231ac6176482645fd899a02dc4928dbb111a02846db898d00b2056c2fe80e307a632ec06e8821113602bc67791f70f9e36cc11191df1ac502de01380b7197524966dd888d014236dc4c6824f124a18246978786924b24bc1278cf9084236cc01680a11b6e26342a18539124a34fc23c8015002e13342ed83230a6218ec3638d210b86497436e86750cee373c2218209044617548268d629a7f24bc0508db7131a36ec6db80590a8614e40ab80dd19de4b2c23c823104a234246c349258142150c29c8479014236dc02c898d1b7634bc492892f02ae03746778251259524966e9860102b2055c6c388711a7e249426783d50252209c16193af115934be6e980dd19de01c40378d8710e234fa67cc0a100fa10ac67c892e9a4f181c6eb8d218a8614e4a2780cf08f533e6266888d19d526361fa8dba814302840398cef01ba36ea050c3ad111a335c12784cd02b2056c0028023016e4e0c6d98d2f131a36fc050813d1a7d02866d981931ac6176400280a11b5e167c9218d1a814336fc0508e02931b361c195833124a24cd420d8dd305de34fc166898c911b001c002804719f236cc6978007000a010c67c8d1b049e22340ee8d7a911b33e44468db7000e47cc6dd488d800e00140218cf91a3613341278059028236bc0ee8d87111a181c6908d1784623422446cd871b96349c4468cee99f3345c544824f19f2183468b8007000a13342a185391a42094423d4cf999f2039c6ca4cf980ae345c0038005099a093c6a58cf90c0e34841188d091ffb039c70a4d098c0a41da67cc1b9000e349c06d8cf91e1e34226a5c007000a011c6a54e3b9a4e120a6a5cd4b07de100470a4d4b9be60fd46fb4d27866a0cac12b942e9a2f001c002824f099a150c29c860b1a2e06e4693841b2852513423f4d278086352c0738d269a97050c0738e2e9a43003400785db064614c431d86c70b861aaca298675015a19da68bc24f000e001402180451a42345c6a58e3a9c8317649634e3b8a7e14c400380051c0f011c02184c49a97001c191833124a24cd420d81dd056e34ec0738d2700f639046a58de11b330a541648b929a8b041c0ae4d17849e001c00280431a2d3486690824f000e001402180470802511c6cc8d269a43001c0028043008e34840a18d451bf5093e03e84cd125e093c1f3889b260e093c49784cd07ce226c6ff84011c65376e0c980450045093e1278dc301ce38ca6c8c04719d7118495c424f9b22093c98c892f049e33ac1d68e3b19ae011c02180451b66381c35b8dda9c7724bc1278d9119d63ff40ac815b285648dc03d8e3b1b7636542e69456a85751346d980db19e93ff62669455000e4ae2675cd91049e33ac0398ffc99d7364412793192856172c6c8824f1b76513406d8ceb1c76515e02b88bca857364412783ad125e335c0218dbb1a4e4c6471d85f30d6e494a98cc4771ffb36ec67ec0db19f93646127892f1b223ff402393189bb7055c6b48d210b9a381c2f9862110f21f3c93e81351bb54c6626680e701ba36cc67784771b9617cc35a922d10f247dc3e79459285602d28f9c0dd289a33ba7fecd91125e3ff4266815b01ce02bca1591f328b13ff695c892e9b2324bc26680e7016d093e4978a891ffa093c012802d01ce36428c2d31920013646a2b84cc849f01f4266815b1b22039c05880af28ba0824111881d230a093aa2ec44328a251526c8c4cd000e517405a84431b2247dca2880e728a95176022800700fa08246c887cf10d2516e073824e9b23364441080e70d12) (ReplayFast.packedGroup 6 0x3647a55319877a118a987c581070e1da2983c6f1254e168a922c26724894be638885c2a5bf126c261516f8ca245ba96bc09b24414b563cd838ea58f1e7c08186eb09914abe31986d0a53f15ac0b652898f6e2a22934c0c1190d22c61a28867116222e4189879b0721498e1bf833aa4a30804322524386b2069c9cc52398a76118a91bc64b27b148c604d93a0a3e706bc0f951df8aa650022f7c3bf0bdd463e42b855323ba50028c5c32f045945be0538218a1671a4434b85c2a0ef1fa410c506d8aee11fa827c359036a41360fe8226a0130f6427e46938d261a642e14ffd89224be236cc72b0db1210e1f688428c3b103c30e40f387e603ca669c5f919a50a7e1a3829e9eff0fcc8274f758bb2460a7b8c5f723153cb61ff8f2c9e730fb48044e6586e24f3269dc4391a7538ee2e4943881eb175c07a4e3786924e6a70ec3592775067601a819c9c33010c94f4e1580de4e7a256c0570959381e01c93249c07017498744978752125a418c3a9106120161d38804886f0e9c21b4803874e200a6ffc34d1b29361e2b68d869ae70db46b94dfb8ae2483a6f9c5711a11327e1a88c9e9bb7155c9d04dd3807242ca6e7c60f289d372e032933c9b8710149ae4dbf80d24b526afc57f1abd06de2f381b699af0eb466b4db786ae4f6a6d9c425264536be03c906c9b3b0dcc8d291a10ada361c0b58703021e13ea6ccc5490912162a6cac551284d36462a892ed284d36361dc889b0449361e1b987589af70d442a987b7235605849da879e9aef071496b4d738ad24db26b4c57307021d926b1c34104da0e32544c5511511357e1c180d102f1352e30a84ef07c934fe2b285889a7749a42324d279a4e170c3988281237534be13f8ca69a4f072434c91e49a431dcc3d64cd18ac615342c44ccf99a2333c2a24d17824a41aa684c5570b351496931816a859746843ad87570a4a0b2c2724d018ad604540b54cfd84e235ca67cc5670e56162c36c885f0d02469496080bb02d933d62c48cefa4b21d62675c37d22dd339e2c083870ec932ee34d80b8995f0cbc18f81a7044d329e12b825b011e4eca651c359272e0ae264fc55302c5322e24680ec990f044c0b34c8382c631fe3df88b90e7931ee2a880a501da1e8c3d291a510724e3c0b64c778a1e166a639c071258926364c6847e98e319cc3ec4c6d8f3a05b2544c0a502c52636965807308f126160d381f288bb0e1c79c41b7808a088c0db445988b211742a2488d8bc61682421c5cb21024b82413c30f061a210a410c057246118762e5861d26b91e1e8fb8f748c0341cc2bb841f2646156c24c84808a7f156c21c8f8089cf01a491c44cd822a045c56b442382b2056c6ed424f89d21c8207ac29b034503ce032904e814300e40794051a6f606fa013c02701ea323c63f805101be31b2028c02701ea093c0398c8b0142324c0378c7300e231ec302805118fe133464783f11e1e4b7c4388c9f104e329c9d7860f267a08c4a278caa849f028401380f5192624bc0ab92cb0462323c1278c7b289a322c1f88636849f33bc050892f0a8614e4298853f08f20eb47038cd6826704cc70c8e1507fa37ca099c1331bf60fc46fb413387d60fa471740f5931a13340ac815b1c6e001495c84610266065401183ad03be03d2099c98d02b638dc00280af0412133495c8461088633e409983e702ae093c965944d04621e1c05b8820849f38dc002898d099a33e409983e725721184300815b015e08242218ceb016e339a099c98d1c6e021a07ad2b9099a056c0578209088633e405080f50c0222346bb8dff016f176494440a1814202dc036841d09cd028605b83ad004e13344978c7f01420f9c20d8415191e325c64386c10b9604cc66b8025008601146388c77049e328c2f1842310f248a43108c9f0bea18ec95186dd194d108e8fb87cf250232c42218209016904ce20a8c870836325c2e58c7f191e1b041f38c7b0bf23cb49168c6d10ee204423b807318f617e41f38c7f02b2055c64f88bd046e01840de83d918e60b0c09940a18846009c49784cd113602dc0509307192d028649785db0c1626140508634930b24bc0039405008631c499a8c730a8614e423f944d03ba04dc6414423804e24bc05b83ad099a0c8c1988423192e4cd4639898500e64944a268ca719ae07740ec8043190634ec63b8c71056e36624c2c5430a72501423f4423804e13344978c8f1136321c63f80b70c361b0421185cb000e32bc43c92290c42327c2fa921909d2329a211c92f075a133466b8a88816f26140138423016e1334497889b26ca321c2e58c8b0bee31fc2a18539191e462c43b928b08f211ec3ff8cef18f532be8fb85cb004a4d1a544ccf903d902de05b8027192e261621185430a722494273d3410009108e05b85430a720f9c2738423131a26146e18e1d1512367423d85430a7233bc23c4a899512056c0ab8065231e340468b80d2951301ac0338d9d231e34024c6c007007600124c2c985099a056c4c68cae930b32bc1f385430a721804446892580ce11ea446c15b0162110c05782090a8614e4298853f02ae22342e592891ada01ec2fb918b10ee339c96590471ee211e2446c5430a72055c6f98df71ad217dc36085cd0c4221dc6759047259636341288478904337cc31b8d8c8f0f150c29c85310a7e35b46af863780ca3422300cd631b66))))) (q (q (q (ReplayFast.packedGroup 6 0xae415d819b0206545aa9acb8506a6054ca94872906a25474051826303ee477c3da87bb0fd2085c0cd82b904ee09f4272951917f551ae0fb80a3069a21d4a8d81530e52477c3da87bb0fd2085c44b819b17ee0ae41b4946aaa2f545c0ae548182065202a99d20f2a634e84231952f808e4b6a5c3c57b02f12be65c38af9231e2e0aa96d1b7072154ae8db879eaa531bf4a905527892203c2a90d521155154962bf920eaa4715ec0928178aa435474375946118b9547e30a871eaa3b21d45a04bfb86d20dc45fd51a386de46943f6816d048a15848d1551b84d6098c59f5461a8c2477aa8cc37b0ee60e82a8bd45f042d1cfe3df873eaa2b028ca6b550f86f6543a04bc541012e10fc939551388fe1a5c2e186570bd2118aa88c53d0a5e1312a87c773292954363da8371234a0b2aa85c099283554262c091c4a9c7181ca71487590ea061aa3cd1cb071d14962b585249123123413583710d0622428cad19501e14d2e9658007257505ce0b98121023a4d2a9dfc06700d60952651c72d19ce02e42c0860f293921d6a3c83590606069c43a837703fa0e849df91c9044e0a0433786730e820af4981824904b6095400e85a090eb51e4181887504fa1bf470e4875a8f20d6418194f307421dbc0d395070e5a08241458c6923ae328c337865d0ce61d0470e9433057a0a048e480430492004400e85c32a12183462b887518bd328ea3c8303034e1bf4651487583e62e14135868310e954260f581e90c56021aa83c7790cd24e469c883a0aa0b0d640d990e6aa071dbc42e55018c261aaaa7fc57d0ece1d9435092f8a9131c0c087948898f7123463d54fd814a057aa7dc351151153e634093dca9ef0d448dc54f587b611f2a79c37902fd509e9d494270b8553c621c94e0a90f0dcc2b6948727b9531e1f68edea1930dcc8645479a98e51e4608532380d24c8aa58c351296151e61819478a99f026ca6754ef9aba04d469b4c8386a2154c64154eda8c2327a39fc8b90e7d00a60148224a9d746846b954e9a89e4b0aa3ccc5d28f22aa2788c109289d3a367468f1101c63e72a73c6cb08f939ee7468e7b01b23b1aa3cc1a706b20d44a3c8e1d056e1bac081879f23ba46e2a3cc55306a20cbc65791c90c8e51e2a72c6290b85538e3048768a9c30f642bb8478a9bf0cbc112539f8aee4e7aa6ec57b0e41536e304871ea9b3002406954d7993e465407441198ad60dcc6b98119290d532e1b794caa9ab124407754d38ff61ed2a68c43508a5533e3cc8c9ea3471a043b350eda95e01a409750e780760892869c0d104a943260fe825523ca02ec34091a319b5417e0da8ca29eeb1bdc2e1487583d60f440358875258a434c873905f21da3dd42e690c9033e01043e7808710f20f9c31154cd83e607ac962c06b258921d60358874a9971a0c16591a3a3464f720e5c12103953ff62ec80391ff9532638186810ead531e1c48186a98b506c6af54c38ad23992a60c1fd2415413e332904ea4170e0c90554bf82260b42a5ec1e70da952ee2b69270a973153c224873ca96f421427c54b586fa07f41ac81a705fe071411391e50d8e07aaa59c36105ee0e3aa58d1b90f3e4f3608193cca78f156c9e352a9a5521bc2038c581070e01c2a57c27f01ee0adaa56c32f057d52ae1a2873aa9531c643b4520b8d3e482aa53d2ed02b91d7638186810eb951fe9f883410fce51faa52c48d1865528e3a8941129430814a13539fa73e13e2a4fc3d90855515ea2b8a88a93b471492e549b835a0adaa24c09b045901c60389449261d52660529196a92f1d0415e54958d3651c211fc1b9017608faa49c6670fb152461a18a88a91f48dc61e52318ab648c2a46caa9151230f2a1fc061287d4b5696a88c6a9170f6423e4d2f864e0cbc69754899b0e521e8d1816aa8fb15fc34f947ca90b14ac29d8468a9071edc136947ea903066c15e547f90160e42a3ec0d1241d51ee0cc94048d3b1a7405c521fa7ba487c66d54798136320aa14c6a928514dee399820106750b2e2b6937a84830b2c12054778d021b42a3ac3d9086108ee11d875aa8e70a0415b54718afa1d9aa37c6eb1c3947368e687c6a89f0334a27546d8aa61cf2a35c27709c951a61b7816ca8cf46ac39e40c9819e0322a32c15904fe46ea065c55306a251840b040c5819603120f7c1a703dd518e38c82e8a53f03041b7929ea8c347743cf545f8fd21eea5bbca5f15122ddaa2ec12f02f14f560fb93d523bd516e3f687b4a8b3469c0b35457a3960e4298cc55b263151568d38390a8a718ec11342a786b20cbc1538224a89f031c01140719d722294038845ca89b099c1398b82a8932264452807502f1511e0fa833aa883315c5a0918f155150ee1978321066a4182a19c32f06420ae2062c0c5004550b61d7943a912b225415d44e189c24bc2a15c64d166150a61c29206a84f10fc322540584fe008a9edc3592376475c14085c2a7b3156c1de923909854f569ea87b498ff0d3c2a98c7f23bd4f3637582bea5f31c5c97c53bb8406008a9dac1c7019609629d9c55b08c54e7e29d84789a0b14c42a18d0508cd41868eb906106754e6e8e58392916309b4458538f8c661b529c1c28106754dee060816ca6db16a42d28722a317462c15f5365910a1f4295bc3af256d4d7603a88a4a697471495a533d803204ba992c6e30b854c8e033845ca63b) (ReplayFast.packedGroup 6 0x2aa45a080a323be1eec3f4944119762be413181f7112e315aabcc30116822e145fd81f715520d3c394815323be1ed4272827917f11a763b9869ca8831dcca20557786022d041cf9575826217be04c85ef14de528c63f865128fa2ed22f7caa92882477c3da8153069e1ca45fc85ef04f213940fa920aaae70b6412a5571a4162f1a123c1fd23b622fc3e1921e8487091c1898242aadf1784114556d8f323512ab5d2030a7649d2ab4cf3d1ae23f52ab3c5531c6d55760838e370f6a1ee43df84e50fee22e40fa955caacb0d841c751db86a2154c3db91ab23b5487e1b9921eaac71ed471b5561807a0432aafc7b90f7e1fdc45c955d853a1cf40cd8647044d556ea7d91dd246d55662d28700aaa30d442a987b5115e476e64f91db0e7954863db8160a94702645378b05231e2f1a906c7b90fee0a72830c7b7235646e414c879e9d1b4b2407d8d5e98831774380487586ee0e823a2c8b70f3238da39fc55306a21cfc64f46f58036003405840f98706483204cc1870132554407c469981463d2a13fc2bb00920ae204cd55b01f231a4a908c4106ee21d40bf86f50d320cbc140827f1d1a1d141ad872d23ae03442bf825504b647142d0866d035e176c05a82bd03e600f404c4e8d86b61d442af80b51d1a315c5a082711e8a193c61e46998dea03e4620837706b61cb443a82b9035e551c3a295590afe1a6421c87438936151237ac0f918820ddc3a087430dea0cbc1ad872d23ae15fc8e294a28deb03e43a186fb0dea0d6c3968c410d33475c068857f238a1a6483040b38022001c059555b90ba03e2aacc24b057206bc33c5557803a003c05754a386b61d4437d86f50552095c0e494a28d330aa434c55558ada0dcc0b5554786b61bf4aa2c55d0ea1336e1b98cdaaa4354ec07c551d8ab611a429d84caa9db0e3c8d394baa9bb1a7c90754b7a706170aa39c6511875511e05380f0a42f16040689216a83f15dca5b40f981f2061aa0ac68104b14f4e06893d281f30c0c07c53d38d3e09629ddd00d02cd16de2db85af0e454e965548c572aaa477ca2f8896a6bf144424c9203877a480a795c5e30ced36fe96a875a841b1d7c1064aa7832e065412b4a4b887e3e02503c5790ed124de9ee83730ada4e9204cc0c904aa02649e946998392096207cc18701f23172125c73326bd083612582e681f3083434c80f918b90aa635186a70b8503e607c820d90ea510207ccc5d18821a7ca8e817f055224dc55483532a3231041bb887528c203e4106949b25b503e61a9951902ae03e249bc9372a39281624c85110ab60ef426149378dd65184554431b8b5e19da106c92f0dd60d3c3948c4102a6028c8ef8c7f197a1e64323944704ee0cbc368825703b23cac10685ef06350476090811d00450aa60c38c4110ea0d4c154827d277635dc49b8271154e281c50286eb05760ae402480f718d205fc06281cb19d60cdc525493786ee09f40e282e71aee0d4c1d089370efe1cbc3af87110e2e1c6412b8259287605bc0d795451b7e07a29ddc2a90d330d4c620837707421dcc13e8c6902fe505415d82b900924eec34c81cb038a35dc173816f024a33ac38e83370b7a292a9ddc27d277550560e28d7727760b9c0928f8ea77735dc0b793f885530aa4a8e928384e2315a525c37706a6475c15d833b02124eea154cc410d3e54841a98c4106ee0e843b982a9125e05fc06880f986ee0d4ca0f825b04b25054197833728660aec02493b5039206bc506802320c203dc07c817929ba1ba22f7cc5f06da2fe2154c35318820ddc43a809b05525464a3985ef0dd6526c96d86a904b517be5258271154d0aa643a80b506a631041bb83a10552526c96d80af283e00740ad8203282a4e0c3bf86cb0d921a4c0d785ef25054e0e3989382a937010c02282bc8553026c1a98c4110ea1bac5258271154e51cca7682a8a8e70cbc10180af1f2b010ca4d42a9816a0d4c1bb83a1055207cc0f486cd0c5218bc365819504b63e5496d800f008651cc2e142a986ee0d4c0c982a90bd606b496d80af04b600740ad95470d2553b61bb803b25b602bc34f9414954f3164a308aa694972d0ca768a4aaaab2d040518aa8a4af1e1c43c4e8da5a2292c0528b30812b025492b4e7b870e16043b4845d09ea11f206ace7b1d1a035406e8f40aaa702eca915551873e2172aa7c55f0fb2196c65152d181464b42620cc410606061aaa6c0bb29ad518e1c3812528c5552e2508544aa930d041c853b78f8a05363d8814c93bb11fc23e843f276d276e4ed89dd0045551e398833aaa8b0adc2f582baaa8715f434d8439131954fe3818500aa7b0dfc17355298afe11f423c8175012d546e03b812ea787513c13f93c2aa2710e423f86912a25072e1bf81caaa2f191c9d0526384fa498aa79c1eb03e601ac90a4c4198822aa2a40d4f3074151ae2af946a988331040c3546b8cce1d42620c15328d60d6ca9488752a7a2e14a8d953f0ede54741a680a303ee5204a8b827704fa2fec272872b0a3e316ca0087bb0fd20994323864f0ea2157c62055418aa202944485447a88e545aa9fc85d28d554f6a35953b8ef22172120c3710fda0902a35d46b155154e63238f7aaa6b0d9c1c8546b830e317443a8b852a6a546c1a995292a3a028c0fb946b04fa545aa9bc06f025154d6a9a8c5ca9030d343da87e502ba520410b5517869a)) (q (ReplayFast.packedGroup 6 0x157c21c8545238a046c339849d09561a648f8423381322f241198aa88dc700ec0584699815a02ac08e94e8851f169435542338466528c34c427b822e230211dc09b0afe0de40ab8fd51b62010c70c84a90cfe42ec80792c3027a5532119c20b04f62e1462e8c5f1ac622fc1bc83550602154c1b8872b0692054c0838e37141a28243da87bf11721e7c39e828f0c8e13940fa822b044e06a411d82330eae1d6c3818569189a548c092944f06330a0c174423b86e2026418c92bb2586548c33f8c4d1eee15a411d431981362824506855b087202ac231811d077a4b0c61280bb0102535a13dc6e30efe2e1462f8c5d0aa6558c1b8872b04160d541a4815304f613940fa889684f7082c04c835502ae0de413b937b04f606443f691a10aa60dc418081071c6e1efc45c879f0dd61bbc149804906321d5c3ad87030ad20ba40928c4c863328245068a0b06e21ab4343868504724dc443c861f06321c0c3ac8569189a1c4c38d85c3035618bc834431985ce0ba443d81cd02de170c0d58f82809309dc18c83791faa4144024867f258608fc1724b89820e46e244bc1070fb30d242a9955f23711b8e554820b06aa2ddc1bc83a105e21a661a481531712082c1aa8c5d17f21ca42a982792ab9082e1058b40848346948d08cdb27ba02ec120429f8f6e0572146c1eb27e607c2120c68104bd082e0c38aa904820a3414f817f0ede1de404c8699016a2f24051834d1a8a1ee43fb86e329461c441388c5b17ee1cac083827906da0a7410595148e230e7c79e46e3a506028c1a680d119d607d4388469981322f243bc92830abe028c3b7872d0132055c2bf8439073e151434c94a3112d1a660688377038a17bca9182590dc61a9c38e429f955205fc120828d053e0d5c43a869f27a6077436a41498102052214fc34d051a0ddc120835701320a7c34c827116ee0e845e38c3b17ee0bc46ca82790f72041c9f3469984820a3414f80b50d310a7e1bb872d06ae055c8eb80a3069a02642af954f0e9a1bac3ec827116ee0e845e38c5b17ee0bc4395836d2a2a041c14f91ed02b91f6604c8bc901460d346a283570abe1d343ec866d0cb6191c1bb872d02ae475c051834d01321eec3f4821903ea0cec37081570e5a15fc6af80d1238a03ec93782a92592074412f4b83870252a25bbc37506020e825b1c60b0b850a36146817e95f3157c33393a095571dac65d4a7da3423992146c18704820d5c14681570e5a0de48eb876f0172339c30785810d421574a4e4a5f84ca517c6ca471198ae523461e87bb0c9e41da146cb4104820d5c1bc8099051a1de4a4992d1016a1c445378a5f15560d1c13181f70e560dc41d08cb9060229f413c918926351c461208357051a1de4a498099069a1c441788af916ae2ddc18087b9020e2d8c3fb827927492be61a692d106ae026413181f717062ed457c8d9497070d5c968826303ee041c1a6815d15f31eec3f4855d27de0862388c24106ae0a343bc837907410a3655480a301321c441468b6316ae2e0c1388bfb15f22d5a146c0a30132098c1468bc917f70e7c0838fe28523054ca338bf8851b2e2404c8bc918be07dc13180a3069a054c04c872b2a2a0a4434188bf0eb61464a0087b50f7613943f4828d112d2e265fd8b6306da2e22a8ac15317ee519e08382790f7a0572a20c7b927cf1fdc9d2c2a10dd64e92388c3010e222e141b88c5e8e2302645e48b8518be07dc13180a3069a054c04c872b0e214e962ae874ca313191c2ae93e085230d340a987b70fce1e2c0ae82178522085a106c1c519d60964197820ca2df0df40e2830122de1f244628d8727ba1c0c34093e6a2df0c041b9856d19b605ac05d810f1e8f3d1c6755061a48a46a4405851928cd3f861b587fb234a0b3c0b381b9017609527a3c32f1aed0906120817e829b05343dc4d6386a241825e6c09b2a7109061208186849b0d846b14095849a0252120c24118b92be617a8897820e55a2388c1072ad205743da87bb09ca1fa4146424184822aa45a080990e22225c3b98c5f1792477c3df88b910ce5184a998c3d28fa2e1244bd4410efd1c465a0918906f2225c57c83a1063e2e140e591df0f761fa4051834f0132098c0fb8bcd22de18cc3178711176a2ea40409515017615fc9618d1727be4b92388c1f723be1eec3f4834f0146098c10b8099274a339c3888701217e0a5c14a8f471ae23f829d2c1f704c6477c3dd87e901460d3c04c81072ad20a3462f83712afd2be657c826303ee4e92a99d1df0f761fa4051834f04c607dc1b88217052655fa9f9c03f27e5225e1bc88969fc73d2c6b88fe2851b0c641468216979b098c0fb9575043117be0e280890bde4faa44bc3a1063e0c846bb85ef82de33aa120cb410bde02641a7958116ae29bc5cc826303ee028c8ef87b50f761fa444b821922de2f1c3238bb5087215fc3948bcd0ee6317c12086810ab654ca5e6c72919761b4c5e68681048156062f78b8517f207dc13c8369155255fe1a7872902a61ef48ef45ef8bde2d02abec7fb09ca07d46af80d1021e55e612a81b9059d23061b6870b118235caabbc6810e061d52abac6470dad17be2f794412ae9528e17a8bf8a31302641808b41069e55dcabc8b5714de2e6413181f70146477ca5187b50f761fa410c864723122f34abdc7731975462639482410d024622abcd5772af2) (q (ReplayFast.packedGroup 6 0x47b685d8ec102863f528f3c01126791f962de85b30e4509963f2826494bf15742be925f0e9247e4937831d0d4a1d9a054c0a90c9e297a16ec15705ba05e253ec55d24de1d323f2ca7d0fc9066e1a887b72356327ca36809b033546e62a88e3685431bac15051ad87da381a3e2c36b0f8946a61a291a8a32b17ac3805189870251c22fec30106060a220b9c1730bfa170a869c06729b2021a16ec2dd067541a683495369fc3176c0f542dd85ba3f8278cce831ec6050c78c507780764aea834c0190026034a801d1c5264a151263dc36f018231ea2fec5fd003a034a7f1c47708513f8607d8f838dca0a227bbc1131fc13cf6052919515113a1e03a921289fb0f8427e42cb86e20b2a6dfc57b261907e611e909c813f07e404f82189b3b15dc6ce4ca38a324f42437c1251abd06360c6886f037931c619f839098b30d1439e4c3f893e1512059c0b326812fe630a9290978f00fc94247fd890e03c23e2c7c50ffa2d0a5abc1f7068e1e2a5a1c27905ea52fa59fc5a50bce53ca150c10305412aa617a82a094df0df40e283730ada35dca4482e68fef479c31d828e8fb31f6461f8b430c9e31623ecc7d90c9650aa3ecd473167d1ef61ae8c708e8b0be49cd8e36847706a411d46e186ba0cea240c62f29c9082e112863b0bce19d20b9c01b002a034a0a4c3870e5e055c8eb817323f101260c3817f04160124a148148809305fc024814904161574240469985ea0b42240c35506f61cbc0ab91d70ede4f840b9c65d194501260a4820b009205cc554431182ae14fa0b9c17302fd066e323822882e702645e481730336317214ec6e10e010a468f68e3683371ca42a9872f06aa0dec0ab94a3033607d41a48153170a2fe471b836904f21ef20cdc553044a0cec0cd82770692041c9068e3682e7317404d8729170a0a440fa817285230dec1aa872f02ae528c08387d882e70d245fc836905210126554804902fd02262be85c325f21a943b4404982920dec105835506022ddc3b9872f0132055c8eb8049179625f45ab8bc706a2154c1358293176a156c14e832f040205cc0e58311015a08a4323867128da4be445788b7261e02243f687990d0206e453791ad01b2090a188c1ff0ab616040ab872f00461274240429d81320a4c5da897d06aa0dec397815723ae0cec142829d0cbe19c42e192f90d4a4c3a14ec37b06aa1cbc0ab833b050602644be91d70d3208aa149c3512ab50126105835502922ddc3b98b85009231742a98c5704d61d14149417384020cbc0ab872f035606a497c817305d10a4e1aa8c5d06920dec397815723ae2ddc3b98301013251b43cf8293020e28343238297053a0cbc0ff8201062208a40d581a925f20474174431183fe026c056821b023a117480180bb0276535a14ec35506f61cbc0ab91d7067608ac14180ad01560474011810d1f8a4c8c09d8e9a80933174024956685270d24a478c5680931efc45c87b90fee1ed43f68b850092317211dc0ad04490126083834904160d540a4830116ee1dcc04c8c5728da1e7c135864700920a740cd823b04510126135830101320c4414980488fb30cec13b87d898bf1b9c25082888293052462f424786ee0d541234d4586e653b2619c1c506fa432243fc52910fd2fde0e2837d23c92f961b38dbe8dd3128c3744a0f941e3b2c7a580e321c12efe61980a5153d29be5378c9f1795283e50780e501ce3a1a5cccfbd21c2036c77d4b8984e64eb2508d0e1141f3da40708efa829305240c3497b8e620a1c19d42a38032002c0584149829205fa119d1a52342487a0a4caa901322f2404c820b046625ec1518349291a0264105823312f60d540ab837703fa1cb419d87f91ac60a8c13b81488ff30d5433487790e8505263da835529460d240a983770e561fe43dc87f70f621eec41d94a3069208245f28bf7014a041c246829d0336413432384511abe381c08781488ff30db4abe47438aba47e2151c35502ae0ddc0fe872d067609dc8eb91e10ce6046c8ea904d0dd6026c0cd82a312fa1d0a151c349054655b43fc42a38692041c151497b83fa02644bd8a0f17962ed41a894fb0f7e22e491b9570941f25ec0a983770e560d2450787b51ac6528c5fc836d04f255f2507c34915122e2461f497b86aa07f404c8a0f179625f44bd95512342358c5088b99044a35cc0d48bbf1abe0344a854a11815602b44bd897d1ac62e646b994c5177d283e1aa91e103fa283c6a2809b044a064c1a48107237228426a2c3491a89283ea3e8a0e9b2b1a043aa4a0f86920d541bb877f07421efc45c91e11b2a191ca368a0f142328443a14d9586aa0ddc0fe904d03aa434a3a1c55b02ae15fc068843925820aa439887429ac707f40688cea991709ac6454233846605fa65cc26718b70d0ca2b4c3d869648da61dc2f928f238da460c6ed26e108ce0c3809917922aa41058c3b0466528c460839f06aa230461e810706922fe4a468279288130f61aa839f18e12fee0d480ad045123065c2837906aa0e843bc857f02ae316c5fd8099187a029408388c098b71de4396811b0abe10e42a284af17f6041c7ea4c3b98be2aa4119820b06aa2ddc3bc837902ae1cb48eb8897170a2fec1a48c57187a5234052848d0f6a1eec8d087a9298603b4aa98c4c91830de47ea88c11e792fee1358c5691834c0c021867f2585225e0ab872d0afe) (ReplayFast.packedGroup 6 0x1d42a7ac37119e952fe18085eea96f1544a7e40f5806a03d2a0ec34928391ba614386e8a9431a8ca5054af866a009c323832304555236015807aa47f12d491f476180ca1d8267cc37319f1329e5538ca6a7eb15dc9fa54038ada500a6c8c34d1b2148062a59200a7bf01dc9ef534f86864d3a4bdc15912f5417e2ee905ea72f15949cb8588a8f713ac3165471875a0654a9c54699dae0ffc77e542d8a0e2ceaa15c34f0e75509e1a68162a69f51e40b153238a6e11ea027c04f233547768ee8866a5930d9468052c38f6e327c04d835904560cbc6bd52919b5e11f28f9c0c128d13dd65a694fb14a53a5606a80db01ae037c7414e778a6e150423f47838aee13e2348c0e701ca39da316c07707c9120e0088007015d10be30c85c28797011c1e642b5856a435a02ac50b185d013e02a86cb009e0f2c4c24417a5220ad40738e948797013c99e8583082d025e2e18201284d015602a804f267a160c04b83cb08fa55d41bc92c309d6145a20bc39f2ae90f2e02a857f241e025c0278583267a55c43c1839f06f20d641e542b5a5223eda04bc0550afe483ca16804f06b2055c2c194f508fe11f42a0843f08820f740c3877906f20e7c8eb809708361b4496493a905021bdc15c40978b060154027857f241e11f423f8541087e11040c38379073e0d640ab91d725861de41ee942d082e1b349648433295e0f0c011404f80aa4cf42c18097056a013c36495470d221a7c2bf81570f060d4c1bc839f2586145c27592e508f60ebc2a0844123ae506c103810b270610bc37f90b2885f14ec296842e809f01542bf920f285a0ad404b81570b064c941a98379073e4b0c05a8517093213ac241852d0a8211048eb941b021610bc25a804e885f523426542b580aa15fc04b842f267a160c3c1839f0c5a1b2c34f8f7525ca415c84282b49eeb3c440f8462d8b064cf402a857f012e10bc3c18379073e0d4c90783ca856b0ad40f943cb8afe50b4961815708fe11f429d852d0a82110403b82b523ae52bc011810b098a0f0415b83cb0dee09f44ee951a885f551c37e855d0cce1b2423f853b269e0f0204bc0550b06025a1e0c53b0a5a131a04bc57f02ae061c1a9877906f20e7c217862d0d961a7c34b8691012e11ec21683af0a8211041e091d7040e52da04bc6910d2e1a7c36592c30afe055c1d6846d23e6025c37b84b926ea42cc1998193056d18b6a16920f08fe11f429d852d087e110420d83dd082a4c8c368810b28e110be2bf837925860e7c3bc8353085e11fc20b843f0d9a50aa217c6cb0d3e1a5c3488433086210bc1e083d9012e1bdc7c790b32546491c00f951a812f4f9c0f885c31d72025a20bc57f02ae50b436894f508fe11f431684170a7614b42a0843f0986475c7ba4cef99de162a9cbd3c510bd49ae220847aa43f0c9c18e82b89e230f4468b8dae96e315941b3834124d5228e2c6874f0725025e140887a80ab025c02a86cb2ada26120d6c1932ab5015645180970d3e1b2c364933d2a8e160c3c1919b06a6025423b80c7019a05bc0d68f1103e207cc44c83b924c6554c5b88e351a9a385c6488df900aa3ce2788c431085a12dc25a83ab078651ec15d48a3812e1b2499e85832a8e52fa0d6c471035912fe29b854108f106ce21c81ad8ab654c204bc58302fe15fc95b80972ada4f9c0d681f2812f55b436680970afe4adc21c93b307924f9c25f40978b064cf436695470f060d4c2bf92b7018e55b404b88a30452064c0d984be914702c40d993971f29025e2c1933d0d9a551c3c183530afe4adc06680d12ada18cc9f386290c5e025c90a81e9035b06b425fcf11243d025e2bf92b702de05d406680d102ae09f417282e92a52025c0ec906705720adc24c8713097e228a0a7c081029d515e1409456aafb101c890526382ae498aabac7832ae319a4aa3556d873e4c92ab4c3b10b7a16cc38f84f6aac7089c02280b0aabf0d0c0b1555d9dde40c409a8ff2aab7065c11355539b7232046e288431b6955461a29534aa9f320409e8d40aa9b191c01355398c32195aa99c211041e3d9aa96c13b2029548e09d9030aa2b18a490a550b8916123c60d54f38bba178415c54ed81ca3a125b8c48b16e2123c1318b20a9cb1c2c60754d986860d04527505986ce4162a62ce7d1d82039476754bf873e1e0aa54ce831de6112c76a52838a524a0a67ac56519e9528e2af84629147228c2e1548f9d7213da9f3c19327cd52361dc82bca913191c368404f821606b4027547384fa0e041725471a8e219f401186ff0212132aa38c5ad0b7619f215ac3b9056951b67ca80b0a8cf1bfc15c545f8a9615342a48a9aa8af1bdc43d54418a0e142c61042b5898a0ad4261542b88660ef41e0867ca80b177c261537589624dd29f9c7b702c54fbe6068b1f1bfe2a1a9f3c19503d14f0e3db8dfea75b44f48ad83fb1ddd4b260c985e7259219f29ccc35927314b261ac821d03664b229d2c32726e30c7415f47c18ace1f040b551fd8e5e09f48fe44ef89de455299ec773264b160c0c35323882a106c26586d10dfe19f298dc26316d54b468eb92c9a80a0cea8dbd1b707254a4606d80df1ddd4a0e2968478a0b30d14a9694aa9e873d0c10a90589b4b0dbc6d24b71891e122c5b8525f8d3615f403392b7004548de8f68ec902823f7290fc16f2785483680a8ec9026a3f728f8c83d0b19)))) (q (q (ReplayFast.packedGroup 6 0x8c491585410e6214dc297872f0a7a0f54393860f115648d21eac4cf07aa22ac67d48738586078443988ab19e521ce01b8811256222ac687405f8066075c01b928b00be0f4c6c9405f83ae078401b80031ce221e48fb803f065a0ccc02f82e7031a18446d386b710e634649298d8f08324a12439c06909ce0f7c043418d86660cb40eb81e100be0b9c1d687330e6214bc29e81932b3a170c6c785eb1b524bc468c84e709d6130a02fc3ad0e66150419c85370a5e064c30a8bf92b3a179c2f58d8f1b2e368c7e88da88067075c0f08037000639c443c91f710221ccc2a08731067214dc297872f032600040c68033075a185427a8bf92b3a1c9c2f582c300be363c9898da880bf48ac0de8231115233dc9898d0c8067063400081d703c200dc0018e7110f247dc408805f00ca4a344398ced046e3894307959d1bea5144683844324c200cc7118cc904464bda676c1bd058622aa439c337065a095c307959d268a37d202fc1d7031a079401b928b066e0cb4439825700d200fc043860f2b3a364c02f8ced0e621cbc7f191eb89da1c72439cd9300be33b48f588a8831b075c0f0803700064a2c4088873031a4a346c9805f19d94a36915806519f5063672c818d04624a3403281bd058e38a2946c333065a0b9c6c9816f025a47ae267928c831b0ccc196818c9cb3377c0328d8a9a0f365c0328e1690e70ccc19681d703c20b9c19b88731a0e075c0f0803700062044995922b1a1e0b1c6794d07875a075c0f0803700062044399873103263964a2595a9245608dc68586112b3a170c67b85e723d6341c2228cfeab530eb43998731032633b411c8da70c2256742e18d8f0bce47ac6d184451b2d512e0de932b99da037c6cb4e5986660cb40eb81e105ce0cdc439d44b1155063617388aa8007204419683331b1236c42fc818d05ce375416392b1115a36e40018db508322f820c6c8111b62063443c91f725161ccc2a083390a6e14bc0c987ff1b720eb430a8bf92b3a179c2f58db51b7a37247e88dd0831b3e5c6a0872f032656a46ea88731b824b342768db91cb21c8201bc1e103ae07940c9881510ee06346e28d891b6217e48008dd12b5237544398dc1096a36d42e59347097200dc68e48738bf240046e88733265636d431288730c1e56ae6e686b51b7956a62fc90011ba2189431185cb1b6a567425a8dc11b7a4dac9a1c6b51b7218446e6418d90ee20540f081d703ca39c46f38d9f031a387c9a181e503ae078443b8e711b3e20540c68e1f0c6e0794730818d1c3e075c6cf87310e5e08dc72e91c1058622eaacec7330e62064c1d585ed0b853f462e783b5888a0ed20c6c1e503ae07843998541067214dc297853d03260eb47c9818d1cc22fe49668e5f8bd6130a0c6c1e503ae07847c98e0107460eb46cf8de70e661cc4196833303261c0c30182c705ce2d742e185c50bce17ac72d8e5f25e21b6c696818d1cba3f44845c23508ee340a7e8cd9f058e180c03681bd0fbe215438684cf2432139c20e8d51027e392a0c6c2370c7206325aecd9f058e0cdc196861104ae397411b8b5d07be10745b08e4b09aa05146a884e71a593e4e1d68d9f1bce1ccc19b85410e620ce429b832d0a5e0ccc0c985ed08322fe42e18e6105ce184416382571cba08dc5ae4e718e661cc40c98e71075a3e4c2f685c30c2256a27c9c3ad0e661cc40c98fd10b8617c43088f9324aa38227e8c5e70bd6060c2fc8da31b521af48454183830640047344e71ab5239c4acd8fd1046256746c98d8f0b963dc46cb559d8c6e37d491686c11c2d3f46acd8fd11bbe37742e58f711bc5566e2fb85f91b253f46399872f03063f4430786ab0d5a48b47028dcf1c253f467e8959b1c1a38a42e58f711c85566e163959b0b9647046fa4fd19b2656746c74e718e661cc40c983ab0bda170c2f8860f1ce218943608d969ce339c47e886250d82390c9b58e169fa318943608de29ce356ac0328e711bca37bc25a8e3b1bd939c68008e711c62394c3608fd09ce312d47388fd10d8238faad5ce1b200212d471355a9a4aa3ca471e55a78b96172470555a58c0a380c4368cb0aaeb0d5caba405180ca0142ad1c211250d568602e823500a13cce1088f32ab3f12243259200ab3b172c1f692e08c27181c30981ecab3717e4311559980c6135c1eb559787d211142e883d300024a3a270c29909c141be2ad906f099501462fc8050aae70cbcab9559587220c2c12255938d061b62636c493018231b29dbc34f0c9a4802636c5670a9631b2977c11324e20bd49db489d887222720d2c5d903491fceac99149223e0ff48a742e1847217fc0df82e125dd09d6032823722761fcc13a5593ab2644d41f49164ab270f3c1f89592a55718149555593a25a0fac8a4559185363f92ac7c7b729ed4b5696a8892ab1b1554261558b8a7614b42615589821a1322ac3c56f27715616299859a9833123c2458c18a43f0d4c90f83a099df1594677558380f645e414b910ca7230d549c8558186ae1d2aabfc11306d61f02abac77b0e9946be2aa850f235d462e1ac81a723150edea1186750e660eda13dc27904f555c613795489a5f0a041548d2eaab70d14137864d27925522aa9c6c30f2e219252fc4390b02055c3968a5f0172339c336865b0d4a400aa9cc58318d214faa98c3570ef2524aa94c6a50afa11e2a7ec66d0df2) (q (ReplayFast.packedGroup 6 0x385a01bc03707de29ec5ae8333065a0b9c4ca89c50c66273a4e2c72f138a28ac29b853d0e1633b44fe49c586660cb44e24ced89ee263c6d64b5d9baa36ac4e7863316ba3c3c7364a7b806e0fbc398872f0e3a1c7c26784ed058629ec8df92aa806f1cc43978d8f0c0a33b4706871d0e3e133c27682c3006e22b499f881e99db363c19683330e060b1c4e2c2e7133922a6454887d00be000c0c98c990bc22714ace8ced1911271663e8c81066e0cb419986090c0e0b9c6548257138a3282676c3b316c6323463e87310e5e33b465487dd23d600da3eec60500ca1cc4397871d0fba1c7a676cc8d18fa0b1c8e08c8d07d232425b1c7330e620eb45b14ce588ee328265fc3fb00b2206a5f9c40d1bf12f1e2e5840726c12e5e0a381411a5529ee0a38d9a90fb000c53d8ddd2b3a21f46ef8ac58c1607c243eca7b1bba56740018c85079e22a46f386290c12181c6d88def158a1f84412887d1bca263c6f84a7b94f6377c5cb8de70006210c6424b978006321453d8ddf07de362c6d88b970c0e2f1a5cbcdb11b162e5c5e3cf0f1bd52e5e5ae86cb1be12d76399872f0d5608c431b4a7b8e661cc40c983ad1152379c2f08b629153000c30d81f090e704ec6a646af87fe32422e3c5c70d5d017e199832d05ca000c29b853d03e200cc02f85f10c52181c305850110e632a46f78dab1ab238a465f8e53131e39d2439cea7065a0ccc17288731152275e19b832d04ae36e46c98e25138b0b1c53d48a9866e0cb412b872f115234f46d382c909ae2d945fa868317dd22a695882c70fc22094acc8d5516ca08dc6a04873866e0cb412b833305ca36c46c58d431bbe37ac16684d710e5063670983ef1959017e0c98333065a0b9400181f10bc200cc39987312b3a170c0f8818d075a0ccc19682e51152017c4e289d7195238a41f78e0c93af267416382cd1a85271663e8d9307de363a454c3ad06660cb417283e70c6622a44c78dad1cea2656163899c931f1cb439785990efd22a66c58d431bbe21c46f7418d86660cb4172818d190a350c09e8de4831b14dc29e83ad0a02063469e8d931b3636ac26882c9132906361d68037031a35646a7936b1a910636162899c80bf14dc29e83ad0a020ccc19682e50e5e263c4e289d70e1637bc6d582c51ab100de01b8c951c360fbc6fe4037806e32241fc8df4806f0fac2028c8c80671cc439794da80071cc4196872f0666075c0f08003006e063417280332a3e017a1eac8a91bfa0ffc718405f80be0ccc19682e50a6e1cbc29e84f90e41070e6f283f71bbd017e96683d52b3a12dc02f8ddf16ba352202fd2cd07aa12dc25a83f300c6183c199832d05ca1cbc39091af00be36c468e81371a81017eacd872d0e5e070c40888770c3e1ab43bf805e83872b140e18d3d026e3462562cd8b1bd6396489d41c380ca070c6a0913b1aa90f56199832d05ca0f541f68d471b1e37741628db51b1e0cdc398832d0e5e22ec12b8e0914f708dc5b2489f8972348a1ead59b06660cb41728ddf1b72364c6a48df51f2e172c40888770c3e1cc435b8e2d257e3892019c18d006e000c0f081d700660f5420e85370a7a140425a84b7113e37bc6ac81371a65227e192833305760cb4172889f1b16350c6ef8d1f059a135c5cb810714f5227eacd889f1a7a364c68c8da90592135c14c8b96913f0b1c5628d571a2635242e482990db6227c4564ac59f2e1f7c42a8ac509ae2d7609b8d24958b0b1c396813717e62e5c38686ed1a610f5629b853d0a020ccc19682e507aa386c6ef8d931a9238a416293529153100c2048df890e708dc5b0418d807e0634001441d883a0fcc1ff8df4883b385c1f68df887ab0fdc1e9c3f31c6106fe0df83ed07ee37f20dfce1b080637d20c6c3e72509018e2e48e3e80bf1adc7374037800600dc1f38bc6806f07940eb8d9f03c2379c6a882c5065a0cdc01f800307ce00cc70f833305ca070c9c582551b8a340c11a853702f22b143f088250c0a0194982403380da000c1f39326800707840eb81e5065a0ccc01b88110006379c6cf8dc5006635440318e1f00be4b3420e8e6105ce2d74a3d40638006079401b81d7208e367a02fc00303ca00dc40881e11bce075c6cf8dc500663544398872f00be340c11a805d1c0606ec95885f1058622a4730405f83ca075c0f080031b8a3e4c1d680371022379c6cf87330a820ce429b852f032611dc72e85ff046e06f402f82c717f2398202fc52f0a7a397a019c06103860b1489d8e1f0376422c72e4003806e4a2c40881e103ae0cb419980031ce221e48fb803305ca017c2fc922b00c606340309199227633cc6f58de5097a11dc6ef418d8e6214dc397853d1a8633940c68d59037e352427c80650e4e44ec3078d54837f1ccc2a083390a6e14bc0c983ad0c2a2fe4ace85e70bd6351c6a98d571fa235320c6cd4f058e4dac0df4063a45617e40318d4319ca06346ac82c7115a06fe0de8d49046e11dc6aa418da59a1ffc6a440638bf246649808def259a1ffc6ef405f83ae00cc01b928b1a7a017cacd8d9300c60f4a02fc03303ae34f40f08d8b007e017c036841d010d017e09f8d9a8067075c0f08037000639c443c91f7006617c42fc818d2b3500ce0eb81e1006e000c40887310e5e00cc02f922b037e4bf411882c310e60f5430a88a989ea1c9a1ead28b102244ec97e82c3037e) (ReplayFast.packedGroup 6 0xde01b80591c360fa4718405987fa0fac70b40379bea37e41f88dfc8007000c01b81d90306016430c959d03620b044e28c988583101c35741b199122fcc70040598306016401b81d90006323470f840d1c2d060e0c180591c2e060c6de8193006e0f7c0d781b10bd6179c19c8183058207540ec83b510e6378a1dace351c7e38e433f86bd1a5218948f492f086730ce40c18df88673060c02c8037032617b4171c3df1c2d060e0c98037030617ac1ef8059058207546ef81470282386c25c8d2483070b0401b81d503b2064c19c83b5030618641ef959d0b8a06c40d784ad05c61aec310887923ee10bc6ee813b1a8d12b633f84ad056213846f38ddd1a3e1aec92944e181ce36d46ea8dd11a3a1b6c27044ad8cfe2e5c6f38ddd1bda379435d861c83070ed432383390582016401b81d503b2377c70f8db9030621e48fb81470282386c69284b71bea10be0169260876b0b0402c803703aa064c1da85ed07be377c0a381411c3612dc69243b5876a0ce4160842f0bce38146e48063030510be1da83390582016401b87330e5a064c1ef8db91c4e37d43609001005a189c43c8cc923ee4a042218a7b1c450f7e3998731075a10ba1dac059006e076439987310326387c72d83ad0c320f7a19cc2c100b200dc0ea81d90e661cc40c985f12b3a0ed419c8e1f1cb60eb41efc5e70b850ce601b81d903aa016416085f12b3a000c0c983b506720f7c39987310bea17cc25685e70b860eb42168e2513921b2471644ad9bd2016c734862510f247dc6e1813b1c9a0ac46a9433980b21ccc2a083390a6e14bc0c984ad0d8217d46dc8dd51b920eb42f38bf8895b016401b81d90e62371470f8e5b0d720eb42f385a11cb90ed61da86bf0d7637121dac3b507bf37747008df50bea383409d8d4709ea0b5a1dac59d005a111494791f710f21894171c0e71b890b0602c803703b2000c3998731032632646408c8d075a1864ace85c3191217142f38c9d0d7a189443c91f7076a324202cc00300b20f7c6448c91006e076400180591932172c17185f719021b047b8862710f221dc63591f72516565c16085e719390b062fb87330e5a1a24acb8001193a514411182c087bf00dc1e787330a821cc429b83ab0bda4a8c23c42e3806e0764001805919320f3c94c8c9080b3016401b81d910f90b06221867c80b300dc399873107f601641d585ed254632fc31282c11b7a495471e42c18d821ad46e64059806e075402c88431bb9016602c8f3905810ac627682b085830b0470581470282227c6fe42d78e621cbc30b82e30e4d0b061fd85f700b24612158c7310e5e185c38e424f8e621cbc158417790f21892031c87923ee2f1a01bc003006e31f46c480e71b2d00de00188a90bf2018c01b8c81103621dc408922b18de0b04161928b095a093c64a8177191a0b5c2048c9085af14bc29e82d72b3a130a16bc2c3117a32a46408337065a184412b8ca105ae08dc1ef8b72917b1cc4397951e82ef1cbc03283f726764aac0bb8ca8849f22a40018063006e17e4640881b10ee20449158c6f05824a2c1278ca9260231d445e8c8d00ca49344eb48bd89d611dc16bcc81066e0cb43978257194208dc5c8870b16fd0b060de88ad046e3394646424f849e0b0c16b82c118e9093e398872f049e22ec64690871941206e0318003006e320445485f91036187c2e484ad1949206e3608c9085631854274871c80c722a4158806307f6015c98840638562204443b87db23ee22a42fc80370e621cb440d8b5d2b3a22f42e480631ba21034794481b895a206a45ec8bd081a18843609342917b36f470b8611270238f240dd5a7103610342038df8903717e4310881b1b6a1b046fc481b8bf2188402b802d28a212346de8e17117a036c40d8e3c94f7088c33e42b180ae22a4158840d07f626566de922b2276207e71e8e17103711dc67f42b1806e1cc43968b5d11520ac440d881f132a015c45482b1103621dc89d922b1c1233dc23b90471be9265645482b11036207c43c91f72b4e4d8240fd5a70bf218841358820903717e46da85cb0c46172c84044ad8e621cb45ae42b1915200dc39985410e620ce429b852f0e5a064c1d585ed056212b440d8bf91baa38ec5ae8dd0903712b4ace80571b72207c40d8dd0903f172471d8dd50c1e37347bf8dbc9037130425a8d1d02863702256d59d00ae21dc94584ad1b9a18443448db8895b12b46788877251617b41d585f900ae4bf4161882104621ccc2a083390a6e14bc0c988ab1a824c0408b8dd5103e2fe46dc42b180ae44ec15880e71c790ac6454959d006e1cc4396860f01c2334c40d8a7b1c760ac44ca81b7232a337a4cac7310e5a465473442b18bda1ccc39682b1034e39a466f84610cf9206e454805710362652669c0e71c852656ace861113292d76158919494f71af46694725873e1c924ebc2c326f927162008e34915300dc0f18003193221f66e280e71c69017e2768e14806f00dc00181f0806f22a443e805f064a14dc19683330a7a064c2f08b63006e18a4304862b0c0e0b9c4e289d709ee263c1d08be105ee30224ebc9d70e5e2f846178c210e1639d24ebc72d0e5e1dfc3c0817b02592716199832d05ce064c2f08b63138a275c71449c587f20fd4723898f1c6100de0c985e116c622a443e805f00061ccc398959d0b8600dc6dc899581ce))) (q (ReplayFast.packedGroup 6 0x90c35580d10b82238e3bd817c8b8306842b883ad075e11ec2d985b904861aac068868101760b8451285c111ea24dc46848a9802e003c95c80048f3315642b9876d0b35090e397877519862d720f7c3ad075610a417081ef134e238c2b885550b361dec66941ef85c20eb41d7857108f6238c1a180bb03421a041c48017001e0eac043817d02de357c4a9826703de2a243cc89c10aa64ecc4548df30e82274a0f7c3630f6a1edc3f6880b048a090c1c681f703720bc417c892d03de25c23ccc16102061e62669c5c113a529ee4e9813311c5285e48780c112b925de50b864b13cd220e2b784f890e7434482a82151e7d1fce1bb92968f330eac1d88f908ba7174cad145ff842232c2106c38104190b8600783e7002e021c170459d841e3db22c8d1f1116d0b861708590834b00e40d24591875a0eac2c88ed71dc20fa47774591875a0eac2c883f5080244622c8c3ad075644841f7913c895b124c50d43d38aae504a0d0c571256d04ce2e0805f006f06841d683af076200dc43e85990b2216541f48e2b1c5a151201bc3ad075600dc09983d2806f0eb41d5803687a70eb41d58b5d0fe506861d683af07560ec40d087f30b2e164c01b81330a8906861d585990b2216547098e0f2389017e02f81a10b820f4c2478a0c87a70b841d683ab0a061fcc88b8403227e07940ef807b2146433401c85d9095a450c11b85ff0b3a1ab436691410c72568c1e987cc8b3b0eb41d59117080644fc1f385b30b5618d2256c3ad0756445c201913f0a061fcc1f385ab24ed06862e082e1075a0eac28187f307ce16ac1f883eb07ee448c0f381e503be43cc03d90a1218601940d09277224d068639a85b90b560eac89d87db0f9e06846659125116e1b343cc867729ee08240ce41a1a2761f6c3e78883001e0eac00e85d304221acc31c81a10ca63d4c22180b085c321cc1d683ab19d9017e2e083e70b6616ac1d68cfb12ee100453d83e907fe34346698eed1dc618d493b86ad0d9a3b9c7628ee50ba2017c75b803904224a1c9b2935880bf174431c83ad08020ffc1f48ee3004207640f18ebb1d9a17fc1708e91095a22044089199037a3ab402f8eea895b0eb4007801d095a16747408209015d0b8602e82e09a1b33ec2e0897707d210041f383ad002e003c0438ee092ef33ec4bb8a0c98df101ca6349778756163443087b7235631bca7b8c9f0f3e332c017809b0baa191c03f83bb103a1e440d0807b2ace25dc0d391df126133ee2e083e7075633ec4ed8ed5218628342c688610f6e038464f4d038ab6119267dc3ad075633ec2e08cd31da6039c8604cfb8b820f9c1d583f519f6276c76e4cfb8b820fcc1fa83e7075633ec4ed8ed899f717041fa83e70aa616ac93b8cd319f6026c64f87b710c228342c48561256d33ee1d58ec301ca39fa676cced1da60fc476a4ced87fa0fac76f4873880a21ca672c359034e52b48e44cdf84fa0d649e74cd387ce276a664d1dd1bfd3256139839298db32a4a7d49db802e003c04349c590c216323c5c18f03221e2a4bec36f18d911362a9844d199521f62cc85910b2a391472391c48b83273c2e08515138917062e089cf12fa2f1c43e497d8b8225f41458021002e003c1d5801d0ab632544ed94fb0f7e22e43cf86eb2b1132562e08bc7139d275e1a9892584fa0bf46bd487d87560ec4492469984f21a622e0c5c113ae279c64a858d0a0621f264ac9d713ce0eac43087b72356327c665809b0c8e01fa4ebcc9513ae2184637c7b72356327c2258cca93af17042a9858d0b16140c2b085670ac615946378cc9075a0ebc4eb4c6f98de280a664c293142d32a60529368992b170464a8553075e0eac5068ca9193e1eec3db87bf1076218445c858b1996148c323844f2766279a654c9cf075e026c052927513cd32561d5912d1bf237dc5ae4c75820653da5fcc599225917064e785c113ee2f1e28a8a0c93ef17042818553178e2fe443089f6978f17042a98c7510c22f1a63ac3ab0f6e46ac64f8ccb0136191c03f89e6978f140c4fbc51113ee16225cbc367071d17062e083ab0e6a16ac010800f0b7a271404c87012b1125f604c897c96bb164c2cb91c48b830eac2e08b9716b917061d583ad085615842b3856513ee2f1c63785c1075a008400783af003a497c23d4c6fa84a0eb4ab4812512412f1e245849310fa27824fbc5650ac615841d683af140611e434d849313ed2d765ae85530b1227f628389fc96bb2d745e34bf986a21edc8d594b9193d2f1e43e89e709120ebca708a2b0d36285a5aec3ab16ba22fc5e34bf38916241a5e3c3af07624b9cabb94e0972f21845aec7b723564b1ca7b4925924a130a53dc447088a320a4ebc69b08f127161d583b10aaa22a4492c4c511bf1bac08180ca91530eac1d8958c913f191c443c09b190521f61d783ab0762156c26193b308ca1bac323809b0e7d21ce1d683ab08160fe488b481b8c7618fc12d4727816a082470341bd858e08dc0de47258b9a188235dc34f0c9a152c39e46af888e237a147c63b051e19d2345c5592ae9189e1a891cf199518762cc87248bd7122c621459d8d624d62270c5410a6e2492256c6b10892084c9ac442f8a824c8a1e9c8870d150ed6398872f0c2e0b5438f43398a7a132a160c00b000e0b4c09741b1a53232441fd8e168307387c70083e91c69016670d83d31c95) (q (ReplayFast.packedGroup 6 0x112c89048eba2ba3db4223913091cb09b4aa448db84e61b12451c49304e6228a3a7c54d1a7e1d3c46148d5a0922182468c33f1a31230e1a18b9690fb16041d5479384d60dc49d842e186ea0b822ffc2fd248d17062b28e648b7b124c2dcc3712b2507e67d081f921dd0ebe1bb91e4875b159449b43ab8ede1eb2170c2fd1f09090e1b98d0083df0e7c0f94017842a083c86d400f875a003c1d784790afe005c0bf41a1800607ca099c7930e79017e001807b042236f201bc3370b7900761f9840d1da5005e0d0800f802e00740078a0d048600dc0f7401d803a003c4f38487139e28345e381ee803b003c506887d03dd003e170800f0b72017c3408d3d120e1b6400e837112cd00760ab857f12a5003e2dc856500be005c34083ad075e122c34f895506e21d6c46188c5118e1fbc3e4879b05962fcc2bf847b0176003c4d582672b29003e34085b90aca122c02f80170d3e25541b8875b118a1f2445f87b70bfe0eb400783ab003a34f405888e50266503c2e09397059624c41ab87790a062fcc334822908560de40f083a08bff122c24789c08b83122c4f645b9802e26dc51545ab89720ada256c2111e750d3e4d3941c85c31a7c00b42538aca352202fc0170486017c00b89b70d020ebc1d585c10aca094c2a686d90b160c1c43087b702c6026c6814253802e26dc2e0856500be1a041d783ab11e2152c36c858b060e21848d5873d0c8e4eca02fc3af07564ecc00b82430c8e19ac02f8017136e1a0447a88f111aa15942a5834f0d3e1cf446d88af06e24f1202fc0170d8e19ac121858300be005c4db8a31128615941d683ab091e274c21485032819005e00b85ab04a6157c6948da884a7094c50682e1095a094c5068d9305c116ae1298a0d1b560b821d8d0470f9a17fa170c2e110fa0ec21e9c36307210ec600b868105c216ac35483b10afa1cbc69083d302fd0ec6506857d0e5e140c1d888db04d6061c2dc88f112fa25dc468864b02ae227447245b98ede283428189770c8e560425893e08b671dbc3de45ab84a6005c354857d11d604cc50d872f05c20f4c4ae8a0d11d61534281890f142e36921e9c15719f5094e00b82e11b52165469440178d0216e42d983ad075e1aac1188e23002e16ac12988ff0412246c50685710aae0f4c23d864704a2248401391c4923723ac4878a1f06e6153436c425384a623fe706801684a716cc2dc86ab1c4616ac4878a1f002e23fc1298251219123fe47583ad075e0eac82b847b08c615c43398a0d143627dc6cd45ab802e16cc2dc86ab1c4616ac1d683af11fe15c42ab83d308f6191c1298251004e47143968677123643242e0492180060eb41d58d971a0e37e470b807b0c0a00e42ec8c9a91ff005c2d985b90d56388c17085030d02283449088fe92ef554c2c6492189260ebc1d58e0d0b1a217c8d093dd1c1e246a48ac2710d8523fe1d783ab1c1a383c2e048a9a7e6218200bc2e1002e22a428a891513b623fa48ac9c91382123443e48ff9ab2121c24889e0915316ac2d985150c6916f60018226802f28346d580170b7216ac33a877f22e225dc5124021a7fa4fea00bc5b90b6622a42b88a0d0aee158429c85290d56388c170868111fe06141cf85b30b7a1c7450685030042005c6d5812b0b1a217c8d293eb133a49c448a48ff8a0623fc39685b90b5600842de837706ae4f8433c81fd067617f41d048ff8b6616f438e8d3d075a162442f91a5234223fc50f89f1124212248a448ffa72e4f7447f4921943e26fc4f889211406163c24484d722f522a62d985b90d561cb445491c50ab2388c0bf4cfb875e0eac1d884a926ea33ea47fc36711fd254e396895293fb0d34109816281530d3405449538aba47122e0c5c114611f960018337064a089a170ce2b1c460eb41d883af0afe11ec0b7878303de283417083ab13fa1f9421589c91b36254c13590d68fcb07bc50683ad076238ac1d7857f08f605bc3c189fd002e003c1d580870852077c0f381871c560ebc1d6857f08f605bc2d985b91c461aac0f78a0d05c21f943af876f1ca6364c256c1330959394e8b1913d214e21c48184e2b83de05fa711c3ad075e15fc068847a8fcb0eb41d783b11b5215f41bd8ce708f60e840b7831f0f060b943f24e0f8ce6528a706c5b90b560ebc1d5955708ca01fc2af8676920f34f42b286d90b160c1c1b9886111a24a244834dab892636aa6f4c1411f95375613980ee9b874b248d394309b57122c4f0496791b604cc4b34da98afa0eb400b83af003a4a4c23c4d9b8926123c4e44d93892623aa60cc493183135661d683ab1ab24ffc1f68d8b87f63b526acc3ad0756445c637913e9aab141c08a87c09aa71d3c1c74d4fa7862182694c1571a5126de4db8d4d87124c92690c1331449246e48d88d0936f15f434d8d21136d35262c38d41a3ea507248dc133123534f62a6854911c934c62be86ab08f934a639795088487157c1214d1985f20e3a689c7790cd24f82687c6692099334e1a98cd29a1b0d6c15d4cfb8aba132a657ccaf1c3933b68e5816099a709f417e82ba96bb0d14a594a7b84fa0bf41ba82e4934f47d42c64037806e145453d497186ce33d249bc48b0b1524b692c858483df15540f74243875e0eac9f641ef848607bc2b881a10d96166a121c57104864c522e0c13311e9090e0d08571075a0ebc23d85b90b66) (ReplayFast.packedGroup 6 0x38f473381bd08161afc49582f3164d116e276800300f6365c71c8211046e1acc22d44ed80061ae40738c7d18f2327411b821108b72bec49182f28763079c6e08dbd1b9a32046e4840b0d62272c61382f38c5e2d8a07bc0770e5a1cbc25f86cb01ed06f60018d7f0422399a0c6c6cd01ef0e7c3c04077837a03dc73180771c5a06340f38cad07ea391a0dec0f71cc606340de81dd1b5906f600780771c5a03dc73187330e6206f473786071bb213b40018d850bbe176c70983b11cd506f603b8e2d1e1e376207bc0771c5a000c6c285cd01ee395c1fb81bd1cea08be26884ba837b06341da8dad00ee38b40de8e6f01ee395c1fb80031b0a173411741bd80ee38b407b8e570e6214dc397853d037a36b482580771c5a03dc72b83f70a6e14f473a84f7104906f61fb80031b0a173403281bd1cea50e498b933a837b0fdc49840f780ee38b4446818d01ee0ed46d680031b0a173403b81bd1c5908be4808dd8837b1f743078e6f01e6391a07bc0771c5a03dc65683fb000636142e68cbf25c103de73a818d037a076c03b8e2d1b5a01a40018d851bb208bc07b8e132682338c83f90ea81ef01a40018d850b9a12d47398e3b0ec221e407b87cf0fbe34da117c0771c5a0fb422d8e12837b39d403b8e2d1aba06f46d6888d10e106f60ed818c80ef063403b8e57045e06f47319335096e357469b81e7026a32b20dec22f037a39d40018d850b9a17d41798d370fbe1f3c43c8e470c3e1b046ec485580da4d023efc0031b0a00d4398872d034603d414592d91ce50bce1178077096e395a117c22f195a391c0738dd8845f08bc709806d1c8e37640018d850d5e4d04671422f9c2608bc73183ff1c8d08be709822f195a1004723422f83ce063203bc0771c2606f473a818d045e398c179840503ce32b2179c00f037a39d403b822f1cc6182c399873105e613b64e585c285e7140c297853d0bba130a117c0031b0a384c2fa840324ae49ea03bc1bd045e18643058e6305e601dc2078cad08b701049424077837a08bc30c860b00ee0bce73a8dad0a0614dc19683330a7a357427d82ef270908be28181bd1cea000c6c285370a7a08bc73185cd05e650e443b881108b6357427d93011b5e36b222dc1bd045e0bcc03bc077195a000c6c28e751cc61734a1c88790f9e00ac0d1828b0286234c69b407780ee2002179c855045f003c0c687330e62177c2e189cb03ce391c2058cac837b093c2798d5d037a398c72b818d03ce04f465641bd849e395c3ef84f31aba06340de8cad03b636b403080031b0a173411782c3117906f62798d5d049e04f472b418d831a06f40d0418d9be206f4656818d028e395a0c6c2f3031a00cc73a418d801e37c44a982f3037a000c3998731064a0ccc2d582b9175a2e6c4c082c7059236b46ae860d28f6170c71685df03190bce179845b1c5a18640de8cad1be204ec0a38d5d28f6395a22dc00f05e606540de8df10006361439983370e620c94199845b1cc618342e185dd0bbe176ca798e73031a39ac6ec8227052e084457f445b800636142e681bd195a0fec6f8802b25c2051c0a088791cae34dc3e78fc3097239ca179c2c31be2000c6c281bd195a00ac196872f066636b417382e509e638b445687db0f9e3f0c0a38e731cae116c27681a324da173473141bd9be20cdc29b832d066614f46ec81bd00ce01ac03680691a2209546d68e2d1aba0b9411a82c5126e39d428084d716c106f66f881bd05e6254c4a181df0e620cb4397833305ce0b9430491ea8b57000c39883250e5a0ccc2d5495380063614398872d05160a5c6208e7292870bcc0de8003064a1cc43968333128616ae2d58c40928700cc73a8df100060c9419982b903be36b41638b9a85e737c40de82f308b7000c6c28297052a116c73942f39cc606f417992cd1c5a000c6c285cd128612d48c18e129287398c0de82f3259a38b4001832506660ae45d6888d87e6391a22dc4b91a6d0bce00181eb001e398c0de8325065a0e846ec873108b638b472382f30d820fcc5b98c271812098436b86d5165219942d042f3801e398c0018df11bb20c9419683a10e620ccc72386c107e6309c60486d70daa0714179888d0571116e7318e751bb237c419683330c3251ec6ae82e905920f4472386c126ee2ff20dec1bd1b5a077c0de8dad08b6395c42ace630fbf1024723445b9cae37c43ef819508b60f7c2e284f303be39d40018d851bb2398ca1c88790f9e4af467187e180764a1222dc7310a6e1cbc29e845b209613da22dce571c5a116c3f082d71cea20962688c208fc3395c6f887df827e357222dc00f032a1ccc39883f707d6398c709860d0bbe170a0dece571be206f46ae87df1c5a250c22d47df865a0ccc0dc82e5117a06e400185370a7a13ec83381ea837b06e40018df11bb20cb419981bd0fbe21543f084f31cea0b9c30182c703d6003c399873120ce182c267870d0db639cc2ee89990b851f866f88dd91cae06f43f088251c5a1ffc4a1c3f11c8d24de00187310e5e536ca6641bd837a38b430288ad1b96380c1618231115634420dec4f31cea180c0de8e031cde11dc68849318c1e1f72490c2f91b85246e24c850f0985243e92291a70595241e007822b044e023c90448ff86f6281a47ac32f06420ada211c00f08460012478c00b25d123ae47588f11ec611147aa48f18892)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a20cec7330e5a06362ed867483170bdc6a241838006060c6b38d81053234520c1d295052e0a6c68f40f78bb603da071c003031a359465e82151b9100ce02881df00ee00ac0c1818b066e0c9400183b5044a1ccc2a087310a5e1cb4199853d006649dc2d694f301c500ce03b81830056062c0198333065a0b9c27984be80670cdc2a08537065a1cb439780330efe1b2c12b88ab08fd00ce01980690a6e1cb4397853d250a002c00692eb025e05ec27b82f30f01062e1da80030a820c9429783330a7a263c2d586cd0572119c6d984cb007a19fa0c1c07700560ed42a08537065a14bc199853d03064ccc4c785ab0d9a119c6d984cb03be0b94019850100da4e4a0c1c02b065a0ccc0c1803303be0b920c1c18300ce021c01e80412a21060e29b853d09f641cc21740f78d9a19da071c00f1882130c2ef8db30b8618a433b84668143000c6c182951a650146015807700060c941998de7034207ac035805101420adc9a08d2d000635e46e28337064a1cb43978cd5044a083c0ce8b0b161a290c3e98145026e154c9538e4b1aa216641588b051cc215942c4886123561e7c2eb81c08143068400181eb00c701ac9c940518342000c0f5806b1af2379c14a93931a5900ae015805101ee01dc6e28dbd00c6102430e8dc080c737140018d8903da000c6b285cd0bf2188c43c80a11b6a010443b928b0ffe4bcc6dc402b80a201dc015861d1b82018c44c81db05a6553a031cdbd19e2076c06e8c808057014407b802b2b563712015c0f700a212fc0018d65031637346e285f30b9a038c0ca872d07be076c3928c8110f21f3c031802b034636d42f485e51ba2372436886391852271c460406380063594031872481e710740c140e39b8a36f420681db1901014607185410a6e32dc028880101c7014407b8077000603cc071824f036201ec0738c7883630a3c0d882b310f221dc3e7928b10d20004015868919190ace7948e391c2e1af42fb8724849f05dc399872d0bca19dc36484be81c7000c127889b056601ec63c80e319690ace1078ccd01ce31aa127c05f01ce0ec2079c05101ee01dc12780f305660ec60018c7904223272159c07701ee014412780f301ce017e02f8e3881e7093c1e78003051e03cc03d8e391922173401586bd056621a2079c28f02ee093c0798daf0c3201e422283b12429111636087e316890ec629b853d0c3a0b5416984fa851f0a3c71a418d80060ec40c68d7c876308441078cd885671f343e7881110f20acc31085f50c3d0ace02b8994849f05dc00187330e621cb42f286770cfa51c40f6417780060cdc1928225113600da028c0f700a238d47008177049e0a3e0738c98849f0cdc1928003044a08246bc85d90072076c6cf92870f9a093c42a8e1e849f0fa4823417781ee01447008e3500ee13b407b80511c02000c6bc85d90072093c03b87330e6214bc396853d0c3a05dc33e84431ba620743c881a305161c0426141778a5e14f4a114051849e01dc001805100f637e42ec81771c7a0ec4001807b02ee38f435b85f31bf210742038c9100da0a3c95e934119990a3e001807b0bb2420a0bbcdf9000601ec399872d0e5e1b240bb8c91080e0a3c104867b0fee3cac22182311c7e374c40a91f7102221e441082b2851f101c364800300f600e4399872d0e5e02dc43484430f9a1f3c1478675102221e411885e3104238fc159ce3b0c4105de1da8003066e1504192852f0e5a1112028c24f00ee000c19b8541064a14bc396805102ee0acc36483b5088b1194a2143b5a68201b427042b387fe0acc1da803b03b6021c6d380671e5a342a159d43d0be60ffc360852f0a7a0acc30e84c28567000c398872d0bc61c0415992531a290ed60018d7f0d5e33720bbc077049e01441ff85cb0d82000c0738c79014205da1d8c1bd245103ce00181ec80a31b040018d6b00a2083c66280f30762039c64443b19b1e000c6b585cd00760ec4ad0938b19ed0ec601d92f3083903ce07381db191101460018d6b0d820144644840d005621a43e7817680a30cdc1928003076208946b585cd0d8200ec0288e0903b6363c07992f31be9014619b83250006089436483b503b601421dac03b0e6614dc396872f0d560a3c308938b25c901466c780031ad6173419b832d0462095423b8df5083a01421d8c6c1076a32241d88337065a2c9c36481db1c12363c12b823715e90ed60018d6b081a00ac59388690d921f3c70488790be61c92127c0f700ee000c19b8325044e093c6b58e0504222ca470083b18c3a0f52127c0f7076214bc2a0846300060cdc19282270ba2116c2fa85f9049e18842228b210422360c1da8d608c43390c1da8d96849f0ffc20e83d5049e390a2e8c07700060cdc192822701ee35e471a8211088a2c84276c3fd0c3a392a22dc5d10a5e15042318003066e0c9411386bd08b60fb41ff840700f6017c648803910d21f343e88811110a13b42258ccd25ee33fc70181db1b2d13b602f935903b6207c7018d9688b71af42e8800308b601ec22288890c41116e35e85d1007208447c343b1800638e46be8e5b0d8217641ff83b10bea17e402d83b51b450ec691681bd814221e207bc1dd01ed06361098cb481ef01dc3998337065a1cbc07b818d0c1611dc36582550d55063630e8003066e0c94196872d0e5e079c0c68257044e0ec422d8ca11c9e) (ReplayFast.packedGroup 6 0x17c62b9877506f61d922e8c64729a117361a18ced1185172e081958e8b8f131c46984c28b8746942c745ab8af21d8a2d0c3670a6f0cfc2a98c3a8a3b1edc8d594f723861cea286c3d908f513b62b985590eca02843b342218d4a1a8403b421d843a088419d44e19f861b6c3e688a10e190b2616482c5213512fe80b82c7201512f684292e6801f023c021800e897709b49cd94008143183c8fc863b0141120608382f927360572232c63b0c2201da217c56d085d118e3da88af08b7327c665809b088b191c6ed442f86e646948d08cdb0eb602ec20ec6811bf50bee2b782fa87bf1c8c8fe871c801f003c78343d5801e34ba1dac00f14bd025e00780968763003c968432d801e29f208ec00f0239022600780888553003c1544325801e544a179c00f13b90b9e00790b285c7003ca7442d7801e53fa064c00f01910b4e007944e818b003c06242b3801e4f6a158c00f28750a3e00792f8849f003c653422f801e349a0e1c00f0b41070600793a8837f003c34941bd801e506a0d8c00f0cad068600794108307003c95a4177801e4a8a099c00f24dd03ce007851c8143003c92e4077801e170a011c00f0045017e01c8727088602dc9478209103a35c43c8933080b30104036841907ca14fc1e640338bea172430f40318a961594099402d80864b6a015c02b006600b430d82b0805b00cc30d802b000607cc03b802b006600b401884bf00d64d040018337064a01dc397873300be540436482270d02016401685030a5e1cb49d080e315ea2c845958b2d0a9e0dc49cb85991649018e0b790d280b301dc0158033005a016401581770065017e01580330c36000c0f98077005600cc016805900d64d040078337064a000c112806b032a1ccc398852f0a7a4e4c04381c90082170c26585e301c62ca202cc06b0062186c40080f2806300c403c861b00be06541ef80590bca000c297853d03e64e4c265405f832a0f7c2f1803100b31b444c74031866636bc274832d0c3251ec17483d10d3e263a016c02d00560acc0ca805f07be17a402c800306660c9415c8031175a060c025853d1b5e14dc33f84fa806300ac01682b3032a017c1ef85e900060ccc19282b9006201645d684f3032a0f7c2f480790306012c03180a11aae0a5c6a140a1827e04f40438c8480c7000c1478d6680bf0acc018805f0a7a150400185370a5e35b4031805901421c0c27b8c208143003c159803100be14f42a080030a6e14bc6b68063006601640ca87330e62360c30b85c30b8a12ea031c003099e13442698d8305ae34e202fc00f005600cc159802d00b2065400187330e620c9429b872f066614f42e6805f0bd213042e182b70be2185c31184f710f21f3c0318bb1174e068c0e6803517261c2c6994063801e00cc2e6802b056601643988733032a00b402f85e90b86130430b803100c608bc6ef82951a49018e0508dee80bf000c199832500560ae401985cd056600c4016805900be06c40c185f725c2012c43b928b097a018c33f8d4280c70a5c0a38d57037a329202fc00306660c9401582b900b22eb2018c02d00b200cc01580030a8214dc297853d1aea37942e6805f1c364b8443c87cf24fa34ac2608e5103823f0c0cf8031199e226c6e082111c99017e0018d75005600b402c82b3032a0c9419983df0bd20ae40e08bac805b01641598195006600ac0168dfd00c60f7c02f88791b823ca4718405f800635d401c85cd23ee1f3c0d1805f0381018e0018d750b9a018c70d405f8bc639349308e30805b01641598033005600b402f85cd034237746fa85f725c221e443b87cf251649f425e81471a46351c644803d037b01d404341a18b9a1cc429b872f0a7a06843c388792872412c71441a18b9a018e0de92e080bf000c2a085370a5e14f46b58d6d0bee000c42192f518f2018c68a402d80b20acc019800300be359446480031ad601e40ca83df0c4a21e48fb81a1004a00b40438c788343000c6b585c5268d017e02c80330056017c6ee81771b62378c36086af1982068423b80df19e506866f58e770be63e320bbc61b0341017e019805900560acc0ca83df00be05dc6d780770072133c2e2872d0e5e4d1c40c91f710a221e428686250b061ab43bf417780060cdc1928e0b1b6a178c1738211044e2ca202fc003064a0ccc375829705722eb202cc03307aa00ac01982b3037e1bac0018333064a0ae40ca805f1aea070402c83df0bca39346e0817704222c2202cc61b00b1017e1fb84091c2e10240df86eb00060ccc19282b9032a0f7c2f2805f00f6093c0bb8b08837f06540df8de5038637b420183df0bd237720dfc19505a60fdc2048403037e0bcc71f82e305cf17a42f18e04837f10241fb819505ce003c3998731037e389c71285e925450bce16983f7000617cc17981bf1c4e35bc2608d250b8e48cc93e42f385a610240ca82e787be38fc2f483d485a739441ea81950c3617a41ef8058856700cc30d802b0563000c0f5428f827e34e2127c1c10812093a0e0cde5052e39420d8ce27052e377a028c05103622c043258b06836319443268bb680a32eec585864f17a100ce028802b00ee1ccc3988033036207044c7424f9bc60a5c71f41c1801e4f9c24041b18e5a1cc401581c1188214bc29e9405001e000c39987310361070600780030e661cc4192833329e606c69f385c30c1a)) (q (ReplayFast.packedGroup 6 0x1fde2b987f690a31dc465d48438ae64fa23fbc7711a111f463e882f70fed20962b39270904354ac1c7480182ae200240fc42f10111e361bf8195033204943c6481d86ca0d8447d48198ade31da3ffd4f70f5f040c8d7429f853e1eba3b1c23d047242622cfc54d0c89093602f859f0ffe1d8c178824c902b028c0ae424d820624fc4cc8341049a202c3db84b902ba23b23b1c7630332064c40a835b0dfa0afa40aca2100be0bc42cf87ff127e2664126880b0f6e477c4764813805614fa400c72f070e475a3ffc0e313651d8e2cf805f01c60c122cfc0e31366017c17f893f04da2604006801f003602bc25c88ed021a041c78b405f81c626cc3b193e71026038c0ca81930ffe0bdc4e58633084e109420f8a130a5220048e09045212e42642cf85d90926123402f8fd29003064c8679055219a43040a28493091a17647ec805f9412278c02f92228fff4f9c40980e3032a003400a8193010e18cc212841f142614a485a90b720a242547fe90b88ec74f9c0068015273914a63b189af04e224a225fc529097d1f4649482f7124d12fe4b582f91315038e3e8830301c50b263ff82c9097e403a164c2cd059242523ffd0bd0592405a071c19301c60c743e88199056e040c15c86eb0ffe288406588ec8fff1f440c980e3063a066437e82b88fbf252c1ba8377129a0de400a801f0252044c17a839720451f7634081f9047208dc7cd47d1927e038c1bd837506ee0de41af8981144e24444cc895f0e56055413c8b570f860b2a358c4a526fd0e6e28a937281c71ac41cd893f001a006c05780e30c8e31fc47646b187361cb4510439b8736065c0cc83570fa10e6e1cd893e895b1d6c358858a87371f741ce839b0fbe12b23fbc99f0c9a265a256c1930fee12b47a587f78326085410990648fbf003400d80ae8fbb065c0cc87d18fa20cea1cdc02723ae1f743ef839b10251f7e1a984b903ce003400d80af0b7616b400a801f0326021c08683e70c66109433b8f571e6e3d3c2cf8f1a8fbb0e6c9f347d1801a005400d80af00091eae0cb819906aa06b4aa6833a8f2319cc1ae81ac8deb0de41ab91d6845b16ec2d6819703261bd433a822c80530d5400681970326006c01481ac8f0f065400a801f033204aca9e812e8ec709b413989388e7f202c22dc7b72356116a393c16502f91c561b2836712391a46006801b015e1ef437a4645869230ea294c2f505ee25b2260c5b5032a16fc0cc82e505d60e0438e44b991da028c49f43318caa0cc43b385290a6a47e4190864486630c7419491f90a5a1912127c7150b5506d60e2924681ab035474a86911d260384789419f814e02945294037806e0d4c198819f279d00de01b837703fa0d4c8eb91bb054e093c0da43d5860e22a21d8c54b155d093e1bb8353033e0a9c11182bd03fa4e0c2f1824f03860ace068919a8387096c0e18254849f0a9c0cf837706a60e8412782b30446525a159d547049f0a9c1bb803723760d4c8eb81fd049e06d68cf81b5008a0f52127c2a706ee07f41a98037033e519411182bd0bc612e405580ad0cbe0ec412782b3277e184a25cc19f054e088c15e85e30dd6191c25c809b06ee00dc8de81fd06a651941d086750b5e18ec1279505008e2614888809902f6165c3ba941709821cfc51f8a7f1566046455144c195de3004633811918a512e61bb835307421df404c42a783fa47220cfc1fd006e0d4c1bb819f054e52bc19d419f83fa067c199c1a7233d067e021803706ee51940fe824f06a6191c31d80272706067c23085e526061e1a0cfc4b903fa0ddc1a983330ce24c0c12a85db0b4a171401b8647004e46ec15591bd2706088c021946504120e841458985038e021c1f384c102f6165c3ba891b0e3e04a4045819f0e4e1f3c43c87630f561e447d180df21e51e46a1c8791225d1eae89580df1f551e4609f9439204d1d8e80890b5027e4312260c3330bb612e41bb898503fa19c49818255038e010c0438429006e191c01391bd28ca05fc9948d5e897307f41bb8353066619c42ed866f006e191c013804328ca093c1d086c90b322614371817f01261dfc2c084a886670ddc01b8647004e46ec1a991d700860f5201bc3530666000c15b8377066e1e441128f95057200dc2f181030dd60e8401587330e621cb439784b909820424127876302ee1dfc0bd87ab0fa2032c48b90c914591f4646690c911e51eae03b84650c0e10a23c8c3530666000c15b810305721bac39983370a821cc4396872f06ee0e843d5817b0efa3cac3e8810b098204249d9879101c6293c0658b4d15822cdc11987b5296d1eae1a9872d0e5e0ddc1d0877f06a60ccc00182b702160d4c1998003056e04241bb835307420cdc3e8817f0f561f4e12d8aa701891f461a983330006519a3d5c0030e661cc40bb86cb03d51e46016824f0f0f05dc12a476380060cdc01b82250d92093a3b0c011000e02c2392c57707b24b92387ccc702d51b062aa83bd23f6145429d84c48d7f1544052934e8d7b0d94133945523e51ae6247858c8d6f507c23e810f0d02521a357c7ab01dd1a4e28385888d1302843b246578e2a1c3c03b46258a0e3342311c56723e518861a293c9072118761a180a32906509a30bc55f29fa1cb40ab857f113a126c21c847f25ca185c23284ab0ea1185e21c847f25ca11949d945f987b21e0a2fbc36711a1) (q (ReplayFast.packedGroup 6 0x22723eec52b07b24c2482b88ab09f11c562ba817c83130624a0e458f8686202440591a50f6e163c09c81608e1f3f9c09a8ed0802f005c7a0426184c21c5229ac5350e1d0876001821c8fa30cfc49047af87fe31ba3d5c3272ae509ee17a827a8f23155440c439b8aaa0e6a198c76b06610bee28782fa8f1b0d5443a45ff86ea17fa3c3c555123519fe021867e8ecb157ca7e42b186520ac238fc72d293908be827822e8e3b0dfc44b42f38aee0bca38ac36328fd025e173809681130e0404446f58bb62cfa370c5db20bd0cde1b58b4282930d740a442d787020b5a158c3370561195e2bc86570ec91a462bc868986ae0dec1d54637893213b628885f887571dbc34483aa89770d9447242af9aa61622156c76d09d902be12680af055a005415743e7832e0664397837b06750abe1578963005209ac50c42af832e064c1aa8225013606b43238c8311ae00a413588e8855b02bc4d9826712bd0a9639686e0816f029464140af854a09344d98231032a00340cb8193075e02bc1aa87f30fca00ac11292bb07ce110c2308477032a064c15686371ac202dc6c742ad9ade02dc6fa42a5849a0e240c982a506ba343c25d42a58712017c0c342958a9e316211ec551269d07e63d580e282e31594a0440af86ee1eaa00ac0af0e5a09341ae801523ae1eaca2240158e2a09341ae85bb0b6a065400a801f0326006c0b882ad072e0e641bb83752a0e0abc3c886910d560924152812903f21f7411e9043026e3ffa0fcc3770fbe23e20c2c5650f2505c60c2838306fe05c40ba871d0e2a16ec2da86ab015e06542df87850e3e07e437a89af052a25620fcc195213a406487881f9059a253238ec24d06ba19a40d64715849a0d7440080af02fd1c3e29d846d09ed1bd6139826b129d1a4600a801b02ea034a294c04f0131061605781848983144c80444bd87b212f211ec195213e444c7d39023047a23e4089894c852b099c0fc40af852a26cc0578691055d0a5614a93ab049912e62b98766857f1234a4c9490852b0e240be80af0d220afc2ac872d02ae15d414a82f10726202c3db84b9067a13044768a8913c513066f98439244612942a244b9815e1a440cb8193044a093214ac157015e1a4415f872d032e066414a833b06fe21c485f42958d220afc1ae835b217e007c006810d032612e479d8f1d052a260225dc00d00360afc387852886bf19cc6ed40af8ef605f40ab85990b261db43bb872d015e0afc37a835f23ae0d6c260435f82fa16ec2da85bf06be0e0c1bf817502e21aac38f847f280e23b40528c5b137612ec4c594e51ee502be006801b015e1c3e3c880b08deb1dec0be89e302ae1db43bb872d0b7616d40cb81991bb61d1c19d838302ea1aac6fd44c191da26cc4c080a50686120225dc9af129e1a0c4dd42bf832e064c157852906ba0892157c19703260d5c11280e2855b055c39686f4854b06640c98359056d06263db88610c49017e0c4850f054a017c0c485ad001a007c2df87d114420a9426088ec854b06242d6800d003e16fc3e884ff11da062417882ad02ae1c0c0cb82bf055e1cbc1c38801054a21da15fc2f10e3a2882157c197032628b42a984bb128e0d646df87150c4e20749a742ad831216b4006801f0b7e1f444768189055e1c3c15f856f0712126427d8715055a223238ac36106ce1c5409289a28e1f0bc41a1838f1042202c37587b70ffd0abe15f818911da16b4006801f0b7e1c3c15787d08e1f0d941b38361122e28b43c6899e855f0bc42b78343071e202c3db849909f6043c1578125122e1c3c28c878702c2107637587ae855f15bc178849909f615541a1838f101246840cb8015003e04a40ab86bf13d21074444872f10020e1c2a282a5055e0f02444c55507121e0440c441d8fee28b40b7841d0ead20763239448857f28840c488ed0b5a003400f85bf0fa20bc41a181990326222438c82ad100220741c7882110161bac3db8c75057d22261788a270e3b1c74156c2ad10ef0abc8d747d18e0204348d747878686208451044c186b2222225fc081082506264768189144212fc260880110a2154c5098877127e0d644c082730e89130640082f913020d6449f8851231e284a25fc015003e04ac25f877110861e1c17882f7098226623c3c4bf068606640c987d1114223e41b188210f0e0e3a450c3430332064c1b2943110421e1e40586eb0f6e53dc0819371292912fe00f801502560e243c387d105e2130425f47d18aa60d0c48883651b8630ec4bc4787832e064c3e894f7193e040c04d88a10dd61e7c45c879b1152471c3c348a9803e0054095819505e251cc5ae89988fa3007c00a812b071206543df88b9199622a4178947311120d643e848a98f7e22e46658647032e064c8cf87869143064c15e88a105e21e1e3c38365121623dc13791b710ad1e1e2a98343071e202c8d587871b86242caad88f6914306640c99388911b20040be41b585fe06d22e5c55320b25544375880b0b960af2444c199032621a615c88df056d1e1e499885713e51c761b383430332064c2a98821279a17320c4c8ed068616d40c485bf0e3a21a45138367119628844fc85690f0e16844618627104220242e791a10eb6224c31c87070e0a4c1a3c3c19505e21e1c17548778aa612ea434c8ed144e21c44618809234221a2438c2f7133121a64fc8d731331) (ReplayFast.packedGroup 6 0x488448091fe8b9714542e546c1901649122e5c7271226172c47745cd997628a22e5c4550aea172c2aa859b0196279439a83890f9222c4a4887b7101649142e6877112d253044a445cd8f02256ca14893a81970ef406586eb27b2562c323888724e90a662a98298878b0f643c1939f283e127c25086cb1fc606f41e281a085330d9c30e8153068a1ca41d483a70ad221043da8809115e53dc64f838f248a1cec62c809b0532258432389411f16260a2e5c5cb08aa23bc2b4872907520e9c0a9855310821ed4a4894f7193e2794081809b2ad5172e4fd85cb0aa623ba2e5c75308aa0e2439a87910f0223bc27cc3670c3a168427c82f105ee25044c1899b034e52d446b85ca89f30d9c1a285cd083a208222ac4f90ae6115446e85150f3226e42a983510aaa166c3b889b10f9226a436083bd0f7e032c45c86eb0e7a191c9ec44558e4e233c22b87750ae61c9c1d183a70e8e154c0bd85150b36155c48280a529f61eec41d84550c961a6c486474780ee1c9c46644f98e8e13e2466c17b12311d1e0bd872712251b061a88553193e058404d81030d8113e64de8747137213e43c0839a8f930e8c1d3848d089913e627c89ad0ad2237439483a9074e054c46644f98e4e23f42ba851307b213e4450816f08f6539c22084290862010409944f98aea166c295905702de13e23a3c8f9137a23ec1cd88dd13621c9c47e81570e5a1f243da87bb234220ec48385190aa239944d489510872034498c874705bd241e0a9872b07460ea41d388410ad226b429f89a9091a029422747c98e4e23f428a87c9135210e41de931924ea24063a087470ce6132401682de8f93054c39587c9296e46e42b4810312de26b437e91ae91f71c9c47e85750eee223247cc77b0735233e0bd88ce91ef0e8c1d394910aa232a2471c3bd263202bc33692df05ad20de37e83c08e4f1c9c2ac851502ca238c9b947c987460ea41d38551014a21043da88372922113c24689b082d705541d483a70a4e1f2c0b547278e4e0e6a35bc6b7017605b49d387c90e062314a7c83d911db4d5ca70472794461c9c47688f38ada28a2476c72711da23ba360c6c1135123b6394851502aa0ea41d3855306a2210441987b5101222bc3e194f71c6e1cec93881030dd623b44798115026e50c48d789ac91e755540b58365137923b608188ed2aaa262466989a491db04e409a8137073e0e8c1d290fd21ea106476847278eea1c9a474c64726312366139832c870b47cc46c86a90709235e133896091a705541d483a70a4e1f2c3df816d01b2058a466c5530a4e21043df846329f626a2226c64b08991ade1ec86b6919715ac460884f0f96090a461c381055923061d483a5022a1362450c57b277121c61a992a48e3f06ac31781f28e3b182c23e469983fa0c7c141822723aa01140114691814a47cc060826b23991a2613e8d0c8caf0f9c8fa91b8875b153c1d646179c6e534c34c45bf874e0ea441945bb867e041ca3c815c8b6b14cc0d0847f210a1174352862c8197156c065879f020622dca6790708b5b0bd417b8ba28a5f01cc83344ad8ab21d4200bd533002d11962ae82e6884b0dd46bb93eb038a0cbc3818d9504ad107e0fc920e87cf15241d6400d86f60d5c2af800c876b152ca2085888757051474d4327864e476219cc80f107a20248d083670aca152c2568870865b192c46043258ae24d420ddc4932815017611a805d0375068e14d92a90345003600683aa85e7003434442e7801a1a42171c00d0cad003e006800e85bf003430b42d7801a1192110c00d0441028600680a0855b003415642d3801a241a154c00d07690a3e0068b62812f003404b424d801a400a117c00d06590476006811c81130034044422d801a1c720fcc00d055107060068324837f003417941bd801a0b9a0d8c00d05c506b600682d68193003406441a1801a0b4a062c00d01890666006828e832f003438f4195801a08ba0c9c00d038105ce00681be826700340de40f3801a06c2071c00d034102be006813280ef00340794061801a01da011c00d0045017e030935a80530b7c3a6401f8c8e51da00dc139028a403a00ac13902863aa2006c00d049a06540cb8199032600541aa81ad0c8e009c1f3801b07320e7c15281eb0d9a1dfa00dc00d002a09341aa80af1bb207e41cb9480802b061c006c015049a003401488a0801b09342d68195001a007c2df819301c6006c0f4805f0e0204344508355072e06b411681f90a5e0ce202fc1950326006c0f4805f083d006e02f81730036107e18189b2803716b42df870101c605cc126800d003e006c058805f021a155c4d98355072e06b40fc833988c20ce20b9c5b50b5a06540c981eb0c6a109c212841f02e5038e07188a082e705cc2d685bf0e02003400f958882e716d42d68193049a16ec0cb85bf233e19d402f89b302f600dc0b988c2815f093410480ae91934cf465d40e3832e064c9b780e28a7349c48d3919086570cac29c8766918716ec2da8d3125c900869fd802122d6101c77d48c18a9e188245ec565111122a62b388889143017c4d94897a322044ca2c4531a462327a297c52f0a62475a446c5550a2a166a444c493276d21de087953e8973192c2a783670c410e161c284b890e3152c31044fb8932143c27d481d87060a9240cc1ab209920061a2818a8fff14fc6d747df8936)))) (q (q (ReplayFast.packedGroup 6 0x268438c82e082d702840b58729144505ae05088ef02a60e9c1d482990a9a159c41a88b702da05ac375879f144505b614c85670142040c4598a2282d723bc14c854d0ace0e9c1d481530a4e1f2c050816b06860d241a889b9130e334c93889a082d7140c26488ef02a60e9c1d482990a9a159c41a88b7014205ac3238ccb02da27ac1de934913a2126428289fe82db23bc0a983a707520a642a685670a4e1efc544416b91de0a642a68567074e0ea40a985270f7e058c04d8503078220d445b80a1249205ac6658a8913d505ae47782990a9a159c1d383a902a6149c3df81630b7e21842c580a1089227ac0b689a902d60dac4c88cd3283a25d20b5c8ef053215342b383a70752054c29387bf02c204e40b5416d91de054c1d383a9053215342b385bf10c2149c3cd87cb02d9059605082990ace075c477854d02a60ea41d38a2f0e520d444598527106a16fc20881030f7e22dc430850302c61e7c39e858b013652e43758647278e27ba050c2990ace075c477854d014210442c48317061e217c43087c1234a1edc0b0810302ca38dc93881371312269418686fd19a626f20b2c1650ad6157417388ca814315ac24c855d0a061a3c41485790c82508c171874d0de602842d5824f032d028605082d709ed0b8e2bc831d06461d9ca1082e28c8315e424c855d0e5a1d248fc86f9063a0c8c17186410ecd20a60eb8a288d1f20cc0eb89b50ede28a22b5c68f0ad60a62347c9fb11de0a642a68411062e35521d1c55d07461dbc3478e11096a395215bc5031051075e14c856511de15341d483a728322184395815320a6140c45f86250a1627ec4e6882711e60a64477854d07520e9c39581530aca414c46e87bf1c6e260c1a9941910c218944fd830706e60db40b089131336040c0a18139028a049417e827d14f63aac0eb82b691e726d414c856511de15341d483a728321cac0a9905311ba1efc405834306ce0e3c0a2919291db0a642b185651401239e35082e2845f0d5c11748e18aba02bc3a448dd91de0a642a6815307520e9c39585650a4d235e24c8d9c916723bc0a983a9074e22ca347c3570ede1d3213fc27f0239065e397876706560c740cb85450c7a47e2198c68f0661113698784990b02113422e48d3878e0f2411083a5241d233e1b18cb8919705a40c0484fa342209a425c16f08f9211e2b48be4906705a4798482b8af604cc0bc400f89321c9421c9203001e49d2414d40720d9209e1ec875b0eb21a0438188ec8f4f141c484416d8ace152c1a283650b160e4406f816c8ad7141c4fd45258932136226ed1550a01136628892e688ab14fc4f2444d88ee1402208c3a9074e05542b39052862b05a40c3430d87520e9c2c4831510be0c3c1868840874b0e9444e431587520e9c1578315062e414a1d2c49d03410bce2ae82f2870b15f400643698afa0bca14cca0b02d305a414c429f8eda04c20b4c7a7089a11541d483a5053e28044ea817b123e15ac08a850909b2212c427882d0f9610440b4929f090e124405d896913de28742b894dc853f01dc226845502f60a7c4848903119e246428485532a1e243424888cd0822241422d8828853f17c4381877500ee113422a83a906d227fc14f81150a4a0dbc098896486d31dd422b844d08aa0e144e188e70aa60204a8786a913ea255c24880c104d60da44668cfd29ae264c4ec8935013606b43388dda870b17c438187750ad61ca40aa83a9074a0e9c08a84dd108e213c41987cb0aa60e123d3c299089a11544e689fb1056232c0bd89128f331dec3de444d8a1e1132227c3e3010d0da61b481130182235a226c44d05330a644da444d889a1e9c3c8444d91a61e64477844d0aa20e8c1d483a7014a113c41f883b0f7e2a24413817b122615b451180771451234e3cc856f08aa123446e8551090e271c3be950f0b3605ec2ac8487120627444ea8c310ada0dcc1a888d291bb121c47048cd87460e9c63647998f3237cc4f248b3a9ee154c45947a78efa28523ccc7751452279439587750ef60ea41d3817b11de288c3cc815311ed1e6647989128f2b538c31a441da3561edca7b841d0f3d1d1e3bb885c89f715bc27d45cd885e118a27cc6fd02350a7e4ff850913a10a663d389e50f2a13e42818455139a0a6451193ab0eee524c4a0833d06b623bc051898305f2041c040829f02a10a663cc89fb0e8e1e5446688ef05321732466c59909f11e6628784f88e8f13e428784f90a0627ec3a3891289f31e543d384ff0aea27943fb8d0911de28a43bb8a230532154c27c89fa8f2b0e240be87a713ca285446e87990f2a124446648f788c6154c42048cd88aa020441583a3074a23323ccc4550872155c0ab857100561514139850308aa12944e692230922026c3cc48dd88aa00ac188482f8872155c0ab85711abe03446fd92e50d4e18b4278802b0a891ece3d9882e91af4eec07748cd9dde44f497d912091830f343c3482b8a1227ea393c3630e4d10461d183a5010210423e4c5e90e911e6604087988f4f11544e6848711ee23ba3ccc3a3074a03c4208882b0f4d1e5622a89cc8e8f15ac4608795259111361d183a708991c9e1a182f925da38da38ac27318b5115622a88ee8b970f0ca0b445588aa0e2428a85cb0aaa1c5451187270eee279450a848d11ed1c5638a859a8e4f14542aa845507120ef40be85750b36) (q (ReplayFast.packedGroup 6 0xbdc11e424f95262a8425c8aa481d30ed404e88ef07ba11145bf84ff0872099c1b192450b6a202440687ed0f52292407492752632026c323826081d329240fb857502ae155c0158a8b0fbe020407480bb1bf64b9412781bc81d315d40ab824501d21a0404d8dfb0a4e488a222c3dd11de0ed404e878f16fe16d42228a3b149219344664445a48a20243f691a5087215c413388cb16722b9c0fb80c123e6091428c86810c422634222478f87ba1e3c5be8af7231e29723c7c3dd076a23bc04e878f0b6a0d8c1a28a4915422a94aad88038a3209a23c7c5b514922a843268a4904c2026c40143dd91de0ed404e878f07b9194e32987a7910a214a3c7c389106a05f21eec09d11de0ed41a2878f16fa09cc1ee88cb0722202c22d8a5c87bb297422d880b07ba1e9a3c7c3b511de027455185b58e7e49121eec157087215c42ab872f1006151405680ab093a0e942da83dd00450286050878e90a7028442945a38142168a477c8e9076923b654988b1149123a65518c37119e2dfa46ec2f717e123361a280c120c1232e1b28363159122e604d8dda876b0ed460748298d3e37cc192856188361b52095d32d02550ed62b0809d076a2a8ca878828916f129444e482982f620a21dac09d0ac22a8c1da817b03ae20a2440cabb085e2cf2414c4630faf2ba42178c54876b0274551856102f620a41da845b08c61e941cd8880876b02742b08aa302f620a41cd809d08ae1a8435285f10ac22a8c0bd88290ae2155c574872f08721f5c0d68d3b078e0ed23ebd36d025a09347228d5b02261f5c2488bee90531dd422d84630f4a20a4440cae9085e2e046288c2304d603043dfc08129a9158661b8881013a2a8c2b094fb0f7e22e43be869f27821b4a44fc78d03ba0eba2b0cc370efa53ec3da91a502f6543c6648ae9113e1584459c35516ed15862b08bf517020dac934489f95ee0b2c59e4881954630dc1498c4e90d331441498c3890b300ac8aa48418c9612341358f890d860c2c18391b28fa70e0c0ab866b06b207f48278f8b27061f94056817328ca1f4a41ac4390aae15d40ab866b1ef647fc98c80ad078e00ac1d287df037a37ea3fec0810ff920ce04095269053145406548038aea055c397889d093a10e49119275079216d2075ccdb201a03aa3e5d1cd19b51f160728f148f570e043b8949487bb0f7497247a7a48a55445c046f986c62e0234ec26d16e1027604e81868a4f0f241d2409d989a05fc629809d0a4e50a434e92171546313c8c78293165d149e04e8c5302fe1be41bc81570efe149c1aa81fd0f1a03446af87f3062a0cec6888dd903b6036c65645278a4e2cea37cc09d18a605fca3e94c115461a6659d8cc9186d0276629809d2a1e1be455187ab189e0a4c5e18c370d320d3a37cd50f15461eac37c8c4f052630dc34c858d10c21e9c8d593c08f57124c245848f186a125c60f47a790c21edc8d58c9f29ee1e7c04d81030ecf1bac8c546f99676463c6274531877a145c1e043dfa7060f7a04ecc53013a31542a585650a62124c2459265154230d42c482e710c114c62a58c4f0b722dfa04ec09d18a9125e2ad83bd24420ed644f91fe813b159404e848b091e125c5518c370a9619ac29887b710c2162414c83b48d33140c0659440892f2a8c61b8565092e518463f940d0dd6191c28193d92881125e1a8942d164610e44748030813b1a645bf82090a9615942c5886123561edc42f91a10d5a1ca41b886d90eb21a14551815329f6327ca7b879f1996027408285cf0db6194c4408803092e210234cc54b0aca162c43091ab0f6e2a8ca0594fb193e332c5e68b2e8d1f124c2458c348cd315942c588610f6e1a3c2dc86688d1f2f04a0e8aa08cd32974a0e8b548a4f149c2b28aa5231e3142320c0f1047203aa2dfc26d263516ae8ed88608ad7124c9324561859652ec5b045279112313a282cae902262fc222ac1930d3110461ae82ac87531f1493843a78dfa0d6c42c81a105bd0e8e1ac81a704fa21a2134c36704d2467473243398706481a18bc80b16b90c3e16c80fb061d0c5607d87f30f560c3e03a812e861b19a42bf872d02ae046c21c924f29450b9e3db91ab193e2f3466542e38aba052214cc5030195093e90c84831a75075e3ba813082db09f417f8a6e82d70ce4aa841699a9e36620b2c3432965028618a81d7053223bc0b28a2302d2140c05085070a1628044ea849902d627bc50288df240505ae0b2816d14450286050891302ae05a428188ef02ca288c1a88729053215340a983a9074e05b41278527106a16fc45987bf116e21840818c9f0f3e1cf42c5809b0dd6191c9e3816a849f05a4281816514460a6447785630a16093c4ec80cb138505a614c88ef0a9a0ea41d3816514461ca40a990530142075c0b4891f11da055c0b689ef0a7e00ac0cbc511019505a60b28a23032e05a40bf4197853223bc2a683a9074e1ca40a990530ac60d440b6957b05c627644fa855b032e163443087b72356327c39e809b2a2d0b8e0b68157049f1cbc22a419789260a620b6c8ef0532153424588cc82cb23bc14c854d02a60ea41d3816510520e8c179856120a505ae14c957b0926277a0b2c1d714521574050829905e60b9c2c087a6814323bc14c854d0ace02840b2816b08221624394831710be21843e091a50f6e043c41989b9022a38dc93889ff130e) (ReplayFast.packedGroup 6 0x317c19d45418a825384015444f8bf2113c3c1489f893e317c9bd8060912f09e40838aa890e3103c2018ed4907f1a3c064481d8a5648e23c4c3d9009e1e2437c4185892606121e9c26707a51fae2f086348fbf07f440e4749a1c23e8406e8eca8e8f30340528a86808b011495d4727983a2a448dc8bae8df30f642bb83c50266031c93546af80824222351c46d09bd06860d0843c8d1f0564aa5443d887a02ac0114669826e443a2ead16922ce3fd489185d50db6068a2d6c6690b5a2f722f5c4930bd519c61398267171519a62d682f91735199e17b8c008cbf19c432f8060887b10f401145ef8bde037c06b8f688bdf4c74870459b8d5e16322bacff7207604dc886456ba7fe1ebc6c591168ac304f4880451f8a7e2f7c015443d830610f2171c1fd0449088e8cd80fb05c603a43de885d04450c2e181948085c703a417180fb842e03a43bd80fb1899097e38194be81f7085c074876f0ef203ec5518b3b0a3e502c2b28c5481f7085c1cf80fb006e0e64074876f0ef60d5c0bf8c69189a07f4396833b04be13fc2f7921117ed097e1118e8d0235088e5518c55107e166c61b40fb842e03a43bd817f044608b410b80e90ef61de43b780fb042e03a43bd822318d20e7c1cc83570e5a09f443881ff28da1582111c21701d21dec626821701d21dbc3bc8aa3044613e412f889709260c2a12fcaa30a9a31545bf825f0ad653d2185c54d0ccd097e3348c54844703a410b87790ede1dec11180fb989a097c07d830b0aea166c1f38c548b3721843db91b91785088e07482170b360e7c1ab868f0b7e088caa3468f842e03a43bd876102fe0e640218109025e06c22dfc8f5277a0af22cdc7790ede1dec2cd8c4d0b7e097c07d830b0aea1a3c62a8b7f0cae09ac5e0468f8e423d24333c89716fe16e462a45bf977e097c07d830b014a15d22cdc39f0ac115d661a8c390b722dd22b0c1a7239208a43a094328a4f0724117451f8926313a240cf6321ae0ed606b8fb684bf0ed43478c4a842f03a40c38559042e4eac3bb825f0cce1d246828571274207041c6d52f23fd097e0be81870ae203a42ac82170eee166c9d5825f0b7e4f4c068869f08fa1b5420d8dae84bf061c10b80e90ae215643bb859b0a3e4eac37886a30e4e12041c691f9063a0c8429380d10d3e158412f45278de212042ba86f90a4e364455144818fd62ecc2408a92871b03a40c382170eee4eac28f86a30e4e191c1cd85750de20e34068869f08fa36bc9e9456181a21a7c2b0847c871b1fac37c8527071a36444058a5d0fce4fc2393c187042e1d1c074425fa522097a351c5710eee4eac3788c0b16362a146ff87bb0f521ff44468c068a4f2cbc5248b0315ee1544393451f81d2085c555817c842f085c627424f85f2041ca53421782fa093c21c81870ae203a42ac86a3181e03a40c3824f11ba085c1b382731196227c40587b715462cec5bf83431006500210bc8cb02ae10e42b8872d154a2cf43ef82170a4e20bc0fc866d2631085e051834302a609cc37c8b810c3a55c4130851f1016191c3db954702ba085c5e248cb887215c42ac872d02ae232a46ec5590eda0aa2419c09b1065234e1ed95288d47149c068882f0d4e1a8c972851511c5233621c872d1197046c339927e849f313c61b80e9030e303c465824f06ce1c545514445816a3da2127c24f02623152127c2730e5a1db4552834329221c543dd87b7062611143f4880b0432055c1c98b3d05f2093a465c8e9181d062e060818a838310e436f81c0913f552459d483f87ce30da10bc7e7067e0d8c0fb821716ad1fae1a1833f14d909561a084930a92029c327889f1b32148c229883f0f361fac12a489f8682218443587e70f36095610c83132ae10866053864f043103ee2a68549152501d607d812f00ea095232ec66f0cba0182442c37d27ad16fe2df8884912f31449d18bee8f4f173c3d3488595ee099c58d43ada9f647d41d648818692058a434c64729091be61b386f88f4f1e9c9ac484d8e5e16043ef88d2906b1dcc9f247d78a96162c42688668f3b123ca05430b95420c2c552478faa1a53ea378c6f1014e029452446f1965e028c54943dd8ace1e7431143b589265292185ca9f0b7a297211ec69f113e1b520c5c365112d03a60748c5282db1e8c3d291a30f6e0c2c54440e9813a0ed4074823d0de21e3c1ee816d04da1114aa487d7101105b61a28b3d031605b4440880887bb0d142b98843106a09b41ee880b0f6e477c51d8aa106ca556c3548519241e02ec8d4483590860d1455d8b3906ca09cc1c8880b08b629223c7c09d0de208f407483b5242e2cec3c78809101646843db91df28fa2a941b38aa12ab6328c293478f84da554462a416d86ce5544468826d160605b455d46f1876a08f4378418b9626062c55d46f18d3223b21eec3dd072115d617c8bc2847b0ed40748389047a358c0be423d876a0e240be86f1013a03a411e857502ae155c21c882f01a2357c972951b01fa151439881f90ce20efe1df91fe8de30ed41c4817d013a03a4293823c8b6b173c37892a70b45149e0688dfa89ff1cc492544b98e621f7a11ec3b5047a13fa222c36706ca2baa1eec36515d108f607481fd241603a411e83b4849f23748de8bc2847b50a4068838303fa08f4127886906ce316c61b423d84e6095461a8c5115420714052836717de))) (q (ReplayFast.packedGroup 6 0x11561d4801902de17ac226ca1126060b6a1cbc62f00c1094e31d86070d8e1aaa091c3a900324c9409181ab86aa2ddc25f41238752048c033932506aa006423b820921a6021c1bc81a900820e840f3950b035601ea0f1cab117aa094c63341aba25a45ac8d6914882474c941aa80190b0652041d4932506aa006423b81ab0246181c0f18631089a115431986aa83570ea4992835500322ddc0d581e3072e1b1c11493031156542c16d43978356181c99283a906aa00645bb8c190c6a09d498188ab05b73fdc81d81351df506ae1d4932506aa00645bb889905b611dc2bb81ed0356113425886d7037a0e5c455821d0dca4cda258d31f096112fe4558636896311dc2bb88bb11564cda22ac20128a511361bd88e687530ea400c83c50ec215dc371803b08821434043443d86ea13fa1e2cb990e92039c06f8e9687530064172c5ef12261f147d042dd8ace0ea20f7c2972b21073e0e781ef08460cea022c1fd06aa011216dc027125e0a1632390068033160c00c817e83df0a140e88454812f073c3f9401980324c941cf80370b0631a416d857706ee07f41aa94c101a221bc3bf853d0e5a0b7426c80191abe047c4379325073e00dc1bb81fd0b0631a416d94c10efe0a9414485a90aee03441aa872d05ba0ce493b82e5121606a404b81ee85cb14d414e42db803207f42c180f902fd0a76396855d1f0109d62ed956e844b15e45c141238a2210c206dcfa52172036c76740978352439a041caf107ba2e4200cc58302fe00640419325073255b42bd816f044a09d40918067010e06a401d82290cca025a13ac225003205bc2bd808300ce55b40918087035200ec11486cd1212533414e4225803205bc99285830106019c1cc956d06aa09d4112808705b608960d4803b044a08a4197946305ca1dfc0e6866f126509d604193252ada00642bd816f04ea02141cc82db83621284288844e84eb019c04381a9007608a437a8275258a0a761e8933684eb23b448483e123c64cda080c5110c6651d2041c58302fe160c992956d0032020c0b78101024714441e241018b0631a4015853f003205bc992857b2ada160c041871f0732040404bc1230e261c6c04b4123a66e0ba41f0892282030064992956d0b06020c49b92bb0ef2517c3b9950b005605bc2bd871f0d5a31a41cc83550712082406685290362048c63981f1123e186c36686290202040c10d886110ca1edc41682db01020a7477a8ec704ea3af216dc72729ee2a3a14ec50b097d086e2c6858b0a161594617412398d21264477933709ba0f8425886e9012d020e041817f18d212640b784ed1025020e0bf849902de13b40b7857b18d20e641aa802b0106086c14e892b02450a760158719098a1dfa10dc16f07320d540f781f1035206ac0e692bb126613fc11582db0cba048e226877e8107150c99b8c7303e218243f54019a64a160c10d8123053a020c042843d003220aa14ec8fd024506fe24c94370a3e021a091c1231a2e466a091d3250b0623ec2c193252ada086c0df81230a2201a42759285268206a411486c908f9048e09180850df205fa091c3990246021c008882a824712640d4803b02fe08a43668122837f086c2c1829d037e15dc634855d0e5a12642a285110932140421f81a90076010401e891d045106fe992956d037e086a14ec21b264a55b42c1829c8a3f01a403693b8853b0d541cc877f0af20a740df85110a010a7601d829c8a034a14043806d0a010a7600381a9114a08a47f088f8837f12640df803b089e01a414e8086837f0e64143806d07c20f6449081be84374c942c1821b124e24bc28f421b8b06227c10d44c58aba1c4c38d865d0fd61d4416d8201015d086eab6821b0a2213143198904898b144414ec3d9050d086e992858311f64c9406a956d126a24dc95c871f079a160c06a871f005614a410d905710fe0f4448f421b8cfe1de424c839906aa131426584eb053a539c19d821b03dd24de00381a903de54540f44935a64a0e64ab685830a8614046348543093224d43bf855d0aee11f448f94212a0124d62bc935d03e2538c3f54933865e080417489318e2601822dfc1a70b7d150e1e88542924f02b4493492992521edc393492b85d60ba430681d9065e0a1432e822692531edc64f8a8e8a0315dc23e908526421402493c0ab1055248e142809692370f6482b489f9a2e05fa080c2290456069c0d5832f0306227c08048ed835224248da82288a872b143f542878aee11f423d9357087e246a0dfc3e307c20f44476857708fe11042a186f50c6a06fc0f58909043a0a1c01148ed87c623b2490c921268223b2490c6f50c7619d43b786aa91db23b411447eb83e21fac0f4491f83e207a42f09276923b48fc265461383da184c90a491b8c1e4aca48cc4051c0d01168f78045044d245e7778f6301c2435a489c5ef1f792446398865f0fc9243632f9318921715ec0688d5f105613ac9354909835207aa1d5d23723da051c1d549078b4a4b8a482c1f10aee0f6424c93b91d724b9a481cec9027e3aa2480c16f02fd23f6015953891f705fc1cc8b86905705fc1cc882a91f34d9c11448f78c7a41b2479c1a728664722477c17f02de36fa474c7612681048e2bd8179024623a40f881eb11db06a404348e98af63ae478884f691c73f7485d81372029232ea1086aa8bf313fc32f453d8a7a) (q (ReplayFast.packedGroup 6 0x37fc29187bb1076114c3278c62886b029c2a4856507ce502c430886510721ea43cb8591155908de11b81710b06061c00c8b4b003202d4041919b0a920f9c43087b710722d1452780a5151214b42298307086a1b6434085268a5b191c1f388650f5221843db8549014a2a24a5b83070db21a0435980ed01e202ec0a0906d0a5a1c449f0452781a241b2232c0a708ca2abc1388f44846f00642f785650b9505c624582370032466c041854902e2055c2ae82b30a4e4f4a11bd19b010600642a485ef0aca067c984821b10c21edc8d58237051a219c55a45ef8a92162c43087b7046e1f5c6ff8ab0846f08dc7ba45eba9f62d222e8d19b10de020a212c301084905c660b817127dd172e2f78c668b8f0c0c43a45c38d3e4e3a2c8c64f04e2114c07686c3086a02ec340906c8a4f1de4293458f838a3cd467541cf8006073a2bcc3430af2163ca1887b5027e170a2bcd1930686163c0a294308a8737fc5a245119c6e37fc58544f79c6e37fc58444dd9c6e37fc58644c58af220d2244c2fd006d12162b2892d0ea91196327938c851b327c6ff8b4c8107020c5bc8083051a11562a68a988557124c2c886ba851b0a342bb801901064c941558c49166a11541798c4688ab310c1d4d18f15310aae62185eb0b710a3699280830032543c6248371166a2a642b2940d2802140c3a4884f0f6908d65a98e3714b5020e245808282d3538456e4083810605a411a80a7171e15242a1423582d2006457e4169810605a411a93e318c202a4558423580322d245278293168905a60b49325046a543c5c8423582d2006404185490aca162c43091ab045f2e3c4338afc82d3006404193250b0615dca878455045e08d4155805507b218dc24c8169024a02d40cf8f6912021f741cf94e707520a342e342ab8a9215941b883e710be21848d087b7104e0aac1e1c50b165108d6992950f01060f0a117c455264a543c2a4823507ba12641178af125ce0dc4262423588aa4c94a878019010615242c6885f10c221948d091ab0f520f7411a856506e2209c55f93e304c6029c3fe8ade88ab4c94a8780830a060f0e2c688610f6e00642a483c31eea50049f18ab48787163443087b70a9208dc155d40105134f8c55842398f6e53ec5274237949e0eb45a4423595e6219c561422f8a162b7208fc2350ec63e7411b8f988107122c041828908aa119402a8371264a08e43bc83570aba47e432a822f0e9a1bcc3fc953b0e5a15242c1811f19dd0a26245932504721de42328019016a0a240cf8f688513160c99282390ef20d5c2ae874d0de647e4330865500c254ec15580190e5a1524a7a811f8e0615dc1f0933702fe055c1bc811f024a3e04144844124e50aae2c6886110724c9411c877906ae152400c8789016a33842ae829d0ba247e211cc08308ca1cb42a482390a06157424c83c308aa01541b88cef0aee0aac38184f702ae00640df9155016a03521e1c4850912309a155c0550a0615942c5885f11ae11542dc850b15b508e60418c190b1a21943d4801908ca08e41558c2b171a2d1c040874b288d0aae11c808318320064232819f016a0aac3a58f408473020c60c872d0aba12641e185650aee00642a48583016a1dcc497837129ea489c9cb87031e8208e4789890109b90f0e0418c19003215242dc82ab816a1e247a0827115f905a6a4787828107122c04193250ef239140b485030aba126431b82b30ca208ba0b4c083264a1de43e240838bd60f6404185490aca162c42f83c300320aac0b443c3a34246942bb94032aaa361c29d88768557006499285110555020e245801908ca152499288130a06020c155c49925ce18dc2ae83570e5a055c1bc811f024a0a741598441040e04cc19d83c30b963e0c15584c290270064232819f016a14447b141698a9215942c588610f6e204c2dc8ab702d228ca409cabd1bfe28f23e2c51122c91e2605280a714811dce530940d15f51d2e131826b168d172e2ae85ca846b437485582351f75119623293248e93142c60d4727826e235238fc439121908661388218801f144400745bb85f216ea2c7c54d0b1d0b5e98f82d68e330d2444b423d8efa08f2389c15710990b6616c8e8684470064111441988324bea37dc1fd19d506d61be81b48deb0d0c41042a98aba0aa2063d48b018e183c25e46e9868a0d0c54d46e58a9a0d0c15742b78ace22fc3e188611b0e4f74aaa8cdb0b121c0c340810f01760ada328d2e70d2e1c6c455948a8bdf2acc5a58cc91891150e3eb88670ca2148c45a453d9f7a42bc11a90e08a6b0bdc58a451f86b61bec3a5450d96962cd41f3886b0f36464458a450191622c3216bd2d305ad07ae0f5932703e1073e0fe81ce850b009c14294ae8753126402787890df20f6436583a8898b1c0c677444d8c1613da1d4d283286d0ace3998a4a818f0f6497f80c683570ee46c68226818f0f642bb948b123642144654019818e0acc99280c70fe600643c681db078903767cf80dd1d91031e1d49325003206ac47e80c68753031c39288fc8247312463394fb1565031e2c1817f018e0064992835506f20e8409194bd0032031c091938f00320ea40b7950b089912fe5eb834f156511562858b72818f0064992835506f20e841d4816f018e115437180190246079c0ed81e10bd612c6870917520763da48b590af00f64af42f98237287d) (ReplayFast.packedGroup 6 0x5ae1b3816b18b21acc9cb42d1a8be007c1688238861304645f441e39ae6045c0f14307986e03e4435879b0bee2ee2168c4f715c90a2600f8c4884ab007c22a801f153208dc00f828905a20d0c61b850701f2218443587b70f36464c71b94b3020609545de8bed0dfa0bfc344425590c21edc8c98103068621ac3cd94b30e9e0bc412a822b84562fa2168ca99186e312437480f910d61e6ca5988610f6e38dc8d5850706ce25c49cb87050e0e0c1c3a782f1188e2fa4168873b04fa51bc59a430792e62eec018873b0c7216d2168c3670aca499c69f803110c21edc4fe4289803e115414442cfa8022cda144c01f04720974144953b18190a2612e8c0d153203e4430885f234231246b98353188e24945f4417182e22a0a12ec0f910c21edc12a4239846e007c61b422f953a13dc51c414d820e0532100c3552a31074e19083a081f3158c349408986ba1d0a00fd325003e466c2c082f30a92007c8cd858101120804283848b0ac6161c430950f046e08e41a9822f01a204c46af81d3073e03e412e832f20b62252117c01f2a1e466c2c080890402158c2a485070916161c43091ab016a19ec117848b2816219c232422fa3561edc11785eb0511081e1388b1e812b0f7c04a820723ce117211cc67b016a46ac3db848b0a92114c16787d70471080611b82f301d10226992801f23360eb400f919b2852152411185070916158c2c388610f6e022453194fb171d022600f950f233608dc26e851101122ab4558826b0a92088c283848b0ac6161c432879710c246ac42f87fb0c96567c39b86c3060e0c243758681261e1c0c2db936d0cea29fc08b82d105e232ba044c3550e5e498c25f82010dfe1bdc0444511aa1e152411185070916158c2c3886123562ab45588c3d14e5137600f950f0a92088c283848b0ac6161c43287a910c21edc8cd8237014a52dca7d810309ba14340388c61191602ec22e83550606069c1e1450d86aa14d226ec5490446141c24585630b0e21843db91b929f62f5225fc355034e0bf48e844538a2238dc0288cca878743b40f443ad8b020bca185c57d05e50a368d587b7296106d617c88a2824706d457e401f9a9a4c9400f8122833f1c0c0da4123846e048c0cf8ab30916114c5a5419f833e122c2c183c306a60a345528a530ac61f5c55a877906150a361d6953b05190f0e559854909ba0eb63db88610c4a3152091c5490446141c24585630b0e21843db858302460eb41aa8ab3296e0c2c18181030b7d0eb6283848b097d048e2a482230a0e122c2b1858710c21edc09142a588923a120f1c70b1091007e0f1848b0a5a15242b285070b12217c8d08d73003e466c1528a7f0a0e0eb45278549155a16e4327827114c625dc0e280d128290eb61ab877916ed0a962a485650a0e162442f91a11ae6502c58a85070a9215942c4940b10c21edca5b81030cae0d5c58482fd0a19078e245852d003e08dc0f182a4859f119452842a5803e2ac42b287d7149d0a261448a4e83c715242b285070b12217c8d08d73075a502c1678b16803f122c0f1919b06f2055c11b801f03fa0a9418ac0d1062a357a00fc52d003e159428385490b0a217c8d08d7307862ff42dc8b64878714b400f81e30a920f0c55685b914c50f0e2b285070a92161443087b7296e195c08183c3179e16e45ac42e9860600da115c6fd0d11078e245852d0aca141c2a4858510be46846b9801f233608ac29482e903c62a02174c5650a92161442f91a11ae621845fe864b05d114a62a48529075a2ffc2dc8b668a532ff42dc8a568457007c11542e9a35615942a4873d060e1d6c340833884570d542c1877f16ed007e24587f90a5a007c2b285070a92161442f91a11ae629fc0f1c85f234235cc1d68c00803f0d548cd8157003e07f421e81e30cca064c0b981d1075d078e02286fa803f14b42a483552336078c5bb835506f20e7c2b285070b0a21943d488612356217c8d085831562298c1b894f50eb61c0c115809b0c8201f4040852915622184539834b125218cc00f422b8456191c39e873706961bac4798a72845708ac114832f03fe06a408e82e883c7159428385490b0a21843db8355296e0eb408181e30a6b0bf413e93ce8a5b08dc111848b0aca2a8ca058b3a8a4f1a9c32e4523a9d6217a286c6fd2795007e42f8861234246ac3ad801f0e7913de1b98d54898b35cc56b42cf8a920b3c31288610f6e37fc27b93ef13ae2d22167c69918a50abe1b78d54846f020c992421b868615342b383650af2162415787270f8105c671b8ba0829f1534abf40838106466c0a78171059d053e11b814f1886124c2b28019043510d6a008b3287cf2ae41a6816102060f0e37e8cd2846f08dc041919b2612542a1c5ca391c6e2b32167c14f1891095654c8e37177108de04184c5029e31242b28019029e086e59a940b1531053e8cd8083029e05c635480d11cf5053e2458171029e086c11b826d04aa318a11bc0191695086e0b885490d3a17440b8814f003214341398b44829f05c48cd85490106053c2e882370682300c17b9565101e20f4984821a846f00640a78b4a83730be45eb414f8ba215240b8869d07ce21ac3cd88630f62217c3fd83670032020c8cd850d046e0c241c58d5f26124f4c08783c30372053c1678b0e846f14d45cb4171891605c411b84351566114e05385492816))))) (q (q (q (ReplayFast.packedGroup 6 0x46e3238184820b02842c18321030102869928ab3020a046c0c080e902a6060433581570141054e283837102e2293c5588a7f03ee098c2a580f9272e53d442f86810e061fb4a92823f0bfd053e1b69350823715ec1e38180820b2acc0ab81810b0604141d6809c820b159428380bf118a20f42c684930762162205fc5c1155902862bf830c805f00bc0b5404f8aca15342c488610f6e5034a7d804e811b168c4298831100a414a027c5650a9a162443091ab272e1cac0a9835100621cec3c587a6805f013c22983a708a61154017885d01f6334443087b7281e1bf408d8b4a805f1534229845501d2334443087b7235610d40a788650f52158c2bf844302a6055c633872906a2327ca7b873b0e7a026c0178103020a1bac323864917be00ac44e849520a6023421b918b04d6251459680a1017e1efa0a7cb4718ca0d4464f94f70e76053c39e445588aa217428380fa874f0e9c1b8854d08ca1bf442e811b01f6141c9cb8683168911961b885650e5615340a980e908aa4e5ca7a85890d0a1a1c341870510c246ac630835100621cec3c585b4874f1594232940d0afe055c396889d093a140c1d344658aca503422ac50701d1114e0ab83ad8a7e00ac007c00f0c6d013e027854d07ce114c07483ad08aa0d442838cd110c21edc8d58c9f179a1cf222ac57f02ae2d34335830d88720db498c920f26a214bc368404f8afe055c186804e875b0dc439586ad088615340a980e908aa0d442838cd1272e53d401888610d0a1a1c38283ac88ab10e42bf815706da483c5a4866b26322fec22a445382ae15fc104804f08a5115601583a488a703a421ac5070ac650321f3c57f078f055c29f836d0a810eb68d5878b0e760e562e786528717007c5dd432186b60c821b6c697087212e40de80f3078e4eca1b4c4b90e450cc6389951c86431bf442e946b0f0907065848bd523be29ca027c55f06b6524c57c946b009e0704188c03b25b50c265a4940f15610c1e5298d7314890bce188818085c3142c35c42b985720b46168887103fd0b461fe840908163b62167cef1275a0fdc76f42b9a8d23bba00ad20d002a3f1409e8e9a821b001c086419186e646948d08cdb2aaa02ec08793f90eba0642156d4c909790a363f892dc85131f248ff41998cb619b40cc419186fa163a0c7c18f03221392115c48d045509761ad82ac84ab1554263423986a2147211ac1a7239223cc46f88f4845f154c30e40298d1636dc2f1877b06ae1564396837703fa0a14014865d03f207241d7422b8f261464448421d8a26527a10dc35d0cde17743a841ffa246456c2028ef083c70d74337881883470304340884082db05b4645414d85ea053471b4181a64a038e0c0821b01c5060600f8c47003e2a640718583046e0274a2f80f910c246ac3cf86eb1996191c3db94f70206327c04d918b0729053e04d81030c8e1d9a071c0e3003e08dc0c081e302d6053c2c081fe830316b461b85070ac62fa460683610dca2a620a7c0e3046e007c61b85630a0e2b940a7818125de2fa20a7cb95029e29aa0c0c1071531057e2eb81a2822b045c08a8ad481c705ac00f823702be060410e8a99186e189443087b701c6464c08182c305fe08aa071cc0d0e5e0d6c931876f10fa0bf467386430e2e0664071851f0bce50ca10ec15f02d606042c0801f046e07fc10e8a9314d62a0c28382f9045e228c54b422f8ed60cc405c8ce703321a5433088e0843b153412e8c3683ff0bcc0b5418182be160c0ff81810437540c0b541ff82be05ac00f823703fe2a4c51c8a6b0fa22a0c10d854706d1086e53587d115061dbc157813114b507fe00f82370a9a087410d80f910be21848d287b71c6e07fa10dcc0b04362b8210ec54d02be05ac00f82370ede30dc07c88610f6e0e2c157813104690806a87816a82bf057c99241ff97424b241c5415fa8be05ac1c0872f003e08dc07480f910c246ac8cd815703c60d4c13e92630402057c54d86bb148e12fc286937b03fe042c37f811d03320b820afc6ad06a609f417e87b71af60b3c1a981a7097e1434081815f01361bfc47c420184fa0bf4a2f82012a1e2a5a100c3530f6e35ec6228201059d078ea2f8237003e0974074416b82d60a220b8c5070aca0db438581e30a3633d20b5c239043a05ac12a801f046e160c3c2885d08aa03e418391f502e1087611b801f043a30dc2838565045e146c2a681e314f108be00f80f910be46846b98be8843b08e4117816b04aa007c22a801f06f2055c1ab872d04ba0bf413e92632a8e1bf431f82b9043a4872117c01f046e08bc61b801f0a0e1594146851b0612078c56a428d89ee03e42918ad4845f05ac12a801f04720a3422a822f09ee03e442f886123421edc2e0838b158e12241f3428d95c62a5c2a684f682d7517c11b801f04aa0b4407480f910be46846b988612356141c1908c47051a2f6c0b58be6851b46ac3db81571886170435d816b150605c45b48b1904fa46f41ac800305190c8611b801f04aa03a407c885f234235cc43091ab0f6e0c8453c8beb17ce327c42b8ccb0b82026c588864723de2d7a190c01f04aa08dc07480f910c21edc42f91a106422a6c6228e37059e17045dd848916f50c8600f80f910c246ac42f91a10642170435d80f910c209741a982fd04fa2cd401b8d7b14b50c863db8a97086a38dc1aa8925176d) (q (ReplayFast.packedGroup 6 0x141c53081b514b102fe5b58a5d06ce167a048c0e302d603e48cd800d02ae15fc9928091013a12e42ad83ad06da03a490793510312141c05d82c90c8e19ac07983db017e0d2c01840bf95222944247808104c6166a048d32501c605ac07c919b02ae156c1d680910a0e03ec07493e102364992048c2dd05c2038c0b5919b02ae4c941bc80f906e21594395800d0b121634290854d0a96124c5578a8d0e5a0d5c0a98bdf017e19cc04888bf149a0f9c19d42dda33603e4006885f10c246843db941d017d0b268ff8153079200ac0af40f9a336038c0b5800d02ae0eb462a80e303122aca017c02f01c6062453340e3a64a466c07c921701c508960fe835523de52bc2fc40f981f20e140c040f981c608940ab828d044a0034164834b0a96038ca87818901f2218443291ab0f521cf43238aad14c609ac2ad84390e26054c2348833151d0b26071822502ae0b2414642bb801e0aea164c225001a062455842af887212e4469871e851b0eb40744225805e089400c80e92a1e0abc00c80e90a0e3184249858d10be46945778623171d0896112828d0592463c4548a3e85932afc4be8afc851b124c57782c907ba2e3a112d50f18c20abc074828d0d0223fc112870315da0b745fe428d968a2e2c1468aec855f152c0c482ae851b098c146443786122a8a21ac48326810a3631180c106de0a3220bd19711010f9e13b8b5686130c24559427b94ce09ec52b42af947e0abc53143c7947e090c559415f8afe057a1e1c48d0d210b4628182d0857f09cc15f43a582ae1f7a0afc157074900d601a815e802f005c03d43b195e215940dd8a3e874f2eac4448bae86d30da47a182131e650da6847859d21c90ac62b382b10b110d4e57884c515d10cce2f1870086630eb410b432f9f9e0b5c8424321a072458c2699146861b441410890b886131c2c53f42fda3561edca078a810d762ff2179c4a508b10b262a5854d15610aee2858c2c856b15dc21c883e80eb01d48cd42b1aa4221820cac1fd066619640ca427fa2ca40ec269914884070fd48a540dd882e037415a41af8a56201a0c3d03109ae44f203ac18100ea0a2ca3e802e80eb0a2c017858300ea08040c3412f8c5618c403041098dfe1bdc0fc407583020a2c017858300ea485c3c24075851600bc6af816f051600bc6af8303051600bc1a982c9099e0e0c2c1820300ea485c0d7838302ae1dfc390872d0dfa0cec15d887b0212139c158812f05e6072448f93b484070c0c1a9827d297e0714675825904063e3c13f42f3839218ac0f84075865e01d2164c2f3046e0b22179c453059303a407d885c847f0424011420186a6171a0fbcde91d61007e221801e8383098c96e4185846e160c63483ac813b54c4100402fa3360036017800d16b101c65338a61148222f4532400d805e01c40c2800d02d6003422981f70382088c0fb8353013a21845c88a6302e22d9413e82fd1af613e45c741f78a0e2dfa0e0c453013a21843db80a194c6503c57e409d8b1a124c530862516f9003607185810b060034229809d0382152c07c88610f6e46ac0508a62838316040068b8e80e323240178583030a07040b5953116b6152c52a83e716aa01c407c41c182d654c45c7854b0b0654c4229809d01f221840e0866b14c60c0c96141c18a0e158c531940d15f906160178d4d16dd041600f8bb6810716c4aac404f8e162e6a017c083005e013c0c081850b662f5411181810b66041443091ab0f6e0284539415388724c62082c0f90c4a152c53a4083830200bc027858102ae160c992800d02a60eb404e85630a0e020c0824153809e543c992409582a629d2041c5630a9603e443087b72356020c375815329ee327c6658103013602520a9ca43111229c2027c02f1a9a054c0e082230032160c0b5804f174a29dca98862517b201c60388860809f2e8c356816b0a0e54c45ea804f14e5054e017815303832f5c5e785bd0a9a29ca0c2c02f1a9a2e8a0a9c02f1a9a054c0b595311745054e0b58bd702a6140c2858bd5175a032c53941538aca04142a5858910c21edc0e0410594ea50345854083a8561e7c52140718ab61edc8d594f7193e1e7c665810301361bac32384670a760412017d325010600bc2c0872f02ae06040a981f7047e0604111801900e2160400685070ac6232439781570c4a217c422889d092a0d4c6008c61022e09ac26d87030606061211fc1810b02003455841538a9600bc04181810446141c2b1858910c21edc8d580a1010600bc99281810b021cbc0ab815303ef143425f84af1139054e11185630a96141c2c488c9030200641a985810e5e055c0388153073e227424a8aad04d6217c4228a7f022e136c3818185834e0f0c16441538b02055c05c8ce70d4a0da2050cc9f29ee1e7c665809b02061bac04ac6470661020e9928083005e1dbc46485830142027428381850a0e060446485810e5e055c2a580f910c21edc8d5889d0e26054c64f8ccb013621a2041c02f264a0d4c39781570172339c350809505fa020a04ac02f01721a84673932506a61cbc0ab81f70107025429f808283ef0d4c13e81ad035f06bca334185861231843db84931389054e52782ab155904162ad853109950256307838702ae0252050c72f05e5013e1b8854d19ea4e5c38287070d0a013a017c02f1566028408281812a62551c32381851559) (ReplayFast.packedGroup 6 0x46ba168c5551f010ae6425804905721e42167cb350752311a000c60300010b263148396858f40f43348ff88577121c2488c42857316649cf42b7814a48ea158c34319da0f4a155c2ff19bd0a8681f8f05026a3fea14cd01f0ac23b3a141c27b07e63bf213dc237040610241f88ee2840710342058202846f0b3c9d6840f07f244fa10dc5590435007611b856b0f5e007212fc11502262b82127d10b1ea2111c87b42398bd212b211bc56b046e10041f48ee2846f3b641fa911a845b0d0c127422386ce4b5208ec11d0632008a062c5130189082e2468f3c840f10e42b8907505ae11fa0ffc557071a376a0fbc483243241d20e8c5a50635073e2ab91fe838307040fb8147028a3a620e0ceab2042050c7e341bb82b203240038005800a108c19a8323004e191c6e341b5830a0be40b9c00f02e506c62ef85e50dad06a618f94de832f05840ae854725ad000616386db09c21c3400088a7275e4ac20c7c0c106de5004a2d81c0801b00343ec4189801a31720c2c00d182106060068b0482ff00345da4173801a2f220b8c00d179505ae0068b3082d3003458e414d801a2d02090c00d1529046e0068b6c8223003462b4105801a309207cc00d1751038e1a68814818b15b435b40bf8a2a1322017c02f17ee031405f80e30df500be37d802f01c70d5406dc0d102f9031634f8bf6805f1bec04781fd018a558c3238665004e00ba062cbf70df607140fe808f0ec20a8c95d86e305a606a492085db03d902fe0fe820b23a902f62ed924081571cc43998060814301b41f2409d8ffe0ee204cc46f09bd007e00f82071825025e15c82d1012e07fc200912e812f1034abe409581b6037c0738e8e81230034a264075a4a2018202ac00d170901260068048809f14045de4031969622c4624401f84e609b45a240198ae21512007c099001b01d400680e3001e05aca3e919a801f003c00c8735009e1594018801f00aa0414583940d0f3a0a641d34055803e00c400c800f231e2c2200fc0310032007c9924031809e159499280190a961cd4007800d01c6160c53880950926088c0b58cf90a0e05c451a8a6902ae00c2027d3250032003c0718a7717a6463c586801f8446141c0bf4019801e00342c180550a9a4c940488565009e2f441c5849303762c2c111801919f205c400f8ad0809f02442b28055001e013c5e781bb1611013e99283570122159402a854d001e00342c18223030203143398507009e47542c48cf501360f52048c00f014101560078a72806302ac1d7868104be121200fc0d102ae0c543f983a501562e72007c031003e140c006800f0a9a01542b281810a0e03a42ad84990576065c11c88610b16123c2498c2708720adca3e869f02d1015600780e300aa141c0c080e9032e319a007c50701d20604285800f151d00c69928357001a007c04b80312a621de411b85c3288100c604880310a0e15941118185022100c600680e300aa141c0c0822300610246283822303022a8c52783470a162a3c53f827905ea05cc3fa8090812f4c9404e932506ae1cb400f8503012e159405e822301f206042af81110eca02fa088d265037650b207cc0bd264a0d5c396801f0a0615740c08765154602fe24c919b02ae04942bd8545261a10ec38d8930817b141c00f4097a64a0d5c00f800d01c603e402a81110a0e0604018c0310ace046c5784031801e038c59e81bb24c9007e05e8565017e02f40908097029a1594558854b0b1221840c0834b23561cec11186ed0dde217c018800d14fe007c0b9414d8242025c05e8ab10a960d2c2b2858910c2217c8d08031001a4c940718d7302d613dc51b814d060e51f417e414d82ae133c323800d06ee07f41aa87e5062a0cea05ec121012e03e40c4854d001a038c602814d2afe043c6af8af2812f048405e809682ff003411183550b56334205ec54d02fe02f40c4c0e3031203a411b8197069e123c617417f8a9a00340bf80bd8aca02f20bfc3490a9a038c0c4810701d20ac44378af2812f05fc2a5932501f215942c4886123560d2c018864710be469404b8a4f05562ab4071816b001a1cec37786ed003f51f42b2858910be469407183c7003e28fa04bc0e302d6003411187e5012e0f1a0bfc121156102ae0fe8355087a074432f87e5015505ce071816b234a20945568a4f1546114c1d84121a64a06048cd83570eca00340ab80d10afe12e420f411b81a20b7a088c189044503e60718ab2818b1cb433980ab82fe025e0ab837d03fa0d548f7833b015a02ac14180c5012e008a05fc54d017b35042c440a181c62f5a046c43926f1007e2b2858910be46848d2872b003e05541b98cdb2aaa4f746c3818f017a04442fd8639011902469af82a1140901c61808f46805f07f41be84ff02e607f41be84ff23ca07440e78193044d00368cd815701c601c40b5800d264a0274146400d80e2038c0b5919b0afe024400681570312141c0179325013a29942ad836d069600c49078647059101c68cd809102ae038c07c856502d60eb4038822316fa29740dd8af680e3466c2bf80f90aca038c0b580bf06f202440068157031209ec5308493014201c4532834b2402191c0a9802b113a12745fd81b102420682050c5070122466c006818914c2124c2c688610f6e038c13d816b045a028205fc0e302d603e4048919b001a055c1d680bf0312))) (q (ReplayFast.packedGroup 6 0x15f415741218506003a08ec37f023904361bb822480ef01dc0c840fd8aba0c1a05ec6c701790386055824c8027004c086409d842e01dc074409587fa01c2040c1fd06aa0ddc19d4079810201c202cc071024202d433d800d05763d9a026c1c10625000e001804d19ae027420a81d50bda186402c807903b2038407e813d069e025410183aa827b03f4070809b0006013466b809d082a07542f6861900b20a6409e83591d8104f607390bb027a403a07ec0e10006013466b809d082a07542f6861900b2076409f80fd04be03740a2814704063a8209fc0e10006013466b809d082a07542f6861900b2076407e80dd028a04fc0a3831904060bf4148c0df1d15080e33f83bd130a02d207ec0fd01c3000c0268cd7013a10540ea85ed0c32016406a84750756038410194c481c30a4407380e11e310a461488145068d0a4675080e51cf103f602680fd2575070614881c081fb01e4026808f0046000c66b809d082a07542f6861900b2117c1a5829101fa07021acc003009a335c04e81d50bda186402c80951cfa0ef495d40fd81fa45521a7c16f259651d4411434b811e0ef41244347a9da245a19bc59501310cae305831b81320f9218cce9b1d42037c744431580ca4b3a11cc04104710c4e0e0870f027204f474e43078de64b7a17ec903028e54b2170c13d1232409212fc25f028e548a0a1d55d05c204e40a18eae85c33fcc7e4813d1d41025e04b843300e10b7e253915485530cbc0fc8fce852304dc09f813b1d4509ee5e782f918250086010807084c749dc38e863484bf3bbc09f8eae8473422411c83cc84bb098c9ea425b875a05fa122c533093a5172116c66301e602ac61f421390e6084c79782111ebd084e107821320f1080e07380e11e9907de218820300e100d636d8034803b10b400e807083eb0e641ce833a83231db4154817c824b049468b846f1141063e1358c7a82d70a8c997414989320eda098c2ff074504160ff93a103ee37ea07cc2f706ce0d1429b86270dea088c12f8be48173193c246891480e302e4617807118120d9c0828a8f068603e461382730e2a0e4460d8809101610bc3db845b15ba30b44178b7304d21464a00955f1652026c1af40f980e2302454780b9185e041407c8add02d604c459493ab0b9a30b2098c071181205ac05c8c2f06ce041440f88e481f32a3c05c8c2f00e230241b3810501f22ca4136861d0146154c616877710ba08b45d640f981f201c46048a8f068604149d58c2d02622dcc39f83d2826304149d58c2d00e2302405c8c2f0fa616845d640f982ae2a3c05c8c2f00e230241b38c1b01f2233c62d8b7304da0e0c0ca8b2880e32a3c0388c2d0262309c05c8c2f020a0524594817b15ba08f45b982cb0f1e1f0c13d8c1a8293028c0388c2d06a2154c0988c27017230bc08285710292306c0bd8add02c61ed48d28cdb059602eca6e8b72829304140a484430262309c082820900e230b42a9877d017230bca00878f0f6a2dcc8d283770d3e336c36a86d30176176c40d867c80e32a3c05c8c2f020a05ec56e85590262309c6898b292a62306c0388dfe826302e46178105026230b43bd817b15ba2a3c0c887bd16520d34051818f00e31ed48d282cb00e22dca0c7c15d020e063a038c10502f62b7405c8c2f19b65554a5d80bb021e01c45f04191820a2a3c05c8c2f026230b40bd8add0ada36dc34585e30d5a306c246855107862dcc1bb8029165219e467e863b0c7e02ec12d4131820a04c40a4c17b15b904c605c8c2f29962dcc0988247151d04c6594918f151d02e6082813115b204c408280b90ee21db46138c2d0322306c1498a8e817304c40c88131070e041460d80b9185a15640a4825d165253645478bad04da52443dd87b70fd2202c638831306c608645b98843184d02e660d813101721a041a281f51712309a0faccbb0261063e42e8bac8263041456e817d0be2115c3ba837b2a1e01dc0eb87030d02183c6138c2d151e2dcc135855306de03040c7813116522eb41aa82910f861f1c3db87ef193e091404d81f50f2252bc1ef429181820dbc94f816701d2044c2358be0832304140c88c27242e2dcc1358a8f02f630241b183430722202c22d88dd185906460828851020a06443fb855710861dc42b9802b0d36550c910832b116d06460c8950f1811064660d810510862dcc4678a8e8263559c3da91a50ff60cdc5f0846b18424a7c0988b7281f30d0c54487b710160d9c38a88e507a615440b28be10c8a03e45e78b5115fe4eac017418b8a5656120b5c18b02d6306a0c5cc1b06ca062c6138715151d062e082818b0f5630ba0c5cc1b020a15b40c58c2d27562ca41a084bb0d7a20240c88b72831722c44878b2918662dca0b5c10517c2062c5b9816b04e609b46138b2910864eac6178801185905ae082836502d630bc421829f184e2364616418b97c2099c0c542838ab21cb428784990dfa551c29f935484f71edc33588b9193d070e0fe8359034e078c0e1904c84bf1b6c31c87090b6905ae2b6853882430adc090816a846f0a4438c415586d6055427281f51eed080e11b827b04060a0c770411584be04545f142dd98c6361c576418185ba06020a6c14d0c9a044216ec1710c9a2f3a00cc55708720062090c0a70146048216bc60b27ed0b4e16988c08037238c00d8fc5027e3f52169c7870096) (q (ReplayFast.packedGroup 6 0x177c2ed862f096647fc00682750dc205aa02bc1830bc20fd402a85df0c62015c6f08ecf029a4cd480f81351fca07a41bd857d005636bc27484b30d461da202bc5e107ea177c1ed86310bba015c77b83a9266a04ec81b40578bc20fd403d8fc30faa48bc2f083f500f60a5c00081830ede18bc088857d0c6200ac02a85df0bb617140c4864b023e01c43708df702fe207444e40018bc20fd403d850300aa177c2ed85dd0c621694882912522da00e47e187cd25160004779820302760f52000c1df2152410402b800100b645020c1c62f030616642ee85db03b9060e108818300aa0fd42f085df0bb6177431885c500f6073c10a912122c200e47e187d5245e1e1c264807111d61d840b5949b26060e9a10ac2bb0f0e03ea108c5db0bba18bc0ee41838bb61774317818303bb1dfc3c283572a89060e02a83f50bbe177431890f32202060c0ea83f721f5061622582151669060e879910106b23b3a0b9c2892259054601c8cb1061a3f0c86f821122d9053687990fb04063b3a08fc62f029a0622038c0390775015e0328cb280ab01540ee81e707ea17842ef85db0bba18c403d83db023e01c40b983a90436174c3e688112516054476a90a1222e3fa402b88ad05860f5c267936d006a0eaa0b9c11f00e20fd40f385df266a054476a8fe9026a40920a8c1510c6201e20a8c11f00e217841fa81e700f601542ed85dd1de63bdc7508211053606940c18172823f17841fa81e70bbe0f6c03d805503ba176c31786310b52171408f81511de6174c3ea922f0776060c088832b04e60e7c0c24151823e042c1ac90a722ba174c3e688111b42457c23b8fb700ba380c161860322c64afc195411f821644848928ed52142174c10887cd1022368489384771f52380c301912b09e60b82085c10b22423b5414c91168217042c1ac82032279042e76f81d51ddd01c62f083f503ce177c1ed807b00aa07742ed862f0c6201c410d85d30f9a2044085811100f209ac08f410b80e217841fa807b00aa079c2ef83db0c62176c10d85d30f9a204401581dd021637dc76a90a1222e368444581511f5215c423884a8821717841fa807b00aa079c2ef83db0c62176c10d85d30faa48bc2e2810b0775086e1fe912482a30fa4893411f9dbe372c75e409989c64d8a038c3f505e218c41e785030206186c03c80710f66054202ac1e707ea177c31890c3073236ec86b8ec71b7a0ffc99a9013026a3f6c02a847307d501561fa85df03ce18c41cc90d71b76430c1ff8ec7266a404c09a8fdb03ba12cc6de821b0132047c12c805503062de21f5c46d0951086e2ef81e70c620e641fa90d721863b1c1ff9335202604d47ed85db096647fa0c1c10b03ce0fd42ef85dd0c62060c13a84430ec21e1c83341838886177c2ed80b500f252a2085c3f50c62110c0f385db07fa112c1fd80b50c620fd40f385db08860ff422583fb0ec218c41fa81e703ba178403d820919621f3440883ff0802086c2ed87e508860ff422583fb200e17742ef83a90c5e169c2d285a90546042c20185fd02d602041f586ab179e1dd40bd864b269614f45ad410b85464e648cf810b0305100e03c8edf1d7a22b416183048803100476f8ebd210e3bd2200c20307d2368485143ff9d8e080c86643eb87d60a6c1018ea087fb45041018ef287f73a0c1018f5a80b74b3402d43f78f0e41ca1fac6310c5e0fd41fb83f98676310a1fbc5db0bbe18bc1fa81cf02210fd6318831887e711ac5fe43d787ae181475e820321410fc623b801c87df38bc0a28e4887db3a941268e9e87d73fb414d914487d3080c189914287cf217458443df98262c7c3278c0c87bb0f740e0825f1db90f767768313223d0ea61d491451dee080c89443db80f6523401c8ed487530ea488e825f1db50ea618983a887ab45748a0947b20690f1e7b5917d0892456a152ceef054a3bfa1cad181028a4592195c32b226a45941898f0086570cac89682fd1db90cae04a83591df503be03c831901dd08d6443823485133bec1019148835b553468241998eda155c6b48199051206b2190c79f1996477c1ca40cf8ae2155c11e94dd0d3e1df49b98829019e06ec0ff86d526a2198c147832a832710e4a7085130982373c6f94075832601d20c3c321030e1354268902a81330264297429185223aba1e1c2e3063a48121dbc3b707863ee41128fb2878704fc1418fae876f3edc7d8824d1f7d0ec67a98f6506963d8a1d5d12b228e080c77c43a99dd2070477b416984e209cc0b441a9807600fc0d443a78ae20e9c90c92ac874f15c4972929d25410e8e0f2807a823719c45b7826b18250246048811104d6046a1ccc39905fa025476143999d8e0d6486143158c0a0c521cbc6090dba49b48c487228723062c441438d9e06459c12f91508717155c0ff91ff082a41d2095c8f1090604aa1c2c30118010df617f943286f3184431643658bbe49da1afcc431716318c5768aad0f1e3182109d137012a45fa00bc01706d208941094071882601c21acc40500e10d3e20380708697100c038433b890e01c218cc49100e10c4e2008070860f0ffc03842fd881601c215dc50900e10abe1fd807085330fe4038428387ee01c212fc3f500e109361f98070844b0fc4038420387de01c20ecc3ed00e107561f5807083830fa40384191881e01c20a2c40d00e104fe2048070827b) (ReplayFast.packedGroup 6 0x1ec1d880350652069403182ef014a10da0a1c545286e0f74220823e827712640df808da1ae38bc04b889b22aa0ed47b1405782fe38bc01287410bc605a40e781e9005619d431e85450bc619d431e8907249e126409d402582d205fc01285a50bca025c036829b07c900f67aa83071ed500960b4817f007a01b402b93270049015e1698dae804b05fc0b480250d9200f435782d302fe01b4113820303d20f9417682d700ae3f3c261405780ae4d0401a405780c6434c0439341035205d49c981eb05de3394182403d812e0ee41698daf03d900d6171831d23c900960b481cf02fe009404b934d21120b4c1e0800b000e486423f800d1c2a050a012c00d0d5e01b40b481e902fe00ac01282ed09ea352c2279341007e00f433d803509de0c8c171942e807b0bb40bf84f500da352c227803f2726073c0f4802b03fe05f40ab84ef1a2e05e49d285ad060a023201ac675248223da012c16902fe01b415286750cf20d7411c808700ae009401f803d00690a9603685af0c7a18ec1f2906d27164e4c20c8025007e015c01ac07b054a458c01a8ff2854b17541a5912b006a3fa20b4c60b0d9a055206cc17f019a1abc0b4401782fe005c47582a502d20f1c06c8369049a0fd206cc3b711d5005e00b80d902fe079411440d981b2005c0bf80cd076f01049c5848081b3005c0bf83f7019a01041b480d927160eda1b4cf5d049a3daa114c36904510fde00b817f1b660794059401782fe02741dc8016854b36cc0bf807905490fd6224914c802f005c114c22916690a0e36691e283ab096c11681be819b0754066410ba7160e6a04ec10b013a042c1418ed703823b82141c10b04be0c4c88c40b3845202ca0eac1d5027e0a0a0eac1d5044a025488d41d583aa448a046c3f521e5008e12d815b004602321fad103069644020eac1d5227d0a0e06682830696445a1f7c3a910150faea6c953482b706840ad91d28293096c0a443e984b60554048844c842712641ee405780ae084c09f83072265000e0f8800303e505261168148819b03348909119049a44ba066c0cd227a07648ad40cd83820c1c8a54049819a01221c8c3910091033e067804887bb3e4402443dba0ba01221c5c38b009106660cc804887af1e64024407780ee012219bc337009108e611c8048820b0414024425584aa01220c5c18b00910b4e169804885a30b44024401980320122062c0c50091081e1038048817f02fc024421d843a01221eac411009100a60148048847b08f402443d18b9a012214fc29f00910efe5fc804883af075c02443bb918601221d5c82f00910ea620e8048874f13ec0244325864a01221cdd07500910e66446804886b3130402443358f220122186c39b00910bee2f8804885eb0bec02442e1a6e60122161c46300910af6217804885371e1c02442978d160122148cdfb00910a26684804884f737cc02442799b6e012213ad3ab0091096e2b7804884b3145402442578a260122124c571009108b62aa8048844f1ddc024421b8ee2012210ac573009108463b6804884071df402441ff8ef601220f7c775009105ee0bd804883d3165c02441dd8b2a01220e7c593009106d62ac80488343155c024419380924e2c01d84192445062612682af1df10616633870b1801060e02485570cda0efa0c0c3030f0105fe2cc804882e7143c0244171ab0e01220b5d223009105a6024859903ed0556000863480b30d4439482f504f20164ab3415183da0f440fb414d887215dc1164141a0ce001c985413b8142025a08fc079063203c2088c2911d51033628983d90e4a0334068816f032604440e78ddb03fe011c0d041118942220a06bc71b09f9008e0ac802280af459c894834b22c1015602b805481670da44758b34813b0bf411280951da5024600091e280e301c40488e330322323a048c2fd027e325a038c3ef192501a61ee8172802343fc0088eed028e05048a78ff1096e0f748a44011a1fe00447f88137205e01a49429341007e01047b0907d223e176472087d5245e45242238070802300f49c9938b00223ed41248f6101ae4352032c0010f29016e1b58c8680b305543da405780ae02541a590d880af430c09f90c680ab4314871830721ad01462b48367233a224a007c1df04ad003618c83f88003000402a83f5221a178402a83f500021774ac185df225a176c8b88049039e01ec028862f0bba176c2f083f500aa000400680490bbe073c007907b195e16b413d826b005e09cc5a74051830a1112007d07b243e4e448b8958300a1003600083f521c100060008599030600042ee85db00aa0fd42f085df0c62073c03d800d0412003c880912122c20a5c3c384c9034a23ac0219303049200441d3400f8f0e0aec04e400d839e01ec3c3809d00f20aec8ae91211dde06140598f628003060c318805507ea177c2ed85dd0c5e0444000800d001e1dbcac593b300b1003e0da81692171003600085df0bb61774ac584c92766003c0b582748003060c02a83f50bb618bc00081b5220a42e408886b301221aa488340018bc20fd403d862f0222060c02a85df0bb61774000805703be0034884912921be42b40a886b30f9a45cc408875f22ee4ac402f8065206e4cd48a2400d8002060c3b785e107ea01ec317811100aa176c2ee8631001a0af40f7818102e20d54113864b0a2e0cd412d400d80aa)))) (q (q (ReplayFast.packedGroup 6 0x33c0bf86d6806700741e7824925ca019c9c58041050500761e7801d00660684124935108724b943638467009a0db2019c033079e01a401a4033806600742ef83cb045a0f3c14c80cf01d209d437840cf879e0aec17080c9804a005a02ac217052e03a2019c01d0bbe0f2c0bf8a0e803b0f3c0fb801d094a12d41168033034a093412f8c97003209242a2843f02fe0ee40f681f30daa06c402a81770d3e001c30982d520c500ce1e781f7003a12dc09d84a500663bc471a8e3300320ee409a81f303da05fc0a482c100a900ce1e781f7003a12941578c91191e00cc00c83b8806707dc00e84b505a612dc09d86ad00f607cc0f680f50f9e21e401981431df60b5410d8720817b0c54456409d82d222b2047c203051101ce030865f294101be0bf8096809b055c024c02702f901161c4804900de2f3c022821706ce0d1446c827314d60fbca9a4049809201345398b5905ce1b02024c1570ea60d141c48bcf008a09cc10b95350092203418c8079075600ac3d48dd501e2006405d809b065e06ba037c04d177229cc4678b58809b0d9ca60947d009a2c041178a6a809b22c45844045868a15a41b3826904e62364a9a8809101646843ad8681008a03441488bb8808b2d4c1738a54805b13ac0964027811e05ec01380b5054641dc0589303269608f40148047008a46c401683af009a025c0bf878d1c4204bc0dd80d2809b009c83b817b047a4d2c05a8029011e02c4023804500de00b41d781bb03fa4c0c0ce85db051e0e7c0bf81f505b20132037c249231a063400e402d817a0fc2013c17b00de00b4013806706224b2c35380e0804f00b423b806f08c2007430386c7006a05fc0138154806b10ac04e402d80de118421c81a102f60924192898d00e60ddc06781bb01920c4401680ff0256176c1479155006a062c0ff80f7073a0e7c31f824b110a484c026412b834201bc230832502f6092421c898d019e06ec064831101fe00b404b817f006a15040bd812b025f53bc656403582fe0c3401a40ff83a2182c396829705be025a064c37700e6087c91280e080df10e40bd824924b606cc02380c9131a05ec0d9925b008e0324965806f00ce11dc3f280ff025e05fc0fb815306c904be92d827b096e32ac6ad81351a6903fe23b817b0366496c02380c92596019c124801902a6011c0d481f706ca062a064c1bb0fca032404080ff003103861bb817b06aa02b493c865f12f60322013c249033a068414484390842106c9d9918d08f2191c2ed812f0d8e181c01387310dbe03842a2829705f61b9c33b808104a506760bd80b505464d2c11e8285005201143c6819d2362034e2fe808080131ab418c90e104e206fc0e982e500ce4e2c0048041007e05ec069816b0cf60d5417141d391364d04896806700d601b47de90af22920764ad283a322d5003e0f3817b03a6434c1bb869f001d08f605a823d26950c0e1aa88b307422fa4181836b0226185c5dc42519b5e0e6c1288324864709348c041d38652074a061c7a1018507560b981d4839f0fa40e7431d8a86310a18dc2490a890c162668504842b086c10a839885eb0be453942ef8aa6153c54e42ed97b62fb453c808d17d50b6e1a1834515610a6616d82ed1eb60a6474142ed85fa089474042db9ec63d7412f8e8485af0cec7b442d3871a0b4c157824d1ded0b4e77481452289053e124814e854b205c34d8396854345648bd825f1e190a6e24d86dd04a90a2e8a49153060e447a02fc5f50c3e4a6c02f41a5834a097c0a28e1e834b32641268c8c814302840c98906829306940a4419380da48640c982908313019c1cd41878312061a141d34102d5098e81d8307207d08fe80f901d0382406a0c3c17f030d05260a48eac834b069481681452055015e02b902e83d701b48398daf03d5073e0b9809682933acc1268eae8277052409d8fef04be3fd209dc149027605147f6418982fe06240e0830722a5061e1df818722d506fe03c8efa80d305fc03441a9894a08b42a286b12539069612f82af206504960d48125034a097c78241a9a2d645241578efa834b09340924189877e447c1269138830f07648a4417980da1a8c90c417582a2496a0b4c86d01e905361e78fdb1a3a346c7ef8225029a3f746d98151894a00620a6cfd703823f620a4c3ed1d41050e0c48eeb028a451a09dc2af049a3a82092d153028a3bb206cc0d9024a3bb41128efa824b0bf414c914881b34594780825f229d02361b38626810708b424c885880e3053492d4063a30244d4183916480af40a40e0903a80ab06c41e6403d80fa0b6c0a282a080773c7c79181c11e4100d6039831a804b009406c85db05060bd401280d90bb60a0c36681cf02fe463433a81ff001a03ec131818702de05f2012c1cf03d205fc323802b02d200943a0803500e2018c03686af00ae0f9490c8083004e050c7e7938b00aa00ec072803c80e300943a085e302d2073c0f4817f0056023403880970772226c255924f02920acc8aa846d040619f41e1817d024a054201ac063006a02360e781e902fe06fa031c02502d207a40bf802b00e2025c44d84ab22aa035201ac03500af0aec07d4035804a1d040b481cf03d205fc015805704361b2409d8daf00c601b417683e505ae00d40414063812e12ac0464035851608248b18e2f0d5e44840a18fcf271600fc01d81a92a0a) (q (ReplayFast.packedGroup 6 0xd400582270406000410a8c17182a0dc40208c0d150e002c01080fb0ad200043198351151202dc3da864723424f4436840418016080c0008227182a05fc0658a86807f0e0c0ca40358016089c10180010c6600d43f18647007e303460a80b7150d00fe124800b0406036ca6e40358016080c5b740218042040400040218016080c0be8001010a027a007c0a31691002e124839900030084101833500420004101800b116602641808375035a0c7c00793df029d003e010800b0002080c45981ad06022b4c6d7814e801709240108001011e05ec1018054800300841018001016a22cc0bd82a30ec204a400340018042080c172802104060cd4000806d006a0084101800f27160104005403580f23b7c76280e51d01008603c817d0186008401a88e9268221540c4403583aa085c15d817f198600d4240833b007e0094064822903c207aa01fc24906da483a01ac1d5042e0aec0bf806727164e4c020803f211a009403f402182fa030c0bf8cc3004203540b78083042e0aec1a38ec8804309240be80c302fe07a40158cc30042037415d82170932151404980351c32022a01ac249008e4dfc0584021805605f4010804702be4aea010c17f03d200ac6618021006a18bc31486cd0d9614bc92d915508de02d424f80748187001c0b782e50fc20f12010c09702fe0082059d4fb064101fe03f80b2817b126412240b9850e0f6a041c08300f5008e0d08022814f068415a409f84ae1be204ec63319d102661018b76812b08b4159401d82b20072045c173042501ee0b9817080530f5c01440718cd62fea036c52f08ee1b52035c2f917a901a60ff885c80c70d6c396837d24c5017e24684430889014e32780a704c212341378341071255c4404880b101a46943f388390f521e5c10c809f08a2047c07680f111b602e40fd83b300fa014c2f9821d0d1a085c4478d010185017626180bf093a558202bc29129e202ec0774055825a0152013c305004d015612c8006804f04b439090172072039406f8f7d004e3c92026c2ad291500f65bc80cb171d00e61b980c4803b1cc4251801880230c34003c01d000e00ec02681e503be079c01e939300da019c01c801100ad00e69c9806700da4524896807b21c242bc7de95a50412083c21a8f688023004486580df1f5900460e090d520fa42940088fb50bb200e4162844300ba40143ed403d800e01340f3801d007600f42ba82c700aa015c09b8ff103823faa02bd0ff038243e202ac02b00da41cc9a08005066e0b92026c007003a00ac01d801700da021c9c99341007e00f403181dd009a39142ba817903b612c2026c01d000e005c0369341009a0c1c7ac80e52195013600e8007002e01b49a08f6f01ca43a201ec1391fd602547fb401d809a001c0208419010e4e2c035805503ce015c02f84b700d2001c026841900824e2c043806b00aa079c02b805f07220074000827f007a003202bc007008210642f48057079901a68a49153027e453a02fc05f20fa3fc48528fb522ae454c03490d480bf017c1268fbd1fee42bc8bc807b21c201a60b4922a80bf461c7e090b121223fec87480f50c0a424a02ac33500be001c020808700d64e2c20c804d0076022c03484b500aa15d408b80711ef23fc412680df029901c609b90ff222a027484f4069800e01049c5841907b5017e0038041010e106401e81d5261612dc008801d05760c8c13f40578216001a01ec03d000d013600383b9007b010420c810a800f013401580570c36049402f8099007a3bec65583071dba01a40ee8335094a0f942a2800708da4224367800c80d33bec1838edd1956186c0348124807b186c01e40698056026445b405f80ae186c026803b00be00f61a78145007a44b202fc61b024a185430c86111df63c2475f8f0d060e1ad476e84b51e16172402f4057807601e478280570c1a182c3048ebf1dda0a8426b82cd0179015e03c8f0502aa015c77683350a5e0f1202bc335000100f625b803c809b0364195804d00ae01a48b582fd1e0901a60c8813f1df5015e06c832b009a0e54780404d866a09ec0a0403ba07600ec02690291ab6357402b8069205e08940a8903c80d301a402b804d2052356c6ae860b0c023ad417e903d10b601c4363817480e301a4305804d2052015c6ae8d5b0c023ad417e903d0132216c17986d280d3015c0269029207e05141268eb525f640ba02bc25904f50136034803b034201341d98d5b0626015c75a860b032601c40aa406980d23ad4073901880d300ec026842704f50136186826280770c3401d8eb5028a0c4c12f903f205240bc19a814080770c3401d901900da4d040728f26807740bc02b824d1b6640fa019c25b04ae0a2200ec0fb01d221740094017830e0332005c00104060a2a000c3cf003a00cc000821701f603a4474827506ae05ec378823916ee04b401d82d7022900061e7804d049200cc00e822d0002191c012918d002e079c0ef86290d8e0b2423e849b00ce4e2c00793412726002c2658e15015e1b7415286f705d616b411f84d7022e093c176401780660004012804d045a01a41704001879e00cc15d801d11d2005c019822d003a23a4067804d00d2000431486d3037a02ac24d80d3001e0b92069c6d3003a00cc474824902fa055c2a2847105c901a61e78186809b00740198db30082021c11686af0ec2) (ReplayFast.packedGroup 6 0x7bc1bd82fb0e060c0a00dc2491532006c55981d703de1eb40d18a6280372a64a658a6306ee07f411988af187a0ba4539401382fa00241aa801300362acca658a6306ee478486481c703920014488807300321b9c040401b86aa07bc1bd82fb04f60e844599387005629fa009c001001e0f44009801b06ee075c0138c0300b22f5c01b81810401009e00081fd06aa08ec37d8bf70602071424b938b0d4e1faa00dc355172207bc1bd82fb04f60e84459938700562d92009c00105ce1e9416191a507a208c413580c106de4a7c0b380e9021e002c1cf817f03de016c02b801b18064c7c96980d70262197c03083ad17f6004c99c400f86aa2ac40078027171e532c63381ef06f60bec13d83a1270e0e14015c1130075009e1aa837703fa075c11d8c6700724324619802b00f209440e38c01003a029c04381130221003e623848d014a003c1358b8f005e075c6008c670072044c03c948701d61a049ca400f814a003c63381d703de0dec5c780c102d9003e052848d29961f2c5c780bb06ee07f496082330d021e8c3da948701e204d4a5b400982fa0114007804700120b3c1498b4904e2193c0134009801207bc0258b4918ce00e413880a3057a1e8c08f404ba31e0f445a5403998ce532c01c8b8f01d245bc08c8c00801309ec02582590011012e13d8f7b03660e2c21a83c4808f2ac452782710c9a009c023827b21c2096418c4047949e09c4558864d004e07bc0d68ab32996298c8b78a7f02320a32013c001247a02d433d8f44801f011418581ff008e2acc52794cb04e2298c007923d016a3d2a007c30b156645bc0078437004d011e0ff8047009e012c1a483e6809f00041858b4b06e609e414b85e303fe1ed48d282bd1a0248f405a86791676338421f829c80970a5c0ff8a8907ce2cd4083827b096a065a023c1ff036a028c02f804701c6041c02580691771012e124829703fe1cb413d8439061a4dd418c8e44808f09c43dd87a9023e09641704045947e2afc8c7827101462bbc18581ff06ae017c572827b008a1ed43dd91a10f52047c12b8b7706a50116071810700d22b3a020c00106322a1c58f80a3069a007c60683df27de082c3dd883b0f2e11441a786c4807f2a6462382cf1892091c57240358686200c158403380022ab464a83d323220bd4a6c8a7f034e1bf403140259746551c012885c800f1c0c1ac80068063092439681b50932055c2a28173088214942768031053604cc02580fc806314941ec88bb057100b61c383d48047000424c81d5039d0086124843902a6068416888cd0209005e124800107020964032843903321cbc25488b726ea41bc9d980171b5e02840f681f105fe06da00ed2eb003a0f641f184f10056008a00ed2eb064a0e6c8349537014e128400e802b11761362007c2490872068439681ff0d1e002c13d9537005a11ea005c033000d000601a80310042003c005817f0002085402340358082069c010800f006a000410a8ab30262066c18b8c02806300840078035000208540184021806a0d9c020800f000218cc01f804f0d02011401086d10c8e189c1788234808b003c01f8553006a0d9c30e4021801e154c01a83450016008407d8569008205fc000893d01f22c54028804502c5014601a83670016008407d8569001e1ed43db91a110161d6492287030245013e007803f0aa600d41a2800b004203ec1b38569008205fc000875b117e1edc8d594f702c61e7c66581030dd6191c9218045819648f201fc00b040605f401a800f068a008407d83670ad20104661803f0eb6211c46382f70f3629fc92288e506fe298c0ca8a4e807f000431986812912002c101817d006a0d9c0078cc300aa011454c88b10a9e293c3108267007e298a022c00b040605f401a800f068a008407d817f000218cc10a866b149e09b4028870306120bfc1bf9247077a515ca388428808300d400783450016008407d817f03d20004319804106ce0114423838f0d02202c8d5804f0b4201543238739052a1bac54c83bd00ba025a02ad2af0001013e01a800f068a0d9c005838f101646ac3db802101f615a411187050e0e211c3568a7312fe023431c80b2808b002c101817d006a003c02082f9008901060208035000208540dc40418492002c1018cc302fe07a411380010c6601041de809724b612e4199805c808f032c5594041801e00d40058227000208541778055009e01046248ab3116219145a58361008d01560078001042a00d41b180550a6e2aca02ac035000208545de88cf14ed013e00082151721011e0178c028083003c01a800b044e000410a8bbd14ee1afc0278361005e2e7a007c00b044e000410a8c67008e00d4005802101f6089c000856906ce2f5403588d1067e202c5f287b70d022ac4020809d001e16ea023c00b044e000410a8c67006a01541a1800b004203ec1138001042a15a40238667030a088a023c03506ce0154005802101f615a4101817d008e0d0c11380010c660bfc1bf806716922394136880900a24684381875b248e515c34081cd01e61b42033c24904fa0bfc0e580210016000470e82ab013a19ac03884af1f1e1f940ad811c80ab002c1138ab0808f00d40058227000208541a180410f6a1edc8d0880b29660f4c63380350016008407d82270ad20d9c3ac8b8f033e3002020c0350016089ca488c46806b))) (q (ReplayFast.packedGroup 6 0xe0c06880010012002c0028a9904e6001c5598367065a2ac41d2800d067e29cc14081c2801b000c00080090016001454c8273000e2acc1b3832d15620e9413b81fd1abe043c1c180d12a6a20243fd8d6314fe0bdcabc40078002000c0028a99001600241398007156222c41968a4f06c650a4531400780060e1c3a98001000a2a64004800b053e0f545318a4f06c6014a002c00b00020024139800514c6001c559800d07a6464419e82db077629fa006c0010006001c559800514c6002c004827302ae20343d4871324b605ac323809b04c2047c09e8a4e800f0004001800514c6002c004827302f6055c3418007003a0cc2003c00b000606840ab82db00765362002c00302f60344002400180160d0c001817b02ae0004009800f02de036c008817f001a00540038b79002e09a42b482170c6e020a00ac15f079205ac05680430622005200bc00302f6003c06d800100323122007c0010026002c1a1800302f6055c007801b075a0e6c14882170d02007400f880b02ca0f4c5b28b9120d6005c03b803d06f1007e148839b0006055c01183ad00160d0c3db82e7003e1c4c22e8221032e496c1bc85e3020602fa00fc291073618440018157006e00a463380ab004100761b395350ad23f3200dc00f0002002c1a1800302f6055c0038b7906c60f4c404880b2342006462480352986041c10b8bb902e601341d48121188d0066005834300022de41e9880b23561edc1b1801300060e1c00c83d5188e154ca7b8c59295614dc64f81030c8e1bac5dc809b2315006600380b5247a0b3c1088f4a801f0004001817b001e001400c8c49053e50a41674019800605ec00280190002004c005834306ce54d400e8bb91f9e006a00ec0030706002c2dd92052479006e0018157045a05ec00280191cee0c6c40687a910161edc000800f0026002c1a1801b193e057408f8c470206096441b401b800605ec002809b054e48f200cc0010026002c1a1800302f61a043548c4906ce54d4404880b23421edc3ad85190ad205843a2821702062ee424c817302120952002c1570046485c1d5829103f20c340c18004801f000c0ab800700460eac14881f9092e060c00740138016000c0bd8157004e007c139833901a20e0c37d86a703fa001ca1a8911017a0062000c00b000605eca4887b7101605940098001004e007c13986fb00350006009800b29221edc40581650f761ea446780a506860e4ca9a80008027002c467800302f602ec06d82bf00250006178802508861234000801d0026006c106830c804b03c403c814704b2435a005c00302f6002c5438039181a1d1c246855105263054012803f16de02a458f802d06ba305c11586472a8a1bacaa38ba3237208dc20b87b517ba02ec8d08d172986085a012c00302f6002c5438039181a0a4c60a80310082041c0124041800605ec0058039006201040fe8a87181a0a4c60a835d00f2357c087838301a252dc3dc87b103c648140d5814b03f2140c07e4031800605ec0058a87007230341498c15053e01144378030808b000c1c18d5f01a205ec0058a87007230341498c1502ae085c02293ef23720d740fe83a517464e0c18783270a4e551a022c00302f6002c5438039181a0a4c60a829f182e1ed48d08d7317ba000c068817b001600e4606848d0e8e1bec00f80b51e8100e6001817b150e002c0ab83ad042e00e460a82e7092e22fc3d283ab007e2dbc08f94c30136305c389816a8073000c0bd8157075a085c0118a8700161cb403b80210032305c32386730cda00e42b48b1f01b6028c1a6826516dd0036397872d00090006000800c807f000408d403b8492233201cc001055100de0008206803f000400f402f8002031a015c001017100a600092d2804f00043384023849212e200ec00118c5006e0008bfc802700045c5400f80023182005c001182500260008aac800f0004621400580021e02001c2490002000c0be8aad15da00140038c63061607bc3d681d718c21a045c582c301820dbc12e91a5168a016c4598bfc800f000455683d1057a31843da83d7168a038c083800a800b00040018c4302fa2bb4556800518c600240038b8b05961f0c3db91b9001701a45e74007800205f40018aad15da310c0028009052e09e42f1835703fe318c052837700520c7405a86790f6a3384102824b234a4684120824305ba0b640038c4e80130004001817d18c6310c5768aad18c20d7c664824716890016000830b03de075c6308b8b29f603041b787b5234a340402d83f301d1000e0be800900060c2c13c83d70052191c002800f00162acca658a62801f00ac624400b84f2191c01481ff0616063c5c8800b296e1ed48d288b329762d92005c10700d22d62002ca3f15e22b94aa08aca800705f40048355001e28fc577829315ca000c0eb81ef06f60bec565827b11660e8413582f1270e004c182921a80072bbc51f829315ca0b0c8d0801b000600141a986fb17ee0124353810c80072bc4577800301d20d4c2b4842480070004005839f02fe125c03d802303aa0e9c0488002803709245788aef147e0a4c57282c323422b2c135868306e2530c3ab80e90e06004c0bf930d000b007409380050759004e21c81a104f622cc6ec8dd7001641a49fa400f801205f4007801300360a4c0138c49007e00aea658b78804f003c00d85530526) (q (ReplayFast.packedGroup 2 0x2c0028a99001e0034531868304e60d9c1968ab106ba12340bd8157101220348d087a90f2e530c3ab86c3042e1c0c32380892a8a05fc00880791baa02ec01583e1012a02ba008c35902de00ba007c48d04e6293c05a82b707d6193c405880d10721ea43cb845101e21b141d9807d0c3601bc7b4400d8006) (ReplayFast.packedGroup 1 0x6002c000800904e6001454c800715660d9c1968ab1001e003453180330002000c0038ab30012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39375 : (runProg 6 (evenMask 217) (s39375,get4 s39375 0) p39375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h60 h64 h72 h76 h78 h80 h84 h88 h103 h104 h106 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39375 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,Z7307,(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),Z4691,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,(R (R Z5705 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u49 Z2589 49),Z6548,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3810,(R Z7540 u104 104),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u93 Z1287 93),(R Z5136 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5984 u88 88),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2787,Z6722,Z2787,Z2787⟩⟩,⟨⟨Z455,Z4214,(R Z7705 u104 104),Z455⟩,⟨(R u84 Z1444 84),Z5434,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2241,Z6146,Z2241,Z2241⟩,⟨(R Z2994 u124 124),(R Z6868 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4458 u60 60) u124 124),(R Z7822 u64 64),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1592 93),Z5576,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2424 109),Z6392,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3312 u124 124),(R Z7083 u88 88),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,Z7346,(R u65 Z32 65)⟩,⟨Z1139,(R (R Z4722 u60 60) u124 124),Z1139,Z1139⟩,⟨Z1858,(R (R Z5776 u60 60) u124 124),Z1858,Z1858⟩,⟨(R Z2651 u20 20),Z6582,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z255,Z3850,(R Z7589 u104 104),Z255⟩,⟨Z1330,(R Z5179 u78 78),Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z6016,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2827 103),(R Z6756 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z555,Z4252,(R Z7741 u104 104),Z555⟩,⟨(R u93 Z1486 93),Z5464,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2301 45),Z6194,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3048 u124 124),Z6923,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z906 u20 20),Z4507,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1654 u88 88),Z5599,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2492 49),Z6430,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3390,(R (R Z7117 u64 64) u88 88),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3697,Z7390,(R u65 Z65 65)⟩,⟨Z1170,(R Z5088 u78 78),Z1170,Z1170⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5810,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2719 113),(R Z6622 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3883,(R Z7643 u88 88),(R u8 Z308 8)⟩,⟨Z1359,Z5220,Z1359,Z1359⟩,⟨(R u106 Z2182 106),Z6060,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2859,(R Z6818 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4359 u60 60) u124 124),(R Z7771 u104 104),(R u12 Z579 12)⟩,⟨(R u29 Z1502 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),(R Z6248 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3195,(R (R Z6974 u88 88) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R Z960 u20 20),Z4556,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u106 Z1752 106),Z5639,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2520 113),(R Z6468 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3460,(R Z7162 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R Z7509 u88 88),(R u1 Z102 1)⟩,⟨Z1203,(R Z5111 u78 78),Z1203,Z1203⟩,⟨Z1969,(R (R Z5869 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2771,Z6668,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z365 8),(R Z4151 u78 78),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u8 Z365 8)⟩,⟨Z1405,Z5279,Z1405,Z1405⟩,⟨Z2219,(R Z6098 u64 64),Z2219,Z2219⟩,⟨(R u113 Z2928 113),Z6849,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4411 u60 60) u124 124),(R Z7800 u104 104),(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),Z5526,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z6352,Z2382,Z2382⟩,⟨Z3245,(R Z7008 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u84 Z1029 84),Z4608,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u103 Z1808 103),(R (R Z5669 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2552 113),(R Z6502 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3505,(R Z7235 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,Z7314,(R u65 Z20 65)⟩,⟨Z1095,(R (R Z4698 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1835,(R (R Z5714 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u113 Z2603 113),Z6556,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,Z3821,(R Z7544 u104 104),Z194⟩,⟨Z1304,(R Z5148 u78 78),Z1304,Z1304⟩,⟨Z2044,Z5992,Z2044,Z2044⟩,⟨Z2809,Z6731,Z2809,Z2809⟩⟩,⟨⟨(R u106 Z495 106),Z4231,(R Z7709 u104 104),(R u106 Z495 106)⟩,⟨(R u29 Z1469 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2251 12),Z6154,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3017,(R Z6880 u64 64),Z3017,Z3017⟩⟩,⟨⟨Z830,Z4467,Z7844,Z830⟩,⟨Z1606,Z5580,Z1606,Z1606⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6404 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3319,(R Z7087 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3653,(R Z7361 u64 64),(R u1 Z37 1)⟩,⟨(R Z1144 u88 88),(R (R Z4727 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1865 u104 104),Z5784,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u84 Z2661 84),Z6596,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z267,Z3861,(R Z7607 u104 104),Z267⟩,⟨Z1342,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1342,Z1342⟩,⟨(R u106 Z2166 106),Z6024,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u103 Z2833 103),(R Z6767 u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z559 u76 76),Z4326,(R Z7745 u104 104),(R Z559 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),(R Z6204 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6946,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z921 84),Z4519,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5612,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z6440,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3395,(R Z7129 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,Z7492,(R u65 Z69 65)⟩,⟨Z1186,(R Z5096 u78 78),Z1186,Z1186⟩,⟨Z1940,(R (R Z5815 u60 60) u124 124),Z1940,Z1940⟩,⟨Z2736,Z6630,Z2736,Z2736⟩⟩,⟨⟨(R u103 Z342 103),Z3935,(R Z7648 u88 88),(R u103 Z342 103)⟩,⟨Z1370,Z5229,Z1370,Z1370⟩,⟨(R u106 Z2186 106),Z6068,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2868,(R Z6822 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4367,(R (R Z7775 u64 64) u104 104),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5506 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),Z6260,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3205,(R Z6980 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u84 Z969 84),Z4576,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u106 Z1756 106),(R (R Z5644 u60 60) u124 124),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2524 49),(R Z6476 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R Z7180 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,Z7516,(R u65 Z116 65)⟩,⟨Z1210,(R Z5115 u78 78),Z1210,Z1210⟩,⟨Z1975,Z5954,Z1975,Z1975⟩,⟨Z2775,Z6680,Z2775,Z2775⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4174 u78 78),(R (R Z7677 u64 64) u88 88),(R (R u8 Z374 8) u16 16)⟩,⟨Z1409,(R (R Z5300 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2223,Z6116,Z2223,Z2223⟩,⟨Z2942,Z6853,Z2942,Z2942⟩⟩,⟨⟨(R Z746 u16 16),Z4419,(R Z7806 u104 104),(R Z746 u16 16)⟩,⟨(R u29 Z1564 29),Z5533,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),Z6362,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3263,(R (R Z7015 u64 64) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z4614,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1819,(R (R Z5677 u60 60) u124 124),Z1819,Z1819⟩,⟨(R u113 Z2556 113),Z6516,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3531,(R Z7249 u104 104),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R Z7333 u88 88),(R u65 Z24 65)⟩,⟨Z1108,Z4704,Z1108,Z1108⟩,⟨Z1840,(R (R Z5744 u60 60) u124 124),Z1840,Z1840⟩,⟨(R u113 Z2613 113),(R Z6567 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R Z7556 u64 64),(R u65 Z226 65)⟩,⟨Z1315,(R Z5155 u78 78),Z1315,Z1315⟩,⟨(R u8 Z2049 8),(R Z6000 u104 104),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u103 Z2816 103),Z6739,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4242 u60 60) u124 124),Z7725,(R u12 Z513 12)⟩,⟨(R u29 Z1473 29),Z5445,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 Z2270 106),(R Z6168 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3038,(R Z6889 u88 88),Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4479,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5585 u60 60) u124 124),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u80 Z2468 80),Z6414,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3328,Z7091,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R Z7370 u104 104),(R u1 Z41 1)⟩,⟨Z1148,Z4732,Z1148,Z1148⟩,⟨(R Z1869 u104 104),Z5788,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u84 Z2670 84),(R Z6604 u104 104),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3874,(R Z7622 u64 64),(R (R Z295 u72 72) u78 78)⟩,⟨Z1348,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1348,Z1348⟩,⟨(R u106 Z2174 106),Z6034,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2843,Z6772,Z2843,Z2843⟩⟩,⟨⟨(R Z563 u76 76),Z4336,Z7749,(R Z563 u76 76)⟩,⟨(R u93 Z1494 93),Z5476,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z6224,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6951 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z925 84),Z4539,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5616,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6452 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3434,Z7138,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3729,(R Z7501 u88 88),Z88⟩,⟨Z1193,(R Z5100 u78 78),Z1193,Z1193⟩,⟨Z1947,Z5859,Z1947,Z1947⟩,⟨Z2754,Z6644,Z2754,Z2754⟩⟩,⟨⟨(R u103 Z346 103),(R Z4124 u78 78),(R Z7655 u88 88),(R u103 Z346 103)⟩,⟨Z1383,Z5245,Z1383,Z1383⟩,⟨Z2197,Z6076,Z2197,Z2197⟩,⟨(R (R Z2889 u88 88) u104 104),Z6832,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4379,Z7784,(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1510 29),Z5511,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),Z6272,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3209,Z6990,Z3209,Z3209⟩⟩,⟨⟨Z980,Z4583,Z980,Z980⟩,⟨(R Z1786 u39 39),Z5648,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2528 49),(R Z6484 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3491,(R Z7207 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,Z7525,(R u65 Z126 65)⟩,⟨(R u8 Z1217 8),(R Z5123 u78 78),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u103 Z2019 103),Z5962,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2779,Z6704,Z2779,Z2779⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4184 u78 78),(R (R Z7687 u64 64) u88 88),(R (R u8 Z379 8) u16 16)⟩,⟨Z1413,(R (R Z5311 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2230,(R Z6124 u88 88),Z2230,Z2230⟩,⟨(R (R Z2970 u42 42) u60 60),(R Z6857 u104 104),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u80 Z756 80),Z4432,(R (R Z7811 u64 64) u104 104),(R u80 Z756 80)⟩,⟨(R u29 Z1568 29),Z5542,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6370 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3298,Z7029,Z3298,Z3298⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z4620,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1823,(R (R Z5695 u60 60) u124 124),Z1823,Z1823⟩,⟨Z2575,(R Z6532 u64 64),Z2575,Z2575⟩,⟨Z3542,(R Z7264 u64 64),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R (R Z7342 u64 64) u88 88),(R u65 Z28 65)⟩,⟨Z1119,Z4714,Z1119,Z1119⟩,⟨Z1848,Z5757,Z1848,Z1848⟩,⟨(R u113 Z2617 113),Z6574,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,Z3843,(R (R Z7570 u88 88) u104 104),Z244⟩,⟨Z1323,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1323,Z1323⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6008,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2820,Z6748,Z2820,Z2820⟩⟩,⟨⟨Z531,Z4247,Z7734,Z531⟩,⟨(R u29 Z1477 29),Z5455,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),Z6184,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3044,(R Z6909 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4502 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1642 80),Z5593,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2480 80),Z6422,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3337,(R Z7099 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R Z7375 u104 104),(R u1 Z45 1)⟩,⟨Z1158,(R Z5064 u78 78),Z1158,Z1158⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5806,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2682 49),(R Z6612 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3879,(R (R Z7635 u88 88) u104 104),(R (R Z299 u72 72) u78 78)⟩,⟨Z1355,Z5213,Z1355,Z1355⟩,⟨(R u106 Z2178 106),(R Z6053 u88 88),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2850,(R Z6798 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u12 Z569 12),Z4354,(R Z7758 u64 64),(R u12 Z569 12)⟩,⟨(R u93 Z1498 93),Z5495,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),Z6240,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3180 u64 64),Z6955,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z936,Z4547,Z936,Z936⟩,⟨(R Z1736 u42 42),(R (R Z5622 u60 60) u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2516 113),(R Z6460 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3454,(R Z7146 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R Z7505 u88 88),(R u1 Z92 1)⟩,⟨(R Z1197 u88 88),(R Z5104 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1956,Z5864,Z1956,Z1956⟩,⟨Z2764,Z6654,Z2764,Z2764⟩⟩,⟨⟨(R u8 Z357 8),(R Z4135 u78 78),(R (R Z7661 u88 88) u104 104),(R u8 Z357 8)⟩,⟨Z1400,Z5271,Z1400,Z1400⟩,⟨Z2211,Z6084,Z2211,Z2211⟩,⟨Z2893,Z6842,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4406,(R Z7796 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),Z6288,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3234 u64 64),(R Z7000 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z1019 84),Z4599,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u103 Z1796 103),Z5652,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2532 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3498,(R Z7229 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,Z7534,(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),(R Z5129 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5976,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2783,Z6714,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z441 65),Z4198,(R Z7696 u64 64),(R u65 Z441 65)⟩,⟨(R u12 Z1425 12),Z5426,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2237,Z6134,Z2237,Z2237⟩,⟨(R u106 Z2989 106),(R Z6861 u104 104),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z776,Z4446,(R (R Z7816 u64 64) u104 104),Z776⟩,⟨(R u93 Z1582 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2420 109),Z6380,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3305,(R Z7052 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z4682 u60 60) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1827,(R (R Z5699 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2579 49),(R Z6540 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3569,(R Z7277 u64 64),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R Z7308 u88 88),(R u1 Z11 1)⟩,⟨(R u93 Z1082 93),Z4692,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,(R (R Z5706 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u49 Z2590 49),Z6550,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3811,(R Z7541 u104 104),(R u84 Z177 84)⟩,⟨(R u93 Z1292 93),(R Z5139 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2029 103),Z5986,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2796,(R Z6723 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z459,Z4215,(R Z7706 u104 104),Z459⟩,⟨(R u84 Z1450 84),Z5437,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2242,Z6148,Z2242,Z2242⟩,⟨Z2999,Z6871,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z4459 u60 60) u124 124),Z7825,(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u93 Z1593 93),Z5577,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z6396,Z2435,Z2435⟩,⟨(R Z3313 u124 124),Z7084,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R Z7352 u64 64),(R u65 Z34 65)⟩,⟨Z1140,(R (R Z4723 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1859,Z5778,Z1859,Z1859⟩,⟨(R (R Z2652 u20 20) u60 60),Z6584,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z261 8),Z3854,(R Z7597 u104 104),(R u8 Z261 8)⟩,⟨Z1332,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1332,Z1332⟩,⟨(R u109 Z2128 109),Z6018,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2829 103),Z6757,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z556,Z4314,(R Z7742 u104 104),Z556⟩,⟨(R u93 Z1487 93),Z5467,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2303 45),Z6196,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3049 u124 124),(R Z6924 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z907 u20 20),Z4510,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5605 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),Z6432,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3392,Z7118,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,(R Z7394 u64 64),(R u65 Z66 65)⟩,⟨Z1171,(R Z5089 u78 78),Z1171,Z1171⟩,⟨Z1924,(R (R Z5811 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u113 Z2720 113),(R Z6624 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3884,(R (R Z7644 u88 88) u104 104),(R Z326 u39 39)⟩,⟨Z1360,Z5221,Z1360,Z1360⟩,⟨(R u106 Z2183 106),Z6062,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z2864 u64 64),(R Z6819 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4364,(R Z7772 u104 104),(R u12 Z580 12)⟩,⟨(R u29 Z1503 29),Z5501,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2326 109),Z6252,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3196,(R Z6975 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z962,Z4567,Z962,Z962⟩,⟨(R u106 Z1753 106),(R (R Z5640 u60 60) u124 124),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2521 113),(R Z6470 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3462,Z7165,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,(R Z7510 u88 88),(R u1 Z103 1)⟩,⟨(R u8 Z1204 8),(R (R (R Z5112 u60 60) u78 78) u124 124),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1971 u104 104),(R (R Z5870 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2772,(R Z6672 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z366 8),(R Z4152 u78 78),(R Z7667 u88 88),(R u8 Z366 8)⟩,⟨Z1406,Z5281,Z1406,Z1406⟩,⟨Z2220,(R Z6100 u64 64),Z2220,Z2220⟩,⟨(R u113 Z2933 113),Z6850,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4414,(R Z7801 u104 104),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),Z5527,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),(R Z6354 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3258,(R Z7009 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u84 Z1030 84),(R (R Z4610 u60 60) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u103 Z1809 103),Z5674,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),(R Z6504 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3506,(R (R Z7237 u64 64) u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R Z7320 u88 88),(R u65 Z21 65)⟩,⟨Z1096,(R (R Z4699 u60 60) u124 124),Z1096,Z1096⟩,⟨Z1836,Z5719,Z1836,Z1836⟩,⟨(R u113 Z2604 113),Z6560,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R (R Z7545 u64 64) u104 104),(R u1 Z195 1)⟩,⟨Z1307,(R Z5151 u78 78),Z1307,Z1307⟩,⟨(R u8 Z2045 8),Z5994,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2810 u39 39),Z6732,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u106 Z505 106),Z4238,(R Z7710 u104 104),(R u106 Z505 106)⟩,⟨(R u29 Z1470 29),Z5441,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2260 12),Z6156,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3018,(R Z6882 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4470,Z7846,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1617,(R (R Z5581 u60 60) u124 124),Z1617,Z1617⟩,⟨(R (R Z2459 u16 16) u64 64),Z6408,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3325,Z7088,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,(R Z7362 u104 104),(R u1 Z38 1)⟩,⟨(R Z1145 u88 88),(R (R Z4728 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1866 u104 104),Z5785,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u84 Z2664 84),(R Z6598 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z283,Z3866,(R Z7608 u104 104),Z283⟩,⟨Z1343,(R Z5186 u78 78),Z1343,Z1343⟩,⟨(R u106 Z2170 106),(R Z6026 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2835,Z6768,Z2835,Z2835⟩⟩,⟨⟨(R Z560 u76 76),Z4330,(R Z7746 u104 104),(R Z560 u76 76)⟩,⟨(R u93 Z1491 93),Z5471,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z6208,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6947 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z922 84),Z4520,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5613,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),Z6444,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3399,Z7135,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3721,(R Z7493 u104 104),(R u65 Z70 65)⟩,⟨Z1187,(R Z5097 u78 78),Z1187,Z1187⟩,⟨Z1943,Z5853,Z1943,Z1943⟩,⟨Z2748,Z6632,Z2748,Z2748⟩⟩,⟨⟨Z343,(R (R Z3963 u60 60) u124 124),(R (R Z7651 u64 64) u88 88),Z343⟩,⟨Z1375,(R (R Z5232 u60 60) u124 124),Z1375,Z1375⟩,⟨(R u106 Z2187 106),(R Z6070 u104 104),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2871,(R (R Z6828 u64 64) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4370,Z7776,(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z5507 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),(R Z6262 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3206,(R (R Z6981 u64 64) u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4578 u60 60) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u106 Z1758 106),Z5645,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2525 49),(R Z6478 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3467,Z7181,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,Z7522,(R u65 Z117 65)⟩,⟨(R u8 Z1211 8),(R Z5118 u78 78),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z1976 u104 104),Z5956,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2776,(R Z6688 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4176 u78 78),(R Z7680 u88 88),(R (R u8 Z375 8) u16 16)⟩,⟨Z1410,Z5302,Z1410,Z1410⟩,⟨Z2224,Z6118,Z2224,Z2224⟩,⟨Z2946,Z6854,Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),Z4422,(R (R Z7807 u64 64) u104 104),(R Z747 u16 16)⟩,⟨(R u29 Z1565 29),Z5536,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),Z6364,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3292,Z7016,Z3292,Z3292⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4615,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1820,Z5678,Z1820,Z1820⟩,⟨(R u113 Z2557 113),Z6520,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3534,(R Z7256 u64 64),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R (R Z7335 u88 88) u104 104),(R u65 Z25 65)⟩,⟨Z1111,(R (R Z4710 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1843,(R (R Z5747 u60 60) u124 124),Z1843,Z1843⟩,⟨(R u113 Z2614 113),(R Z6568 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3827,Z7559,(R u65 Z227 65)⟩,⟨Z1316,(R Z5159 u78 78),Z1316,Z1316⟩,⟨(R u8 Z2050 8),Z6002,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2817,(R Z6740 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4243 u60 60) u124 124),(R Z7729 u64 64),(R u12 Z518 12)⟩,⟨(R u29 Z1474 29),Z5448,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2273,Z6172,Z2273,Z2273⟩,⟨Z3041,(R Z6893 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4491,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5588,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u80 Z2471 80),Z6416,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3331,Z7092,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R Z7371 u104 104),(R u1 Z42 1)⟩,⟨Z1152,(R Z5059 u78 78),Z1152,Z1152⟩,⟨(R Z1870 u104 104),Z5802,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u84 Z2673 84),(R Z6606 u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z296 u72 72),Z3875,Z7625,(R Z296 u72 72)⟩,⟨Z1349,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1349,Z1349⟩,⟨(R u106 Z2175 106),Z6046,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2844,Z6773,Z2844,Z2844⟩⟩,⟨⟨Z564,Z4346,Z7751,Z564⟩,⟨(R u93 Z1495 93),Z5477,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),Z6228,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6952,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z926,(R (R Z4542 u60 60) u124 124),Z926,Z926⟩,⟨Z1712,Z5619,Z1712,Z1712⟩,⟨(R u113 Z2513 113),(R Z6454 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3439,Z7139,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R Z7502 u88 88),(R u1 Z89 1)⟩,⟨Z1194,(R Z5101 u78 78),Z1194,Z1194⟩,⟨Z1948,(R (R Z5860 u60 60) u124 124),Z1948,Z1948⟩,⟨Z2757,Z6648,Z2757,Z2757⟩⟩,⟨⟨(R Z347 u72 72),(R Z4130 u78 78),(R Z7656 u88 88),(R Z347 u72 72)⟩,⟨Z1394,Z5248,Z1394,Z1394⟩,⟨Z2198,Z6078,Z2198,Z2198⟩,⟨(R (R Z2890 u88 88) u104 104),Z6839,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4384,(R Z7786 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1527 93),Z5512,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),Z6276,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3211,(R Z6993 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z988,Z4584,Z988,Z988⟩,⟨(R Z1788 u39 39),Z5649,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2529 49),(R Z6486 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3493,(R Z7215 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R Z7530 u64 64),(R u65 Z127 65)⟩,⟨(R u8 Z1221 8),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u103 Z2020 103),Z5966,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2780,(R Z6708 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z406,(R Z4186 u78 78),(R Z7689 u104 104),Z406⟩,⟨Z1414,Z5312,Z1414,Z1414⟩,⟨Z2233,Z6128,Z2233,Z2233⟩,⟨(R u106 Z2978 106),(R Z6858 u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u80 Z757 80),Z4433,(R Z7812 u104 104),(R u80 Z757 80)⟩,⟨(R u29 Z1569 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),(R Z6372 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3299,Z7032,Z3299,Z3299⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z4678,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1824,Z5696,Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z6534,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3545,(R Z7265 u104 104),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3639,Z7343,(R u65 Z29 65)⟩,⟨Z1127,Z4716,Z1127,Z1127⟩,⟨Z1852,(R (R Z5758 u60 60) u124 124),Z1852,Z1852⟩,⟨Z2628,Z6576,Z2628,Z2628⟩⟩,⟨⟨Z247,Z3847,(R Z7576 u88 88),Z247⟩,⟨Z1327,(R Z5163 u78 78),Z1327,Z1327⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6010,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u103 Z2821 103),(R Z6752 u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z538,Z4248,Z7735,Z538⟩,⟨(R u29 Z1483 29),Z5458,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2298 45),(R Z6186 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3045,Z6912,Z3045,Z3045⟩⟩,⟨⟨Z883,(R (R Z4503 u60 60) u124 124),Z883,Z883⟩,⟨(R u80 Z1644 80),(R (R Z5595 u60 60) u124 124),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2482 u104 104),Z6424,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3339,(R Z7106 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R (R Z7376 u64 64) u104 104),(R u65 Z62 65)⟩,⟨Z1164,(R Z5067 u78 78),Z1164,Z1164⟩,⟨(R u109 Z1905 109),Z5807,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),(R Z6614 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,Z3880,(R Z7636 u88 88),Z300⟩,⟨Z1356,Z5216,Z1356,Z1356⟩,⟨(R u106 Z2179 106),(R Z6054 u88 88),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2852,Z6809,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z573 12),Z4355,Z7761,(R u12 Z573 12)⟩,⟨(R u93 Z1499 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),Z6242,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3181 u64 64),(R Z6958 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z957 u20 20),Z4550,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1737 u42 42),Z5623,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2517 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3455,(R Z7148 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,(R Z7506 u88 88),(R u1 Z99 1)⟩,⟨(R Z1198 u88 88),(R Z5106 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1957,Z5865,Z1957,Z1957⟩,⟨Z2768,Z6656,Z2768,Z2768⟩⟩,⟨⟨(R u8 Z359 8),(R Z4136 u78 78),(R (R Z7662 u88 88) u104 104),(R u8 Z359 8)⟩,⟨Z1401,Z5273,Z1401,Z1401⟩,⟨Z2212,Z6086,Z2212,Z2212⟩,⟨(R u49 Z2895 49),Z6845,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4407,(R Z7797 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),Z5519,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6290 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3235 u64 64),(R Z7001 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z1023 84),Z4602,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u103 Z1797 103),Z5654,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2549 113),Z6494,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3500,(R (R Z7230 u88 88) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,Z3797,Z7537,Z139⟩,⟨(R u29 Z1261 29),(R Z5132 u78 78),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5978,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2784,(R Z6719 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z446 65),Z4206,(R Z7697 u104 104),(R u65 Z446 65)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5427,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2238,Z6136,Z2238,Z2238⟩,⟨Z2990,(R (R Z6862 u64 64) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z813 80),Z4450,(R (R Z7817 u64 64) u104 104),(R u80 Z813 80)⟩,⟨(R u93 Z1583 93),Z5557,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2421 109),Z6382,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3306,Z7054,Z3306,Z3306⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4683 u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1828,Z5701,Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z6542,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3572,(R Z7282 u64 64),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3595,Z7311,(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),Z4694,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,Z5707,Z1833,Z1833⟩,⟨(R u49 Z2591 49),Z6552,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3813,(R Z7542 u104 104),(R u84 Z183 84)⟩,⟨(R u93 Z1293 93),(R Z5142 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,Z5988,Z2041,Z2041⟩,⟨Z2802,Z6724,Z2802,Z2802⟩⟩,⟨⟨(R u12 Z460 12),Z4219,(R Z7707 u104 104),(R u12 Z460 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5438,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2247,Z6150,Z2247,Z2247⟩,⟨Z3011,(R Z6873 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4460 u60 60) u124 124),Z7835,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1594 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2456 u64 64),(R Z6400 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3315 u124 124),Z7085,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3649,(R Z7354 u104 104),Z35⟩,⟨(R Z1142 u88 88),(R (R Z4724 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1860,(R (R Z5780 u60 60) u124 124),Z1860,Z1860⟩,⟨(R (R Z2653 u20 20) u60 60),Z6588,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z262 8),Z3855,(R Z7604 u64 64),(R u8 Z262 8)⟩,⟨Z1336,(R Z5182 u78 78),Z1336,Z1336⟩,⟨(R u106 Z2164 106),Z6020,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u103 Z2830 103),Z6758,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z557,Z4316,(R Z7743 u104 104),Z557⟩,⟨(R u93 Z1488 93),Z5468,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2305 45),Z6200,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3050 u124 124),Z6930,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z908,Z4511,Z908,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5607,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),Z6434,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3393,(R Z7120 u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R Z7489 u88 88),(R u65 Z67 65)⟩,⟨Z1172,(R Z5090 u78 78),Z1172,Z1172⟩,⟨Z1936,Z5812,Z1936,Z1936⟩,⟨Z2731,(R (R Z6626 u64 64) u104 104),Z2731,Z2731⟩⟩,⟨⟨Z340,Z3885,(R Z7645 u88 88),Z340⟩,⟨Z1368,Z5223,Z1368,Z1368⟩,⟨(R u106 Z2184 106),Z6064,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z2866 u64 64),(R Z6820 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u12 Z581 12),Z4365,(R Z7773 u104 104),(R u12 Z581 12)⟩,⟨(R u29 Z1504 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2328 109),Z6254,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3198,(R Z6977 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u84 Z967 84),Z4568,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1754,Z5642,Z1754,Z1754⟩,⟨Z2522,(R Z6472 u88 88),Z2522,Z2522⟩,⟨Z3463,(R Z7176 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R (R Z7511 u64 64) u88 88),(R u1 Z104 1)⟩,⟨Z1205,(R Z5113 u78 78),Z1205,Z1205⟩,⟨(R Z1972 u104 104),Z5871,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2773,Z6674,Z2773,Z2773⟩⟩,⟨⟨(R u8 Z369 8),(R Z4156 u78 78),(R Z7668 u88 88),(R u8 Z369 8)⟩,⟨Z1407,(R (R Z5282 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2221,Z6108,Z2221,Z2221⟩,⟨(R u113 Z2934 113),Z6851,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z724,Z4415,(R (R Z7802 u64 64) u104 104),Z724⟩,⟨(R u29 Z1556 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),(R Z6356 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3260,(R Z7010 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z4611 u60 60) u124 124),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1815,Z5675,Z1815,Z1815⟩,⟨(R u113 Z2554 113),Z6508,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3527,(R Z7240 u104 104),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,Z7323,(R u65 Z22 65)⟩,⟨Z1102,(R (R Z4700 u60 60) u124 124),Z1102,Z1102⟩,⟨Z1837,(R (R Z5722 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z6564,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3824,Z7546,(R u1 Z201 1)⟩,⟨Z1309,(R Z5153 u78 78),Z1309,Z1309⟩,⟨(R u8 Z2046 8),Z5996,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2813 u39 39),(R Z6736 u88 88),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4239,(R (R Z7711 u64 64) u104 104),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1471 29),Z5442,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2263 u42 42) u60 60),Z6160,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R Z3023 u60 60),(R Z6883 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4474,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1627 u16 16),Z5583,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6410,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3326,Z7089,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,Z7364,(R u1 Z39 1)⟩,⟨Z1146,Z4730,Z1146,Z1146⟩,⟨(R Z1867 u104 104),(R (R Z5786 u60 60) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2666,(R Z6600 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z292,Z3868,(R Z7609 u104 104),Z292⟩,⟨Z1345,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1345,Z1345⟩,⟨(R u106 Z2171 106),(R Z6028 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2840,Z6770,Z2840,Z2840⟩⟩,⟨⟨(R Z561 u76 76),Z4332,(R (R Z7747 u64 64) u104 104),(R Z561 u76 76)⟩,⟨(R u93 Z1492 93),Z5472,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z6212,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6949,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z923 84),Z4531,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5614 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6448 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3427,(R Z7136 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,Z7494,(R u65 Z71 65)⟩,⟨Z1190,(R Z5098 u78 78),Z1190,Z1190⟩,⟨Z1945,(R (R Z5854 u60 60) u124 124),Z1945,Z1945⟩,⟨Z2749,Z6636,Z2749,Z2749⟩⟩,⟨⟨(R u103 Z344 103),(R Z4122 u78 78),(R (R Z7652 u88 88) u104 104),(R u103 Z344 103)⟩,⟨Z1380,Z5238,Z1380,Z1380⟩,⟨(R u106 Z2188 106),(R Z6072 u104 104),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2877,Z6830,Z2877,Z2877⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4374,Z7777,(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1508 29),Z5508,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),(R Z6264 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3207,(R Z6984 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4579 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1761,Z5646,Z1761,Z1761⟩,⟨(R u49 Z2526 49),(R Z6480 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3488,Z7202,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R Z7523 u104 104),(R u65 Z118 65)⟩,⟨(R u8 Z1215 8),(R Z5121 u78 78),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u103 Z2015 103),Z5958,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2777,Z6696,Z2777,Z2777⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R (R Z4178 u60 60) u78 78) u124 124),(R Z7683 u88 88),(R (R u8 Z377 8) u16 16)⟩,⟨Z1411,(R (R Z5307 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2225,Z6120,Z2225,Z2225⟩,⟨Z2953,(R Z6855 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R Z748 u16 16),Z4426,(R Z7809 u104 104),(R Z748 u16 16)⟩,⟨(R u29 Z1566 29),Z5537,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),Z6366,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3293,Z7017,Z3293,Z3293⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z4616,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1821,Z5679,Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z6524,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3536,(R Z7257 u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R Z7336 u88 88),(R u65 Z26 65)⟩,⟨Z1114,(R (R Z4711 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1846,(R (R Z5750 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2615 113),(R Z6570 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R Z7567 u88 88),(R u65 Z232 65)⟩,⟨Z1321,(R Z5160 u78 78),Z1321,Z1321⟩,⟨Z2083,Z6004,Z2083,Z2083⟩,⟨Z2818,Z6741,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4244 u60 60) u124 124),(R Z7731 u64 64),(R u12 Z519 12)⟩,⟨(R u29 Z1475 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u106 Z2279 106),Z6180,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3042,(R Z6900 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4492,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5589,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u80 Z2474 80),(R Z6418 u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3333,Z7093,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R Z7372 u104 104),(R u1 Z43 1)⟩,⟨Z1154,(R Z5060 u78 78),Z1154,Z1154⟩,⟨Z1871,Z5803,Z1871,Z1871⟩,⟨(R Z2675 u124 124),(R Z6608 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3877,(R Z7633 u88 88),(R (R Z297 u72 72) u78 78)⟩,⟨Z1353,(R Z5192 u78 78),Z1353,Z1353⟩,⟨(R u106 Z2176 106),Z6048,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2846,(R Z6778 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u12 Z567 12),Z4347,(R Z7753 u64 64),(R u12 Z567 12)⟩,⟨(R u93 Z1496 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),(R Z6230 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,Z6953,Z3158,Z3158⟩⟩,⟨⟨Z927,(R (R Z4543 u60 60) u124 124),Z927,Z927⟩,⟨(R Z1733 u42 42),Z5620,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2514 113),(R Z6456 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3451,(R Z7144 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R Z7503 u88 88),(R u1 Z90 1)⟩,⟨(R Z1195 u88 88),(R Z5102 u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1949,(R (R Z5861 u60 60) u124 124),Z1949,Z1949⟩,⟨Z2762,(R Z6651 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u8 Z354 8),(R Z4132 u78 78),(R (R Z7659 u64 64) u88 88),(R u8 Z354 8)⟩,⟨Z1395,Z5249,Z1395,Z1395⟩,⟨Z2199,Z6080,Z2199,Z2199⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6840 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4388,Z7789,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),Z5515,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6280,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3232 u64 64),Z6994,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u84 Z1017 84),Z4587,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1789,(R (R Z5650 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2530 49),(R Z6488 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3495,(R Z7227 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R Z7531 u104 104),(R u65 Z128 65)⟩,⟨(R Z1223 u20 20),(R Z5125 u78 78),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u103 Z2021 103),Z5968,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2781,(R Z6712 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z408 1),(R Z4188 u78 78),Z7690,(R u1 Z408 1)⟩,⟨(R u12 Z1416 12),Z5421,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2235,Z6130,Z2235,Z2235⟩,⟨Z2979,(R Z6859 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z758 80),Z4435,(R (R Z7814 u64 64) u104 104),(R u80 Z758 80)⟩,⟨(R u93 Z1580 93),Z5553,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),Z6376,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3300,Z7039,Z3300,Z3300⟩⟩,⟨⟨Z1042,Z4679,Z1042,Z1042⟩,⟨Z1825,Z5697,Z1825,Z1825⟩,⟨(R u49 Z2577 49),Z6536,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3563,(R Z7266 u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3641,Z7344,(R u65 Z30 65)⟩,⟨Z1128,Z4719,Z1128,Z1128⟩,⟨Z1853,Z5759,Z1853,Z1853⟩,⟨(R Z2649 u60 60),Z6578,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u8 Z249 8),Z3848,(R (R Z7577 u64 64) u88 88),(R u8 Z249 8)⟩,⟨Z1328,(R Z5164 u78 78),Z1328,Z1328⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6012,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2822,Z6753,Z2822,Z2822⟩⟩,⟨⟨Z550,Z4250,Z7738,Z550⟩,⟨(R u93 Z1484 93),Z5459,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),(R Z6188 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3046 u124 124),(R Z6916 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4504 u60 60) u124 124),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u80 Z1648 80),Z5596,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2490 49),Z6426,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3341,(R (R Z7110 u88 88) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,(R Z7382 u64 64),(R u65 Z63 65)⟩,⟨Z1167,(R Z5069 u78 78),Z1167,Z1167⟩,⟨(R u109 Z1906 109),(R (R Z5808 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),(R Z6616 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3881,(R Z7641 u88 88),(R u8 Z302 8)⟩,⟨Z1357,Z5218,Z1357,Z1357⟩,⟨(R u106 Z2180 106),(R Z6056 u88 88),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2853,(R Z6810 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4357 u60 60) u124 124),(R Z7769 u104 104),(R u12 Z574 12)⟩,⟨Z1500,Z5498,Z1500,Z1500⟩,⟨(R u109 Z2323 109),Z6244,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3182 u64 64),(R Z6971 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z958 u20 20),Z4551,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u106 Z1749 106),Z5624,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2518 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3456,(R (R Z7151 u64 64) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R Z7507 u88 88),(R u1 Z100 1)⟩,⟨(R Z1199 u88 88),(R Z5109 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1967,(R (R Z5866 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2769,Z6660,Z2769,Z2769⟩⟩,⟨⟨(R u8 Z360 8),(R Z4147 u78 78),(R (R Z7663 u88 88) u104 104),(R u8 Z360 8)⟩,⟨Z1402,(R (R Z5274 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2215,Z6088,Z2215,Z2215⟩,⟨(R u113 Z2921 113),(R Z6847 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z692 u16 16),Z4408,(R Z7798 u104 104),(R Z692 u16 16)⟩,⟨(R u93 Z1535 93),Z5522,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6292 u64 64),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3237,Z7002,Z3237,Z3237⟩⟩,⟨⟨(R u84 Z1024 84),Z4604,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u103 Z1798 103),(R (R Z5660 u60 60) u124 124),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2550 113),Z6496,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3501,(R Z7231 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3799,(R Z7538 u64 64),Z141⟩,⟨(R u93 Z1281 93),(R Z5133 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5980,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2785,Z6720,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z447 65),Z4211,Z7698,(R u65 Z447 65)⟩,⟨Z1440,(R (R Z5428 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2239,(R Z6138 u104 104),Z2239,Z2239⟩,⟨(R u106 Z2991 106),Z6863,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4452,Z7818,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1590 93),Z5573,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6384,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3310,Z7066,Z3310,Z3310⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4684 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,(R (R Z5702 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u49 Z2587 49),Z6544,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3575,Z7285,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R Z7312 u104 104),(R u65 Z19 65)⟩,⟨Z1091,Z4696,Z1091,Z1091⟩,⟨Z1834,Z5711,Z1834,Z1834⟩,⟨(R u113 Z2602 113),Z6554,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3818,(R Z7543 u104 104),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1299 93),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u8 Z2043 8),Z5990,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2805,(R Z6730 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u12 Z471 12),Z4220,(R Z7708 u104 104),(R u12 Z471 12)⟩,⟨(R u29 Z1468 29),Z5439,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2249 12),Z6152,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3016,Z6876,Z3016,Z3016⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4463,(R Z7841 u64 64),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1595 93),Z5579,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2457 u16 16),(R Z6402 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3318,Z7086,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z7356,(R u1 Z36 1)⟩,⟨(R Z1143 u88 88),(R (R Z4726 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1864,(R (R Z5783 u60 60) u124 124),Z1864,Z1864⟩,⟨(R (R Z2654 u20 20) u60 60),Z6592,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z263 8),Z3857,(R Z7605 u104 104),(R u8 Z263 8)⟩,⟨Z1341,(R Z5183 u78 78),Z1341,Z1341⟩,⟨(R u106 Z2165 106),Z6022,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u103 Z2832 103),Z6766,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z558,Z4322,(R Z7744 u104 104),Z558⟩,⟨(R u93 Z1489 93),Z5469,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2312 45),(R Z6202 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3051,(R Z6931 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u84 Z920 84),Z4516,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5611,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),Z6436,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3394,(R Z7127 u64 64),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,Z7490,(R u65 Z68 65)⟩,⟨Z1173,(R Z5093 u78 78),Z1173,Z1173⟩,⟨Z1937,(R (R Z5814 u60 60) u124 124),Z1937,Z1937⟩,⟨Z2734,(R (R Z6628 u64 64) u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z341 103),Z3886,(R Z7646 u88 88),(R u103 Z341 103)⟩,⟨Z1369,Z5226,Z1369,Z1369⟩,⟨(R u106 Z2185 106),Z6066,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2867,(R (R Z6821 u88 88) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z585 12),Z4366,(R Z7774 u104 104),(R u12 Z585 12)⟩,⟨(R u29 Z1505 29),Z5505,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,Z6256,Z2329,Z2329⟩,⟨Z3199,(R Z6979 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u84 Z968 84),Z4575,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u106 Z1755 106),Z5643,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2523 49),(R Z6474 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3464,Z7177,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R Z7514 u104 104),(R u65 Z115 65)⟩,⟨(R u8 Z1209 8),(R Z5114 u78 78),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z1974 u104 104),(R (R Z5872 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2774,Z6676,Z2774,Z2774⟩⟩,⟨⟨(R u8 Z372 8),(R Z4167 u78 78),(R Z7674 u88 88),(R u8 Z372 8)⟩,⟨Z1408,Z5299,Z1408,Z1408⟩,⟨Z2222,Z6114,Z2222,Z2222⟩,⟨(R u113 Z2939 113),Z6852,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z745 u16 16),Z4416,(R Z7805 u104 104),(R Z745 u16 16)⟩,⟨(R u29 Z1557 29),Z5530,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),Z6360,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3261,(R Z7011 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u84 Z1035 84),(R (R Z4612 u60 60) u124 124),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1818,Z5676,Z1818,Z1818⟩,⟨(R u113 Z2555 113),Z6512,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3528,Z7241,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R Z7332 u88 88),(R u65 Z23 65)⟩,⟨Z1107,Z4702,Z1107,Z1107⟩,⟨Z1838,(R (R Z5740 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2612 113),(R Z6566 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3825,Z7547,(R u65 Z221 65)⟩,⟨Z1311,(R (R (R Z5154 u60 60) u78 78) u124 124),Z1311,Z1311⟩,⟨(R u8 Z2048 8),(R Z5998 u104 104),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2815,Z6737,Z2815,Z2815⟩⟩,⟨⟨Z512,Z4240,(R Z7717 u64 64),Z512⟩,⟨(R u29 Z1472 29),Z5444,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u106 Z2269 106),Z6164,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3037,Z6887,Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4476,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5584 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6412,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3327,Z7090,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3660,(R Z7369 u64 64),(R u1 Z40 1)⟩,⟨(R Z1147 u88 88),Z4731,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1868,(R (R Z5787 u60 60) u124 124),Z1868,Z1868⟩,⟨(R u84 Z2667 84),(R Z6602 u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3873,(R (R Z7611 u64 64) u104 104),(R (R Z294 u72 72) u78 78)⟩,⟨Z1346,(R Z5188 u78 78),Z1346,Z1346⟩,⟨(R u106 Z2172 106),Z6030,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2841,(R Z6771 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R Z562 u76 76),Z4334,Z7748,(R Z562 u76 76)⟩,⟨(R u93 Z1493 93),Z5475,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z6214,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6950,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z924 84),Z4538,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5615,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6450 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3433,(R Z7137 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z87,Z3724,(R Z7500 u64 64),Z87⟩,⟨Z1191,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1191,Z1191⟩,⟨Z1946,(R (R Z5857 u60 60) u124 124),Z1946,Z1946⟩,⟨Z2750,Z6640,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z345 103),(R Z4123 u78 78),(R Z7653 u88 88),(R u103 Z345 103)⟩,⟨Z1381,(R (R Z5244 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2189,Z6074,Z2189,Z2189⟩,⟨(R Z2887 u104 104),(R Z6831 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4378,(R Z7781 u64 64),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1509 29),Z5510,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),Z6268,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3208,Z6987,Z3208,Z3208⟩⟩,⟨⟨Z979,(R (R Z4580 u60 60) u124 124),Z979,Z979⟩,⟨Z1765,(R (R Z5647 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2527 49),(R Z6482 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3489,(R Z7203 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,Z7524,(R u65 Z125 65)⟩,⟨Z1216,(R Z5122 u78 78),Z1216,Z1216⟩,⟨(R u103 Z2016 103),Z5960,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2778,(R Z6700 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R (R Z4179 u60 60) u78 78) u124 124),(R (R Z7684 u64 64) u88 88),(R (R u8 Z378 8) u16 16)⟩,⟨Z1412,(R (R Z5310 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2229,(R Z6122 u88 88),Z2229,Z2229⟩,⟨Z2964,(R Z6856 u104 104),Z2964,Z2964⟩⟩,⟨⟨(R u80 Z755 80),Z4427,(R Z7810 u104 104),(R u80 Z755 80)⟩,⟨(R u29 Z1567 29),(R (R Z5539 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z6368,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3294,(R Z7026 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u84 Z1039 84),Z4619,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1822,Z5694,Z1822,Z1822⟩,⟨Z2574,Z6528,Z2574,Z2574⟩,⟨Z3540,Z7259,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R Z7341 u88 88),(R u65 Z27 65)⟩,⟨Z1116,(R (R Z4712 u60 60) u124 124),Z1116,Z1116⟩,⟨Z1847,(R (R Z5751 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2616 113),(R Z6572 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R Z7568 u88 88),(R u65 Z233 65)⟩,⟨Z1322,(R Z5161 u78 78),Z1322,Z1322⟩,⟨(R Z2107 u42 42),Z6006,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u103 Z2819 103),(R Z6747 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z522 12),Z4246,(R Z7733 u104 104),(R u12 Z522 12)⟩,⟨(R u29 Z1476 29),Z5452,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6182,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3043,(R Z6905 u88 88),Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4498,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1638 80),Z5592,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2477 80),(R Z6420 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3335,(R Z7094 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R Z7374 u104 104),(R u1 Z44 1)⟩,⟨Z1155,(R Z5061 u78 78),Z1155,Z1155⟩,⟨(R Z1894 u39 39),(R (R Z5804 u60 60) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2681,(R Z6610 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R Z298 u78 78),Z3878,(R Z7634 u88 88),(R Z298 u78 78)⟩,⟨Z1354,Z5208,Z1354,Z1354⟩,⟨(R u106 Z2177 106),Z6050,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2847,Z6797,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z568 12),Z4352,Z7756,(R u12 Z568 12)⟩,⟨(R u93 Z1497 93),Z5479,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),(R Z6232 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3179 u64 64),Z6954,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z934,(R (R Z4544 u60 60) u124 124),Z934,Z934⟩,⟨Z1735,Z5621,Z1735,Z1735⟩,⟨(R u113 Z2515 113),(R Z6458 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3452,(R Z7145 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R (R Z7504 u88 88) u104 104),(R u1 Z91 1)⟩,⟨(R Z1196 u88 88),(R Z5103 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1950,(R (R Z5863 u60 60) u124 124),Z1950,Z1950⟩,⟨Z2763,(R Z6652 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u8 Z356 8),(R Z4134 u78 78),(R (R Z7660 u88 88) u104 104),(R u8 Z356 8)⟩,⟨Z1396,(R (R Z5255 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2209,Z6082,Z2209,Z2209⟩,⟨(R (R Z2892 u88 88) u104 104),Z6841,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4399,(R Z7795 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),Z5516,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2357 109),Z6284,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3233 u64 64),Z6996,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u84 Z1018 84),Z4588,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1791 u39 39),(R (R Z5651 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2531 49),(R (R Z6490 u64 64) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3496,(R Z7228 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,Z7532,(R u65 Z129 65)⟩,⟨Z1254,(R Z5126 u78 78),Z1254,Z1254⟩,⟨(R u103 Z2022 103),Z5974,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2782,Z6713,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z434 65),Z4194,Z7695,(R u65 Z434 65)⟩,⟨(R u12 Z1419 12),Z5425,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2236,Z6132,Z2236,Z2236⟩,⟨(R u106 Z2982 106),(R Z6860 u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u80 Z759 80),Z4436,(R Z7815 u104 104),(R u80 Z759 80)⟩,⟨(R u93 Z1581 93),Z5554,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6378,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3304,(R Z7041 u88 88),Z3304,Z3304⟩⟩,⟨⟨(R u29 Z1044 29),Z4680,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,Z5698,Z1826,Z1826⟩,⟨(R u49 Z2578 49),(R Z6538 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3566,(R (R Z7271 u64 64) u104 104),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7345 u104 104),(R u65 Z31 65)⟩,⟨Z1131,Z4720,Z1131,Z1131⟩,⟨Z1854,Z5775,Z1854,Z1854⟩,⟨(R (R Z2650 u20 20) u60 60),Z6580,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z250 8),Z3849,(R Z7587 u64 64),(R u8 Z250 8)⟩,⟨Z1329,(R Z5178 u78 78),Z1329,Z1329⟩,⟨(R u109 Z2121 109),Z6014,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2823 103),Z6755,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z551,Z4251,(R Z7740 u64 64),Z551⟩,⟨(R u93 Z1485 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2300 45),Z6192,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3047 u124 124),Z6922,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z905 u20 20),Z4506,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u80 Z1651 80),Z5597,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2491 49),Z6428,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3382,(R Z7111 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3679,(R Z7387 u64 64),(R u65 Z64 65)⟩,⟨Z1169,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1169,Z1169⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5809,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2714 113),(R Z6620 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3882,(R (R Z7642 u64 64) u88 88),(R u8 Z306 8)⟩,⟨Z1358,(R (R Z5219 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u106 Z2181 106),Z6058,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2856,(R Z6817 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4358 u60 60) u124 124),(R Z7770 u104 104),(R u12 Z575 12)⟩,⟨(R u29 Z1501 29),Z5499,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2324 109),(R Z6246 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3183,(R Z6973 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R Z959 u20 20),Z4552,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1750,Z5638,Z1750,Z1750⟩,⟨(R u113 Z2519 113),(R Z6466 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3458,Z7152,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R Z7508 u88 88),(R u1 Z101 1)⟩,⟨Z1200,(R Z5110 u78 78),Z1200,Z1200⟩,⟨Z1968,(R (R Z5867 u60 60) u124 124),Z1968,Z1968⟩,⟨Z2770,Z6664,Z2770,Z2770⟩⟩,⟨⟨(R u8 Z363 8),(R Z4150 u78 78),(R (R Z7664 u88 88) u104 104),(R u8 Z363 8)⟩,⟨Z1404,Z5275,Z1404,Z1404⟩,⟨Z2217,Z6092,Z2217,Z2217⟩,⟨(R u113 Z2927 113),(R Z6848 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4410 u60 60) u124 124),(R Z7799 u104 104),(R Z693 u16 16)⟩,⟨Z1553,Z5523,Z1553,Z1553⟩,⟨(R u109 Z2363 109),Z6350,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3242,Z7004,Z3242,Z3242⟩⟩,⟨⟨(R u84 Z1025 84),Z4607,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1799,Z5666,Z1799,Z1799⟩,⟨(R u113 Z2551 113),Z6500,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3503,(R Z7232 u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3800,(R Z7539 u104 104),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u93 Z1286 93),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5982 u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2786,Z6721,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z452 65),Z4212,(R Z7704 u64 64),(R u65 Z452 65)⟩,⟨(R u84 Z1441 84),Z5433,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2240,(R Z6140 u104 104),Z2240,Z2240⟩,⟨(R u106 Z2992 106),Z6864,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R (R Z4457 u60 60) u124 124),Z7820,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1591 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6388,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3311 u124 124),Z7082,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u93 Z1076 93),Z4687,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,Z5703,Z1830,Z1830⟩,⟨(R u49 Z2588 49),Z6546,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3585,(R Z7289 u64 64),Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39375 ok39375)
