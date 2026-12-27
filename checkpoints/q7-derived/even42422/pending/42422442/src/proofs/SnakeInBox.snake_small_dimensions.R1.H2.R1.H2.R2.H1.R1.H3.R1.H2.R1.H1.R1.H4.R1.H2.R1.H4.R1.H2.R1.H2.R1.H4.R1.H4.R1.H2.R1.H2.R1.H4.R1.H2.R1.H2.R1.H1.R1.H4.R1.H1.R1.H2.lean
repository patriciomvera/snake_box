import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s37028 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 1153052362329145452) (lf 57349)) (node (lf 103915728511141) (lf 92368640737296) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845455) (lf 17180876808) (lf 16040845455) (lf 16040845455)) (node (lf 139104127590573) (lf 140750776483848) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9597722763) (lf 3457357) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 7379472340983537303592) (lf 16308936883) (lf 16308936883)) (node (lf 135804653068487) (lf 138001863180310) (lf 135804653068487) (lf 135804653068487)) (node (lf 132506789224625) (lf 96766552866830) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (node (lf 2056383) (lf 9298113871936450363438) (lf 2056383) (lf 2056383)) (node (lf 17248821471) (lf 17181311131) (lf 17248821471) (lf 17248821471)) (node (lf 113039213253971786519593014) (lf 1044949469739221014) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 8412490009117514285188) (lf 13423370312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023060679) (lf 136355548954736) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 1108016360619688046) (lf 15638257831) (lf 15638257831)) (node (lf 9335178535360133824700) (lf 1107993272284790852) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1204363) (lf 3473695) (lf 1204363) (lf 1204363)) (node (lf 61026049810471) (lf 7822230214356251344912) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843385361) (lf 1062934733606715404) (lf 62127843385361) (lf 62127843385361)) (node (lf 110621361578709332567834670) (lf 9076437672385918910476) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 79174300680324) (lf 3408225) (lf 79174300680324) (lf 79174300680324)) (node (lf 12685058213) (lf 138549740404776) (lf 12685058213) (lf 12685058213)) (node (lf 8120967241) (lf 936838892849070116) (lf 8120967241) (lf 8120967241)) (node (lf 2007157) (lf 8560036925811680657422) (lf 2007157) (lf 2007157))) (node (node (lf 10256777044238822162438) (lf 963877532305375248) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980091061) (lf 7896107282434980642868) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 140750642962500) (lf 1876163) (lf 1876163)) (node (lf 9372063017957968363734) (lf 936845490522816548) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8486322024707362447522) (lf 16644333688) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874309) (lf 9150593976835685220424) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 140746883694600) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 9445881521099733975230) (lf 1071984266475061352) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221601413) (lf 3375405) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971407) (lf 8855337954478412857360) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430150867) (lf 1044920335231418382) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 8707610877302113878028) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96216999387275) (lf 3162479) (lf 96216999387275) (lf 96216999387275)) (node (lf 12819292327) (lf 9298275998224501112872) (lf 12819292327) (lf 12819292327)) (node (lf 2056415) (lf 882796796832153638) (lf 2056415) (lf 2056415)) (node (lf 136905641320661) (lf 11811340308) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14966841503) (lf 1144021518340046878) (lf 14966841503) (lf 14966841503)) (node (lf 1144019320927797406) (lf 138550679928886) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7047258149) (lf 1044949473161969744) (lf 7047258149) (lf 7047258149)) (node (lf 17249018103) (lf 1153035864822644772) (lf 17249018103) (lf 17249018103))) (node (node (lf 11879653541) (lf 1117002669690388552) (lf 11879653541) (lf 11879653541)) (node (lf 127557309112518) (lf 9372081032898448162936) (lf 127557309112518) (lf 127557309112518)) (node (lf 136904835670185) (lf 114354578178056) (lf 136904835670185) (lf 136904835670185)) (node (lf 1157564759124345056) (lf 1153049061109858372) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 13356032135) (lf 13356032135)) (node (lf 132503030833321) (lf 94568603549726) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098999269653364932) (lf 138001997414420) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192107217) (lf 1153030365653811212) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44531361882121) (lf 3252619) (lf 44531361882121) (lf 44531361882121)) (node (lf 516157) (lf 9150593961442522431532) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 107763951951940) (lf 8523604055) (lf 8523604055)) (node (lf 9150688575524852891828) (lf 140753058463764) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 29140078370853) (lf 1008900885470511148) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907571875973) (lf 139651399532616) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 1130537662458789992) (lf 15369543845) (lf 15369543845)) (node (lf 2072701) (lf 8560226090190170095654) (lf 2072701) (lf 2072701))) (node (node (lf 15771984011) (lf 1080981571400237142) (lf 15771984011) (lf 15771984011)) (node (lf 7315431437) (lf 107762541953032) (lf 7315431437) (lf 7315431437)) (node (lf 68727060930667) (lf 108863462883336) (lf 68727060930667) (lf 68727060930667)) (node (lf 3383707) (lf 9003056057440805912656) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155655) (lf 3277079) (lf 155655) (lf 155655)) (node (lf 130304007577741) (lf 8264898028930557345808) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978771065159822) (lf 137998104690700) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1135039063399415980) (lf 1107999865461932040) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 7379508369780556333096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135254360342726) (lf 138004547862550) (lf 135254360342726) (lf 135254360342726)) (node (lf 8892402629997261095088) (lf 891790796242731022) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5704425491) (lf 3473791) (lf 5704425491) (lf 5704425491)) (node (lf 1400987) (lf 9150593962542034059310) (lf 1400987) (lf 1400987)) (node (lf 1153045214564942032) (lf 936856485035114564) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 140204444672231) (lf 140753058463766) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 30239724216359) (lf 14228676692) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 139654620758136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 140754334679156) (lf 16577781959) (lf 16577781959)) (node (lf 14093884496544902529118) (lf 1062958375522631750) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142112669538808283150) (lf 100065222246416) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16174948553) (lf 1130537656284774412) (lf 16174948553) (lf 16174948553)) (node (lf 16175194347) (lf 140746883760140) (lf 16175194347) (lf 16175194347))) (node (node (lf 94567664820356) (lf 3514795) (lf 94567664820356) (lf 94567664820356)) (node (lf 1499191) (lf 8265042157312772997160) (lf 1499191) (lf 1499191)) (node (lf 1549304248956272712) (lf 1062939682415673380) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 64329148440629) (lf 1044931880103510030) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1269899) (lf 1116971880478695440) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 8855392017465150701620) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 1130517868967493702) (lf 1892547) (lf 1892547)) (node (lf 9372063017957162926262) (lf 1098975077108449316) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1384489) (lf 16913031292) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 9372081006510169096264) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 936826793187459080) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304359002353) (lf 140753327489132) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1006706695) (lf 3408175) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651750) (lf 9150539902853831098384) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 1071941932995690510) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 891809492638416908) (lf 1974385) (lf 1974385))) (node (node (lf 10671497359) (lf 3309935) (lf 10671497359) (lf 10671497359)) (node (lf 135802505322663) (lf 7896017206044386557996) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728667) (lf 1130517866820010022) (lf 1728667) (lf 1728667)) (node (lf 139104933028069) (lf 96768163627028) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1843345) (lf 900812289283219496) (lf 1843345) (lf 1843345)) (node (lf 680003) (lf 9150485880549023481910) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1130534362313244752) (lf 7852564549) (lf 7852564549)) (node (lf 16712114409) (lf 9076861023945032040484) (lf 16712114409) (lf 16712114409))) (node (node (lf 1044931881915957412) (lf 1144024264971190339) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 614411) (lf 137998238859272) (lf 614411) (lf 614411)) (node (lf 9150634525732254580904) (lf 936838887815544840) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3187075) (lf 1153055658179723332) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134925950983) (lf 3178821) (lf 40134925950983) (lf 40134925950983)) (node (lf 1080961229026328744) (lf 109961766567966) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1098999269653364932) (lf 129752774836244) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192074417) (lf 9002947933666353479692) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1225023080250834952) (lf 3424633) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 516147) (lf 7822230230848925761582) (lf 516147) (lf 516147)) (node (lf 1843423) (lf 114361021718608) (lf 1843423) (lf 1843423)) (node (lf 69827109511283) (lf 140748494503958) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 88253503491431971867082756) (lf 11677491246) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026930679425286276) (lf 136353669906516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986815079) (lf 140754334580840) (lf 7986815079) (lf 7986815079)) (node (lf 1711436586065690684) (lf 9003056034351061729318) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 59926403915789) (lf 1144031966183538774) (lf 59926403915789) (lf 59926403915789)) (node (lf 1495254455284170764) (lf 114359611817992) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 8389533805) (lf 130853695766536) (lf 8389533805) (lf 8389533805)) (node (lf 3260681) (lf 9076861048134287851600) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 1106053) (lf 1106053)) (node (lf 6936768500368374268044) (lf 8855211853688846254096) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223433) (lf 138000521592844) (lf 6510223433) (lf 6510223433)) (node (lf 69826572574827) (lf 140753058463752) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3020038157) (lf 3342681) (lf 3020038157) (lf 3020038157)) (node (lf 33538661720085) (lf 9297969753449839362088) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839167561) (lf 17181925398) (lf 5839167561) (lf 5839167561)) (node (lf 1990771) (lf 1107963581577740302) (lf 1990771) (lf 1990771))) (node (node (lf 30238650327059) (lf 734173610343907344) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548349) (lf 109963242962996) (lf 1548349) (lf 1548349)) (node (lf 827427) (lf 1062957274601717828) (lf 827427) (lf 827427)) (node (lf 136905775308983) (lf 140753998102550) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 88859811084653856798556166) (lf 14362894422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 8855392028460266979400) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 747674506507681800) (lf 1908841) (lf 1908841)) (node (lf 115457101795695841518534718) (lf 140750777352262) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594819598) (lf 117657408552976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16174948497) (lf 738675560569667598) (lf 16174948497) (lf 16174948497)) (node (lf 132507192058031) (lf 792723703766220812) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 17043571204103) (lf 3309923) (lf 17043571204103) (lf 17043571204103)) (node (lf 11437260579116744491030) (lf 9371846801737359360040) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1558312547588390986) (lf 1130537657895387172) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 66528305913909) (lf 1153029266276384782) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 156134677839884) (lf 10940039198) (lf 156134677839884) (lf 156134677839884)) (node (lf 8523341871) (lf 9150593965840568942644) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 1130533262130511942) (lf 1925283) (lf 1925283)) (node (lf 8121147509) (lf 1153029267752779812) (lf 8121147509) (lf 8121147509))) (node (node (lf 57727112224777) (lf 954873083104755784) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047028745) (lf 9150666041026793046100) (lf 7047028745) (lf 7047028745)) (node (lf 136905372803301) (lf 91262015406088) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304358904033) (lf 140753998577782) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1543626759) (lf 3506485) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 9150593946049359642640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 1130538755930636302) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129722695761) (lf 1098975075497836556) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671480967) (lf 3482023) (lf 10671480967) (lf 10671480967)) (node (lf 1499305) (lf 116559775957036) (lf 1499305) (lf 1499305)) (node (lf 15101305045) (lf 1130533259983028262) (lf 15101305045) (lf 15101305045)) (node (lf 136905641074869) (lf 114361021104148) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 319523) (lf 1080956280485314600) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 9150593966940080570422) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1130538760359821392) (lf 16443580645) (lf 16443580645)) (node (lf 1024123) (lf 891809494383247398) (lf 1024123) (lf 1024123))) (node (node (lf 3154468875) (lf 963886881576763476) (lf 3154468875) (lf 3154468875)) (node (lf 7315529803) (lf 16844505096) (lf 7315529803) (lf 7315529803)) (node (lf 109412288176133265261412394) (lf 96768163627016) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3260675) (lf 9076734941847163109446) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205138888510980100) (lf 3342661) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1080961228892078224) (lf 131951999451166) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6376054807) (lf 134150821412884) (lf 6376054807) (lf 6376054807)) (node (lf 141303419347177) (lf 9003056020057410568204) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11879456911) (lf 3219847) (lf 11879456911) (lf 11879456911)) (node (lf 1564861) (lf 117659421818926) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 129754184507500) (lf 14967038111) (lf 14967038111)) (node (lf 69827109511223) (lf 107763951239190) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 99517413531813) (lf 954862087988478004) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504451858498) (lf 131955757547606) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449927751) (lf 1108015261108060268) (lf 7449927751) (lf 7449927751)) (node (lf 141304224653533) (lf 1153055656166457382) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11068532865973856059404) (lf 1144037463741677664) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040730823) (lf 129752774836232) (lf 16040730823) (lf 16040730823)) (node (lf 8389500973) (lf 891820483057057800) (lf 8389500973) (lf 8389500973)) (node (lf 3211535) (lf 1153055658985029712) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 1597573) (lf 1597573)) (node (lf 8707709974640019669132) (lf 95667175669776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223377) (lf 936833944040112140) (lf 6510223377) (lf 6510223377)) (node (lf 69826572574767) (lf 140753461166088) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 368653) (lf 3490139) (lf 368653) (lf 368653)) (node (lf 11363716799950764785684) (lf 116559507521576) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8120885321) (lf 138000521789476) (lf 8120885321) (lf 8120885321)) (node (lf 16443662547) (lf 7674584203072756809742) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447049751) (lf 900799095143686160) (lf 47832447049751) (lf 47832447049751)) (node (lf 499757) (lf 131953475846196) (lf 499757) (lf 499757)) (node (lf 106994141370981130044981282) (lf 1098986071620747332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310323415) (lf 9002758795676143108132) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 127005338443943) (lf 15033983072) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028807) (lf 8265105225299742343240) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642281) (lf 1044912086343319560) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304358887615) (lf 1098992670099800144) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221927) (lf 138548129792016) (lf 131403519221927) (lf 131403519221927)) (node (lf 1080987069898621072) (lf 138000521609230) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17114718443) (lf 1153011673955860492) (lf 17114718443) (lf 17114718443))) (node (node (lf 25840603750407) (lf 3309929) (lf 25840603750407) (lf 25840603750407)) (node (lf 11437512784544503480342) (lf 9150548923247225389096) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2056413) (lf 140748495216676) (lf 2056413) (lf 2056413)) (node (lf 112434676557187077582258228) (lf 8707908115977032499214) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1288063580368977934) (lf 963857187447529502) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 17114325175) (lf 117659958689846) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 1130538759688732742) (lf 1876069) (lf 1876069)) (node (lf 141303956300021) (lf 8707800041680603316260) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 128104447402149) (lf 963880284506996808) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 9150666047623862812768) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 17180033032) (lf 128108474212521) (lf 128108474212521)) (node (lf 141303956250849) (lf 8560226106682844512324) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 4764917767) (lf 3506487) (lf 4764917767) (lf 4764917767)) (node (lf 97318524493969) (lf 9298275985030361579536) (lf 97318524493969) (lf 97318524493969)) (node (lf 64327135043605) (lf 137999849668628) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662138960) (lf 8707745985290935238668) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1187857) (lf 3277173) (lf 1187857) (lf 1187857)) (node (lf 16711590057) (lf 136350985551916) (lf 16711590057) (lf 16711590057)) (node (lf 1826911) (lf 1130537658029604902) (lf 1826911) (lf 1826911)) (node (lf 134705544077493) (lf 140750642249748) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1368227) (lf 11544059948) (lf 1368227) (lf 1368227)) (node (lf 5704818693) (lf 123158724870216) (lf 5704818693) (lf 5704818693)) (node (lf 15906676933) (lf 1130533264412213352) (lf 15906676933) (lf 15906676933)) (node (lf 2072827) (lf 1098975077242667046) (lf 2072827) (lf 2072827))) (node (node (lf 11611234443) (lf 1117009263874179139) (lf 11611234443) (lf 11611234443)) (node (lf 7315480589) (lf 137999849668616) (lf 7315480589) (lf 7315480589)) (node (lf 16040943819) (lf 1062940778772611080) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 1153051260267364422) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152083120300036) (lf 3293511) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7717953587) (lf 8265042151815214858270) (lf 7717953587) (lf 7717953587)) (node (lf 65426781003847) (lf 91269867290646) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303419347121) (lf 9003083041655174840332) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14026940557) (lf 3441021) (lf 14026940557) (lf 14026940557)) (node (lf 2056381) (lf 138550143057966) (lf 2056381) (lf 2056381)) (node (lf 1843297) (lf 134152231018612) (lf 1843297) (lf 1843297)) (node (lf 65428660084791) (lf 17181310998) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 125906229502117) (lf 1135007169977540662) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 131956428636256) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 140753327054956) (lf 6912794663) (lf 6912794663)) (node (lf 9445872513900345131228) (lf 1044942877501489220) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 97318390292621) (lf 86871082516496) (lf 97318390292621) (lf 97318390292621)) (node (lf 13624729743) (lf 138005084798984) (lf 13624729743) (lf 13624729743)) (node (lf 139104127639725) (lf 140750642249736) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408145) (lf 1153052362060709992) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 9076897092324469669996) (lf 155653)) (node (lf 97318390243469) (lf 7379454313390888255504) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978771065159878) (lf 17181925384) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1135039063399416036) (lf 1044949469739221000) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476770955) (lf 3490125) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 9150359772062875484200) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 127553751547926) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303419117745) (lf 747675606019391502) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 1466539) (lf 8265105211006091182126) (lf 1466539) (lf 1466539)) (node (lf 15101305041) (lf 17181925552) (lf 15101305041) (lf 15101305041)) (node (lf 113038991888536552793096246) (lf 1107999865461932054) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8412526037914533249156) (lf 14227767331) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118210990497927) (lf 138554572243056) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 1130538762373087342) (lf 16577847527) (lf 16577847527)) (node (lf 2089087) (lf 140750643134532) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335435) (lf 3490079) (lf 1335435) (lf 1335435)) (node (lf 61026049810447) (lf 9150395787665754980368) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192721) (lf 1130533258238197772) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503521126143666995246) (lf 1152999579327774732) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 774698310208405636) (lf 3440993) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16443220149) (lf 139649252048936) (lf 16443220149) (lf 16443220149)) (node (lf 1549291054145634376) (lf 1130517866685792292) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 66528306159701) (lf 1153012773601722382) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10256777044239291965446) (lf 1008895936393117712) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16980091053) (lf 8265042163909842763828) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 140750642700356) (lf 1876131) (lf 1876131)) (node (lf 9372063017957968363702) (lf 1044931881579905060) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8486285992611741450374) (lf 16643981379) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 9298167929425630068808) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751456828358694338600) (lf 738668406630367240) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 9445881521099197104318) (lf 140753059053672) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221798021) (lf 3457325) (lf 13221798021) (lf 13221798021)) (node (lf 131404458746023) (lf 9150485859658302554128) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309199059) (lf 1130531059349127182) (lf 16309199059) (lf 16309199059)) (node (lf 16040911023) (lf 9002758782482003574796) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 3211631) (lf 9731956875) (lf 9731956875)) (node (lf 16577454263) (lf 9372080988917983051816) (lf 16577454263) (lf 16577454263)) (node (lf 1826971) (lf 1130511269750145062) (lf 1826971) (lf 1826971)) (node (lf 139104664576213) (lf 96768029392916) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 999903581552459918) (lf 774711505823563816) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 565315) (lf 139650191573046) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1130531063778312272) (lf 7852630117) (lf 7852630117)) (node (lf 16712130793) (lf 8707908128071660404772) (lf 16712130793) (lf 16712130793))) (node (node (lf 128104984289445) (lf 1117002666804314179) (lf 128104984289445) (lf 128104984289445)) (node (lf 127557309112516) (lf 129752774959212) (lf 127557309112516) (lf 127557309112516)) (node (lf 9150666052579048063176) (lf 129749620015112) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 1157564758855909600) (lf 9003074065242245660740) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 108862792384647) (lf 3522875) (lf 108862792384647) (lf 108862792384647)) (node (lf 132503030833297) (lf 95668115193886) (lf 132503030833297) (lf 132503030833297)) (node (lf 120960574963908) (lf 138002668584980) (lf 120960574963908) (lf 120960574963908)) (node (lf 132507192107185) (lf 8560226075896518934540) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1224988445433233416) (lf 3277175) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 499763) (lf 9150666019036560490540) (lf 499763) (lf 499763)) (node (lf 6376054815) (lf 138001864065092) (lf 6376054815) (lf 6376054815)) (node (lf 9298262528114529304756) (lf 1108015258624950292) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 24741763391493) (lf 1008913530458210348) (lf 24741763391493) (lf 24741763391493)) (node (lf 125908377182341) (lf 117661971955796) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041038983332) (lf 1108013062084804712) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 68727329366077) (lf 8707800042780114944038) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8633859947400709554314) (lf 1117010366271782998) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495254455284219972) (lf 138001863180296) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 7584194667) (lf 114361021104136) (lf 7584194667) (lf 7584194667)) (node (lf 3178761) (lf 9076843033735778336848) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548871) (lf 3293463) (lf 548871) (lf 548871)) (node (lf 103915460010125) (lf 9150341744470226436112) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978771065127054) (lf 738675560435449868) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1135037413930598572) (lf 140751447654408) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1140957195) (lf 3178841) (lf 1140957195) (lf 1140957195)) (node (lf 1482805) (lf 7822230227550390878248) (lf 1482805) (lf 1482805)) (node (lf 135254830145734) (lf 134150821412886) (lf 135254830145734) (lf 135254830145734)) (node (lf 9445818464107209818288) (lf 936826793187524622) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3556941829) (lf 3506559) (lf 3556941829) (lf 3556941829)) (node (lf 2056363) (lf 9298167915131978907694) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 1130517868833275972) (lf 843877) (lf 843877)) (node (lf 140204444672215) (lf 1108015258624950294) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 30239724199943) (lf 14362001443) (lf 30239724199943) (lf 30239724199943)) (node (lf 1646665) (lf 139654889193596) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 140753998143606) (lf 16577781927) (lf 16577781927)) (node (lf 14093884496544902529086) (lf 1071965574777389126) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1089541) (lf 3260709) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594852390) (lf 7822239221555506102288) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14027399313) (lf 1107970729880502284) (lf 14027399313) (lf 14027399313)) (node (lf 132507192090799) (lf 96766418665484) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1171471) (lf 3162467) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 8855337967672552390696) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549304248956256328) (lf 1130533259848810532) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 68727597867093) (lf 1062946278613024782) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 19059081228) (lf 1116999919636250640) (lf 19059081228) (lf 19059081228)) (node (lf 4228309023) (lf 9150539922645040398388) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 1044943975603830854) (lf 1892515) (lf 1892515)) (node (lf 9372058511608756486326) (lf 1107982276363206692) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 22542605918217) (lf 17046986878) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047094345) (lf 9150548947436481200212) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404873) (lf 1044913185854963720) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304359002337) (lf 1108016362028974190) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1543577607) (lf 3457327) (lf 1543577607) (lf 1543577607)) (node (lf 8781442908838841073806) (lf 9298113855443775946768) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16309182611) (lf 1130534357884059662) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946281) (lf 936845488912203788) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745239183) (lf 3375473) (lf 11745239183) (lf 11745239183)) (node (lf 1107989974220161190) (lf 9371756731943835041836) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056395) (lf 1044926383417786406) (lf 2056395) (lf 2056395)) (node (lf 139104933028053) (lf 1044926379994693652) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15033680016) (lf 900827139132686376) (lf 15033680016) (lf 15033680016)) (node (lf 1614019) (lf 9298059833138968330294) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1130537660848177232) (lf 7852564517) (lf 7852564517)) (node (lf 17249018089) (lf 1153051257985663012) (lf 17249018089) (lf 17249018089))) (node (node (lf 1400875) (lf 1144024269602144328) (lf 1400875) (lf 1400875)) (node (lf 1925323) (lf 10402037768) (lf 1925323) (lf 1925323)) (node (lf 9150666052579047833768) (lf 1062939679260966920) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3195139) (lf 1153056757691367492) (lf 3195139) (lf 3195139)))) (node (node (node (lf 22541129293829) (lf 3195205) (lf 22541129293829) (lf 22541129293829)) (node (lf 8855234388183685070992) (lf 116558836432926) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134155184283844) (lf 138004547862548) (lf 134155184283844) (lf 134155184283844)) (node (lf 141303419363537) (lf 9076734909961325903884) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9731956877) (lf 3449251) (lf 9731956877) (lf 9731956877)) (node (lf 516139) (lf 100067235512366) (lf 516139) (lf 516139)) (node (lf 17114603743) (lf 138002669371472) (lf 17114603743) (lf 17114603743)) (node (lf 66528440377399) (lf 891803990382395414) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 88255274378863047984037892) (lf 1008913530592428078) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 138552693194836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 1071986464089030764) (lf 7047274567) (lf 7047274567)) (node (lf 141304224719085) (lf 1153049059096592422) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11068316684945203691532) (lf 1080987066810892384) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027415751) (lf 138002668584968) (lf 14027415751) (lf 14027415751)) (node (lf 68727060930605) (lf 134152230699016) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293449) (lf 1153051260938453072) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488486564) (lf 9150359758868735950864) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7583965257) (lf 882790748511567884) (lf 7583965257) (lf 7583965257)) (node (lf 62129856929839) (lf 1099008059235991560) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 139277) (lf 3359067) (lf 139277) (lf 139277)) (node (lf 64324987297813) (lf 100066832859176) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120885333) (lf 747687708499165220) (lf 8120885333) (lf 8120885333)) (node (lf 7986913395) (lf 140747017994254) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836371475) (lf 9663963152) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094074925) (lf 116560312827956) (lf 4094074925) (lf 4094074925)) (node (lf 942183) (lf 1130533261996294212) (lf 942183) (lf 942183)) (node (lf 140204310421719) (lf 792724804888477732) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88859811120682653817520134) (lf 15033172003) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 9150539933640156676168) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642343) (lf 96766418583560) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304358953199) (lf 1044949474571255888) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 4630585349) (lf 4630585349)) (node (lf 97318524510375) (lf 123154966773776) (lf 97318524510375) (lf 97318524510375)) (node (lf 132506252353737) (lf 747682759824424974) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114734831) (lf 7674584201973245181964) (lf 17114734831) (lf 17114734831))) (node (node (lf 25839664226311) (lf 3342691) (lf 25839664226311) (lf 25839664226311)) (node (lf 11437512784544503578662) (lf 8855392010868080934952) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827037) (lf 1107975678689460260) (lf 1827037) (lf 1827037)) (node (lf 68727329300533) (lf 8560226076996030562318) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1302559) (lf 10603749406) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 9298167918430513791028) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 1071965573368102982) (lf 1990851) (lf 1990851)) (node (lf 8121147497) (lf 7674737337554715590692) (lf 8121147497) (lf 8121147497))) (node (node (lf 1333122667058069512) (lf 954873077803057219) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 114912455614661) (lf 9298239993616737894484) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789388489) (lf 11811323912) (lf 132506789388489) (lf 132506789388489)) (node (lf 141304224751857) (lf 7674737355146901635140) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 2617368583) (lf 2617368583)) (node (lf 97318524526761) (lf 9371954874934276915216) (lf 97318524526761) (lf 97318524526761)) (node (lf 7852433477) (lf 10402054164) (lf 7852433477) (lf 7852433477)) (node (lf 13577312605488510992464) (lf 1107982274752593932) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11745222791) (lf 3506545) (lf 11745222791) (lf 11745222791)) (node (lf 16711606441) (lf 117659287601196) (lf 16711606441) (lf 16711606441)) (node (lf 16980386013) (lf 1071947981182058534) (lf 16980386013) (lf 16980386013)) (node (lf 139104664461525) (lf 130853695766548) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 352291) (lf 1080956277062393896) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 9371954895824997842998) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 140751448006736) (lf 15638241477) (lf 15638241477)) (node (lf 1040507) (lf 936845490657034278) (lf 1040507) (lf 1040507))) (node (node (lf 7181033515) (lf 1008922877850550356) (lf 7181033515) (lf 7181033515)) (node (lf 5436432397) (lf 90170355646472) (lf 5436432397) (lf 5436432397)) (node (lf 16040960235) (lf 891803990382395400) (lf 16040960235) (lf 16040960235)) (node (lf 3293443) (lf 1153035867104346182) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79791760605864921497911300) (lf 3162439) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 136350046027806) (lf 1466419) (lf 1466419)) (node (lf 7986667591) (lf 135250333057044) (lf 7986667591) (lf 7986667591)) (node (lf 132507057856721) (lf 1153049057351761932) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14026940559) (lf 3375485) (lf 14026940559) (lf 14026940559)) (node (lf 1548467) (lf 123156980039726) (lf 1548467) (lf 1548467)) (node (lf 2089183) (lf 138004548419692) (lf 2089183) (lf 2089183)) (node (lf 66528440279095) (lf 108863462883350) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 95119098552453) (lf 1008913530995081268) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027664485213765386246) (lf 136353804124246) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927719) (lf 1108015258960576620) (lf 7449927719) (lf 7449927719)) (node (lf 141304224653501) (lf 1153056755678101542) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 90673421238057828838834188) (lf 1135039055815114819) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027382927) (lf 138004547862536) (lf 14027382927) (lf 14027382927)) (node (lf 110016824881924623630630956) (lf 936856480001851400) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3244303) (lf 8781713156148537688168) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488437388) (lf 8264925050528321617936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7583965201) (lf 1130517865075179532) (lf 7583965201) (lf 7583965201)) (node (lf 69826438324271) (lf 140753863868424) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95117487743115) (lf 3539291) (lf 95117487743115) (lf 95117487743115)) (node (lf 11363716799950764670996) (lf 117659019165736) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 6510256201) (lf 882795697320525860) (lf 6510256201) (lf 6510256201)) (node (lf 16577880275) (lf 8560027918612425900046) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256632915856606773254) (lf 900827137522073616) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8389107757) (lf 136351522422836) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 1130537660042870852) (lf 1892581) (lf 1892581)) (node (lf 140204310323383) (lf 1153012775078117412) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100616656707719) (lf 16107044899) (lf 100616656707719) (lf 100616656707719)) (node (lf 4899528713) (lf 9150548940839411433544) (lf 4899528713) (lf 4899528713)) (node (lf 62129453998121) (lf 1062926485121237000) (lf 62129453998121) (lf 62129453998121)) (node (lf 140204310388927) (lf 1107999869354557520) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 4630683653) (lf 4630683653)) (node (lf 105015240155279) (lf 139647641436176) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 882790748645785614) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 792724803277864972) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 81604190059559036492267526) (lf 3342697) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93696104730988573316399126) (lf 8855446054063609479208) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810587) (lf 140754334023716) (lf 1810587) (lf 1810587)) (node (lf 112434528969722038816768052) (lf 1153049057485979662) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1288081174635470870) (lf 963877533244899358) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12819226783) (lf 123157516910646) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 140750777180230) (lf 7315726437) (lf 7315726437)) (node (lf 136905775554793) (lf 8781587017975575740452) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11879653543) (lf 1008916280780783688) (lf 11879653543) (lf 11879653543)) (node (lf 1044949476249747652) (lf 9298276029010826690656) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136905372803273) (lf 91262015422472) (lf 136905372803273) (lf 136905372803273)) (node (lf 9482770506747171700960) (lf 8707800059272789360708) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 4765048839) (lf 4765048839)) (node (lf 132503030849705) (lf 92369580261406) (lf 132503030849705) (lf 132503030849705)) (node (lf 12544308434414017740820) (lf 11812429844) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1657386792527921232) (lf 1153029266142167052) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 9346855575561) (lf 3309941) (lf 9346855575561) (lf 9346855575561)) (node (lf 2039989) (lf 138550008840236) (lf 2039989) (lf 2039989)) (node (lf 6510338135) (lf 1130538757541249062) (lf 6510338135) (lf 6510338135)) (node (lf 9298276040563618513108) (lf 140750776483860) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1400995) (lf 900814488306475052) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 131954818023496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 1071984265065775208) (lf 15906676901) (lf 15906676901)) (node (lf 2089211) (lf 1107982276497424422) (lf 2089211) (lf 2089211))) (node (node (lf 15772000427) (lf 1144030862041055299) (lf 15772000427) (lf 15772000427)) (node (lf 7315529797) (lf 11812429832) (lf 7315529797) (lf 7315529797)) (node (lf 16040943787) (lf 1098969576328445960) (lf 16040943787) (lf 16040943787)) (node (lf 3449251) (lf 1153055658313941062) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138699) (lf 3342663) (lf 1138699) (lf 1138699)) (node (lf 7717969971) (lf 9298059819944828796958) (lf 7717969971) (lf 7717969971)) (node (lf 65426781003799) (lf 137999849668630) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507057660081) (lf 1153055654421626892) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 114910844559501) (lf 3473789) (lf 114910844559501) (lf 114910844559501)) (node (lf 1564851) (lf 139649654702126) (lf 1564851) (lf 1564851)) (node (lf 6510338129) (lf 138005085290612) (lf 6510338129) (lf 6510338129)) (node (lf 69826975162423) (lf 140750642249750) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 125905692565637) (lf 13422362659) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430052551) (lf 136354475212896) (lf 14430052551) (lf 14430052551)) (node (lf 16040927463) (lf 140754334613612) (lf 16040927463) (lf 16040927463)) (node (lf 9445872513900345131196) (lf 1062957276011003972) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 95119232770189) (lf 7379409277394614468624) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040681615) (lf 135250333057032) (lf 16040681615) (lf 16040681615)) (node (lf 139104396091621) (lf 936857579513495560) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457297) (lf 1153055660595642472) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 286725) (lf 3162391) (lf 1153056760375722092) (lf 286725)) (node (lf 130304007577765) (lf 7822176171160722800656) (lf 130304007577765) (lf 130304007577765)) (node (lf 999913480043151502) (lf 698136016963354636) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9298240007368016167084) (lf 1062963868517138440) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476787339) (lf 3539277) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 7379481348182792060968) (lf 16308953267) (lf 16308953267)) (node (lf 122060220809414) (lf 138004279394326) (lf 122060220809414) (lf 122060220809414)) (node (lf 9445818464107210014928) (lf 96766552883214) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 115460667555987) (lf 3408255) (lf 115460667555987) (lf 115460667555987)) (node (lf 1466523) (lf 9298122879135705120814) (lf 1466523) (lf 1466523)) (node (lf 17248821469) (lf 891820488761327684) (lf 17248821469) (lf 17248821469)) (node (lf 140204444672243) (lf 140751447654422) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8412526040113556504708) (lf 14228414548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 139654083887216) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 140754334629998) (lf 16040911047) (lf 16040911047)) (node (lf 69826975227999) (lf 936857585956028486) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1597579) (lf 3522847) (lf 1597579) (lf 1597579)) (node (lf 34637770711055) (lf 9297969740255699828752) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716473473078722576) (lf 1071941932861472780) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13503584176538450182190) (lf 96766418649100) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 94567664820362) (lf 3473761) (lf 94567664820362) (lf 94567664820362)) (node (lf 16443154597) (lf 7822320299542938452008) (lf 16443154597) (lf 16443154597)) (node (lf 1549304248956272724) (lf 1044925283906158628) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 66528306159669) (lf 882802293517877262) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1302683) (lf 1008913528579162128) (lf 1302683) (lf 1302683)) (node (lf 138551150149804) (lf 9371846808334429126708) (lf 138551150149804) (lf 138551150149804)) (node (lf 1925351) (lf 140754334285892) (lf 1925351) (lf 1925351)) (node (lf 9372063017957968232630) (lf 1062946280089419812) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 8486322021408760414342) (lf 16912769148) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028805) (lf 9298239987019668127816) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205487591464) (lf 747675606019325960) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 9408965512754617893054) (lf 1071986465498316908) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 107763146522757) (lf 3506477) (lf 107763146522757) (lf 107763146522757)) (node (lf 131403384938639) (lf 9298059812248247402512) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 1062934733740933134) (lf 14295916691) (lf 14295916691)) (node (lf 17114718383) (lf 1153012773467504652) (lf 17114718383) (lf 17114718383))) (node (node (lf 96216999387271) (lf 3244399) (lf 96216999387271) (lf 96216999387271)) (node (lf 16577388711) (lf 95669054717996) (lf 16577388711) (lf 16577388711)) (node (lf 1728715) (lf 1130512369261789222) (lf 1728715) (lf 1728715)) (node (lf 139104664576181) (lf 936838887815544852) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302673) (lf 11275624488) (lf 1302673) (lf 1302673)) (node (lf 581699) (lf 7896107283534492270646) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1062963871671484496) (lf 7315693637) (lf 7315693637)) (node (lf 141303956283625) (lf 9003056033251550101540) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15637749925) (lf 1117002671837872200) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 85221546491912) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 17180049416) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 1157563659344281824) (lf 9076861041537218084932) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 22541129293831) (lf 3350935) (lf 22541129293831) (lf 22541129293831)) (node (lf 132503030800529) (lf 98966650126366) (lf 132503030800529) (lf 132503030800529)) (node (lf 134155184283858) (lf 127553751547924) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303419363561) (lf 8707800028486463782924) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1225023080250851340) (lf 3342711) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 499755) (lf 9372062976718496792620) (lf 499755) (lf 499755)) (node (lf 8523603999) (lf 108863463579718) (lf 8523603999) (lf 8523603999)) (node (lf 9298276040562678857908) (lf 96768029392918) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 29140078338053) (lf 1135001672419401772) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026937276696404162) (lf 123159530176596) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892455) (lf 1130538761970434152) (lf 1892455) (lf 1892455)) (node (lf 14020088513050675347516) (lf 1153035864956862502) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1417261) (lf 1135024762163740739) (lf 1417261) (lf 1417261)) (node (lf 1495239061718728716) (lf 108862053597192) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 8389501035) (lf 127555160834056) (lf 8389501035) (lf 8389501035)) (node (lf 3211529) (lf 1153049061915164752) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3326231) (lf 155659) (lf 155659)) (node (lf 130304812884133) (lf 94567664025616) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071978770662473870) (lf 747682759690207244) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1135039063399366828) (lf 1062977062656868360) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 3020005387) (lf 3211609) (lf 3020005387) (lf 3020005387)) (node (lf 29140480991253) (lf 8264952085320225423400) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951430) (lf 135250333057046) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445818464106941382832) (lf 1044913185855029262) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5704687637) (lf 3539327) (lf 5704687637) (lf 5704687637)) (node (lf 2056347) (lf 9298276001523035996206) (lf 2056347) (lf 2056347)) (node (lf 942181) (lf 1044942876092203076) (lf 942181) (lf 942181)) (node (lf 140204444672183) (lf 140753326931990) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 56628540203047) (lf 14362632278) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 7896161336625625464904) (lf 4899528773) (lf 4899528773)) (node (lf 15503777959) (lf 140754334695542) (lf 15503777959) (lf 15503777959)) (node (lf 14093884496544902398014) (lf 1098987172541661254) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 872488965) (lf 3309861) (lf 872488965) (lf 872488965)) (node (lf 11142328842320922066958) (lf 109960827043856) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16175079633) (lf 140747891376140) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735783) (lf 140746883776524) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 17043571204107) (lf 3195235) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424633258007) (lf 9150485872852442087464) (lf 65424633258007) (lf 65424633258007)) (node (lf 778315) (lf 1071946881670430756) (lf 778315) (lf 778315)) (node (lf 68727597867061) (lf 1107982274886811662) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 19059408916) (lf 1134986279256612880) (lf 19059408916) (lf 19059408916)) (node (lf 8523341879) (lf 9298113875234985246772) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 1130531063107223622) (lf 1990891) (lf 1990891)) (node (lf 2039929) (lf 140749300858916) (lf 2039929) (lf 2039929))) (node (node (lf 57727112241189) (lf 17046683715) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436416009) (lf 9150593983432754987092) (lf 5436416009) (lf 5436416009)) (node (lf 132506789404841) (lf 1107963581577674760) (lf 132506789404841) (lf 132506789404841)) (node (lf 141304358969585) (lf 140753461706862) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 2617319431) (lf 3506479) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715651726) (lf 8855401004873196158992) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8929188018558074372242) (lf 1098963530759962638) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946257) (lf 1044931879969292300) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671480971) (lf 3408241) (lf 10671480971) (lf 10671480971)) (node (lf 1499317) (lf 100067101294636) (lf 1499317) (lf 1499317)) (node (lf 1663131) (lf 1130531060959739942) (lf 1663131) (lf 1663131)) (node (lf 139104933028021) (lf 140748628738068) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1335331) (lf 954870334661230632) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 7896161326730020814902) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1107999867945271376) (lf 6778560549) (lf 6778560549)) (node (lf 1153058410315284712) (lf 1153056755543883812) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3154485291) (lf 963886874261880867) (lf 3154485291) (lf 3154485291)) (node (lf 1663115) (lf 16844488712) (lf 1663115) (lf 1663115)) (node (lf 9150666052578913616040) (lf 1098968476816801800) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3219847) (lf 8560226107782356140102) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134926016521) (lf 3260741) (lf 40134926016521) (lf 40134926016521)) (node (lf 1080961229026328720) (lf 117658348077086) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1761367) (lf 130852286480404) (lf 1761367) (lf 1761367)) (node (lf 141303419363505) (lf 1153035863212032012) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 97316511015053) (lf 3539321) (lf 97316511015053) (lf 97316511015053)) (node (lf 417835) (lf 109962840309806) (lf 417835) (lf 417835)) (node (lf 1827031) (lf 127555161251944) (lf 1827031) (lf 1827031)) (node (lf 69827109511271) (lf 936839987327189014) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 88255274414891845003001860) (lf 12080930868) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276495052932) (lf 139652204838996) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 1130534364192292972) (lf 7047274535) (lf 7047274535)) (node (lf 141304224719069) (lf 9076861025044543668262) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11068532865973856059428) (lf 1080987068958376032) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14027415695) (lf 127553751547912) (lf 14027415695) (lf 14027415695)) (node (lf 7584194605) (lf 135251742343176) (lf 7584194605) (lf 7584194605)) (node (lf 3326217) (lf 1153052360450097232) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 1204357) (lf 1204357)) (node (lf 8707655931444491223180) (lf 9297933711458680799248) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416017) (lf 1130511268005314572) (lf 5436416017) (lf 5436416017)) (node (lf 69826572574823) (lf 1108015258624950280) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3020038157) (lf 3391835) (lf 3020038157) (lf 3020038157)) (node (lf 11363464594523139899412) (lf 7822239234749645635624) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6510272585) (lf 1130494776941264932) (lf 6510272585) (lf 6510272585)) (node (lf 111830139851395719213236274) (lf 6125057700878335901710) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 47832446984211) (lf 10939924496) (lf 47832446984211) (lf 47832446984211)) (node (lf 499765) (lf 117659824472116) (lf 499765) (lf 499765)) (node (lf 843843) (lf 1071964473856475204) (lf 843843) (lf 843843)) (node (lf 140204310421687) (lf 7674593222366639472676) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88859811120685952352403462) (lf 15033720928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 9298113886230101524552) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642341) (lf 891789696731021320) (lf 66528037642341) (lf 66528037642341)) (node (lf 141304358953183) (lf 1062963873080770640) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 1409392645) (lf 1409392645)) (node (lf 105015240155303) (lf 131951059927056) (lf 105015240155303) (lf 105015240155303)) (node (lf 123709085524113) (lf 1130494775464869902) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203907735727) (lf 8560027917512914272268) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 25840603766799) (lf 3178857) (lf 25840603766799) (lf 25840603766799)) (node (lf 11437512784544503578646) (lf 9150539916047970631720) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810643) (lf 1130538757407031332) (lf 1810643) (lf 1810643)) (node (lf 68727329169461) (lf 9076734911060837531662) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 34636696838159) (lf 900827138461597726) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819292335) (lf 109963377180726) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 1130534361642156102) (lf 1990819) (lf 1990819)) (node (lf 8121131113) (lf 1153030367264423972) (lf 8121131113) (lf 8121131113))) (node (node (lf 97318121824421) (lf 954873085252239432) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147973) (lf 9150593984532266614870) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388457) (lf 114354578161672) (lf 132506789388457) (lf 132506789388457)) (node (lf 141304224751841) (lf 8560181070686570725444) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4764852231) (lf 3408183) (lf 4764852231) (lf 4764852231)) (node (lf 97318524526737) (lf 9150666003643397701648) (lf 97318524526737) (lf 97318524526737)) (node (lf 5704818709) (lf 90170355646484) (lf 5704818709) (lf 5704818709)) (node (lf 1657386792662171752) (lf 140749300662284) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745353871) (lf 3539313) (lf 11745353871) (lf 11745353871)) (node (lf 2039991) (lf 123156845821996) (lf 2039991) (lf 2039991)) (node (lf 16980353237) (lf 1130534359494672422) (lf 16980353237) (lf 16980353237)) (node (lf 139104664461493) (lf 135251742343188) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 417827) (lf 1116985074618228776) (lf 417827) (lf 417827)) (node (lf 5704851525) (lf 116561655005256) (lf 5704851525) (lf 5704851525)) (node (lf 15638241445) (lf 140754334384208) (lf 15638241445) (lf 15638241445)) (node (lf 1007731) (lf 1044931881714122790) (lf 1007731) (lf 1007731))) (node (node (lf 90068884478223274941366282) (lf 1080980471888609364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315480645) (lf 137999715434504) (lf 7315480645) (lf 7315480645)) (node (lf 15906726091) (lf 936839987327189000) (lf 15906726091) (lf 15906726091)) (node (lf 3318163) (lf 1153049061244076102) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152082650513412) (lf 3211591) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3691421747) (lf 138549069316126) (lf 3691421747) (lf 3691421747)) (node (lf 5839052823) (lf 17181925396) (lf 5839052823) (lf 5839052823)) (node (lf 132507057856689) (lf 9076861010750892507148) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 114910844559503) (lf 3391869) (lf 114910844559503) (lf 114910844559503)) (node (lf 1548459) (lf 131953073193006) (lf 1548459) (lf 1548459)) (node (lf 1826975) (lf 130853696135278) (lf 1826975) (lf 1826975)) (node (lf 66528440148023) (lf 114361021104150) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 125905692598437) (lf 12215148598) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736542807803314182) (lf 138552827412566) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798663) (lf 1130538762238869612) (lf 7986798663) (lf 7986798663)) (node (lf 139104664527069) (lf 891820490170613828) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11068532865973856010252) (lf 1135043453861691459) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16040730767) (lf 130852286480392) (lf 16040730767) (lf 16040730767)) (node (lf 139104396091627) (lf 1044942872669356040) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260687) (lf 9003074085033454960744) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 98965710602256) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 1044920335097200652) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438291503) (lf 140753998102536) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95117487743109) (lf 3318163) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148170917) (lf 123156577386536) (lf 12148170917) (lf 12148170917)) (node (lf 8120967253) (lf 891802896575283236) (lf 8120967253) (lf 8120967253)) (node (lf 16577880243) (lf 1153011674090078222) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256777031044682629126) (lf 954870333050617872) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1024061) (lf 138550545711156) (lf 1024061) (lf 1024061)) (node (lf 1925349) (lf 1107993270875504708) (lf 1925349) (lf 1925349)) (node (lf 140204310192311) (lf 882802294994272292) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100617059360903) (lf 16107462768) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 9298122893429356281928) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 1098955282677071880) (lf 66527500509225) (lf 66527500509225)) (node (lf 9445881521099734106334) (lf 140751448440912) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630814725) (lf 3506473) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221903) (lf 7822320286348798918672) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 1130511268139532302) (lf 5839167571) (lf 5839167571)) (node (lf 16040943791) (lf 7674593209172499939340) (lf 16040943791) (lf 16040943791))) (node (node (lf 9961376916589078724614) (lf 3359083) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12282388647) (lf 9150593959243499175976) (lf 12282388647) (lf 12282388647)) (node (lf 1827027) (lf 96768164585510) (lf 1827027) (lf 1827027)) (node (lf 112434676557187076642734132) (lf 9076861011850404134926) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1288081174635470862) (lf 1008913529518686238) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 17114325167) (lf 131953610063926) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 140750776918086) (lf 7852597349) (lf 7852597349)) (node (lf 16712130805) (lf 9002947946860493013028) (lf 16712130805) (lf 16712130805))) (node (node (lf 128104984289447) (lf 1080973869248479299) (lf 128104984289447) (lf 128104984289447)) (node (lf 114362699792580) (lf 9372063005305799114848) (lf 114362699792580) (lf 114362699792580)) (node (lf 136905372803241) (lf 11811340296) (lf 136905372803241) (lf 136905372803241)) (node (lf 1157564759124410608) (lf 9076734940747651481668) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 11208351879) (lf 3391803) (lf 11208351879) (lf 11208351879)) (node (lf 132503030849681) (lf 8855193846986918133790) (lf 132503030849681) (lf 132503030849681)) (node (lf 134704470319301) (lf 16845766676) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192107241) (lf 7674737324360576057356) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44531361898509) (lf 3342709) (lf 44531361898509) (lf 44531361898509)) (node (lf 2039977) (lf 139649520484396) (lf 2039977) (lf 2039977)) (node (lf 8523620447) (lf 140748629696550) (lf 8523620447) (lf 8523620447)) (node (lf 9298276040563618513076) (lf 140751447654420) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1466531) (lf 954857684640227372) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 136352864600136) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 1130534363923857512) (lf 16443547845) (lf 16443547845)) (node (lf 2056435) (lf 140749300875302) (lf 2056435) (lf 2056435))) (node (node (lf 11745452171) (lf 1144030866671910996) (lf 11745452171) (lf 11745452171)) (node (lf 5436383245) (lf 11812167688) (lf 5436383245) (lf 5436383245)) (node (lf 9224444023324234301610) (lf 140748628738056) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3482023) (lf 1153056757825585222) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006739467) (lf 3375437) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 7896161313535881281566) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 11812429846) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419314385) (lf 1153056753933271052) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14027202705) (lf 3506557) (lf 14027202705) (lf 14027202705)) (node (lf 1564843) (lf 9298059828740921819182) (lf 1564843) (lf 1564843)) (node (lf 193520556818512) (lf 135251742646390) (lf 193520556818512) (lf 193520556818512)) (node (lf 69826975031351) (lf 936857579513495574) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6641602578041397330052) (lf 13423108168) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503794375) (lf 138553498501216) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 1099009161364930670) (lf 16577798375) (lf 16577798375)) (node (lf 9445872513900345000124) (lf 1071964475265761348) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 130303739125925) (lf 9150296708473952649232) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966907023) (lf 138005219033096) (lf 14966907023) (lf 14966907023)) (node (lf 132507057823917) (lf 1044943972181000200) (lf 132507057823917) (lf 132507057823917)) (node (lf 3522833) (lf 1153056760107286632) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 548869) (lf 3211543) (lf 1153056760912593012) (lf 548869)) (node (lf 103915728511117) (lf 7895963147455695224848) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071971074081079438) (lf 85221546557452) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1080994218402152620) (lf 1098992666072973320) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7453250302387237781643) (lf 3244369) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 98967321215016) (lf 16308920467) (lf 16308920467)) (node (lf 135254830145746) (lf 129752774836246) (lf 135254830145746) (lf 135254830145746)) (node (lf 9445818464107210014896) (lf 882783596853772302) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3556941843) (lf 3441023) (lf 3556941843) (lf 3556941843)) (node (lf 2056371) (lf 8855446057362144362542) (lf 2056371) (lf 2056371)) (node (lf 17248821457) (lf 1130512371275055172) (lf 17248821457) (lf 17248821457)) (node (lf 136905775538391) (lf 1062977062656868374) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1368103) (lf 14227767363) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 138555109113976) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 1130538762775740532) (lf 16040911015) (lf 16040911015)) (node (lf 69826975227967) (lf 1044943977013116998) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1335443) (lf 3178789) (lf 1335443) (lf 1335443)) (node (lf 61026049777679) (lf 9371756716550672252944) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206729) (lf 1098963530625744908) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735787) (lf 936825693675880460) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 94567463469188) (lf 3490145) (lf 94567463469188) (lf 94567463469188)) (node (lf 1098981675319574692) (lf 7896107275837910876200) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1549304248285167688) (lf 1130531060825522212) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 68727329415221) (lf 936845489046421518) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1269907) (lf 1080971122617221136) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 8265096207105371308084) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 936857584546742342) (lf 1990887) (lf 1990887)) (node (lf 9150697582724241866934) (lf 1071953479344177188) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8486322024707295297670) (lf 16912449603) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899512329) (lf 9372062992111659581512) (lf 4899512329) (lf 4899512329)) (node (lf 108807751488355205353373736) (lf 96766552817672) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 141304359002361) (lf 1108015262517346412) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1105927) (lf 3359023) (lf 1105927) (lf 1105927)) (node (lf 7010555477762724118670) (lf 7896161305839299887120) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16309215443) (lf 1130533258372415502) (lf 16309215443) (lf 16309215443)) (node (lf 9372026984762366017710) (lf 882802293383659532) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9731956871) (lf 3285391) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418983) (lf 98967589650476) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056403) (lf 936839992360697894) (lf 2056403) (lf 2056403)) (node (lf 134706483601589) (lf 140748494503956) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1843359) (lf 900812295390167080) (lf 1843359) (lf 1843359)) (node (lf 614467) (lf 8265042165009354391606) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1130533262801600592) (lf 7315693605) (lf 7315693605)) (node (lf 17249018101) (lf 1153049058962374692) (lf 17249018101) (lf 17249018101))) (node (node (lf 15637815465) (lf 1135017065582231619) (lf 15637815465) (lf 15637815465)) (node (lf 876619) (lf 85221680726024) (lf 876619) (lf 876619)) (node (lf 8855486620552901755048) (lf 96768029392904) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162371) (lf 1153051260133146692) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133315338247) (lf 3547567) (lf 40133315338247) (lf 40133315338247)) (node (lf 797232803100295312) (lf 100066161770526) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134154714497220) (lf 138004279394324) (lf 134154714497220) (lf 134154714497220)) (node (lf 132507192074449) (lf 8781587004781436207116) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1225023080250851336) (lf 3375481) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1007677) (lf 98967723868206) (lf 1007677) (lf 1007677)) (node (lf 15101321431) (lf 138001998282822) (lf 15101321431) (lf 15101321431)) (node (lf 2023543) (lf 936838887815544854) (lf 2023543) (lf 2023543))) (node (node (lf 55528894341157) (lf 11678277678) (lf 55528894341157) (lf 55528894341157)) (node (lf 954873085387358340) (lf 131955623329876) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449944167) (lf 140753058881640) (lf 7449944167) (lf 7449944167)) (node (lf 1711436586065756220) (lf 8707908129171172032550) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 33538124849165) (lf 1144031961552699427) (lf 33538124849165) (lf 33538124849165)) (node (lf 1495254455284219916) (lf 138001997414408) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 7584194661) (lf 129754184122376) (lf 7584194661) (lf 7584194661)) (node (lf 3227913) (lf 9003074071839315427408) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 7379472327789397770256) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 96767426265100) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1099005860212703240) (lf 1957999) (lf 1957999))) (node (node (lf 106507) (lf 3277145) (lf 106507) (lf 106507)) (node (lf 64324987412517) (lf 9150395800859894513704) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510272597) (lf 17181138966) (lf 6510272597) (lf 6510272597)) (node (lf 9445818463007429755056) (lf 1071934784021905422) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10182981059645083369476) (lf 92369916026920) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227824150015983770) (lf 100067638165556) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827459) (lf 1130531062973005892) (lf 827459) (lf 827459)) (node (lf 136905775440087) (lf 140753461166102) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 88858040197222780681601030) (lf 14362001475) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259987013) (lf 8265096218100487585864) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 738667307118723080) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 14093884496544365527102) (lf 1107994371796418630) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594852366) (lf 116557896908816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101206673) (lf 85221680775182) (lf 15101206673) (lf 15101206673)) (node (lf 16175194343) (lf 6125057699778824273932) (lf 16175194343) (lf 16175194343))) (node (node (lf 25839664226315) (lf 3228003) (lf 25839664226315) (lf 25839664226315)) (node (lf 65424633159703) (lf 9298059825442386935848) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007711) (lf 1130534359360454692) (lf 1007711) (lf 1007711)) (node (lf 66528306044981) (lf 140749300678670) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 19059408908) (lf 1144021517400522768) (lf 19059408908) (lf 19059408908)) (node (lf 4228243487) (lf 8855446060660679245876) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 1062958374113345606) (lf 1925315) (lf 1925315)) (node (lf 66528440393833) (lf 7674728330355460833316) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 57727112241161) (lf 954873077803057187) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 9298167936022699835476) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 140747017928712) (lf 136904835915977) (lf 136904835915977)) (node (lf 141304358969569) (lf 140753864360052) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 4764803079) (lf 3424565) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959783715618958) (lf 9150548910053085855760) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 1130537656418992142) (lf 1744981) (lf 1744981)) (node (lf 62129856913489) (lf 1062946278478807052) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11745222795) (lf 3457393) (lf 11745222795) (lf 11745222795)) (node (lf 16711606453) (lf 109962706092076) (lf 16711606453) (lf 16711606453)) (node (lf 9224371956932425629850) (lf 1062940781927301158) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905641205973) (lf 108863462883348) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 303139) (lf 1008898686447255592) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 8265105215404137693238) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1107999865797787728) (lf 15906709733) (lf 15906709733)) (node (lf 2056315) (lf 882802295128490022) (lf 2056315) (lf 2056315))) (node (node (lf 3020251147) (lf 963886879429279828) (lf 3020251147) (lf 3020251147)) (node (lf 15772246155) (lf 10402054152) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 140748494503944) (lf 7449976939) (lf 7449976939)) (node (lf 3227907) (lf 8707800060372300988486) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740061023700435124228) (lf 3293509) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1080961229026295952) (lf 123155906297886) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5839151127) (lf 138004682096660) (lf 5839151127) (lf 5839151127)) (node (lf 132507191877809) (lf 8707908114877520871436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 114908697059469) (lf 3187075) (lf 114908697059469) (lf 114908697059469)) (node (lf 11585104751533025017898) (lf 116559910174766) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 17114587351) (lf 138004279984232) (lf 17114587351) (lf 17114587351)) (node (lf 69827109511255) (lf 140748628738070) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 88255274414894044026257412) (lf 12080144436) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 123159664394326) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 1130537662727225452) (lf 7986864231) (lf 7986864231)) (node (lf 141304224719037) (lf 1153051258119880742) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11068532857727317475340) (lf 1117015865977405536) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966988999) (lf 138004279394312) (lf 14966988999) (lf 14966988999)) (node (lf 8389501029) (lf 17181310984) (lf 8389501029) (lf 8389501029)) (node (lf 3162383) (lf 9076897076931306881104) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486540) (lf 9371720687753653223440) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7584096337) (lf 1130512367516958732) (lf 7584096337) (lf 7584096337)) (node (lf 62129856897071) (lf 140753326931976) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 106501) (lf 3473755) (lf 106501) (lf 106501)) (node (lf 11363716799950764785700) (lf 109962437656616) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8120967255) (lf 96768030367780) (lf 8120967255) (lf 8120967255)) (node (lf 16577896691) (lf 792723703900438542) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327047) (lf 9664225296) (lf 30238650327047) (lf 30238650327047)) (node (lf 8389107765) (lf 123157382692916) (lf 8389107765) (lf 8389107765)) (node (lf 942147) (lf 1130534361507938372) (lf 942147) (lf 942147)) (node (lf 135805995245751) (lf 8707610890496253411364) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100617059377319) (lf 15033172035) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 9371900862525073948744) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642313) (lf 936825693675814920) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304358953151) (lf 1071971072335528016) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 2483134469) (lf 2483134469)) (node (lf 97318524477583) (lf 136349106503696) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178546321) (lf 96767426281486) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194287) (lf 8707601870102859120652) (lf 16175194287) (lf 16175194287))) (node (node (lf 25840603750411) (lf 3211625) (lf 25840603750411) (lf 25840603750411)) (node (lf 11437512780695877238806) (lf 9298113868637915480104) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810635) (lf 140748495478820) (lf 1810635) (lf 1810635)) (node (lf 112434676557187077582389332) (lf 1153035863346249742) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 52228882882575) (lf 954870333990141982) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292319) (lf 116560447045686) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 1130537660177088582) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1693419988264583272) (lf 8560226089090658467876) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11342766245) (lf 963880282359513160) (lf 11342766245) (lf 11342766245)) (node (lf 128107132035271) (lf 9371954913417183887446) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899593) (lf 129749619998728) (lf 136904835899593) (lf 136904835899593)) (node (lf 141304224686305) (lf 1153030369411907652) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 2617434119) (lf 3424567) (lf 2617434119) (lf 2617434119)) (node (lf 132503030849709) (lf 9298239956233342550032) (lf 132503030849709) (lf 132503030849709)) (node (lf 7852433429) (lf 91269867290644) (lf 7852433429) (lf 7852433429)) (node (lf 1657386792662171728) (lf 7674728317161321299980) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 6420178585566483398790) (lf 3391859) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482921) (lf 131952938975276) (lf 1482921) (lf 1482921)) (node (lf 138553499295956) (lf 1098969578946330662) (lf 138553499295956) (lf 138553499295956)) (node (lf 139104664330421) (lf 17181310996) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1351843) (lf 783720904101576748) (lf 1351843) (lf 1351843)) (node (lf 6778691653) (lf 117661166649416) (lf 6778691653) (lf 6778691653)) (node (lf 16443613413) (lf 1062977065811017832) (lf 16443613413) (lf 16443613413)) (node (lf 1007723) (lf 1071953479478394918) (lf 1007723) (lf 1007723))) (node (node (lf 11745468587) (lf 1117009266760155220) (lf 11745468587) (lf 11745468587)) (node (lf 5033730061) (lf 91269867290632) (lf 5033730061) (lf 5033730061)) (node (lf 15906726059) (lf 1044926379994693640) (lf 15906726059) (lf 15906726059)) (node (lf 3326211) (lf 9076861042636729712710) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205152083120300038) (lf 3260743) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3557187603) (lf 139648580960286) (lf 3557187603) (lf 3557187603)) (node (lf 7986667543) (lf 90170355646486) (lf 7986667543) (lf 7986667543)) (node (lf 141303419347153) (lf 1153051256375050252) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11879456909) (lf 3416479) (lf 11879456909) (lf 11879456909)) (node (lf 1548443) (lf 136351119769646) (lf 1548443) (lf 1548443)) (node (lf 17114587295) (lf 138004682637422) (lf 17114587295) (lf 17114587295)) (node (lf 69826975260727) (lf 130853695766550) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 99517413499013) (lf 1008913531129298998) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 139652339056726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 140753327317100) (lf 7986798631) (lf 7986798631)) (node (lf 139104664527037) (lf 936856486444400708) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 97318390292645) (lf 1144052852273938499) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040681671) (lf 138004682096648) (lf 16040681671) (lf 16040681671)) (node (lf 132507057873069) (lf 1062957271447273480) (lf 132507057873069) (lf 132507057873069)) (node (lf 3375377) (lf 9076861061328427384936) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 1597575) (lf 1597575)) (node (lf 25841409253391) (lf 7379508356586416799760) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750363153) (lf 1130531059214909452) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503584177088541573222) (lf 792711609138135052) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 774698310208405636) (lf 3375457) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16443154611) (lf 136350717116456) (lf 16443154611) (lf 16443154611)) (node (lf 8120868937) (lf 1130512369127571492) (lf 8120868937) (lf 8120868937)) (node (lf 9224480056519836713138) (lf 792724803412082702) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256777044239291965458) (lf 963849490866397200) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12685058221) (lf 139650057355316) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 1130538759554515012) (lf 1990885) (lf 1990885)) (node (lf 135805189939383) (lf 891809494249029668) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6715398561535624495238) (lf 16107044931) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436416069) (lf 8855446071655795523656) (lf 5436416069) (lf 5436416069)) (node (lf 108807751488355205487820872) (lf 1107962482066030600) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 9445881521099734106302) (lf 1062977067220303976) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11074117765) (lf 3244331) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 7896107262643771342864) (lf 96218744414351) (lf 96218744414351)) (node (lf 7718215763) (lf 936833944174329870) (lf 7718215763) (lf 7718215763)) (node (lf 17114718439) (lf 8560036924712169029644) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961448974183116652550) (lf 3195245) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16577388723) (lf 9150666016837537234984) (lf 16577388723) (lf 16577388723)) (node (lf 1827019) (lf 138000521805862) (lf 1827019) (lf 1827019)) (node (lf 139104933028083) (lf 1153055654555844622) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12819095695) (lf 1116999920575774750) (lf 12819095695) (lf 12819095695)) (node (lf 17114325151) (lf 136351656640566) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 140754334302278) (lf 7047258181) (lf 7047258181)) (node (lf 141303956300009) (lf 9076734923155465437220) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 15637749927) (lf 1080973874818842696) (lf 15637749927) (lf 15637749927)) (node (lf 127556839325892) (lf 9298276037806919712880) (lf 127556839325892) (lf 127556839325892)) (node (lf 132506789159081) (lf 108856348950536) (lf 132506789159081) (lf 132506789159081)) (node (lf 1157564759124410592) (lf 1153035866970128452) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 13355835527) (lf 3473723) (lf 13355835527) (lf 13355835527)) (node (lf 97318390276241) (lf 9297915704756752678942) (lf 97318390276241) (lf 97318390276241)) (node (lf 134705007206597) (lf 107762541953044) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363565) (lf 8560181039900245147660) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 44531361898505) (lf 3162487) (lf 44531361898505) (lf 44531361898505)) (node (lf 136351657132200) (lf 7896161321232462676012) (lf 136351657132200) (lf 136351657132200)) (node (lf 6510338079) (lf 140754334040102) (lf 6510338079) (lf 6510338079)) (node (lf 9298276040563618382004) (lf 1062977062656868372) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1351717) (lf 963864884028997667) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 138551887888456) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 1099005862830047336) (lf 16443547813) (lf 16443547813)) (node (lf 2056427) (lf 1153029267886997542) (lf 2056427) (lf 2056427))) (node (node (lf 15772016811) (lf 1008923977362178134) (lf 15772016811) (lf 15772016811)) (node (lf 7315529741) (lf 16845766664) (lf 7315529741) (lf 7315529741)) (node (lf 1941613) (lf 107763951239176) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 8707908152260916215888) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2885804043) (lf 3391821) (lf 2885804043) (lf 2885804043)) (node (lf 12148170899) (lf 9150593953745941037086) (lf 12148170899) (lf 12148170899)) (node (lf 135804116164807) (lf 107762541953046) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303419314353) (lf 78066802130958) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 936845489248256140) (lf 3539325) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1564827) (lf 9150539919346505515054) (lf 1564827) (lf 1564827)) (node (lf 15101321425) (lf 138005219508342) (lf 15101321425) (lf 15101321425)) (node (lf 113039213253971786519593046) (lf 140750776483862) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 8412526040113757855906) (lf 13422362691) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512007) (lf 139653010145376) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 1130537662861443182) (lf 15638257863) (lf 15638257863)) (node (lf 9445872513899808129212) (lf 1098986073030033476) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 130303739125901) (lf 6346436645261274316816) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040648847) (lf 17181138952) (lf 16040648847) (lf 16040648847)) (node (lf 139104396091565) (lf 1062958370958917640) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178773) (lf 9076870070726705397868) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p37028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd141b95169868a21dc1b9448b85161b82244c489097a122a8b3c441090d459634b855d0a6d458e22a835aa2c3012c090800300e9457e0198074a2bb0abc8a4515b806200b47195159868a0ddc08e9157a27621da8aac57508fa0dda8a9d127009e454645c8075229f22743f5514d8aa21d242e4514b80a201f4007514982a245028a3c8350fe723843f95145944a01d28a1c46708ae2d328a0c56d00ae064a89fc6970e7a1c9a89ec8372277231c40451398ea61374199878d226f406c09d513589da0dec241506180c24182899c4f1090d44c627986330f3941d619e90748e030ee42a985c28dcb15a429e86930b3e22d447788df0e011b7e0ab803f02f91836372851f0dbd1826306851d0c1144be3a88095218617c4896c1f1225723ec421c8d1108544a635686b116d5449e2b585a2a24b073411741858ac20612891c6970db9448634b855d0db9447e16182bf061d069e19b833b034d447628d851d0c8d446e2ac860ca233219445d511791de21cc1ba416b829e00dc0f4816aa22b1a5c88240818102035a889c081014544463ad87590f7d1ca634b86e08e4b1c942938728a21f3e547cb864b1f2544360ac858b034d442e7cc87351f250db61a584d106d94426486886385de219c4315107856a241c42bc8eb10ad44162c187930e45440e109821b03b20282880c4850e4143fe04080a0a1fb04a405050fb88861a7a86dd0db1f2543e60ad81d9005143de3c98646a1c7013c87147998f321f0a87ac01d0a6d43ce2bc8375868a0dd2878c34500b60dda877c82b11b3231c46c50ed84fa0c3a875c1590b0e14da512c8ab0fc528868758a250d562882875c6ad0d62292a874c073105320a4873c8f10fc9439645588b4a1c70d141ba90e180e6437e43988ef0fc543761d7839517cd22264758888a1b73e643978f9aa1b314dc3ae869b099d23a62bd85c48fb71f6c47450d791de21ca86ac14f02d51d963a88764a1a71d7434c84cea1a314fc1d285a2a19f075c04280d6a19b1b5c3be50cb89e2050a864c4f7067e1e8a052c0a5002602a2863c75b09de1c743d050c58da61b0c29b50c3863617c43b450c18eb213543658780a17f115c09650ad87961d7c27986390f460bf42ee477f8eb21df43bf86970aae14da845c7e50f9b003c3e687caa0b71d6c38287a1097a1a7a779c4fd0f1e3a3e80c889e9d1b0cf43d24e89911e1fa2741c54102d5019e0258067009e01347758ef300923a2411b80e11dfa03647418e871dfd3a2e19c879e9d0f1a0c1374e838096019c027804d1dd606ec779406781c2012c0268049008e019c77a8eed1d1605642c68e8680cf012c02680491d06019c025804907e60fc474740678b1a0564023908b00ce3a1e0dd81a2905f1c743e14067a116012c0248047046e019c396882f032e39fc74682c50e663a4273fc681076e172a033d08b046e0194033804b009242b40cb82c505aa3a4473f8aad0ade0edc1d98e8d1d0e115482d508b8096013c024908aa17b117422f84cea17713e40a550b982b216040de81a2a16f1c0c28685a2a16b15442e2505b8016000482d50b3850a0c3a858c34d076e15fc1c450af88aa1f34435835a8f4b1d6c3d250ad8096013c024804702b216340d281bb211542ae1a5836ca1530d2c0ab80430051429e294851b06d9429633e8f90a147154c1b250a18ab20d92625c55906d9236e4788800918323bc46047d58faa236a624cc4b1892133a84fc56100860da2812c68120493a0e1f98e82a13b141c0a5509b911a42664788828905f05642c681bb03491f663ec882ea12f00a4043c129010d425606c814a846b08d4119830ea0df41bc1ad505b8a7e168c828835a911f231c447481ba0b6206a745ce8b046e3bb2848c1592121424e0bb8028a1130fcc8445091834a16042c683bea0fb41f440d508f8c1e09323f0c81b0fc2423644f84fca1173bcc1f98e84a1130fc412650878eb6069c2c3858b0f4942160ac81a6a107075c129824ca103191483fc0d5049941f6481889ea0f733a41f98ce4a0f3075c1265077a0ba13f283ac75b09e619143d1507382b216340d350718f522df2837c10f20db21b4835c8c7100541a634b86daa0cf19dc33c86711f2541963ac877ea0c723c443550618b1a069282fc8111141417647a88a0a0b7240c47950598b820f0a82bc4a720ab21ac478888ca0a7213c4758812a02b146480a88688f3f1d6c3cf505190d623c445b504f86622bb2826c8cf0cad23e642788eb11f1412e0eb8248a09315f42e150478aa21b7429385c28b9b146c39145cb8b96146c2e650458fbe23f2821c0890bbe40e2480c5830e45233e480890311951f763ee88cea0834064479503f91ea40ce18a9032a07b0b2c1818250a077056c0ae830ea073075c10b4831906223bc434503785ea094281ac5990cb11d9e3a88766a0671d443568766a0631f743fd80e4902323dc408502f82e20c7c108502d869e0d44267501fa03e196a815c6a108c940a613e902783ae0c7c1875025838e09ba811c827115723bc41847c98f9222ac28c484b91a2212a423c903108d40862208464a03f233447ac8f711e94076481881aa037242c411c8a9104540664818900a02f0c7c109501591de22aa3efc7df102d404e048812f20230394807c81111ee1fe2806c0990126284a805c5dd0612133a804c3cb0805) (ReplayFast.packedGroup 6 0xffc33f81f921920afc8c5c69d0e4522b6054823300d6019406c8f331e2a15e41a28f2102a206a47628ee7020611d48c583771e5e21d443c88770aa60104478889d118e22b43e588c91012003c090807b05520abc8be8f3f1e7215f48cb85c523961c8a8ebc1030241468e081810e846702a40d480d902b216040d181a5066a3c841198ca319420af41878207238a09c28b8d1851e7616040ac81a90346087479991d7234615c48f68f38a2b7232431140a98152013402491711e290b1e0e391c50b9502a60548f33058e3cfc8ad8f151dce47ac2bb8151055e45140c9515b81523ccc8f591f11c6602a479980d922b547ce22284cea3e3036c8b8cf210aea3a628adcf2100ea06f48ea8f2f217215fc3f288f110d645cc79e85510b8a095c0524575846e42e2054c0d90aea45c4015915b1e42082405451ef8a5214ac0144575809e0b1c79f8f390aea3c547738345055e45548d09187a30e21e28b8c2c71e7e013c8b891928aeb0b1c79f8575009e0dbc2c08f21217206f48c2821d23463cec8f6c8790b9e227446486230c9247a62e285cb0aa60ef28dbc34d0a9e01048f45199809601d2163c2c71e2a466479991b723d70d3401580331e5e154c8f4c3b506d146de02691b6a387154c8e151dd88fe133a8dbd1b700e946661638f15009a466402691afa31a01d28d2c4ed099d45a640488c722d1463e8799171a31e21ca163c57d194632840ac91af1e6645c40d181a523aa0b1c7978ee7068600cc02580750fca23c443591a522e60d6c79e844f1e42154434b86db064208d28d7c1590afa013c8b881a505523b9c8ee8075000611d40908809118e21dc8d751dd809e1fb4432887b235f3c848d1d1851e7646762b88374a32b23c443591728a233cdc8ca91ad233a06a429c8f210a2215fc8ea85c51e5e19d42a28f388a2346bc8ce91a31e2a3c840d485111e6545b68b6883a8a233cfc02685390a22142c8e3857b1e76464c43c889d107247a48e291dca3d33cfc1578ee6a35f46748d18f15009a06a429c850f0a1615f48e885c91e72150c2a28f3d1e5e0ed479991af227e11b48ded1bd06ed468e8ce8581234546768d6919ca3cf1c1429b51e5809e464a8efc76b0f7946768ef80792339478e0de86750b890b2616382c9061d478628590e2a3bf3ce42a28f2f233a474e8da91d4a33b3ccc02780010a1e142c3f6886510f60ddc23a8ee6a32b3cdc8ce9194a3930ed42e3519da35a46728ddc04b23a546768ce854f035247242bf91baa39346748e88f3f23923cca8eec195043a089c74c91db81e209ba8ecc8f1115a14628ebc54f035246ea8e8c54f035215f48dd51cd82b206928ced1ad23391ade019845322e61adc3eac7d510dd237e47788dea33b46742bf81a923aa3cbc01991d71e2a01348e685c50aa2474479e51d7a33a15fc8d151d58afe0ed42a985c8a34705640d481a31e4208dc74c80492346154c2a88f2f1e7a474e01991d1a2e6439c03851a3a3463d028e7c5cb239b4714790519da35a3ccc8ce857d1e7e47260279193237b21cc47787e32399467679c81a91e42013c8e491bd1e2a15e48d78151009e46748e6d18d00e1472e3c186490cd23cec2e7861ea33b0d143f287ed11e22194456887b232e46741bb51af855246bc77351c99e7e464c43988ef0fc601c40198f2f0aa6471a8d7c04f068a11d48d78376a38f17148e2c67f1e81465e28f86910b8a14643349196a37b013c1a281590b02069477382a9058a3cfc8aa847d235f21cc43b88ef118e1f8c40480710006048203cd1af0afe153c8de40778ba6181a000c077000201e28e1c3b50b85470616281a4a37f0d0c019835aa37b46d42e251bba35e17128dcc6970ed61b6a8d7c6711e81465679b9195235e3c540268077235a46de8db87e511e221ac8dc91b5155946de3f288f110d646dc8dcc3b523663cba8dbc57f0e5a46cc79785530b9246d60e38f20a3670d0c01991b186b6115476251af8afe05640df8ee7034a012c15482c500ee3cfc3f1847711de201409081031d8946b63a58f40a357115c76251a990222072873d0e710d5469e0199172a34b00cc1ad9173089e3cf42a88728a34716040de867f0b8946860a885790325467e1a281510af2064c1bb82a9233b11b4393519b90f2461c0c851998fda219443d90f2a32f173c79d4ab985aa2ae28cacf33009e01dc3f6886510f60dcc7735193868a15d4239837686e70d1423a8372a30b08e485c50af9b9242bc79c80d9230a06a40d7806d1e423c548c980611e6615ac1a28ee70b22011c008801f078211d41bb8879113a22e42cf87351e7a15741b451938c92192c13782391e7546161d88f39008e464c0308f151dce15b4762802f00ea1fb43f58865113a22ec41c85a30b421cb4324864b1e7646147a05193a31a3ccc2b58047232345bc03a518f91de1f8c03a518d805e3b12857cf2f1b920ea4023918d00c23c540d78033068601d476290af0fc907e610381f9061d4636799856b1e5e37241d48033008e3b9c8c5c3431d8a11d422a837706b646268318874a30f227441c518582a2064c8ae819105523cfc10e91838b061e4c88291818a5a191a8bfc011003614ec79c917d8412028a8bdc53b0b4545e62d19177a1ae22d28bac6050a5a1b6a8b9c3430a92114c1ad5171837a3c828b7c7ed22db219443d8374a2d7)) (q (ReplayFast.packedGroup 6 0x68c15e823488fb000c6e48f330a1e06bc78a815903523c843f5805d08fa3cfc162858b23e2068223ec0031b92143c0d78f1500ba3a64008839d08fa474c06d90af1c651fae6e4810300063ccc1ce83450a1e06bc78a815903523c843e58f3f22aa11f443b88c71012048415491dd03491f2e0ac8ef28a1f372400183b11b9221ac78a804d1d8a3b9c7908dc9157221cc4358f151002000c2b691fb1e5e46d43f688651176168c2d2864908da22448de8f3d22f63ce488d8e3302a21fac44e88390322087428787e311de20143f288f10f9600bc081800f023a452c03d81331d32458602f8f3b81e2035a400c46d00061cb439987351e7e3cf47a08ee710023b12435c873157211b47908dc903764582400c697000600bc8da91bb02061f943f682a911e22194882886b100222ec79d856722c63cbc8d78f390a76192c2d051af8aba46e43b5844f22420a2c0875163868614fc8b14873957211b46e480031e660d142b5804f06ee21cc47787e3235d46c6099814aa23746c488d4ab99dce2ae478a92011b92012c8d780030ada1fb43f58865113a22ec41c85a322ba14f479f91ff1e792ae679080030b2206ec55c8f33078211d455352019b923b9c00187331e7e1cd479e91fd1e2a01348d791ff800647f478a856d0fda1fac432889d10f620e48a482a9227e162479991ad868a46b28fec58b058a44fa8fdc03322a2434288dc209223547e60a88227032147de22c835b86860d6a8fac151032547c611c8406a3bb067c2c38237080d466e0a8919d044e466a8e7c56b22dd471e3c98720a2ff036c03950af81b23c84001801b22fe45f485751c18ad60dd285bc56d02a2064c41d88651176239485b516180060ec40ac90610552470477388650fda20348b051c191ca22ec00182a9058a3cfc2b48733216d46ee02591b500f2475a55cc00302b241841628f3f0e6611dc55c51b5805e01d28d9c0cf005146b623a8376a233056416290609e6f012c7734ef38b164702462c5d5099d230e3b58602917f1fb488c85a090df1914746485ba1ce01d2001cf37235a000a240c48123b9000e0018f3710b60e2c8e7485ba36a3cda41bc3fd099d003600680be90071374779440b91e222fa203c407097e102a3f7c54908b21aea310c0bf058f23bc3f742c391c2231215fc90310b60bba03cc809118e1fa2001cf3700f2011c401806100be3c547738dc91d32054415f872d0e861d2479f8f3d055e15dc23b86930e06238c47288c710ca20dc3f4880d032a04840918003016a01c215fc05f1d32372477380611e2a15fc0238f21038e475479782c707060afc79f82af08ee471c1a185390a223b1215fc343038e0afc33a8f390a8a46cc437886b11e2227441988c31162188215fc1c7194632842e2851f23761c9c06c80db057e0b0c71981f904e1470e2bf91c2a3d7040c22a803b021d47a607b8218a37b115c25348039e6e200c03c51ab863e0a9a8adc4e90a11456634b87209007456478a804700223b9c031915b01b23724799857902a23b14017880321fe38ca8adcdc91e6615e41a2847523794566023805d1dce372479991590e5a1d0c3a48f3f1e7a11d48f2887311de222c8d584a6a2b33a6477381bf0b023ccc8f484750c9247ac79086690cea3cec79c8ec50ae246742e7810310f2456444e80b522b547ae7738dc908ea3b148e9c02f238b471403851d18a9e472e2e9865d0c0d47163f6886510f645aa8ddc5530aa23cbc8dd8f3c80f301e46e451b18ed63d02235c15920c1119e23384b508d5468e08184550242129c406886511214636388848886d70d2c1b548c98afa1712456c4c5097e120a288c03b08aa040c1ad812110d202a6477880480f33cdc28888c90afe02a429c80790e923cf42a185491e723cbc1da8f21038e22b203cc8c9015201e479c854523a63cba837c4c5090523268d688c8a02b0d2c0208368919340548378f151e66013c4648f3f232611cc43b8ec51dce231c08182af10120482464cf210352013c05485390a1e142c2be91d10b8a3ce42a18f3d0d2e3b9c23a837710f221dc44e88c711922024773857d23963b143918103055204828b8c21d0c4541be79990151e42013c8b850159e66463402780a90a164642054d1ad015122b633a85c6846721ac22a88f1111a12aa054c0d9015206a403582331c66036c8f88f211d323c540a888ad0afe475479791a31e7e15dc8d8823d1e76405483785c4a36309bc837c67520dd468e8e8906f87c23ce2456c2331c6602a48f88f1502a201ac0328f330af2200e1a28ec51dce11d4081837710ea23c43e5808b001d08ce054806b00ca06a406c82331e4222b4401906ea02b0d0c2a8854f1e7a3ce434991730b9e4052837cf151e7e15dc8ea8f2f0686054483782a9234608740ca883311e221ac8d8506f86860b7c1458ec51dce040c22a906ea34747141374803815206a445691d51e5e0d0c2bf82331e2a3c84035806501b2328c65091d11e7246cc437886d113a231c45888391192200c8f58e990c42171413885511e7a114c8cb82df05163b148d18ee6a32f0afc16181f88c43054432486691e7615cc11385cf232e065431082a923d947ae06c91eaa3db1e0c39151eba3aa3cbc0a88ca3194247ac10e823d1e7615cc0ca82a905be0a2c7628ee70206115408751eb8afe02041378267027e) (q (ReplayFast.packedGroup 6 0x48e601680db245d48de2b8804f005a038491ad22d06e908d60d48fff1c2a35d46b882351e9206c40d580311fee3db47d385750b023af4785923503ca081c0d280611fae488c857887510ee418c84c888f245e036406f8fe90d0209bc0ce92370b8a0b7c29c828b02dd48de911872d0e92400c23a9173094e3f1422783b906cd488e70a838b0722488a917c049245d48d670a82351e923e9c0d88ff7035248ce07b8271246319fc802522781f61a0413842358352385411a8f6d035e3e9c7fb8203244d08d60d48d751ae23e9c105c20b0406060436f851b0a3a0a740d28235003606840f182c1061d48be857922da1be01c2105c2a1041548ae2af8182a45312cc24352278aaa06028d2c4412349489622a835a8417082c0be5223a2623f123e7c57b0f9d48862c08555239a068c0c18ca10301487e2b08182a43b1a042e3521b8ac2060290cc2030301485e081807d006a11f61a2847d1131485601d83430206003c8f55213a13205b2415d06b105548462b681af032121563f287e3213222ac0b690d5032247d4189828d039a0ca43e888550569294602681af2369293e5278a51091e2922842c2450b0e4212805c245201546b6225869d0209226602c91ac8baf1a4c8b98703113221b2041c5d70105483e3278f26a41b162c0d1520b850a427a904c1df0a6d481e25e84c50811069e0d391f0a40b0414014520388ee1c0a900c8b70b3d47fe26184cd080947ee2928602a3e313d40a151e58bb6020e04181e2a3c741442cf51dd8af6153c32e85c4a3a7153c2e251c788aa129a8ddc5510afa1cec2e251b986720c3a8d7c66d04dd467e8c98473233d468e2698778a34314ec328859ea33f21dc44784a8a33b0abc23b91a2846708cc433519b8d3621ca8c3c4d108c523c63a088f0a2f745d4793517982261f32287c3750c9e143a8bac6970e7221ca8b2c8b522c7435c83051578c6e1a2a8aac54906b5454e23b8f2aa29713d419b8142a28f0bc416545a58b4a02fa8a0c57d0e8617223f9c27f02091f3e33285c28b4f15f439d91588b4b1fcc3e7450b8b4e142c2d2513d80fa1f325cdc8b50b3d2d265cd8119169144c62a98368a25f13dc0a1511b993a327c267503d866a40f2880c7d3107143ee879853f007622dc831835aa1e714fc2d050cd8b0a0e22865d187214541c68389060a19315641b450c3897a13142025087817e451c0c8507190f620ec0c850138472402e2c381a29d0712cc741400fa0d6003a74cc58d07113a1e2bf83889d0712dc20249038e7246ba47bc05b233d23be2c59100834b06ec0d246b7874e1ada475c39d22a5238e18c901291c315c48cd48d7863644ba372c72f0dc923460ac9086918f1d7c80548bd8a9e478a459c34b22c922c61a29154915f053c74148a98ea2430a453c7592199227607e8e8691371ec4838416f829e05ba0b4c14f02d105b60a7816c832b05440ca418f82a2063a1bbc34506ed06460a881908f171d4c3c547918ea61e423c6c7530f191e263a9878886f30d141bc47698ea21da23c7c7530f1d219e1d28e98904b219c412481990ce20623fec8670ff9217e454885e910722a445348659152220a3ebc8650fad1fb643287ec8fa722743e94879913a21e2405c89d1015220646888808ff723443fd484f91d6213a34ac8f70d29217647b885c8fa323dc3e8487f91ee21fa2e8c9030ba12186481886090a7240c4294899918e238a0eac8e103a9221e47088868f8f23bc3e3469591ae1a522e8c8bd0ba114664598518912f22c428c4895915e1462258c89b0961224e44b84b090c3224c258485f913212c242ec89509610bbe43082ee907f217c17747d190ba0bba0eac83f03a9003e3e8800e8f9f1f3c00747c78f8e003a3e9c7d3001d1f5e3eb800ea18f1dac2ab9174a15f01548ce50a380b64682850c39b23c9069e0ac81a6830b055c0c2509f8eba43ea0b5c54702d541ce3ad9130a0c3016c8795029824a432a7a0c34b2141312e1a58c4a9e7f0d2c8514105824e041234fc75d0d3d078e0ad81e28f3b1d6c3ce47a18eb61e823d1c75b0f45068e0ac81a2834305640d0418382ae060a0bfc15702fd06060ab8180833f05640cf436786960d9a2eec75f0bb91df63ac877c8ef71d643bd47798eb21de21c4c34d07110a260ae8288889b0d44226417d82ae05f20a1c12502851e063ac87809e7b0c743b3436986960da21b2c34b06c921be279886e8aeb01742ba4f398672431a79bc75b21913cce03090729e5f0d2c84f43718ad60d148bc837090131104241421b874a20220c9c56d02a220140c94215842a0bd410d4f21896e102278ac6370d113bce325859e957312c41778ab911313b9e02b815123ae44f48a04ec5874a458a74cc03b22c538ce2b4880522b937262e986029947156480a4ca1866a40a240bc81705de2ae645488609077219441d48f18f261c9245dc2bd061d046e099837522ae046a439c583238d21ae87285a0901b174c8044809807643448289162900b43942d1450fa2ee168223ec7cd10e9000e6e48f371d8a143c0d48dc9000606bc78a847d00c21f2c79f87331dce11dc1d88f2102b216342b490610552328465181a523ae468c4068f2f10ca224447291bd094e1c0c79e844f0d22157415186e30ede3d02400c21d017d1fae0ac82c50b16068223ecee708fa3b120d2c159034a) (ReplayFast.packedGroup 6 0x2fc10e80fd04d947de70a810107623fda8b6c1011fee3ffc70a806100be3db49118ebca12f036c84b420b82023fdc70a83b1041520ae415816c84173854105804b1e15082e0808ff704163d242a091f71ffe159c0348e1500ea1f943f1914f213222ac45c88af0b420794324864f1f4e3fa407d916d243a3db28b6c1011fee3854908821d04d9082e8fb80691c2a45b475e804900ea45b475e820b1f4d45b6075803f22d9082e70a8049007e04047fb8fff0fc622ac1058f6d2447089c90852218766405290ec1bb04e1082e6ba8d71036a082a8fbce15232300bc771516da226080c7d3450f8ace143a080c1011f4d445e88b8826a04b154c1dc901491270f9c443c881112506e60dc9220906f154c92447e787f220da11ac8870fcd08062a887450b8505a62b9802d01b60802080c1c702d239d470a81011fd208d41d690250aa63ffc91b8fd70afe48c42e350259fd239d41ee8fc4834b0e441ba41019c2a069470a81691cea00b4812806902023f142a991f70aca15fc8c88fd6820338540b48e75005a4094034885b02023d242a682350d0238540b48e75005a4094034917322da400c3f285512132171c86a857f012a48747eb4235a44608d47f45223871638540b48e7500d23ffc1ee92231f8908d61c581011e9238540b48e75005a40940348fff07720edc7e28fd70a9a15c490e9117104e025486a41019c2a05a473a802d00d2040411a85650afe3f5c81291911c2908d62aa82351fd21a042e382351fd2040470a81691cea00b481280691ffe0edc7eb8571232148767ff85711c2a05a473a802d00d2438a11ac2351f8a05a43fac3dd1ce908d608082350aaa05a473a80691ffe38543fa91f71fd2038490e9223876a3f5c135c57104d548762e38263140547de34083b90b8d1fd608081691cea01a470a85650afe3f5c1358fe907723cba135c02d01c2438a080c555020108d62aa8e1502d239d40168181002209ac7b68101046909ae2aa818100863ffc2b98fc502d239d4812806922da1f8c4558191043a089c75e87f50d0203d4135516d9c2a00b403a806f07460e4406d8fe9212e3f5a812ce15009a01247b685751d7939fe70a81a582020e9c31041699dc606940b4868101f609c478582031e92079470a802f00d239fc08187492006152c22b829321aa20ae415810e9cff38540258169034a1a040348fff1cfe172c7eb838b0ae201d486f8898834b3ffc0de8f6d0ae6385402681c31e9200c40b48069204a06441138ebd07e63f5c0d2918ea04b38540188839229e01d41c583a71f8a081e0209130834b3854911839100823f120b4c1c71fd240947ff8e151aea35c49198203040e3d2401881691eda16042ba81a51d7a3f5c06f922e82d338547f490252466080c7a4803103ca01a47ff804d0ae601d470a804d00621f943f19099115643540b491f50a960a2c15490030e920b7a85cc57f076a45320d2c0610349409670a83a3020218862a98fc4847715cc02680df0403089c039811b944a0642034cfff1c2a35d46b881a900d20044015811b1fee08ec1008e75008200fc7e28f491dc606ac2a68f6d1f4e16042ba81a51d7a081c02492271fd2037c03887e520c6489211dcfa70c4208ec7e246218352154c080423b874e3852100cfa702363fdc01580111c2a08d47b681ab0ae63d240218fc50c423f5c10082351eda18847eb85731c2a013491a42019c2a06ac7a480431f8a1554026802b002a06a46ba8d7101b2038406d8fe91d7a1a048128271043a08ec0eb817704020c3c85c852705120aa48b68194a17317143a4900322e621a486b88991e15188670a862101c2036c7f4909787e63af2310ce15009a01c43f182c70c423af41f987f587ba3fa2310ce15009a01f411380be846b38542ba90b91d7a0874024807d01b601c431087e2823700ac0088013035238540d7856703623db47d38f49008600fc7e28ee31cea0ea411a8fd71e1638540278103246e48e47f48ebd046e03d40cf80d70552046a11ac53f1c2a0ea40d88f491f4e06bc7b681a91aea35c4922858d1d7a069402480db04020a84038817f0fca157c83191f7200501a60d48fff1c2a35d46b882351cea48ec0348f490fea3fdc0d7839d1eda3e9c9268fd68feb01a47a4855503523e9c080c38b1c2a0e6c1d68fd71fd215fc90e40699c2a01a4036838b1cea06a46ba8d71036206ac7fb8f6d1f4e05642c085751d7a3c2c03e92411fae0d34030846b034a068c74382a905ea087423684ed017e1fd489d8121090e04042629096a4830e6c70a523b9c2a00b40d48d751ae249047eb923b1d7a012406d80710fc60b1c9258ff7035e06c47b68fa71e924936030858d034a05f610082a102f9492e70a80db00fa01249258f4903563db47d38061100242e2925c57f035215549248fc507ba3fa41db85c70d023e9a924c3b506d148ee70a802d035249147fb923b1f4e3fa42ba80e11eda06ac0268f4900e215543f2818320c60a948019249200b1d2c8025249a3aa491e8b98fc4a48b017c0d48e15035e3db47d38237248716340d15241835238546ba8d71246e3fa491c8ebd24763fdc0d781b11eda3e9c7a4805d046e067c0d182bd0582146c91fc18303020a8491ec1f7061d48ee0d48e151aea35c47d380f50aea3db40d58f490aaa060c0c0820103ee0a74187823b2049)))) (q (q (ReplayFast.packedGroup 6 0x149c8c0508f8ea61bc413a91090f192106055908e83db0afc42081eca50b156c0bf484d9046213286fc4dd21bd4a0e0e681f091f31ad447c5281886218dc0658408a4ff1ed4366877ca4fb183c3c7527b879a030c04352798fa6225a93bc7150e3649d62fe85f70a6d493e270924ea4e70c5c35a8766a477413432b84ad2476233292bc4d3064613ac3d5833920ca1e843d185f924ad400e27183330dde400c8c7525186464942936c09d24d949c60eb82550196191419e824ca4df18643c7526d813600a2934c6cb24d149ae27290e6a4d30c8c3da926789a61df2432c86507c549960c382b291f30c5c47c8766a4c7215c40f525189a64942930c55d06d1497e0d08f330c7e101a92ec5870341496e8ec8874a4b31eac832517f8de21e348bf8736a4af160c3bf5255888a0412929c1ab1ea949463db923ea49f1bbc3c6524d8b32196a925c441090949261c28536a48f062415952458b321cda920c619209948fe2ff9064a09b41343c7523b90fe0f9a895d12b03d948d6199878d203604f2919c5830e4123e647c8298a46340fc48251f7854e0c0c10951c9888211828dec6ab0ecd464625683e6a31f1aac79e5185a0821d9a8bfc7db120d45b642f890aa2ab1bf43c650e7865a437e378878c851f0a3c0f94ff79fee0f9282bc3130132402e0868130a00741043c64ff791022052432c86511f93fa62af817e9faf08440ed86029dd7155c36e852d0c05374e0cb82469b7f1fec4104dbb9dd636fc02d80591b7536fe7758dd300ae36fa775c04b009a013c7754fc3809a0e6c2bc807521be0dda7d3c4550076415c1ad4f6d8aa6472270ac55120050dce2a885531f8504de16e85c280d338548c88069026e0ffc7eb8e1507ea3fa41cb83729dc715e40c843739f4e3fdc09b85751eda3b8c1b980691c2a0ffc8c78fd6957310f455c4ee380d204dc7718e149fef04dc0348e151fee3b8e0278ee29fef04dc0348ee31c2a464470a8ff7073a15ac8b7900aa10b0174842500b86e601d470a484b8a8200c43f287e3213222ac457816d24220c4c0e6883e8203040403a483f8ada013490891f504ea0ca4117884b107d400e2bd86650e8a17127e2c4eb0f413d2633385c69dc70ffc7eb4ec590b645ca75ec02f236a439c7624e7f8e6a46f273ac45922a90dce09b80691c2a06a46b98f6d03560dcc7a44d7380ba402a1b9c1a900d238540d78ff71f4e15541b948558a5a1b82112c541006215b402487e50fc6426445588af02da48448fa82750626087c11281e7857e21040f8417d805e0e9c91241379c2a3b8c017817d1eda3af40248e7f1fee06bc2b68fa7076229443f287e3229e418c84c88ab11723b149088fc5043a45fc2d08649230a3b8c73f8ff71f4e05f47b68e150762294401787e520c63b147e2917f1cfe3fdc7d380f71cea05f47b68ebd1c2a01241d88a510fc622ac9088225043e00bc3f290631d8a3f148a788b90ada06bc6b985a30e6a400c2ae813722da3d2209bc07d0ada1f9484c8151115e05b442a81e7051a040c17787cd028a0d1c1a48933026e217a8c2c26f04da07040f288af1e9145fe29c85410a7a3d24801916d8086489a802c56122d93ffe33387009cff05f47b68e15200a3d240d5802f1d7a01247ff80751f4e071c73f4fff9ffe071c7d34fff9f4e39fc03486690fc6435c3f2906302fa3db47ff90611fad3ffe70a802f22fe14e42a98ffea2ff01a42bd88e90b8e1d241da9247200540160348555038a3e9c1b9c66906e53ffe9128fc49e17453c0374d7580820d9a0bec17d1f4d22fe2b08801808642aa310c2d11e650af62a088be837b00b4871417d80d2161c70a8d751ae208e40de81a90346068400d80110c4219a47fb81b11e920b0415e817d061e07dc3fac5db03c5188603482390b0e06a40d08d751ae2188428e864709e60ce43d088011fee154c7e282bd200a46bc2e58269085607e43fa8fe8900301a411c85870352068c00881a11c2a35d46b881b11e920af40be923d04d1188603482390b0e06a40d18011034238546ba8d710c423fdc0d88f4905820af491f4621835201a41b9d00511d106f603485871d7a20047fb9185037a19a40308fd71e1618847ff87e321ae3f5c70a8ebd00920dca310ce1507160e4431085c6900301a475e8e1510023ffc1d7839d1fd20fc47eb4fff9c2a01241058e751ffe3d2484bc03100e93ffe70a81b5040600fc0c0856122be3f12400ce151d7a012470a87e321ae01a411c85870376068c0308fd7073a4702034c0691e15082e016804922fd0406033800080d347dc70a820b1cea00b4034804b00ea425c7a481011fee082c73a88011fd20f747e280431c2a3ffc03491f70096487429e90030a720a940c181c11f4d48be1d98f2ea44f07041528182900320047d3516d80860daa400c7e3058e435c45590971e92385402591f7041639d40348fff244e3af4857807d01b605a47eb8f6d22da16340da88010345489e3f190d723ee3ffc0808ff70ace0fcc1ba8fd6a12f385402591f7041639d47ff81011fee159c0348541243a3fa484b8fd722de01a48fb8e15041639d4025802d00e94876016856701c2193c45fc8bf00e5425e70a820b1cea425c0808ff70a82385402591f7041639d40168fff0ace01a403987e50fc6453c84c82c7117222bc2d081e51f4e19241f98ebd00fa) (ReplayFast.packedGroup 6 0x4c4606380fea61f0e645f2509d97fe043e092909c801f003c08752e98b0e4ba2986c54f0b8d4c2e3858482a61311d47e1447d805e301a045c08d181e022c61b80db17b5022e023805f00ba2f6c6728cbd18fa00b40a885790736022c23e810318b54c1e2918028a60b0d3420153038ce2171297fc7a70ef9283e04c8a0e93ff02644ff52fd86120bfc094812501ae0ffc12452f99a2a31b473a92e31af94ba60ac81bf25d148d62729234a5d3153c18284c90ba6477429b87490e861a7a8e3d02303214386018802d181538ce00c8536940b013c87090a092871f9403740778ab201da487c52d0c15240e26684c308051ca60278376829b174c875410186960d341df408d820228146768ac90e524be463e812702522f6c62d804b02060234014834b069a33941df8475137102366078bdb005a33b418482f702ae05340ac8211192e32f40e481ad14a2250c487808c8203303c5028ced15921ca497c8c7d0612049c17b84c302524b740148157029a05641088c97197a00dc0d6805717b6072462d81011286243c081808d8fca02343e64729940a33b46078ac9098613247198cbd0e5233f463e848712060e2c1cc8e9919c9240e23b873312062f6c8488127025206c464b90a919c2316c0be9055238d240e84892e923951ca6848802b0b162f6c1d8872919c2240c63e4e339c6631f297cc38b074a47be8648ce09c6738cc1d88bda9c6747bc2b69091181e0c2417b8e3319fa4ba42d085a30c921cb439a8cf91a02155c34b876b0dba0a941088608a5d300ac45c914f02022f6a719c7331c6547be0d78bda8e531f2c0d481b70202325c3f29063213245cc1ad816d19f2113c14585570e7a1ca2481c04b07624244015801709860bfc0218c9718b606c408191b50fca453c46d9099117205b41498cf9239633f439e8697058a240c45987230ba61e8a8e5c5690e66168a848c53f0a8233840218c969e17012c63e4a05981e049c0948a051e1600a41a58ce1239604a40938a051e1600a42978adf1592153c18482f70ce64bf484881c50b8942461a68ce50696338426184bb09921d243a18cf908c233f4241845308e62742785cac902ae0bdc18482110a62153c785860695bf049c09491ee940b2b24607830905fe006400b802b15be338450281a917b60e9c97c90910af616042bf857d197a09246728cfd009a4ba4916d22d214142465ed8ce1074e19cc2a7830905fe171c2e283b725fe33942e9804f260201c4974824905aa4242980c3a70fca1f8c83190d7234e428467c873b19f94be656f92f8a5ff14dc301872d0d221d8435f8cf90d6f152435b4a05940a2f6a97ec2110c0d2816502857b1592153c00b80190ba614dc56f8ce10056303c1d392f907e2339408092fb809e0e9c3f287e320c6435c8d3919319f21a5c67e52f999c2472c6074a0595be33846078a0523970f746744a0595be33845ed83a719ea303c25d84c918b601142318455038a2a9404983b7140a33940799239186d2b7e5648c0f06120bdc0218211192e2f6c62d8adf23954ba6094812501b2036c06b8c36a3972f6c01591cb25d216042bf857d197a339467e84731f85472e5ed854f07160ee41da8ce919ca48dc8e58cf4a5ef1b2c23252e98a9e3404338874b0b853c2e3388d0095bf130c26481a9035632f43e58581239a33f463e82a90096121c23b91d7227621dc8508ce5076a3a1a564c30905ee085c9748cf1181e4bdc6708bdb0086325c015830905fe2b241cd83ad076233946748ced07e615fc8448c370092036c78581a90356068c65e4ac997b6316c0218c9703d200ac26184c925e206a40d881ab25f233b465e87cb0b0233f42438c7d239a11dc56f810d059a2b22978d2f102d54be65ed8043192e12ec264835f08ca2a040d881ab19da32f42c0914ca5ef303c1f08cf0a5eb012c03752f387160002785c16b1e1620b2978c82d229e0402977c39b075a349a5f0cbe100862f4a976c04b23ad4bae1a6840ca5d30bdc184821719e2303c9748c9703d2049c09483df07c233a4670834b005205642918cbd06d20ee45ed81c90356250a974cc0f19e2049c09490a907c23382973c3b503914b96341867f18320ebc60e48a789aa0c8445352e3854a05fa970c099025d4b7e24d849d14854b761a8834d09094b6e2ac855708c14b662788711090d4b5e3af85d98bb2133a368c6d108cd4b5626e875310b94b4e2208462a5a3077412652cf8bf617d429b52cd8d8a1b5429b52cb89b613745bb52c98a4e146c37050df865a437a963d2bd05cb417c27e41f5898a12fc24341ef83ea0b940f752c5a0324074199928d027a183c055840ca5871104960c4ed257f0dec24252bd8632024409752bb89ba137c53b52b9867e1f0a03bc66100ed4ade1d183a11c214ad67df8df9075e3f02959c0c7070e101a958c51b0a4a182c34452af944a47d278bcdcb1e8606bc78b52ad89da0e1c20652ab8c8a092a127c70b09de1e82125c24f05fa092a954c4ed090d4a9e065863704ba0932952c7ad0e1641ca951c70b10dd4a863d8929f8c6a0cf43d1529d8de22cd294dc58b0341235e0e688d6a53311240825297896a121a94ac05d033d4a4e2f6809903e14a462358406a51f1864946c33309ca1e3a945c31302c20a6a944c3cd010d4a1e20b904ca303156c0c04855a0ca155c42a8606a213)) (q (ReplayFast.packedGroup 6 0x4402e8c9318aa036406d8cad183931566228c87181600340308d2b08ea0e6c652803100964712006c1a9188a321c6058ca50062012c26184c90f96358c2438c55001a1f8c038838b07363a64695400d88ee012c0d490d7058e02a48508d2b248611ac10e82370552324c006812098ab31146438c0b01b22fc464980db183a30c610480a4981706c46228c77076206a426684c30992315400880410f96404c60584871ab630c464e92431d3208dc1d98408986348dc91c8003186203d607a8bf098ab012c0d88c4518ee3154017834b076205642668127098612ec264812913fe00a488d805d0ad6324c44c887b0fda01c406c80db195a302a63bc1b1188a326c62a83b1036206a426684c309761324433845510d221b486b888f18ee32cc3e587eb00c2017411c911b192642bc6ad4c7787621ccc253847718ed32de33c8270995b04a48be4ca999a606ac6564c69996e06ac66e4c4598d231145f647ef8e3a0b2a3eac7d50fdd324e62081b11861321e64181b118ed31a66348ccb03563292634c1af0362324a622cbd7035a2f4a610c6750b024c325f8c129024a08dc06b4bc38ab6083c0c048c98e86232256fc6750a9e181a564c2f70976182430385570ef922c610291809097157c913482b8a960a4c41540bb99e202ec6a280fd021e35da1d1d02321a9089602090fc836b0c2417b81290142029401f8212822b013c43490d7034902ee5f883ad07460d2c05d8c21008222c44ff8ccf17e2212c67881b5188a012406f8115195200c45e18073047608946b58d570b0a19a40e38f6c93ff049c094815900c200a21d1c3a3116306d426184cd081e10121d1c115195234442a6803d036a311445880d917e20e8c024884b00e61f94831817d18d1212e0d481b5022a32a420784cd098606ac6788ccf00c2212a458c40f099a34440da8c45022a32a405d8c2106120bdc26180a521fa0794109801117e2037c1d180490aea06a40d58ccf1097404c20445758a9a00f487490d4836b045465480bb184204a40928cf101da02940f2857500be06d406b8d11043a08f411b803d0a9a35ac667857317e206ac02691c721a915d605d8c2119e203b408a8ca9081e15d45f8805d199e06ac6978bf1022a32a40189309190d15d626684c30252049406b823d080506d605d8c2100820d2c67880ed014a045465481270252049402f80d700522b7c11e823704ae094c6b58ccf1eda355c0d6864f12a1045605d8c21022a080c6784115807e04a405340bb881e022405d8c450aea331c08a8ccf00ba2b240da8a24822b2fc402681870aea00b407080bb188a04540d491650aaa33c4425805f1a5e321c03892370fc635ac86b857b0cd222c42e287431ae1212e2ba855501763114044840f099a130c094812501e2035c4ff9319047a1d2c201857f0b8904562ba8bf101c202ec6228127025204548549086822b00b402680730fc6435c45587e502a2017c6978c87068a15e48518377022a023c3e6457597e200b407080bb178632a42ba8d57075e06c42a08f3b199e013490e884b00e53cee05d8c45011204a4092805d159208dc79d4a25846e0174809931e8aeb02ec6228089144a333c2ba805d0119289665483dd1a22331c184808905ee08645f881ab1449331e1d68bf0944b2fc40268553005a038405d8c45011201cc3f190d7144a0da4507801101e22b22512c3b520c234ba15ec1ab00e502ee05d8bf0831f148c1b440bb8156103c2668089098602ec0c7808d00c210120c7c0bb0156103c26684c3081206ec055840f099a130c11c9243080902ee016804901ba01f46678151190e02ec8b281ab19e232a42aa8c69031e040c2d2834322c2344205dc3ad0416289403e80dd0092333c6638d6b190e00b410587e3229e435c05d88b920c234bc67882bd229245146ab42bd843a00b4154818d055e01a48a28d5707ba34448b08ca9057a150432485a31aee1cb48c15161897613240218561117e489c23251458b0a19a40e38f6d210f0f746884cc7844e15cc8434c0d871601c20c7c1a9044e35ac33488e90e9635da05dc151058e22ac0c8818f0176145408887c6857b06ac1d7856d057927fe98989ff263a33a24ffd161043a08dc4ff8c19198e4c6433f8d4117d20ec4016804d035e451490849ff93fe19fc98c49ffa2c208dc12e8257047a0874989868513fe4c4c5e283df17e127fe9898c0d01c227fa606c6491842309460692e5183a15cc026921121ca4c824ffd31313fe0f7c8b2532589ca04f28b2cccf035e355a8b0d16107fe35cc9898649264a35145f48d2722ca19a46745165998e15e46a0839d22ca4c82992d16126264c743369318a63b303c1ef8cf0a2c34c74094812522c2240a991c1af22914c8629d81af0b414c7e26684c32486100a989c6610cf619e49899319898612ec09280f10a12052a330d313024a198407993188cc34c4c330931d811a017c481531b863a1da298acced073a3392989d313024a4c5498cc42d02954c562189312a48701849214d5b995a06c46ad4c3f987e4c5406d80dd17d14c565e280df183130fe5e38c0501c230fa989c66126254bbe092814a8cc34bbc331865f0cc2130c25d81250a1203fc0a552ef8cc6022c046865d0cc2017c02e8bdb262e0f04977931514054c5e65e81af19d94c56330931101194c4e26684c30811) (q (ReplayFast.packedGroup 6 0x11c05d817d01de3394008808d0056011c00680bb021e32f467481bd19ea08ec1828c36837b15fc18482ff037a0ffc12340ef802202ec023800d009e05f465e80ef0af606f410e862081df32f41b78cf501de238461b417d8b0206fc0be46218af241c2077c30905fe09240468129024a240c07780d6860b03ac97e41bd802e00642a782f70976174c32e85370c8e06f4301410f8afe153c33983b7026e4c32023c0bb008e043c1c58ca30ffd043e6768047060a043c31080bb19c233a42ac9220905b43f405380d903ca083c41646218c42003465e804d1d7a316a416c575192d1886182810f0c420fc4674462186120bfc416824d0c42490a416c36f20f5043e023830512be043c020800d19c2316c4168c3700923af2416c0eb001a0ffc67a85670c9e43cc45b9099139a0292087c305069a27fc4af8047001a04a405390fd03ca036408788af105a453c039804d009203ac619410f817604a4087495f808e082c05d4305808e02ec18285d3001a02ec0948ce5009e15ac4af820b00e61f948a79063213222e44e680a7008242446708c5b0b42449c1ad8e750c921cb42278cf9218e2b224e6c00d0176079410788af192d082e094820a92bf013c09480d912be00ac050495f81b204a405080d912bd0c16023830501b2339402790fd0056257e2b5800d007e325c05281e5222e22ba23ec1e5014d0c16023800d017604a423e820b805600c4087cc97041e029a023c08d008e017465e810f262a33b4105856d011600348718ce4841700b46074047821e011c67241bd837a22c43bf41bd89860bfc18284c90d3e1dac3d04047811a011c045800d19da0e742b581bd0ad60e740068c0522de082a458c5d30f26197c323447da62a33946768cf50ace438a087c10f011a018423e805f0022003405d83f1127222c465e493987664322458ccf521c20234023808b0cc220e48a780730fff33b41d48ce08cc315cc0c88227186d11f6046805f00c2011c006810f07e248bc67a8ce1197a30dc6768c0f075205a2105c073041611f2087c2ff011a017c1848061048e007400680bb197a30dc6768c0f18fa33a42b6802d075e08ec1058cf50fc6453c2e98585115622e41ee915d19c233f44598cf90a7a168432486470f26340207ad0770ed1003605d81a9001a03d45ed93170cc204d40468061021d198667681b1192d043e5ed80f503524c546728ced1e1606c42b58c9706ea04d443d808b181e1fb4016807081eb043c0d4854f01ea04d433088c8821f043c17f84c30af61e943ff80f50352153c09a808d0022060c15284c90afe12ec2328d010ce2172c3e188bf0a0e0ef23ffc74b1a0105f607d8d00826b00fc5e140f5826a03d207dc54f01f504d62c0810f8a9e06a468080fb8e964c0a07accbd192e06ac5ed400d8176003409a80f5021e31a40be84c3116215fc07d860f099a100c33a874b05fe130c0be80fb0c1e1e943ff48b1826a03d408786750a9e06a42e2874b18d1043e33a854f03520bdc25d8205021e22c42e2874b0efa1822458c6750a9e05fa3ffc5070f85043e2a782050cea043c0bfc5250c0d043e2a7820502fe19d42e286cd0c1103ee33a854f03520bdc25d80fb0ba647743a4874b0efa180a07dc0f5026a153c0d48ca91b0222c4102810f18da00ac0bf8d1525c60a2c1d38d7d25f21a4c39887d481eb06a426684c301ea30844e6817d0ffe03ea0bec1a90a9e19d446440fb82fa06a44e68d33184203ec26680f50976130c2648c49071604d449c90e112bd2736809801f25d1257e0248c251b02036c91649398a9e19d42c085c511620814008817f059e47320bec4c30c1e06a461080f5099a05f43ffc3b7081105f60d480f502f903ee0948209186203ec1de8041014d05f626684c30c1e103209ac6750a9e06a40be8581026a17120bec6750a9e2f3c5eb81a909860bfc18284c91192121c1658bfb055e11dc59c41358e962ffa087c0431161003605d81a9001a057c2ad88b1040a4b8c015804302fe0a2c087813517c22fb45e5853f074a4894436906b23d62f3a09ac135190606bc63c4135826a31946af8d0d0a9205f209ac1af0762315c66b87ff1981043e05d800d0ab606a4102817f05164b8c458804308ce00ac008803f02be130c17f84c901ea1f2c80987a5090e043c49c8135188230bc6268c3b07621ffe3ff91a69273320c63f8c53191a27346454135826a11dc6b18d1d18e614fc0bec17d0fff41b48f54135824a1ffc0a9815512be24e44f38319026a1d4c0f647ff944a31cc3ff8c2a944b01242338125144a31946388c5f180e0ec42b48733234e114c2eb834300fa21c453e81110fad28963ff8c1d184e304c4e6c3b10e66469c34987d48fff012406d807d242a343468c83b11cfe3a24038410f89861324243802b17c22f2c5e28bcf178e2fec1a191eb08aa040c03e805108ee1ffc4e687c6801b06a426684c3188a00345e98bed029e2fc407a810f144a404c07e8408944b31140068bed17a6053c5f8810f035203d403080fd23fd043e0d48bcf01ea2f1c0288be503522f3c26184c90f96404c5fd848717ea11dc5ff8679021e29343278be881eb289402e80f497e303646058bc700ba2fc2605c0d90352302c1048cb717fd302e05580d9213a30fa5f2c01100c232b45f2930f178a15ac90b8bca801b31146438c0b001a) (ReplayFast.packedGroup 6 0x1041e14bcba0764824187466380ba473214ec31f132a0a742fb8bcb0cc6081433d86790cea13cc83987a305f60f041e182a706fa22ca5e5c5fd0bee177c4ca8999008e10a43198cf919ae19c45e58cf505ae2cec5798b7b153a062468283c106f6490c5b786f51eb533d631984f3067249dc3d24bcb8c6613cc19e8cf51d1a2f2c67e4d0596762bcc5bd8995153a1fac0c48f5507820f0c39a837d11663d6266bc633085213cc83a87a30d1a2bcc19c85bf0b562cec0d08cb715390a76682814b0c6610a4279831f0eb6049419f89cd053a1e943d68cd69a0b26544cc84290c661a242d985ab029613cc18f875b024a0cfc65487a5060607640ed85370d2e1a6c8f880d1054e04148494d01a1560f0a67ed04b01a61f2a67cc5bb0f5a1a3267ac33d20f133c6140830e99db0d2c1a683ba99d302d409e4ce586ba1b642b14cdd8a3e146c3934cd78cfe0b341e0837b06fa1c9c89f8cd385020a9a62fcc5f054d333e187903b03b614da665c34f260932a618f8ca8853b0c7c14e923c998f01048554cc189e61e7265ec2db0f8a41d416b8af3153a09bc0a582cd147e2cec3f58cb783123d72659c2ed0455078e04281e2995b05dc10a4ca98426329614e830e993b13dc19f87a48c83190429b4c9b8e2a14da649c60f0cb13236221846098af17c462b4c8b9e7a1a842334c8789c604f2641c337061d31fe0ed85dc98fb00fc90c4c79902223aa63bc11909c604ea639c5e90836407c638c5e90ed131b640892bc98d3301c1e14c658c1e08aa62fc3030431316e10a821903ae09ba62bc09503e13156314862f0a6d314e214868c989b13b42044c4983ae084a620c37b091118ae31586310a6d30fe198924097870cb48bf48038ea6200a3ffc4e917850ae61c782b8872b0ec43ff426b872a09aa61dc67923bd30de2b69320806f00dc9784c33874a3af20b4c05302d108ce1d2823298630cc493746618ace198223ec53d08f90c162a58304834b013c0d24c2f88924aa2528c02f25e91d5e1d88a508eab0134911403b807648922e8c7570ba11a563aa869483ab054c0ea4c2b86324b825f0c4e517c12f5e1968bd693cf0c844f34c27863a04ba481c4f31205309602d8ee286e7153c1b94c218afe3db260ec3a7234d302e01d8e74917b160445e4bcf89ea2f3a4ffc34d13fd301e021921a980b018474c4185808606125fdd01909ca2f84373848697eb105c27e4bf19e5e328c1084be58a0e10e25f0c3330f192f5e270915497a713ac19c87a0979f0cec06a814297972f2c29b875d0502409a5e5c1990c62412a5e3c0c910592f163e29074978710b420484b70a11003e03e8035001d2b26747878c94fb0cd46e94a3f89ee0cfc3d049e78d9a1dea4e6c6331e6d240e31f87090f39070e4f389cd067e29a4193833d15da28b405a81c316ae138c09e88210ff6240c5ac87b1147d27360498a2c838727344818b5909d60cf419f82fd05e2279c3d887af0f2e1eac5ae8b5f14fa28fc0448b5b145a141c20d85e9012a3e540348acf04de1ccc10c81c31fbd29f63fc88f5090e11048c78b54947f2bb45348a2d016a29f24f3ca3f139a240c5ac84eb067a0cfc534832705e241944f38b5e94fb28b45ad8a4d883603924f3caed145a02d4284840f085a2d6c2f489e6947f240c5ac84eb067a2bb419f8a69145a02d419384b509a2134c5aa8b5f01260c74097880f1032407447f813d09c62d5c243870b237a2d724e6c90316b228b42ef89cd09a62d7c512c093140b0c74097881911fe1da24fdc42d0a1127364e685df067a2bb419f8a69145a02d419389e7812603943fb87f9203a21fc8c8813c939b240c5ac84eb145a103c20d8b5b12bf1ec4284493980ba4432481c33f217523de31c85368fc31f8409e48eb812604ba470c33d0c6a1e7a458c70923cd21ae19f84f71e6e1e8431691e6905b0cfc89747298aae053215cc0330a7e15ac03a88eb0fca1f8c83190d706b6124c39442b785720ba415b4805809a48423ffc53f234e1cd48f146618a763bca310c03d0a9a0d6a287cda71d5206bc74f447d8ad21cbc2d14305852605b2135c05b0a1d082e27c87c0832321ac0c841bd900a06420cdc6cb0ef905f60e388c8808f011c5ed410f821e349c1cf8d04821f0e341c98d0881df016c310401f803e43d2023c19b19d202ec077810f19ca05f4023800d037a02340458c0f005a09ac5028cf519fa15ec68084cd098622c40698404837b02ec077810f19ca05f4027800d0252082c05390fd03ca083c06c8c9700e61f9484c91e121a9066e05d80ef021e33940be804f008e153c00681290ce606f4670882d0066339402784c3099202340458073140a1f8c98092fb19fa22ac86b857d11ee171465e819b090a1c9a0dec3b9219105f61c5839123dd043e07780bb021e0eb41d38ce912723382087c10f00be30dc1a680ef13fe31f465e804d02a20034092817d0116303c000802d00fa05a43f28cf507e203fc1c3837f147e27ec48c917882fb043c17f834d01de27fc184805f048e007465e804d008e15fc05d854f001a130c10591b700ea33843f287e320c622ac8b9866119f233d42e9865d0c8e14dc1bf869704021e82087c34d01de27fc65e804d008e003405d812702520234014820b236e055c6708c970a9a0e9c03a87e5213211f486a40ef802202340208ce1074e))))) (q (q (q (ReplayFast.packedGroup 6 0x5b441388ab23ea09ec4cb87c8a65b17b4732532b8b2e196a994c5890e454c9e2c58722a6431f7c485508ba11601d26b1cd6325794c7e6af81eaa4bf206492f531d83c60c3a98cc42921c14c4e2ab85510d094c3626384b908c54c0640a884303dd494e4078331203a33a2913c57b244d050616b8140a477106c1988619247546be31c9300a01f403c07440818102004487f50e988d610327aacf551e46494c6f24f55a61a06bc0d88f129c5f16ac34441419dc6050214ec1ab1c79067e22b873682830a7406c819f059a052c7178093028138be06c826f21e62dec2ff831f0f0212d425984d51eaa2d920a0c125153a2bcc59d818901b209bc879899513321d6418f86d7054a0a7c5b2814103f23a4474c8d911c5e4b3403681b116b216ac71f414196f6036413785ff027e05047ad9065235e227420484c51ea93d6e5bd84b51eab127c2498b59257e2dba0cfc29d059a4c4c0cf85f90c022a7457982db16f62de42cc8b3b03120c7c06c814b01264c648748e911eb23d5439888c91eb543a618f82fb257204fc153820f21d2368298cca9d0bbe00345798b3b031226543b58775262a2dfc30c8fad24ba3d720cfc19f05394c4e14e85ff033f2a7457982cd1676062418f80d926321e0426a8b65033e3a4476484571eb1067e18f82fb05fa0a9c10b8177117e028400d819f26254c6654e8af3059a2cec0c4831f01b21b5c1528b650426085488182fd00823a4476484551e9d4c5e27a902ca62b1d6451f8f3709ee160c84353139e9e114c7ac4ca98eb20c7c654821309760a943c0530f9bde3d740d58f2ca61b371c0d68dd0a60b42ac45f80410421161e2c38646a60713cc3d187a10c72326a980c63f25994bf618f86d50c021dea974c5810b8904ae049812a853b0a74974833b21294bee18e88eaa5f3183c94652e9853a4ba419f9094a5d30a7497482c105ae3c467998b3b0fd62dfc16d848916f61efc5b786f11fba11d478852f58dde48d2978c31d02594ba616b829d01b24bc419b8b3b027e4ba4579826f153a062454e82db0f7e3774751806d01be2d642148f64a5e30b341a052eb86fa101a974c29d212a0cdc59d82d715e62a740c482db0f7e3d72972d2751a4e14da14ec0d9053a052a971c7230de23ec2954c64504a148e679b8c9d0e821f1214ecbcf053944de19984e5226e4a3290dc0d900da48e25a7cb510dde2d3a80dc333203546ce1ff8488853b0a7416b91b2853b2bcc90d92a9053a3d740c482cd16750a7690d8af325520b6c06c87bf0f8a0a745ac806d059a49dc59d52a985ae2a7293bc1891ba149be6b18c26a4bf23fc3b25241a1d237ba91ed01917ad48e665e8b588f2b1c9c3ca924a9c3f369c70f80e11d4d48de6d38d9301ba378a916c4cb0819489e2be87a491a71f7c46952258de248d2911c37b244313b4201521d8606084290dd21b037646ce1668e9195e61fac94a8b3b05b62dec8b28b6f0dea46cc53780b502323a4290dc2cd243545268a48ddca4372df414580d905ae2a74579826f1676062416d8b7b243637740368b59197a1e0c3788f730e4a10a41bd83c10cd234362768d0ca4370364341867f0f7e0a745ac8dd780da375a90cc54f0aa2317a0d1c58b00ba068a90bcd73105948462e288e90afa1e7a904c57d0e4547be22684cea3cf115c00748f789e6240c47b87a2a3c7138c1998bd7023244da8f0c32f22fd4776198924ea38f34bc13f830ea38b214c40751b783b6349a0a1c4f51a5e050a8d9d29523e146063738790a037075c123904b0156183c80d93248577498c15d517f8c3233a480dd01b251945f62708c30a0ff095c0eb833b20fd45e627683390e3a43f28b0c33920e1455692e916097370f7c3b446fb8dee1bec3e48b9a9baf45546eb516fa18612128b2d29b1e6612228b0cf33252a101a8aac3ab1ba945266e781ad1c21451619f912f8f5a41c2877d0ef0d75449e27b833f11a1446e6ab911786060a9a886c71d0f4943f631987a4a0ff18dc83f50f58dce2f82879c5ff0f66279a874ce5501b63aba3c5cdd30f15438e3d39074a1c316ec1e0486b9e6e189c43550c786fa0ef20efc1df1a4d42be26284849a1b3434242509d879618e42ee509386f60ef2848c76d205a4b32843d02d0efd41ee3c086a10e6d198e331858b049141de17e8218a0e318cc73f506d8b221cda835c2a720633cbc23350278082118a7b6c37b080d3cee23584889e1709fc92a4ef382ba3472420d28d10824c92771c0d91a893af647e87df11d53a663af81db061d04e680e884702720afa674c4e519d13a263868d2a9cff13cc3d14e75a0622082697c0d11a5d374e176822105653606197813c81a7034c8d94d7d863a358c0964d7787fe0fd41dd4d71816a0cbc6434d6ba52a497a6b1d0451e79357e42188149ab702ac4164d33a4ea34cc29b4d57843219e41084d45979e052a699c5b30d1106d660384668117011c04585df036934be066802891a3234402e882c9a5713cc3d04bcb86060bd41848bca93db0d3c975496385021a7a3eac7d5181525864b089630a6d27ae4f589ed0a6d349e1e585dc9a3b09fc0144cbd962e2dfc65e829d1a310aae46b8af2827308a415581389a332b5468ac31b0be21da447e87df25c1326e38d8c9a9a231a6c3934d0d898a100a331c2490cc60932682c2d704cd33f62c4872699af) (ReplayFast.packedGroup 6 0xc5454e80d915e64434137861926da2cec0c48ed324ba3b22593c33119d108c60a08231162d1ae63558b26846332f40a080d9024609c456a86b9046132f60d48cbca737089c7ae539989da2fea3c5c7530f154e5e1c38062a1ab0c5c86a5391888e133a9c4c707088e120a86ccde507323782636c7070e1e49d2597c449020a0c1c26746418b124362091ca9d01b2052c6368123165e075c1298640a62b0c8c35f877ca24f0c8c1874cbd824641d4597ca9d01b2052c597812318da4c54191939116f92cbe0918c6d262a0c8c1788783028203649c49127166632f44e68141164613dc3d18b2f08424da47ce536382ea0852893c123262a4e2417884f70f460b448939362a72b157437053639eba20b46f78ed71df2042c98483ff1f214c5606c814b02822c5c18a88eb01264e240918c6d262a4e4444d936316f14e460a08b17062a23ac40c88ff268240cc5bc87ad16f54c560a08b1727220c54475880f01b24e5498a84d516ca043476b5395947e3cdc5798b3b06522c5c13a833f024a1d6c5be8751057e072c187869d0512008400a80a120e2085c10885d32727156c301539182822c5c18a88eb103223fc9b689cd0f5a2dec819889aa71f0c549c7538981b24e240a5538f85324d0a9c6d1a91ae144365798b7914de02d4049910c8c2f008c00e80d68b27185c2c98658a71305049c48b16a71717e43008c9aa62b0cfc3ad812520764c548325389862a23ac636812304c22de4049936388364d8a9c3c70b22cd4c562fc9314975f1ac45d753858bbe08529c1c4f30a6e326c31f87a4a7031c748b35341863a4d02091c1232129406e1298197066a406a790c4b31e414dfe1298197066a412a225c44b0d3d4df66f78e5501c23e72091cbcf02454dee010801501414de680e901910814dde18a88ea8f2313843c853658dce4d22091ca9d05ba0b440918b7ea1ab09d49b2412382822bcc58b8b3b16f60c5413a9365101e23aa08fc54721324352004c1230012047a9bac37b07814dce3ac84d508821f9c242537182822c5c5bd8b7d062a3af675e9032a6df4d0c8229272a6db0cdc0a08b1716f20c5404988eb083620543fd80e5015647c29b5c6a723b14da61fa91f0833713540cd4299821a0a629b3c56d23e94d963a986f10f1530961a28c24a6c720543fd93619ab60392636c0d902962f3c636535f8bbe1a843c0535d8d2e1c8a886c8eb08364042636cc6d21291abe19c910c8d4b1a943578518a6b715fc29b53358bda07c2636cad515e631b4941c141162d31e6365877898db31b463c928325c31ea44e64c6da5c220b40558c6d0ff24cd45bc52e182822c5c5799283a57a4a0c0e68313101e2a745bf8753057e09d41688b3aa5070cc45bf5101a506357c9704c2580b644046124e8986723a2263ccc7916f94d66373913298f31ae4613881911fe22a456a4241863a31e2042c241010949963739264a6af0cb437e910717ad4d56083810b0fad1e2630786e70f114d4e141830e830715540c14285850a1b0484f423182c2395436f8f2c845b08c4175822ca6a340cc820924ea69f1c448b3534d8c9a1da29a5c81911fe40ca9a4c4ed22cd4d1e2a98466a68b13d48b35343862a043409648f9821a23e2821c31d102223d48214841866621029a0d2fb208a31c263bc32b18ed4cfe4799032a087309c82187688037006c00880a0a67b2fec4075231a46249aa931cf37047a20b290fc043243d497e409884f05290ad608c84e3056a498c09d522b8aa21b7214cd05305311b3e3678536a1030c7492f8c26977b085c1098bb7807e48aa5a9c023002e02825a7c3510696118235ec6bd169e2d4a35ec6bd177a1bd45db46bd8de21bf45da46b981222b52286c6bd0a1a1ae2320c33b210118ee31d8640a6771394199813aa64b0c8436b84d50f014bfe1999324a523406493550e9a1d20942944c27b0a6d48de1c083c0a4371b9c620516f86f63b8e276916e82833b8c0a04f118c1e02ac1254e1fa522092a678c52d0a4a1c9a0eec1dd251109260ad815904911fd606987f4996f0f2c8d246058ab618120ccc19904951e4637e8790909318f432185368feb092c968819d00510ab619684e517c20ab409d427b8eba33c2117c3210d9a4bfa042c0850fe908a691b8e1f01b6037c7254141828203640a582d7059a2bcc56a8b3b153a07341948189045e20b405582291092204490d422f996e050406c814b15e60b6c5bd82cd16760b5c54e827b03122b54048831904ce2dfc3e186f11e2201b45ac8429045e486e0a08e9198562b52117c1410516036411780df014a392a13dc14115aa024418c8321257a2054421928309ea177c3bd827b20c9314e2df8c52996f03640a58cb7067e1e0c0a0828b05ae0b347488af316fa2cec1338a9d243649da788cdd10fd637b265bc14101b20b5c16682db15e62cec1338a9d0f7e3c4465b53398892133a99bc6f1167531960c38c64a66b025452652498812101c1e59248a6671b9c2464c8384fa320a998c5e90ec94cbe41182ee9b7f02542f881ee81c736fc0715279a0322f820f8c3190122073495e818d9abe07c20c5c18d031649e23c5c3292032214c3c582be9eb707340f5483d8fbe20f213dc6d716ca1b347ad422f86621d4c0e6880f102a211c15f87fb108608bc114815501c607c40f5861d0c3601340d585470062)) (q (ReplayFast.packedGroup 6 0x117c1e085ab0d3618cc0c7843109e6117c201920d0ce219fc3d484b7098a402406480ab19961eb407584650d8e14dc0ab8215090a13cc16687270f4a0c9c49884df19fb42bc09e445f86fa063c06180c709e618cc2188ccb0d361d6c69383c306ba0d7c9d085df0cf2011c22f87a901d633f4305853122373c2c0144cfd863e446c33c85df008e1d6c0ab8cfd24ea0bec3cb909ea74318cc21880f10d11117e22f845d0fcd349e34d818f0ce21eb42d98633086213cc6658d26a15f207440888f51382125c9d04d27a3aa119c363837d06f613cc16690af0f4a0bf469393c10a6d063e27c818f02954f3e7978462a76b1b1c84f4d6b85f6427a02ec05d1ad54e966038462a41b12dc26286d90aa61182151c0130022035a0c7c82d031e1a0c33e869b0f5a0fcc2148633193a2f3c068920d09e63aa492582a3092a3d5454d418f905a18cc27987ad0d364ed40c78403098a12149a3c2a3092a34462508b7285472d5c24b8b5c853f1064522418f8c664d1c06880d51ad613cc6658c9d067e04943ad85891a220e243898ea9053e117c151818f27490a8e00b83630a6e0a8c2fb93d08547099c9dd429f9e16049423386d9053e0a8c667903b014a01140a1534789e60cfc91385c90db24d1a9dad3b50d35333e18f8ccea76b13cc3198ccb193a1eb416693cf07864ed41af853527494f3e3d6863309e616ac85784030f2a131425b86c708c942be1bd91d5227e119a4e0cc2b15b126c64e084a1093a26c24e0c9c10936275a34dc69b215d4c1e5a08c7716e9234698390aa8d372344218869b0f5a18cc203837b275d47de4088c2a9ad713cc6b5920d06721e9234dc8d101e21a6a688c75b279a3442837c31f23ed347683784029a231f9c2c48d331a211a6e3d6869b276533f618f81fd02ee347234dc8d119fa13e434d4cc78ab2331a34dc4310f52135c1e086330d12177c02387a909e61d6c1fc837b0fce1a6c3d282f105fa0f0c2ac90ab260a00548e3c60b0a5a113267ec7ad19fa4eca8dcc2fb05e20a9a67ec8d10c6610c43d685ab0b6633f42798403098a402466583bd2156005c29b93af0e2644d267ec37b0f5a4eba34dc7ad0c6613cc34d8cfc91a3234421490aea0fb41f409d48d191a213e4416814a994b45e460248d189f223440a542a18542329213ec75b04fa46e2468c8d10cfe19e43d487ad279e4f4c9d941f7824a0c7c81d81f702ee471a9e9c0d505ae18cc2798403098a327413383bb059a4f4c34b855d0db54f4e45f93d12156121466e53d1863e010462f53cf8c6632743d487ad09e61d6c2c483f901a2049427c84d70fce34cc34d838919fb0b3467e53cd8c6613cc8bc833907121c6c3d253cb86060bd415353c7863e4f1a9e4c57304354ebe9d78b73093a2d8a468c8d121754f1e2aa855123ed234646890af8f5a4eca699c47f0fcd23463198c9d067e049416684f319961d6c27c88d1063e40ec857837b0e321c4c8048d32a15f0cfc3ad8125063e40ec3198c9d0f52135c2798ccb0f5a33c466e90af063e1eb43198c9d067e13cc9e38727244e4ed29e3c2810d2e0ef445f82a6a15f0fe432048d18c6613cc468837b215e488a468c4f3059a03543198c9d024a13e43d484d70f5a1d6c6788cdd0c161a242d587270d361f9c3d68c9d19e2078c092833f0f52337430586890b561c9c13d88d105420ef4855802b148e10649e2cef51ea6378c7c2800303564c229e1c55522814f064c693bf892e26829decc7714514eee7aa93b0a5bf11048d283eb09093aa679782a508cd3a0681d8d1d9a3a0c3a619c88309f9143e7428e9f1d023a946d3850f1d52015c6194a4f948e0dec96f8a49094228f2523c4f9149e125c24e8a46a77312dc20153b3a7662da424d8b5ca76f128453453b599fa0fe41e053b3894212745aa4cfd8852488c67e8402a48f0ca492353b1953e128454b4a07940e125c50553af892e123c5b453ad9672125c59f53ab94e64ea624b8a6ca74f1314206527780da49da9d2cf0b1a5d4e8e24b84a1154d4e865ba88a915a5210680c901d03ae095419a8840a73f12d434f5385a6864dc68d48c768d9f1b04367532b88264caa9b6c4d509e642b43bc9065218a0bc431f87a298f3135463c5301813217b49808c2aa20302642f69100a4fb49f470f41ed8bd607b2931c4d5218a1df23b4c31d102223d4613876901124e1290bc6b1271d4106618904118e148460cb80cb048d38ce8208768975f157c36e4b3386d2119a35cc6b9175e2cca35cc6ad0d71007e30b801f0a6d048e1fa8f9c80cb03640a58123035238cc0328f37067e498c90b81a91eba4c3c6f79211035e3e8a931c06502463cdc51f8e33105a1d0c1fa83ff0782498c5ac42898a3e0a22931c06d21b148462aa92109c67048c0d4806501b238cc137401f803e009406b4e33a4c6052a425c84b0abe38ca9abc6010d921dea941c2f10ef91a7634e8288856b0cac15a500b862a402a86ac161153932ce0c48cb3248d32f686a933e846304649ab406596fe4a0c06c814b179e32f40a0806516f24db411882de80cb048c06c8cbd04de37bc036806502824dc416f872d273e3d743f592431f62467c7c8539f96760624579537185aa4dc29cec1af1eb94436049900f11d53b4e1c2848899d306b4701423184620c8c0cd8b65197a03640868d4519d11e46196879099d3) (q (ReplayFast.packedGroup 6 0x143e5b5848f16e9113656691e315a5078623284630db2405209fca7b173a2ea48f18b4a810b06c40d58f60806f00dc85d407b83c2177201bc2db027e2f1c336844d063e197c34d86290c5e18dc335866509ea049401b818f0c920a2c27c91110f7e42bc3b690911d06275c83788f102ee47c417e8217014201ec527850f010a10647a98f771f263e644f6c56d072904fe5e3866d089a197c317866b0cca00dc0c784f907861efc4f6813e87233de41c88f86834b19848bb81a4978f0b6c5e349d793ae0d9a619c53703b64b925e3c44d031e13e48a193b3006e13d4226818f09f210a49758409096e132c1e583cd063e13d409287bf0bfe1db413f80a11aad2d266f28ddf071e3782226c2db08992b2628d8388889b00dc27a844d178e4c9436b86770cbe1024501c4c5096e11924f6c42909ea1efc99286d709aa197c20484c508c9113601b84f5089a197c4f68f410cee10241e584070cf219c43248ac90f661d1c16c82cf0e82182c235855b1eaa280c7cb8f9b20ce378c7cc8d011eed2b2601b844d276627b632f84f50cee10241e589ed0ce24bac1e185590c161dac1908b49117e005c66992ce95070c843c04a479866242a503cac909f9273e8a5929a91e3452c799476d8642273a226cbcf1a0a0b6c16b84f9006e063c3df88f10c5218bc3358665276613e4888832109ea04948f883c107860bec1fb837b180e0a9c3b686c52122133c013844c91e30b6c16b88f0939f42443c048f191e210a49d948f189f2063c3df8321222200dc27a81250812101c34484b7079615fc3c09091229a0dec4e740859ba236f46d98ddf02a2014c90a403789f2063c01b865f1506021234dc1571c5504fe1a5831f117e084c88182fd1a21021627c814b05b604fc0928085063e00dc200866d0c5218bc335865f031e13e43df911120760b5c166909120de22fc6b984f90f7e0c7c20083ff0f0212d424288f10d36291a042c4f902960b6c04242a19eaa0a846778bdf035e32fa042c13f024a00dc042866d07fe19ac332818f09f21efc8888321140e0a8484281c907824eea8e3c4c10996100a740c31d15b5355e0ab815b1aad00de27c80370295320e14093b4940f04946414037806e063c27c8e81140e0b6c8a1c7bf215f17fc9924e818cee2a0e99282db0f7d281e09f80d509ea049401b80ab031e13e466582db05ae0b3478587bf2222099c94a832126e64c9436b903b0ce2119c697835f180e3d5450393a31506280c4714e5386a214cc2948723091938ae0ad82129c4b156c305403785b600da680c56f07291fce22487f299cb01e408e429f88220a7a634c7df185500de01b93b2978f13e40c787be9407104420c8a02969b3d043444a438822290a54ac55306d5278e37886fd16e50ff60498a3a806f0b5c01b931907f9275e02193d087fb10a401b83c107fa10a401b85b321560ef24e7c9d7092e12744e749d793ae123c4f143fd806e10a41e084f9031e00dc21480cd0ce216ac54a81df07f92a5606682a309ea40241fec7bf04ff005c00c81f786424b343c040cd89664ee201bc2db006e19fc33c837d00be0d34214818f09f2052c3df9111024a04fc06a80cd064240ec13381f704fe3a0477981db259a0a9a13fc32120760f0c190804127a208640ed92cc806f0ff41fc842909f200dc2dd83c30d1215642ef8047178e42aa01bc27f0852063c27c87bf006e1a242fd8d00806f13e40c787bf22220dec214838b0ce24754166872500be43fc0468321069a13e40a5813f019a40ec7798029020a12d43c082a5149e11ac01b8dd11b7a36cc6ef8ded055e115423b8b4c806f31a454a803701c23e52634cf5301c238ea01bca9501c2000c0d58036952b391c7158e251c62394c157845503562a5213fc37b07fa0fe4214818f09f21efc1908ce50d12177c2ff87710ed6011c13f8c69054d339627c818f0f7e0dec1be84290ce247541a684f9029604fc06a82cd1a221c946724d11802e05dc65481db259a41ba672c2cd24860c840528045054a1e0425a8a4f0d3710647688ef51ea63e6c7cc82af08ee450a13fc27f0d352f1e1bd8429178d243e28f890e978f00542dd87b30786156426b8bc705f20c7c8e384ce978f00543d984d70d36010c3a382a6969317ec855469b860e0a048f7445f8ae643ea0ffc369002e14da0c7c2d70d361ea43d6818f08be07fc33c867f0c6610c4279826319ca2f1c20484b7098a101c1e58ccb059a118c23286d90d8e0da400b92490a6e16243d283272756137c857813b169234445ab4b49892a125c5a44ce589e6102425b84c50796101c975837b028a4e9467284f3199611943638537059a24c485793ad204f31dc4c641ff8c6613cc0c7843108be102425b84c5080e1a6c3d681ff204e1a242318ca301fd409e2bf920d0b9107fe3d687a90d36063c22f863309e610c4204840725d6131425b837b204e1a241e592db0c16332c07f846503fe1b1c9e092e4a04f47542314ea99142204427dcc2b14c1117e0c780f10d36063c21886330f5a117c27d80cb00ba3aa49dd4d2788222d7a27dc45f0c66063c21880cb00ba0324279869b0f521eb433f86711a4e100c26284b7241a4f3c2e492270afa0bc417e83270906084c27d4cfda04e029a27dd3cf0156118c1b4802b278a13ec67e93aa9a4f15fc8ea85c90db2119a22fc18f0862) (ReplayFast.packedGroup 6 0x45608a8c1c8f771d643ad87bb1b113e9e3ae8759261a1b6a637cc4f1a2e35b46c18545214221d4831803b18dd3d260798555036e1d7c3ae81570b5e14dc00c82db030504fe69291a71b1103ce2aa836f189e06dc26584c11e9203cc7d386050d02172c8f2840d04de03541b784c1098e120c16a8b5b0eb21d6c91685e9027d48b65f28d7a9f4f06dc7d385cb0e96340a542cab1155618645424fa78cfa340a079c0f31f4d2e365c690dd8c0a2f7a5c6cb8d17e53e9e260836f036e15547a4922c971b15541b781b7098212e42638be30a8a4d5c7d38bf9171a17142be846109062ff45d5c4530e6211cc5d54b8d971a4d6c5fe4b8d97f22f8c2aa836f189e1d7c3ae84c10972131c0ab86e708c2120c2298473171a27442d785369f4f2f8c2aa8c4f0eba1d645e6930d0db61cb439d8bfd08e63e9a627c38b189e3cbc9d04f498af63d221ced0dd17d60e7469453b18ce6171a612c15118494eb69d6839f071a34a29d6cd070726342a627d3ad189e4ca41c583b11e5e343a397c72d0e5e46fc68d53ad989e0e2c7978be2989f0e9462753ab8d06300a0cac1510d260abc28c883b0329313e627932982ae15548894c4f874e2fba478c3f3189d07063af875d069a23c20dbc1b703810c363ae875b0b161c820e0c1c1197e0c340e08bdea39f1d743ad9328871f0e3c60551bf8eba1d649d651b587562faa868c73521a1457e39a8d1a975f14fc1d491be8eaf34dc3978d38861b4eac1d881a903824eac18686418ada013467180330a7e190467d915f0e6a168a320c53f0eba1d64152855f0dc62ebc227872d06b6414493f430da75607040d4875f09961d7418684c109721d640ab834b0ac246d43ab864119fe11f467d82a5175e1d1c6814757809a339c8e7875718b9458e8b18ce6a36b22e48a7804d236a31729d6c2a5175d4eae0e281c119dd0816102860aa74f1bbc6c650cba19642429adc73f18054d5e33e8c02a2271d7c3ae834d26b519ee01f820301db03b488946058cf6181242dc85b237d457e45c914f22bd18163af87590c094b162c292c526ad4e963af87590c92192c5f98605840a18129d1c3f117ed457e1d4915ea7434e845f1839b1a0d4e861c683a717cd4e461d58ceaa6af0fc468552e599ee193c67552c58ebe1d740ab834b0ac214da3ddc5070f754a562b5856d19894a2629f853d1a354a0644288191855295e20b85e901e91aee2f685f114ad152622985490d7549fe2b685a2a42b1cec89141918ada0642906cc0507d64692902c619100547c621180b50fc147be18d85eb01e91f8626f87e0a3cb1d0c2e551778642134c93f5143902223d485f8f3ca23700cc2a2835a82df00e42a5816e976f0a945db51038966492a878d0f12206380288ace1b07363f6a854d0a91fa60e7c7db5103874e3eda878c38d073637e2854c36f0726423a15ec0310579129e23a84a6a12315e4878508f9f7e0e347e9507d8ae21f221bcd0d706f141be01e816ea0cf13442304e8f89be13f47478be09ec3131425b84609de7139c9254e81897a1422520c41908222902729c4dd140d38ae2689020918b4b6c301875f1189355e97891a9027534763ee88a49a230cf43cf45ad8b5a1a22676c7b318f132a631f84f3080530ee2d783ba95070ccc92749cf862a04b20d1c1a3139d0e461c883a9073a3dd215cc04f057123463a38c3a8c7b0c8c9ab43058e7244520eec0390609033e06781dc88970a1c22541df8c7a077a41fc309008e177c17b82168edb06bc41f45d789ca4b12196c32d211d144639885d688030d0c288427f86be446a0fdc32d15d5030e2768d1c81070c640974037806e10c40c784f90106197c33286370c5e18a433682cd05b61efc8888321264a09fc34d88d10192031c06183ff08020d041e08ca9061242443b689d7096a07ec729877083f70c0c54181fb20dd2a0e541920491a313e416d87bf06421a6c9929111059a03fc0a2834119520c240fd906f21224b342768ced0ee109fe041865f09f20b6c0c787bf0c5218bc3328037086209fc1ff8401264a0f0416682db275e26c472981f7096a2d2a13fc0830cbe063c31b866d0c5218bc3328037086203fc0a284f905b61efc8f282cd068209fc9928321014e008c012812903ee09ec25a84b3220a121c9d7427f8642006400b804104fe00fc96684bb0ac64a22080c10111a20f0a665c3191d012d3e5338bd714ed020e16d80828ee31dc44dc848f13692a0e0bb80448ee3125424d89d08543280c2014083806e10c40c780830cf2097416684f90f7e4444992832101e205142038f2106820d3454186d50d8a4ebc2768c4d2492133481d41e398562b32041c2cd006e05140c784f90f7e0a841a08321222210c416b81e309da4acc3f98d0d19960e141bd8083018603ac1fc808d207600a43b8868923aa17242aa80448ee31dc49c892ce810734341c284ed19964acc1908f21240e03fc6268487099a0f2c391903b0eda09ec936808283c7078c9d742a18862032c16b8e1e83c700dc27c818f0f7e0c8421893250dae42bc26a84670bbe19c42fa8b4f08ca280c02384bd088a481c94080c70186078c85482a705ae0b3417d8ef3252a0d7c15093b09a0b378c0d58f529a0302941144cd3980a101a5e3c0b51b012e7626084cb08112d2e276848494f712f49d34a4fa0fa13f2478c58d0a6d)))) (q (q (ReplayFast.packedGroup 6 0x3cc3028d131ada159c5f980330302344c62781a51ade1784635872d043506968b9905121a1060630281b717e600cc627875f0eba055c0d78cd10b1a11ac42582a9058a32246b7806908ee1442079ccf3057219dc68140ed836e0c2c18090892485001600282031a8d001602a8d292652350c08a8d4b0e6a03b40f28d0b189e06dc3a780f3199211ac03082a9058a35440028d49202633aa002c5690d2614fc1a185cf0c96198437288b7116a1e1c3c2840b20c6476446f85f302a600140aa870307aa1d8c55c835a81e7015469481151a96342c9948d430e6a14fc6278c631816418c45b81a524fd03b60768c1b030203cc6a341818ebe1d6471240f387c2342a076c0551a524ca46a18d0b189e06dc09a803f0dbe351c0c0828b0abe352c39a8c6308b2302c076886d11b217a428640ed8a7e302c3ea90630a26480202ac0f300aa082c60d8ceb06de132c26080ec841703cc105805504060f846a34203840a33aa0d2c1af17d5015610580f306de1d7c26584c10eb6118402a85550af606941018647080a08f41ed8cf2840719a43328d02834b1d7c3ac865d0c05015610581b707b60f7402a8d59026a307a02ac1a508c2082c1ed83dd0406313c0db82050cda35646118c7d0cf6157c623838f00a9080e079836f0996130415c8d59184603b410141a581e60694230420381e606961b784cb098210140db8d73197e129c0d240ed807e080c0768404894f06bc5ef42b98ebe1d649c9420b81e60dbc3af87590572343c2aa820b0a86344a230c36f01e6471a105c0f31a16082c1ef8c14841706dc15c8d0f0aaa082a15cc0f31a160694627856b057230f402a88791172338c1028d1323421cb43978d1f10ea2f8c0d78cc2840b1d7c3ac855b04090ae60d280f306de06dc5f181af198635cc8e3405580aa47020d2c0f3034a1d7c3ac84611a26156c30182b90cbe3492230c0f3034a342c62781b70ebe1d743ac875b02ae177c2538d0f0ad614ec32885a1116a11844a58aaf155617c41ef8a81182a080c34487bb1e9243ac68f86f919851eee62781b709721d64263855f02f211a45448d1a88c3129c23046f9a1ae22ac1a281512146424437c86fd0f92179456144a7836e03cc0d285551a160f7c60a820b98fa338a0d2c1a507b6129c2aa81a5041603cc62781b702ae1eec986875d0eb21d2436d47bb8ebe1d7425c8759098e11a46a5889908b22adc4a685e90a6e16ac55944a7834a082c0798c4f036e12e43ac84c7094e157c23487bb0ad60f6c6a58459156e17a487d44a7834a0f6c0d280f3036e23bc63e84a691df03cc67547bb87b6350a253c3db07c2306a0d2c20b01e6313c3af8759034a351c2ad86030c921eec6a1856b08aa43ea0d2c20b01e60dbc62781b70ebe1d740ab930d094e157c2f08455154a25340d244a784164c34079836f189e06dc25385910776115455244a784164c34079836f189e06dc1ee88ef08b22a944a683bb094e06dc3af875d0eb2055c09a855b183e14dc2d5860291df06dc6b78135185122662298aa48f7719c46aa45438c0619748e344a78aaa06dc6118c7d19e51186079836f07750ae61b791c6841703cc63181b707b60f7463581351811069661d853681e703cc08ac55f0eba1d640d240f3894e15ac08a8c4f251203cc8af85430b4503ce26384b908c2129c08a80f306de313c0db82b90416114c5fc44a781e6343c08a836f189e06dc9868c6708aa082e1df8aa4822b1d743ac820b0f7603cc08a8d0f17de313c6b08453183a21b444784a719091eee0798115189e1cb42f08d610e622eac6b2411586de1d74260875b098e045439687350e6617845fc8d87035e23bc66c45e18abe3e9a08ac56b189e04545f181af1986338c33786051a2e344c3308543916a435c44c8c80822b1d743ac81150417157c0d2c2a5261a1b8a08ac56b022a177c30287bb0eb21d6c67d8c5d072a1924119820b1a05045626384b908c203cc1b783bf0ad60d14627811519f633cc3ac8453172626bc5ca8bdf0a7e0e5460e8d030bc221a43a087c90d2633fa08ac56b034a35bc08a8bf2834b131c25c846101e60dbc1df856b034a2e442a18bf89723313c3ac8453172a17a422983951721069626384b908c203cc1b783bf189e19bc0d28bf717f24e942298b91a7562e420d2c4c7097211842b58c4f18de06946bf4c6f8ad6313c1ca84530c92192c5c982391b0a1d04637466f8cde08e27a4d0d70ebe1d744a585370b16418466148758eba1d6c2c582c50e450e3e43a9063071d2eae6878c67181621a486b8bab0b1641846664bab8eba1d6c390872308da0b148488ccc95132abc55286b515112e363ac875b0a0e1f0211cc75f0eb608e42c347bba1ba2fca1c7cd891a4a0e3c63a46d19ab218146774543835e3362079c0f30aaa150c3dd86d11f4e131c25c846109820dbc373848319c62eac67d46d189820dbc26386e7090615540db875f0eba055c2d785370032060c3688ce308e6274422a8c5c8f77150c3dd874319fd1eee2aa85430ebe1d74260875b02ae33fc2be872125ba14da2a1c555036e18143408f490b8a15f47d38543098e12e423084c106de120c6b78d13175601a22a1c5551f4e2e3430281b70d0223a42e2857d18de159497483450b9e1eec68d8cc31a3e150c0a890a10d26496a3ddc5550d0206dc2e285650f76) (q (ReplayFast.packedGroup 6 0xeec06585bb0c8d129e22885c1120a14341d7852f0a52148429990e712ee129c4b586df11e623f40a287df127a30ac4208960894f47744ef842b094d1b7e29785290a4214cc454903312c232844b9453f8da212cc29f46d186960d44231466184be05c410a453f8a1a0ebc29f867b075d032628683af09b2144c36886df019227c4330834d06a24c2a064c4e5019224f236fc51309b2143436f92dd13bd1b7e28984d90a1a0ebc27089f10a7f14fc2f946d18a1a0ebc28986d08cc3277c21586608cf70d341a5867a8a1b114428688a10b83204447a8c2707c24c6a286c641075e0d341a584fd09b2136c26e85c10a7e19ec286453f869a0d3c214853e8b834b744f4450d869a0d4424289e126822482064c42b019113d61a683510df1114632083af08161144214842b0be61b9449392fb01261c0a23cc0931fed114636f864108160ebc1a6834b06a23efc7d9845107761cfc7de8473226a277a228c34d0c820d2c7d98d091a161b7c20583af0ec21d442e084fd113e228480c881111ea4bc46138f3d2636144426b902d09e613b422884f50a1a10f423c893717c22772228c9d107b2114443045c1869a0d4426c84df09b613742e086f992764c2c4a045c1869a0d3c20280d5069a0d2c1dd85c10b76476c7bb46df86961b7c1d7834d07791b7e1d786df08561be236fc64108161b7c6138703902a204444088a109fa12b41f246f98c82102c36f83af01261b9421489268dcb0c7452b8c710bd212b4432440b8dca141c281840a8dcb0d2c7df8d0b1a12159236fc3af0da30d341a5866f0cf710ac1de466f8ec21484299834b124a17840a0936f0dba119c4e940c9869a0d3c27a80c88cc30d341a784d909c624f4064c0c9080919061d7840f0c0b0d341a583bc8be714bc29485210a6624949a089ea8bc324940a089728acb1404282902c8a2323d464544a7869e0d4489a878924450ebe28889bb0aca246c20c851113760d341d784fd094e136426d89b5249626e22b2c511137615941d784fd09be051449a43af875e22822b2c5650b3f0c7440888f50b3b2e6c61345658a2226ec1a68351103a15944da848f169626e22b2c40f0a2226ec1a58351082e26fc231834d019a3a0c31980ab0192272c97f89348ac30f741ed8a048a87411498d453f8c66100a288c1490a21144e1a58351230d144648d831d00320d2c0129341012623ac05089bf103223fc79e86a10a2226d48de89c50f72118472d451186960d44833450d87b22182253c44f075e1dc445084fd09b24b72230c45308aa35f2205c34b1a42349427f902c875f23d4408834b1e7a4bc4350845708ce26d21c8c34d06960eb41cd8fb2871f1d2436e42c1858222ea0bfc51b02fd01be06d806e80e7012406f83af00e50ae60dd87ca854b15042d0421b87222d22105c7390aae1dac891420588c6498423241b7836e2af45dc859b174106de0db8abb0b2e2aa20dbc5990b3a2e7a0d2c03d06b506062c488b2826b1c3c241411588ea3242002c1b7022a0014152921e822b00142b084b9098e119440040ed99ce11cc67f4055890a1c92002c1b7000a103c02a80ed2486018408a8134827f0f6c67140ed81da04d60c08ce281db04d402a9329000a03b41ed8d0e81db04d40768005189e06dc3af875b0ca214ec0c08cc3186e04fc45a821d11560f7c60a8c7d0cf6146c61e87551a2e191c3368d24830300141ed813580aa4ca41a680ed000a313c3af875d02ae04d46898d5900660f7461181811ada161429b855f1ade069466881af009a33cc33d8c4701be01cc3f29063181631aa0d2c13500aa06046b681b700c2404c6794181826a33cc09a800500aa060466881b72486183c20780f2830304d40028d1307ba308c02a93291ab203b40198c4f035e08ec623867b19e504d600281b7026a08140c083dd1821015602a820b034a34c2105c0551a0e0f6c00241a5840a339a076c0ed17e608145ef4181840a338a08ad01301e708dc5ce40ed800a0f6c5f1400581da00140798055189e06dc0c08d071a5a0d0c2a28555022a318469b8c0b10d2069469f867d04071d2c2e241a58aca15ec2be85811a6a34e466285cf0d2605443e441818302001499480ed1ad206463418b8c83034ca467780ed80aa03b40c08d07258a345a0c0c0ed000a06049d1805517cd0606076800500aa060469a803300aa339c3378cc5252a06bc02a8c4f022a069469b418181da00140db811507e235fc0c08649171a36120c0c18113da33520c0c46b058a360c2b48394827f06bc026819081db0014101856701e6192c2e78c4f041622dc45a9063115623040768115030204fc5f18bf918162f320c0c1b722e2490a09fc11520c6313c09f8755198633646058c58827f03cc08a85670b9e313c0db88f1030205440d7804d23ea0aa410d90630ace192c2e786a10572473c3a0813e85731a8429d859105721a4c8ec895512a61a0c3a642b987e6314210dd06301e614ec627872d0e6646fc8e78d1f1b0e0d0c88d86a323b103b66278bdf01da32fc0d78640841703cc29d8c4f0b3e1cb48df80f3189e1ccc39a8bf91b0e30dc43a8cd88407159c079864b0a7601546278d0717ce080c83188b7186e167c662872d10ea46fc3ab4203989e06dc1f08c17176e34dc6058c6083030fcc61a40f380aa03cc698860519cd03ce99486d107e2) (ReplayFast.packedGroup 6 0x26dc29b8581126e337a077c0ef05f307fc69f839b18050ae61bc8826834b15f439040ef822a35a40ff8d3f0eb60be423681a501de337c0df830d15624e9c55640ef822a35a415c80ee834b1d0c2398d8c81df006408a8d6901de36142bd82f908da07fc69f800519761d7c3ae87590eb6251c5578ab1229a14dc6c485390aa634940d2883321460aa437e872b1b1903be08a8d6903fe34fc30783071a060dc40774307822a0ae46b442f983fe0c1c17c4371843a132c260875b150a1a0420141a5807a418c84c81a50d6a05b217cc1151ad22a9c15cc1c71a0504560ff8d3f000a32ec2a08399022a3634239873306e2001417c8cba822b001465d82f903fe34fc1cc875b057221d466f84590e4a0aa408a90ca88b307fc183c4c1098e121215cc3990ad6001465d85410e5a1cf42d18d89116e42640ee8c7483ff001465d81ff057235a417cc1b118050ae60ff8c7503520ae46c6800519760be425c8759060e131c2bf914d1b120a9c149893b1a4a11a422c8b2d12e2444c2a78d7b0d26152c3988549165623742d887d9165217ac837493b803231d40028cbb1b120a4c18382f9054e1d7c3ae84b9098e154c29b846508ae25c249ac0f9014907fe15c8d8d09820c0418384c703fe3494648848708ee301466f82cb055e2d141d38c0283ff0ae40ff858d0afe36346b48cdf192211dc1578ee718e907fe15c8d8d000a32ec26084c703fe35a42a08935239622d44558c91090e45746028cde926b07fc6b483b1180507fe00c875f0eba07fa15cc75d0eb6162464882b91ad21d0c43a852f0e42337c2368057126a24ec16891d492770aa40028cbb1a4a15342008c74926f06ac601493580320ae46b485890ebe1d7460183a71a4a07fe2a981fe8573300c6488005197600c40d8804b076201d43f188ab05721cb443a91cf19be0aa49b342b99922001465d8031076206c40258075229e22e42a0927f19be018415c8d028a5f1d743ad92088a1b146c39041ef82c207ba0a6c0190ab605321a5c42b078500661a5850d0eb214bc0a5812500324c5a497c8a7215e1f0a495c1d704aa0932493c4d50f892496275879c92431374618491d8846246e198920491e33abc9cd8fac91df10dc43248d989ba0d3245dd149035606c47b54899a6f2423243cc0cb049521962dd868c909707a47ca42c19c1606ac7b2423f847e0b02400cd0500051f560868e268f77058471847899c664a323c3c0ab011203fa3c2d2b725691dc61728c2a8ec70c6488047578b3239ca3aac4df17e91cbe3d38e888e07105c52046f9910222922f9c33d0be51b960c790708dbf47dc45046d18646419233dc33f049d19be0d68eba8c830c8c2ff877a8c0b0c8c91f45f38c6a09322f0c5ff1891170663885e911f622041f445658f86019215ac2750dea0ad22a1c4f1090914fe26a846286a316ec347434d883213f200cc52f133200644d484d5131212cc1a68351091e12144c8434b869619ec4c0452f8a5e109c302453389a613ac3d585088a5f0d2c4c0452981fa03e4046452184ea23e2289c4e7090914467c48f1f03d23922286c019135113fe3a585c88817134c1c8c4e70a110d2e1c8834b069a102c25384ff0a420d2c1a6840b094e14a41c585c30e9643c227fc67d21e1129e1cd83b1074e3ed2205c391094e13fc33e840a89ff0d2c1a690f088170d341a5840b09eb0e341cc8df4894f1484294838b069a129c1c683a51bfa170c16e85c6894f0d2c6ef838b0a4214a41a5834d1be20e646fa81c70b8d102e6f8834f874a37f2087c5e900d1032626f832b149d0066064801908160d341a584a7069e043c283838d1a75129e205834d06964eb4283838d1a7d0d3e1a6834f06960d442b290a90a0613fc267440b869a0d3c1a583510816103c85485050a024eb408784ce80330064064839187220d341a584a689b30aa439144a7894e37c41c98df2894f0e7c1c68dfa87230e9c1c843e1863e05c488b902e8437150c978401980322662012c2d70db90066253821b081e03241c5876100320d2c0128439014213d426b891d25f6024c40883e1182a304c450902d09b213f227ac019004a129c05080c9071610e420784f507c2032418e85c111d6228427e84a1092a137428643e181920d3440c88ff26360e941c683e11cbe19f473044f5881e032427a88a109fa128424a84ad09ba143423cc47925f514364958921254a24ba27ac34b0a21129e10d840f069610c425384f51142144437289d489eb103c06484fd0942125426c84df09ba051427a893e894f10c407c80c90ec214bc2908603069a0e9c1c68d9507c237fa230c15302aa1f4210dc0c90936086a1d7c32f23e1086e1d7936f019214bc29485210a6617844b980f901fa086c21889ea88a3219498d421b8ec214bc29485210a660d2c32485e90c06086c72c86610132258210dc5210a520e2c1a6834b0b8e086a1d7c35501930ebc28680c908a2274c9b7867b0bc111461d78451069a0d2c21a83bc88a30ebc06484510c82006401280a10a26118448e84a7012610cc2828e6c8a2711442308019004a0ebc05080c90c8224742538093086630647368c1b0a0240b2253c91d26822752064c5130a1a03241d7834d069617cc33785bb077d0326286853f13e203241d7852f0a520d341a7834b0da212cc25c84bb094e27bc21584050806))) (q (ReplayFast.packedGroup 6 0x64924447d8032315222cc01911ed050e00c81428743006498140d38032034a1cec0191a5d0e5e00c8bca872b006443543798032326a1b8c01919e90c3600c88b0860f006493a42f9803218aa15ec019259d0a9600c92cc84d7006493642458032495a11ec01921f108e600c90c483ff00643bf41c1803214da014c019005106ee1a2907c832707149e1413f8096040c672813e832313bc385879c830f0974125413f8062466202ac4c10eb6131c8e7805481df1ce4306912108c503b63a2922a80e72ea4592936f172d00ee07680ef007601cc0c88cee8237013c1cd919e81e7013415e40ed80e603bc01d811b027e32fc5ef818701e603b40d88cff0982131c1d891cb116a435c8508ce7090e30120c3c74110e904fe079814f01da00143ad81870ada06b45ef81c903261cb43a3874119f633fc34983b112922ac42d188b7116a4764455813f100a186c67b41938a0e444209fc3f122c5046e01d819100e503ce0028191193103b6002875b01d901ce01d80050eb604fc03980ed8a8214ec0dd8c9911a232aa039c239007603cc07780ed023604fc122819303820134154800500e608f445a88b921ae453c0ff9097196907fe02680050eb61d040ff872508da424484b8c9e847b15b43ac875b047901ce09f803b01e603bc076811b047209140c981c10ada1d643ad8073116e08f62d0823d24fd01ce152826b027e00ec07980ef01da046c11c8245032607042b68151213201cc8ec42a581e6046c09f8239048a064c3ad894913921bc416e89c284d703cc08d813f047209140c9875b0dee2d82039c03b01e603bc076811b027e08e4122819303821d6c5b0856d000a1d3c37885a3116a22e4455914f100a186c0e98d49195e00c40b688af00e60c4c3b641c1855209140028759192a332466a8cbf029e1504018864f05f2159c152800b009e22dc662909903fe22bc66d81e504d647642e781c119a109ae3ad86930dd61bdc66c8747174d091600281af036232520c9c239027e046c01d80ef01e603b400287590eb609146578cd50a8215b4026819323ea1cb445587bd116a19241524245847204fc08d803b000a1d643ad8567060e013413591f5048a22ac64c8003196a22d43278741186e1ef433c8caa860f04fc11c811b01e6332417c804b18f50be60028c950062159c3279151054909ae2b380050eb601348fa88ab116a11f41228c99000632c432788d1186e32aa122c56723ea22ac45a87590eb615041528193047b192439687bc847304fc08d803b01de03cc076800517d62f645fb8bd50c9e15040d6826b17ce08e402b8bd0847300145ea81ad0ada0a9445a88ab23ea0aa40ff8bfd22ba2f420ffc741239d070633c8608827f03bc5f780ef007603cc0028ca7199a06ac08d87590eb604fc3de81bd85ba2a5a09fc0ef19de350c01d80f301da35740028ca7199a06ac08d80310476310c07886791ab22a5c13080a507be307a08dc0ef027d03b608d8cef19d60eac08d8cef000a326465f81ad0eba06f40e081ff19ce08e4865846d10e603b211cc11b19de06f40e0875d0eb60aa4480873319fd07fe0028c99197e06b42b6875f06161d74180875b07fe16141238c390c8e014c32482a5116a1ccc4558cff09b247d20e0c1bd19de001464c8cbf035a072455641bd99de001464c8541197e06b42b6872d0e8e168c67d88b72132077462e411b8eb21d6c33687bd0e5a1d1c3a0811b047a0b748ed41bb800a150429e8cb08237132c2608405000a1d7c3ad85850c8e087409f811b03762ff45ea8bc917b215a42a08053035a06f20ddc1bb0a8200c40d881ff116a07044558805199107fe93f85a30ad2336a0e0c8b5117222ac8a7880500e630d20ddc005192a32c465a81af100a439423e411b800a329c6a18ccd1aca310c2bb805317de06ac06f811a827f04fc6a183ad17dd04fe1d891b481e703bc01d80f3027e19b411c413f99de006409f875d0ebe43ac29c81bb1ae60b4484241bb99d6132c2608c39038206ec20241c18756001464c81a917be00c4039914f1172142c8e5872d10ea33fa09fc019000a3264675875d0ebe43ac26584c10eb61924328858719e609143948559080a30e467d8ce3074200f40dd8bdf035201cc8ca87e481e703bc09f80f325ca33ba09fc0ef027e03ce07991c6827f471c0028c99029e33dc67785670a8233ac09f81590eb207040dd81a9054a2f7c45b909903fe00c40b68ce30aba156467d8cf30d12173c5d289bd26d507fe1ed8cf30aae0e5467d41bb80c2301426084c70f96121a079c1bb01e504fe09f81bb01e60e746a18bef072e34b2079c0f3248504fe9c88cee822b1d1c36e40ef803200ec3af875d0e9603bc0ac8581037e14dc2e580fb0aa619f409f40ef80761d2c3ac875b022a07fc077857f0e960be48ea85cb01f604fe33f8ceb027e33ca17cc74b05f1046e08d82bc85f3071c0d48005197e33ac64c8cf717be15cc1d68031047630e402f8e87000a3264018804d0982131c243852f05524abc03a411580761d2c3ac875b022a07fe33287bc822b00ec26084cb080603be33e8b8c807707fc69f81151ad203bc63a800519760be4692854d071a00ec43490d71806001465d81ab2142337c6c6874310e90be600c81ff1a7e04546b480ef0352154c8a08d8d000a32ec3af875d0982131c241847305f2) (q (ReplayFast.packedGroup 6 0xe3e2a8838e951302ac11449f1866a27c20dcc00503710e462688390950b134443544bf8f5212fa4b5c4d512d5237627888dc950313448e44a4f8aa248520b7c29302dd0c2e17e830a8e1b1ebc3864a41800a32620c5c151031504e61948138942b1d6484346fb8de21bea508c329196514de27693728493092429b44c189da13024ebcf4113ad168e23e85a293f7153c9e349f184b248422a0c3390a8127be18d8c5687430ca46e9439786720e82185c30b072d0e563d6839493d713bc46887a0937b1e9c0cd47f58f561fd2187c323061d26a63ac912692e734745fa42d985b202822f0d223098a44d2118c2750461080e295852304050c3e2ff869a85df0c8c2f0409f861e03643ac809f06460bbc977903a8677024c4f542ef85de027c191815b02ae26a419d8973137a10644f782190bbe26ac4b3899d09ba30fa4dec09f064603640ad8157137927be06c8b52937b17fc5a9821885df027c19189bd1351027e06c80170046027c17749af82b2055c987477f806e0502177c9a905de0cfc3bf87a920e11dfe4d480d90efe2f3c13649a9861e4252177c9a912e61dfc16b82ef04b625644d5899d257a137440888a117e90bbe4ac8319083225644d5896d12ce4af44718753066207343ef80ab05de09d48a5897493531dfc18780d9029603645e78266853b05640ab8d97053a000a4b9c30f132925c622092be8eff26bc04989b71289185e1bd877e861f0c3c04980d916a639544f7899d01b20c3c5a984d30c2e41941918959012217b473b461793de25c4191861692e314c429186068c2f25cc4f780d9061e2d4c2ef80d90a62148c30382530126259c4d489bd1262185c4b8497392e626844f7899d01b20c3c5a9852b0a4617144a28599012639ca4f7c30f12fb134c4c84971816a388a187c1470a02141c3d587b712e603642958535134226ac498833313de27c45f09235121602ac411830f0e4625c48b38ee3130a0dec24f897c861f1d64291815902b605740ab83350596091c0be82d104e225141918c45061d27c60ac815d0dce1bc44ba8335059526a604989a913391d1e3a3878093df259c48a899d126245fc4d549ed93da106448a49ed92ce24544f5c8b713d302d473a49d585e2056c0ab91e9028a095412f89d5067227a40a487c293d3097c12a814505aa275629885230682180c3b587a713aa0b7a4f0c33f0e1640a44efd1b31939277694b850893ab05740ab91aa93a749e440749cb8f6227323cac4eb2541009601282dd134100964e585230a6a1cb43ca8024937b04944de49d1a5fe3c44946479593a61cb44e889cb0a46056400b853502ae24c416882d7029225d44b686e103920ad426a898d0882118c3ca89d509de20dc92549d592ea1cb4295853525c626aa3cac9950e5a1e54250897c8f2b14ac0ac853502ae16fc97387c30f2a12224e9c14513a326bc48a47ef866e05640ae87ee93970b744d789a1122a05144e2c93102b2005c0ab82d105ae25d40e4896d04ea0ad490b898d130a11042338465106e440a4dfc2271ea526be16e82d7135d26f63ad833f207526be16880d9135e26844ac896d12ea09d490b89851332052c4ca92bd101e206480c88ff21be40cc4d589a509ee20b49b98497131926664ba896d134214ac2918535028e134449882b5131a139c2208e2b2496459c23186dd0e4626642994949932a26744a4893093773a7c75682af1d0926e672881e91e5126de0ac81571c76364c0d58e30936b3ca47ac81ab1bd526be00b801d0046027c04649a9a47626aa050c1490142245247cc4e711f12626274898891f3134422090210e7a121a050c973134a05244b682dd05aa25d413a88f9130a134405087b926822672432c43310c92666291801707660da24c8c4e913f526263dc89fa930314c4291819b18f20c8c303497782b2055c7aa49738292134c3da82dd0143251448a852b0a46005c01184e910d61424050897d085a024c036899d0b8e166c6cc4971a04e25d24b5c6cb2041258627793868bc3095c2f049558e7e1712384c7090e0a0af467644bf8bea25543d184b3097e419417a85dc92ab0bc417e9065096e17724a9c3791d15253638c88ae92971b5c81046bb8d7628442f48a149293137c52b494189ea37c249fc1c100de15ec1dd493d8ea2217249dc353126f10ac84948f78aa241a246ec449090d234638c8713038123262748489090e0fc425a8508916f137c5e348b18e161afc3ec88ae829b075c4958255048e40e40a68210915f13bc3ce487589a621ae213915a90931b2c715476791ea40ac3b348058f560c843be47f589d6134c3d0874f0f451f6631f863903810e8e01881ab009a0e8c8fa479f8efa12cc25d87a120760c323bfd0c322691db6464874319b91d7619193150c7a41942fc81c08e9f160c83285d303fd1c363868bd280df174c2c281c0805b0124016806e8e8b16ec3a64729833633b417982f120b61e7c31682bc801f4bc40078c268e43139c40446f78d2e1ce439346cf89e60f2c31c84088d03153c9d8463b8e9619f42e5427d8e4e09f4390462b8082331c855827f8aba1e0200cc01904fd17ae00c8cce8b47006461941f7803207da2c3c01924c515b600c936c8ad30064367454980324e2a2a0c019270514f600c8c6c8a6f00643fa452f8032212226cc0190c75132e00c91ae8983) (ReplayFast.packedGroup 6 0x3d5407d867d1e4a20041ef80a7136d0096000801d135d000600e853502ae25140b4800105ae00941c78faf1dae3cb477c809f88ae00e44154025928a0b740008169003a0094295852302b2055c04f830f0b860e2c76b8f2d1eba3be46f7803900ae4c2408091c31f21000600e8945004a055c000832301e605743e281690ce208545a9801d128a0094000832302ba148c29a831f0dba05144e289a082d3251400e815902ae07220aec2dd12890006079801d128a009434d85df008e000481d82dd2221000600e815702b62514012821101121a6c079852b0a46056416e82d1039219c495c85c30f861e643e2838b067a1e5c04f876b02ba03e40758975003a05640ab89bb02d2000411d8fab1f363cac0be8dec800300740ac81571e2637447ac80011052077211dc01d02ae0abc77a8ee51b7a3bdc0bec039047505a600e81591d923b541578ec082bb03cc49189ed122103ce00e815702b6251401280f3064608440a48b52820300744a2802503ca055c6f78f2d0aea3e0a079c94501e60b4416b89a5133225b49b7898481e70b644a240bd93421ab44b640a1831e2732026cf17009a3d9c0d58e0c809b06c40d68dd8804f0c84370401f85fe130c3d1401d803a007c013825f04b20a72013c01f01fa009c026801d0a56148c00b80a106d2171c4a392b50f0a3f941d48e0a81430134013801f01fa03dc00e8951014203c406c8159071617ac4a784171eca39b475b8e0b01e6014c03e81690fca1f8c84c82c702d602f432b84df12e50286291801702ae000c71c841307ba105c4a38f31129e2a148554027809a007c080815d009a007c4a280a104b2009a0aec01f02fa0b0400e804d02ba0a72160c0cb0cdd0a7614e899c82fb013400f817d04b225120bec01d009a05742f5817c853b25643b1896682fb1f0c16e826882bb057400f815b02ae0c8c8f4415d803e14c429186070203097c4a2404d803e03f400e801f020201340a4899d132a028420b829c809b013400f801d02fa056c0ae89d5135217ac3e0875b2076051418882c08bd7052400f42c1929226920bec1a902b2055c1018c44809b007c0be80f7009905f60d4801d003e14ac291815902ae10ac2e380a2809b007429885230582180c3b0801f035200742958523002e17ac2e285c7130242ac0be80f10e9205640ab838b0e5a245435b860b1b9e3cc47a68ee9009a467235bcddd1ebe3dcc7b886930d6d182e0d58df91b5e38746e28053233917ae0ac815701450b062f5815b02ae086417882c1003e17ac12a81a9003a14c4295815902ae028c0be8c2101e2101c695864685831dbc0ab860b02b224c4160417d8a46055c0ac817d014524c60ac83df172a36822f5c53102b2055c0518adf003e148c00e81a90a56055c0ac80a30b8e10ac3b780f713560b042f583df1b4117ae0d585ea922b05640ab8db91d9a06ac763476f82b2055c7b78f4b0356385a2f5c1591229040607b801e803b008c00f8263002e029c00e898d1262007c2188159002e055c2f580a30cd2101c41b89571355028604c8958804f259c4ac89a5039a0c6c2f8912d1151007600f8263003a1edc4ac8d151349007600f8679086224c43368f210cfe055c4c68159188a481c5ce8b2d04c6099412e8017003a009c0118995014200dc3d982df173e1dbc232810113612e7e291815b0a6a447c3c086e126924f02050c995173e1efc0c7832501420b7a5cfc7ad05aa2e7c1a0832520752e7e01b89949357055c3054957803e05642f580f704c609741608b9513561fbc4ab4b9583563dbc1ed8f5e965b051400f498d803e09944a2493181e2007a48acf6f1eca0f7c72248bb863622a42f8912a8fdf36840f48e168c17000c71c83df1e9517ae0ac81570cf219d4051c8bb22923c6c0d78f46803f007c2f5825712b2096c4a28915172a2cb4298852302b2005c0ab80230c16028c2f880951c6e39dc720867f035a39ba337c15902b60cf4954401f803e17ae48a899d26822e52050c75b067240ea00fc0a10eb62e44130852b0a4614d40ae801f024a0cfc2f5866f225e0b7a337c0a1003e1fbc4c68147132a0b549df401f972209844a28967122a0284298852b0a4614d40ab801f126202d45cf818912ea0ce40a584e90f621e8c74e86690cdd2e7e0ac8ea30f62052a4d5c15902ae45246ee8daf0cd2089c70c40a193562e4459689a5063a24540ad815716a623ac04988111032281445088ff0bbe236410c8995063e02844b69033134116762ce84fc97371344219850897232e445cacb2d13492e4668a8958971b108c8f74b49a30a2a0a5a2c42708112cb604f891496532cb412e8b28965b0b7431b84ed165a032c5944b2d84962cae9a7846b249504d622084ed070a04d2594cbcf02962b0e26889889577497494d879c9573040c02887c68b4b014403e85a495670a0c94c41b980c206e2415c10310552ac62bd8ffe955f135436587b319da17ec2fa877d0e9a0bcc2d4909f03812ab612b903892bf13ac26885c90b8a10cc4af485b8066216a555c033074e3b1241fc12704d620fa0a6c33503ae091c0ce875906460534135812726a505361918759066a075c41f90b302992a9e277870b0f4e0cf43d04aa589de4e02394c71126911c263d387090d961ca2425c84b1c95092619a824890cb1ee443247458f721d1227ac39b09e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x137c1a38349096220642338a030b46228427e840f10be23f4005800706864c6c61588eb08222fd44b2892d138e27cc13184f30c661a241da84028687265c26f8347069212c440c812f0b4622841ef84fc8017001c4cb84df0fea0d241a389f70ea20c74258885f0b46206447e88a10b39001e4d280070882135400589a109de0b9c96d82f70efa1b0c1a188af129a007a1a1c38f00de120a17bc4ef05e20bdc3d192d708f90b9e277844109aa1d643bc90650da60bc417b847d0bb21e8a005c7f5128e268c4cb84a1134225fc4d2800709de25c2003c0070fea265c4a38968800f265c26f8007134a265c3cf8968800f265c26f8343068a0b9c6918d3d000e13f46a988a1076620447a09005025e35e465c81e900160c8c3bd80718aba0d92005c99712ba126c4ad4007868a34f44d289970eba001c00589d909360dec4e1400b868a34f44cb84a1093a0dec4d9400781b20d1469e87f5132e26ac396846d0fea145c00580070a2a1c2c6c586ff11ca1fb460083ad00e11d76099875d029526ae4ed849b06f627224d2c997134a25424d4c7a905b126964d489a5134526a63fa89ad097b1b2c26a87a7137a31e4178846708ca156425e87a10f46174c0ac49a5931e125c4cb49a18fea26b248bd28d25fe2f8430789a08feb245c4cb84dd06920d1c96a88a109fa103c3a9881d120a24cc94687f525fe2f84307898f134302ac373896c922f05144cb84dd06920d1c96a88a1122e13f24b7c4d5004a1de23cfc34706922184407896b130e4d0c16d896e8d9b0dc49cf839c845f1d6411789e706421b3425a84b30bf617d43cf815905f61a7c3ce862d0201267e00085fb0bea26763878707003926662209398932f1d744cb49958f524a0c838498d86721c543d2415d888e258a00fc75b0f46007c178815d099e1754832498584ea485a4c0c3230e320e5c07986010c4f05e462f44bf8c4e12fa4bbc3cb0bf2231a4a4c4f3129125d64ef882c92e7104427e496d83ea31323ccc37b0f1e1e3430786e70f3125a64d18967893a261a4acc3871695255e4f2849713e9254e3198cf88feb0d241a3916d06661fd24a8c98f091e261a48bc419122d253e316894c92931e843d286330f89251e3d389ac928b0cfc814493fa3e60702498c7c100c90ade0c482b692531eac83a475d82921d7449489ad06860d1c48b8147012611e449983e5134e22143d585330ffa41d42168969133e20a605a8a4c8ebb1d744bf8415105124a63a9875d12fe05240a3891712661054272834306920d1c049880088f30d0c1a3847892471edc453491589ce459a488c4d30f6e14223fac7f511a311dc5f048cf89a62622459c7b1124a4c4c83448b186ce0d940088ac8913b0d947a0855d0ef10bfe17f82f7061d221e19e830e907f0dec384482b86f62d2c6868ee3088e11243328d7704720d840e047d986f6150a3aec75d028e24ca3aec4270eba1f6429989ac829b09540a648298292245a3ecc75d09a621ac41484270fb120a63ae87b5105213943a98349068e2174482814912522a0c48f48298eba134c43587b70ea613941a18349068e024c430887d07ca106c4cf4801910e0f923fac349068e12c4412813a8fb3139419985e1a2de02ac09e923510461b9c48592f9084e17823ccc8ad24451d763ae89a68edf1c2c89a475d8ede1d441a483470292245c3ec89ad0f321d7448b8133068a138c4c7842706f621ac83a80cd1d0618cc0408093133e106c72e47998292245c3ec89ad0f621e623ecc75106920d1c2728861101e23cc97884571e791dbe4c3876f150a26b40a487b1122e1e669a0899e8edf13943b747858e3a12223b7c75106920d1c0a489170ebb12c440c92fa8e9f17a498d470989e2492a35cc2af07451ade2a683a710b51a6e27990fc8cdf0b140fa4621812627a45e3460b91b217ae82f93768b470d1c1a4885c81eb0c7407a45878cb2233c946405f80be3a1a2bac4d30f0115b635c8b31175a1ad45dd456980b60e348c991890c4115261298a7c8a8319cc824453d8c6610c413185ff0d1514d644e91db080d14c63d789248a5f105c80f452b88464b1a26cc29309b1148e349873124051366877816c8997155c2ea801c8003000455744c380021c220a6c00102991306000883e88fb00044f544598002254a037c00100dd0e7600087d8872f00044684395800224fa1c7c0010e9d0de6000875c86e30004458430f80021fd20c0c00103010c3600091128033000400c43078002168a0fbc00103ed0be6000858685b300042b642c7800215a2160c0010a910af60008540854b000429e429d800214ba135c00109b1091600084ca847700042604239800211f2101c00108b1050e000814283ff00041cb40d38002034a0e0c001073905f6000839482d300041bc415d800228520adc00106e10566000830c82af0004183411580020be2080c001057903ce00082a4817b000413540a780020912014c001116500960008238804700040ff401d8002070200bc0290003005c0ab801d02b614ac00081a9004a008c07d9017172205244ca8017004a00040d48023006e080a00bc0250a4614d400b8115000200740ac8157134a008c3a580bd1369008e000801d12ed005e0128001035200740ac8157002e080c7aa4017803a055c000802512da0c3c4ac816102b206a429580170046) (ReplayFast.packedGroup 6 0x7ea2dbc1c108921f9c5a545af8b5e16dc00e4757870a1c3c24446f9888e121a351d345218218042fc899c8d2b29ec5a546158c021b82308c5ff1559165657c8ae70b2a2bba2f3c1d704ae08422d1ca6b093a29ca2cad27320ba2362171c41714a9093624e8b6a83ab1904302873d252d02be214882a815b077c012406b810202bc03587b712f901ae2d18a6d0bce28c45b8841b015e02040358ad3012a17b40568b731856238c40a80ab11021f741f383c509d2195c995860f0d2902b65b88a31010202bc2f385a314da01ac5699177162a4c040b082dd153501ae5b88323110e2ddc272833303ae106c26986a316e601ac83285df209a183c049892d015602b419a901b04a2093454d88bd04121d5a056cb7716721c944f182e31cf901ae191888716ee106c3518b7306661d4c0f2821d1316024c49680b1015a1be480d8a9b0b32161c30a8611059a2c5418a9377101e205480c87fb0fba2f8407485950dd201ac44b88950fa6075413b82be8df30c8c4438b7716e6134c59c872513c62f84283890712123e6c3ed87dd04a602cc54d46a38646221c5bb84e909a61ed48bb83790336419458a864316c6177c0499377125a2054055888107d20f9c1aa83c50d2b2d145ab45e794622dc420d8081015e134c57885a314da18843b184e512922b4c5bb85df064649622d1c147015d14663d985a30d0902be0578b6e887f0f2c01243af8c7a05620b3c6f907d102be0578081146210640b38b772596236430592c7113e2c54569901921e62dcc86f82cd1671059e04080af25c2052a057cb6f015e28c46a2885e82cb05940b3897e85c708247d840af9a8a28c420c80ae81671664926935f0e6d02be5b88af1015e1d8c56940af95e22dc451883af146202044b48b730646024c0578bf5275e128424e84ad09aa2d5c1718b1526ee205440987fb11021f743ed80e501d20f941f385950bce02cc42d85df0b3241ea171c4d51e164c9436b86010bf2119c232835f088607041ce801d14f6162464e40af9462024c4c5808111422294408887f0ff61f749bb812b11d6039407485931266165458a802f05c602ac05980af22962ce40848b63264a25742ef835307d1042608487d70a321a8c21f86eb0d2925a619f84f70d89259e3d3859c92bb1b5c23349478c0217e400e43af96e22bc41d78a6c8bcf1b9c3998c93193916562ca85e70cb524ce30985e30cad22de5bb89e3167122ce02f80cc8ebb0c54097433b916e407444f84df069902065ba833b01021d745bb88b316e628c40a38a6d25f613944078d15268240645698b7121ce075c12b895d167122ce19d80811462024c9a08d15140a2dc456985df085a18dc3dc82570d151d76518879512d104e666b90fe810302045bb8af1067628c40a3877f14d9020618e8a310676259c578875d16e61ec43a892fb0126203c2168919139618cc839833914da2ce405a8139126610545ab8a850ffe2d8c459808112721aac73c82211c851d7697d875d102a2b4c42189468ebb1ec43ae497f8fa6225a19dca3106762dbc4b3897f1a2a2b4a4bfc41920fe29b426f824092f30cf43724241848213f24b8c24111b125a69a08b7086770cec4b3477fa4a64bea120c24111410cee5188b6f15e210643bf833b14d91dfe5188b6f12d22dcc97d88111032228447f88d920662ddc58a877f139925a651892fb1022228446c914516ed259e5b893411461188e2b786930c45259604989328c47188c161889492bb0cd49bc4007800e2ae22d2c0070b49003e003800e832b001c0ca495b800e422a352c0070d49255e00393548317001c0c54953800e479a37dc0070df51f5e00387d68f8f001c3e34895800e225244bc007112d254600391d88a33001c28c47c9800e1f223e9c0070fa51f3600387cc9293024c4724947839a27ba499d011184d24b673a92fe923f0ce448cc7b120e1239605a80e50fee1fe480e887f23222f1a42fcb7715e224745b8427b84f609f2403c31714ad1fd68e292468a2f1eb428b479fa03243d23aec42d0a2d1c16191830e840713cc10146ff86a6119a362c7a70c7a080e3d087050405176632085ff25fa1b1411c83070b561a122d1c5bb1d0d167648183788a2f41cc31987051206055c18385b10d0911e647a874e855b0ccc3a9901d20320ab415f41b59fd206d21a4c6df17e90d1e00386ad00a240cc6be88fd0206042c3ef8121184e44f440343438f521812003c997068e125c4c78997068e128400389a1067e04941a48145205214dc384837b138e0d0c48c4349932e259c1a3c9a30fea26b400389e1068e25444cb4347868e12f44d34347932e0d241a38751063a258423c84db10c21456407889f11e6167223cc343000e051448f4007800e24ca1a2c3390e3a25221a1c997083211e2003c99709be0d241a38007068a1d4418e84b110be206447e8f3d217e261a005c5530739001e0058007132e0d0c3a8851513ca1104277851713ea128495f89c68a2f001c4f28961001514561a187510016001c4cb84df08da12544ab89c70a2a207480e8811113e13f42078c2b17ea10644b289f3125a098c4a9451586861d44003899708da255c63b82d512f10d0e00383470692265c26f885f11fa0d0c3508f3d134d0d0e0038343063a269a1a1c343068e0d244cb84df10be23f42ef931b068b001c4d34343932e)) (q (ReplayFast.packedGroup 6 0x1f0c00483fb0cf619ac27c80090f860fec9d946d989de4a7a30ac00909f2052c16d861509f2052c00480a107f7052c2788441090a0b6c3ad889707f61f1235cc5890afa0f02341c3650aba275a33dc14b0872131c1bd92c10f8a1f0c95c8489096a111c9b4871912f919ae0a587c312ea1e4c45e461d863e18cc0c786e5129a22bc17d8713060e05e436c82a685030b34220831f0a8644cc38485890e464d74140906a8c2b1f0c45382cd0882185496087028c2b13e43e1844122661c2496086e70b1210e44058723094223645c046058afe12222dbc2db0011150e214837b0a8634342448447059a2402263c2cd098d16d6535934314c907565b69343163d01ce802821480cf2d549a18b1080b30c8c25a84470efa1854832400989f2052c004883f09f2052c039800900b241fc220806703aa039c9ac8419134a12845c48971170d1656092853683ab17fc26a83230f021b4c3618307070a1c22073ca37094228b2039c0590c66327438c8713060e2514004917910b6019c03983f30e1101ce16f82610b6a1a22004c4f90296002402c80730c0a12d43ec80e680e7016405780e6801313e40a58067001220ac51b400980b2039c2148073139a019c20c837b071604cc2368fd30a863c142448d0d088e0024154890081cf019c9d9407389f2052c02c84f900ce1efc319911109ae04944a28c9d1a6601cc2149223098a150a039c4f909ae019c88881250f7e251402c8633193a34cc38c8713060e216c30681250b6e34340bd86830cfa039a033c05900ce01cc0d3c5ff19d901ce03380591652110495290bb107e4b6489986e705ba165451d8a2d1472287450c8a2909ba104418e82750f164232033c06700b201cc27681d480e7016495280730ac6069c335849b0c3901ce02c80730cd70dec98c4067a176019c22087412265165620c8997163e2d0c57d8aa326ee09d43fa406789f2019c0a541a792e22daa0d1d36f16bd019e02c867b015e00ec3ab907f0f664a9427c84d700e6019c34186770cd6068c1c383f32296069c16e85630b2a187424d8a9924ee2cda30ec97116bd158e5b68b1f26de2e2a0d1c757015e0494276938909122d2c183873914f616dc0bd80e7842a35d42b140738346126c517406780b21ecc27c84d70cf602bc01d875720fe0494396864903ca11b403984dd0832165427e8331113e2284452880320321fec307861b0c3a1e3468686e7226625b421d8447015616dc0ab830702f61a2429c800304c2039c072924300ce053c3a986fb0d723d8c1ec885c8df73c0477683b10df606bc85b467b8eae1cfc2d89133088e0c1a039c0590f6602bc952807309362db202cc4f900b2110433d88390e8e0dec2a1814a92730d7c1df4747888213b427c803b25de492c1c2874709aa20bc267474789f213b40a5924b112e110489986e7179e10e4381880b0e8e470c823846691b3147c29691090b86180c7f68fe50c963faa44bcf3707fe251241cc4f90f861f1488883fb029520be26a83cb0f2f009423246a38646135422084ed0e261c643c9894712ee1a8a1fdc32309aa11042768125128a133c1e583fb193a1c4c38c89470d4700943c0467b80b213e4351867b107e052a33dc4f90296110427c867b0e0610e48998bcf0dce1e5c405c70313491e5e3a187479fca0ec470546a389f2016485d89610f820c8c351440194422924511936f14b1068e51e8a1f26de291209fc1272671016627c87470f2e202c0a5837b09121c7c9608449231a3ce4154838b08da04cc5e78337028620bc68682d1034609bc6dd813f0e02171429c805900123be202ccedb1dfe10047db4009801201648b4482f866e44749b483c105a21712405c7970e8e13e4405814b098f4b0422384c9098e12d41bd8489071604cc417932712021c8c53d857d027e16da417d2c1088e131479b833f26d2002a405c4f902962f3c3cb874709f21d5c4178c410e160dec405482f82664b0426484c7096a31041bd838b14f624e42db8743027f36ec015846d11b222fc051882f027e45ac43b887b22761fb408e8075020636e209fcedb1e6a04fc700482f9dfe3bbc7e18dc49017447432381db05ba09bc3a183c1077e4da417893048f2f1d1c1bd84f90f2e463441784888f2f1d1c1bd84f910161f0c3e283232582122425a84c9088e112438c87970d3a1e4c74c8947072e1e042a8802911b1202e3a384f91882268438587c08e8f4ecc16a870309f210e43a3814b0cf62f3c40584891a1a1b9c88e89a506ca423a405c4f908721c0c0a58f05179e04cc2368f331eca202c4d18edc9017015c2bb82af0012202c41c91f50352225a3a3c4f90e8e052a4d2c9a516c11d1e27c89e10f821d0419184890fae44cc1c28447128e1d1a4d1c9a30936265c5b649a39346269626e904f140d268e592810d172d2686191837b09da4e249608489096a1ce438789470f01265e26e84fd113e40640fd878c931f0f041de85532155002e1bd92232126002c1e04987865e28624bec947236e07da4aed0c3091924ce7358e0901b63ad246ccd0d077e10e245ec37b1a19225e1378f9c912b2bdc24e8aee8d0f09843199073129a1c4c0ab83070b6a1a1a42fc85f16362e1c35a8b6890bf44a458e86ab1625216e19f85f70bfa0e5c23e865f193920ae24e8a2e8faf12d491447d383ae094c10841fb8662) (q (ReplayFast.packedGroup 6 0x17e44a38775075e1a7a2e8c2d500ba2dec5bc8b6f16fe41d40ff8af30a3614743b18ad506460be42498b64832f1564233405d80ba1e9c5bf405d828a1f0c02e819724e229bc5bd8b6f16762bcc08c86f518ee0ad440f8b1710ae0b5c15b8a9c822f045c3e38a5085970f1c30985e303a617420cbc14514de2b545b78b3b26e230aa0b4c169241501760cb82d100ba0b3458b405d96f62a743e1927116de0ce4279828b09262d9426a82cb17c610ac39b805d17ce3d5490f83c297cf489c3d785c497c72dec5eac49916b10b2e07e91db05951cde21582ca82ab11dc39b415382a6055415f41978f862f4c5ea819715aa2f665bc8c2b102a210c18c87590bda2a7400681ef031a2c5c0e5832114f52f5656a8af30ec62de2165c6cf172a135419c846508ce110c90390c3073a21cc1ae8559180a1e0417982ca97a7026456a4b498d5a0c5c5a446538826165c329430f86420c3a5e8c05f08112f368d48bc697970cd49534a9b89ca1d4c54d8bfa979313442324b2d965a31da3b3c31d0ecd2ee6272848c976f026498f8c2a855b088c1564bab8862145a5d4c31506592e9e0b487a4974b19541ef903497430fac240443f8eb210fc85e4b9f817a03fa5cec29d25d525061918781264a2ef2464c8bf04311ebe19186010aa21e02330cfb9074e380a181cef108ee3e02153c4a7128105c618f825f02e240bc330861506060a9a007c103001d14c63d7870b11921c2c298481b884e1e622a5cc7710361d3a26cc54b09b1116628d8458972f0ce43d28c6505952e5636186d30579116631684589723137440788111032406445088ff251a4d3427e4b5398562b3a5a2c31d0be207340c64b2fa3522702596c82312161e42592c417164a0d22595cadb14ae2b5a0cbc0cb04b2065c9554b258bda4642160c6010ed617e4160920b057927c60eb89f0852b0bb414a4adf98562832564c9e30dde2cfa55dc41116ad2ae634686890bfe1efa0dcd01d0a29061e12e80cb0c6e101c78a81b9030d0d1e81988f3203a4cec1a392fe955f135496d82e6955b17b45c14a9b88762182163c385081904d609a82c68c633a34932824a8333096c318819894fb406480e8f3b13a129ee19a90ec8f8f1f1c3f14a4d85e2410a36cc7a90db129165598016947b1f749264a21819626f250fc1cb254d285627e840f140f032c31b8e1e9347032c31b8431134527fe065814c8a2b0c7428a40f58bd203d24aed379267d0e3e1bd832f027a02ac203883f071e25724fbc43104721a2a0c6cc2b01320632147c31b0be21d446158099101e205484082bf10860a3a4fad1f7122d27ce05589ec93df0dec4f249ed885645ba4f5cf97137f26fc753406381fe018c05e41439566050a4f4c6bf0039279e05e8947042e08540ed823d02f600724f2d01909da175c5f084c52665277e26f834892c703cc4b149db8126026450b479386461e4a02cc44100b127660938b2e85c7106417145d9885217620cac057032901be884806e8a871ea42a143af8f4e0eba362c4f30d8914f63d4853c8a83153c2a04611864618424ebc00900d508be3d3822e8a93075c2a448f78e7623da0dcc9ff0371022e06c808a93ab13b496f43958ba60e520cac57703290dc63d38370938f02ac9038bfa8e1f0c8c2ff87808c2f1b0c36989c6818718bc3878385018516be7b685af0b06185a4e5c7a9097e0c844bf80f3096a1dec2fd8101072e258a48bc905103a245a246c33309192576276895c891b0dec276901d203204f40558f6d2186183c8c0848c9393427c080497f864203cc3be43bb888213b41bd84290b7644d49c483bb06ba267411c90088d9330ac56e43718d920dc21accf3d0d26309c98d8097011e17942f7897e86af0d641ab897e938f08e411d49c58156101c79989bf1f2d270e08185a4937b10ac7b642818f4e0a024ddc09d206208524cfc099141910164cf8cec879f0dec215840480f70f3c03d406fa23a01ba4dbcccb025d1e5e22084d50f2d26d67998b4a936715fc24149b1863a295a4d7c4ef1e722aea3f5d2430fd612224d6c4ed16551d7e3af8cb693573c8423445af86f647fc2d749a79e5e2fc410945af86f613b47b6883f218616ba4d2c4472581268e346868b080e153c1bd83850b91236646c8488854f155c15349a18fae1e024cbc75909aa46924bed2430f0a459229fc4410a7d25d61c0857d09112536181810504791abe27786ae92970f041de855311d101766b9805c8b9b147c2e648d9888e1c8a457c4ed0d5e1c748d9489783b2021a42dc38300c520fe1bd8e82880b13b42038405115a0f2c2c190f6907303bc232480b8912111c88247938e0e1e4a3facf77074e378a3c9c70f0e7a1e4a3ecc3850af648823c9c9470ef51b3628d91fa8c8f450c40e46159fae08522dbc7430d1d16be96b86468ab716bc1e04211842e156c108459d946e28a451789851439150e25f8397003a18b445744c787620e946f94281849e0bec0c8870b05010fee31f894c850318f4366859c801313e40a583fb0012131c2a189cd0b6e0a022a1c4f90296131c5e78614898f13e40a584c707f6273400485b70a864eca3c5cb810e8f12745b344c789f2052c2db83fb0012131c9d946e5863a1b9239cc4f91a891bee5b6849d17111b968a1890487f7002401b83fa8cf713544a5466b882e246a1fdc4f90b6e) (ReplayFast.packedGroup 6 0xb542028a6f16de2cec13a819915e6097416e83d70c1e198a0ccc27506661d4c18981cd03cd058e189811102c62d9459d827505ba072c54e41638626003408887b316ca2f4c82b88151086066454e81611eb62bcc12e833503e6177c0b141f38626287c0f9419985a6044656a8b17028a04445378459065a0b7c59d8b7b001a10c400682b516de110431b80cb189a0664417432d88b204445378af3039a2cec189800d0b0e177c4d4832d16fd161e00681cd04ea0cac5bd8313056a2dbc08b8b7f0ea6079a088c14516f60444537858708b1030606092d08b0f30ac40790190a850446006845902222dfa141c28324a9152e37386ef26922dba2a1ca8317c24d945b7418d86320632140c2750501072e0b081ca88b32c5c22c8b7b16ca2cec13a8bd30501116658b8b7b16ca1ac482b810d1026213c94582d115390cb6272832d16f504463d484bf08b2044223ec17f23a50f5e19981190dfa441c3c841e795aa2f4c0f342bb82320aec63b43d38d6204349a1905325150e86426912483ff1df4832855703fd0e3e1ec83d307ae3eea122c7b30c7a19040e7c6bf13ed072e82b810d24bd05a65a381191731008e25f88e1253e12cc01141638862455a08bc4bf0f52045a00fc7a9086213cc83992071e42101c2c4801e822f023c2a1847d072e1b0c6b54111897e1ea44b780250bf605a408040838f52253c4e5400d801a01760a28a6e801b01740068b7d16f20c7463888f3203217a427287892082183c57980cb02220954495824b066a2cec5eb926b16de2dec16e808282232de40068b7d063a31c447e87df1d2102fe0638016810711ac34a400d80ba03640a28b7914de0e3c08b8a9d0742003412a89ff1676478c5b782b1101e09149a1896b16c9003610e84e50666264c3ac8ad517a617b40418319001a203c0c69301203a072c0e7816102c64cec09e8b1700a20c8453d80bf16761fc408887cc874305145378117153a13945bc87830f862dec2cc83a10646075c12a89ff16762f0c350877d0ef613543008b65260a115c2298ed887432dec5378ad517a6020c5ec880f25222cea08bc3a105ba27c459d832304b206a410e84e50666264c3c180d90f862dec37891e3246a2f845b780ab120a241c48582d71022215c4118b1726762ea413a8985139e041c3ae807f05662d9401a8089184a14fc08b87d301fe48bc70043a195aa2f4c041880f20320b745bd82d1266e2f821c7c05d07422de45798a9d028a29bc30c84e506661e0c94789051212242c40887dd104604f4055838f05aa2cec8f18b6f13da2d64209859b0b0d0e3e4118b790ec62b5419187c316f6166481a85e30caa103c209875d0bbe2d6458b9325071e14d65b283af89262dba1d0c2dd028a29bc272833315e62de4947890b104604f4483885716f60b4459d8af307420b5c58b43a18de22ea413a821f05650ac63cf8a7c85331e9c1d74281862a402c358829883b713543c08b9503a7076c84e419f8b32067a084c7cd1285023e2208aae80bb0174047810916fd05c618e86b526864114998410985020514537853516762df45bc810916fa0c745bc8c7111f61f742f48a05011223cc140814514de49c457985351676074c5b783fb09e61d445bd82b1162e05c44d78a9d0b3206247b591d31edd0ac6429832f04ea261415f8b652586459c5ac86e70742194a0e9cb7d0a962de20c5c31d0ea209d408386a70d661f4415881d3031514d69388af3065e2df418e8b790bd23a2419c8f3916f639fc5b78c71140a183c47988fb011240743ee8c870ca602ac5ac842b01fe097c2f18a9c85032df45bc814514de1f1416a8b3b02130424122c2db162d042618e8c7111e6407463b8b6f26de25845b2408f9a322df202ec05d09da17445bc8b7f16761b141408b7b011e0fec1168b65130a091458b408f96f21b141408b7b1676184c5b28985162e0b5c5bc86c505022dec59d861316ca261458b927115e60c8c4c9814514de13b454e9165011e146c31f8719070a163c3d285350b960bf434f408f8fe649c48b2837103121664140808f02110dc607593970179042671d8e3f01fa476c2e585c5107e1eba047c1890b3249c48b2898505020cac0448097011e189c1b888cb119a18e4379884710a60422379cec91d9603ec07e91db0b9620fc0fb46c595aa30ac3b185ed102a2bcc3ee92a30c8a28845bd932b16b1091697e815d0f3a1c4c1cb89472159057631c8245073a0e5c0ae422d86460b9c2fc82f8845710ac45e41098312183c8c18245142208ac116815d0de60bb40e980b9073a14e4084462781120a04938832306e2183c8c186c5048a05744a3862707391b1659885e315190dc60ec828105be1b141b841d983b249ea362c7131302251c8db469fa60a24da1b8c4ed0f4a0bf43f983230912121c1c38447002e279c0bb83708c2713b426a84410d4614fc23288090aba1dac3618385073a00741e588c686e349c419180fd23b603dc36792070432258c4a34191849e1c2c0c8837105e21d348e8877a8ba32de45bf8f390f4e2a9435782cd16f62d943078b17268620543ee82d1153a40d424f840f0ba22d622f1c599174917461bd894a80bb051402e85d114de2de45b78b7f167641d4579876315aa0ebc5bd8493056a2d944538b16875f18f419189030d8a259c17d83af215a27a43bd43af896a)))) (q (q (ReplayFast.packedGroup 6 0x145424e8ad3203a2d8c131813d268e02ac16b8f0b01fe0b348aa80bd06fe018a01bcb73093a2d8c01b88a681070b6c041421789da063c48b881111ea332c615812f15b64c6c28a83d91535063e5c58d1515b9020e041862909be03d40c782172586187428a899916c209362508b88842f063c9618d1515b21284567418f8cf605369618450818f002451c8d151419020e0968629065e137c07a84f901061d840638b690676189c68a8a37027a2b640558263086227b40a683fb16b9031e19784df018e275c9d985fb0a29031e24e8d1515a1020e3f9818f170e0c84041833b171228dc21889171022031c4e0418f831e085c12643fb8f7e10447ce4217a766079e01b85d8831f057419d882b01064ecc24e843716da27d4568414d831e18cc83983fb0d161c4c0ab40c78bfe098c063814d03ce085a314c0a10b4629cc96193b68c4f0c743234451970e12845af415d849a2e1a07ac2db01e9002e3b7842b098a002a07ac1f1025a114407a84df16e205744d88b7482bb2dc419784df09f24ebc9a384d5114e1b5c992842b0f86119423384170692110c1ae87e115a60e7405592eb128d03d6228815d01e917ee80e89f3027903d607a8b81093a2d9c25092c316b503d626f8613093a12842fd92c3082e03d45af461393622e1a2fdc9b116d505760ae8b81093a19ec5b3415d825a114419781f10cf64ecc1bd842b07820ef42a985fb093a105c3f0891b015605745c445fb8cf60cbc20b87e1123602ac5b6815d82ba26f2228c0a114da02840f885fb14e629c453a831d094229a420b85e914ae12b449d84508bf7028433d85a2825b2b9c16d812c8b5b16ec1b840e781ce2bd2096caf7014216b40968a6309be125c25083d715da1fcc68a8515158a40744eb82d7086e098c1668aeb22ca0cac09e80ab10b62e7a096c5fb15e9003e028800f025917ee05085ad14c6174626f89b08b5b16b45868497094212745828afd25862c022d6c3d70cf622522c3c48d101d0f5e57b82cf892e2bc20f8c0a12175032620b80c881cf0d2456240c982320322050c14501ce2b9c50c841901422bec2c381f100120b3c0358aeb03f60f5a2c3caf70b0e07c60508afb09ba286420c92c71589028616d8af70b0e2b140f880a115e907c650c8423258e238c26d80ab128a2bc2073c14501ce28742d680e70ba2275c0f884db1632108c27e88a50ff6024c9b041f181ce16b44eb81f1228a17462d6800901ce174458c8b1f2596108c52389208ba316b400480e7163e2c540f88971163a069c2478b128b5b039c50e80e70b5a17445638b190846238c96380ab09b6251458a45d18b5a039c56392e111ae2c722d6c0e7163e2b1c26e84c683e3125c58d40e7828a07c407385ad00d617442fd82db0c23125c51b45fb8b5a01ac24b85fb0b5a01ac26d861112d21b5c9928b810bbe108c04984fd114221fc37f83e88c230b6c5c39341170107c607385d10c2216b416d806b09b6125c51b8ad9170207c45c685df264a2e1a308c0e70bf716b416d93ae8ba3028407345ad89f225144f080a10b5a19ec38487c507fe3cda2d6c009014227844a280ab0b1e1d1c3b1849d15a1163e51b8ad91702150e21188e281cf05140734459959222da20fc92117ae2cf2073c2db01ce107c51b8587147628d419884591419107e073841f1712161c5c2933515b9107e48e8b81092e275c20f40e78a8628dc073854b892e01aa073ca37093a039c9618a2e8a87150c5c4854b0b0f125c4eb454b8a862e2424b806b05ae0b345a18267154645940c480371eb9150e19885430012275c2a582cd1591152e20c8e528a870cc4166841909ba4b1c7298ad90de22b3220fc33109ba247456b92bd258e0b34407840f083e2cf480c8b5b17ae1e6403545358d721caa263c419258d116626e86190bda4a1a1ebc6fd1ca50ebe21b83c286e310dc1e041af835e3a5214dc1ef1abe04ba0c3c29b1b9a3d140d78f18801b003412e826504c6017458b8a9d15aa05840c38ad4865b0bcc8a3429b853606b40d88dda85373da40d58e0e82b31eb4367815920e5091612284c70cc109161cf83ab075a37d211ece03073237ea0e5d2071355061e5798b7d039a22ea0a6c09d195903163ac8255029a328406284c082bf3d044644111885616ba02ec111001a17fc0af8111001a017416b90af21e62dec5b28187047a072c1d7423d822200348798b7b215e2d9413185ff0646085410b817709262dbc3f981e7847a06662189310818f10c42ff87f3017a031c1c392b31d0618a431781f6830f0b3402ec111001a098c2ff824500b9057e1778611007e10c40c3405d80ba057c088800d0bfe098c26a870f0da61a84169819916f610c42a585430472241c34487db20d9057e0a28a6f16f62c5c5b2815f0112124c8058b6f101e127c5ac800d086e2ee40cc415f82222c5c5b2810d16f61ac418a800d04c617fc10a815f053621443ef81e683e717fc26a82d30e1e1b4c0f942d389aa1b0c38741f3860e08e42d641e796ca4d0c58b41cb8fe645941b8419b89aa25020ccc00d16fe14f4088cad502220b6c0a2819916762dec537819b16fe1bc44e98c2a8337044400687a90106229c29a40238046162c125401f8c66007a0ccc2cd0221058e12e863710f1044656a8b17028a04440b1800d000233b42ef84c316fe1ecc0cd82f505e2) (ReplayFast.packedGroup 6 0xebc16a83810706061416e8a5b239a028a0c8c1912575044600a8265053e137c0888b6706922b42088c01504ca0a7c26f822f0936123c068881111422fd456b8b710f162d6c68a83cf022206445c1429f94c229c43b18a6284cb00541328a6b16ce277c5684265845e123c068881510222204450820309be13f4207875516e21e2c48b92a31709080e5308a7101322c92068cc2b01a1063e4078123a03a4064076c8d1267503566158ad101a34d0c56340238be60bd401140c784ca03fa03bc0890eb9005606380770c664b848a28145069a08bc0528325105a035405080ed081e005445e829f01a240cc47e87df09422d4a068c419148500568a2833f0d364b8400a820303824954141828719ba1c9c891837d140632a200ad145067e1a6c06a80d125c213dc3ad8125002a0a0c09181c0802b33740c79123002a2cca076c22f069a05140638077105a451419f869b25c2035405080a50c6641c4324844f05b20b8c0358aa5088222f44da871306c6448410580ed0d12099c0d483f509420fb47138e671cc638f422f8e5687eb02948068e271cce398c71e93c91cad0d8e11780a508ce06140018363201a12841f6c093141d0d8e71382931cd10b8e26d84fd092e22848068811136d0b661a680c700ee20b48a2842907e61c249a341238c661a6c3ad8015031e4f3438d8715019a100c804801d098a0d8c234855f008901de0a284f9179e09b4052812300ee18243e281979f52395404986ba80ef065c1a68077028a048c17185950a95080e1af8695008a07141e14197905a031a091c145014a0d3403b870309f208bc063840f067e20b409181970382495414392390c720ffc2ad419786be416434a41238f4e1b2c16c8197040501de0a284f9045e0d340638bcf04da01dc1fa83ed0f8a048c79b43ed814a13dc3ad812509f213542ca806b0bd60fb4313893e8bd702942f5462788720fcc1af8939008a071434a43f580ee0514063894500d6136c3134077869a05140638bcf04da258403580771f3a3bd423b87411f3501de0a284f9069a031c5e7826d00ee20b41fa92388d2b0d7c2338fe9008901de3d38f37147e0b647ce874300ee10e41f883be8bd7392c24b900c831f33c434e931c818f063c2f58145069a049403584f1088212148b38589179e184405080c708321b9c26e84fd1ca6228419881fb102223d457c871120662702063c34d0bd605140358125088213c424291670b121844063418f824a0d342f5814500d61104278848522ce16240c78611888220bc4cb45eb8bd6184420c8145141918462f584190d2a05143088c2b101e1a7e80c8bd705aa28a234ac5eb0832051451d45eb8bd6136c0a2822f0d2a2b1c3058a0c8d2b08bc50b858f159517ae26d87708bbb17a456d44238846163e2f584fc8a873c0c23a8fd08a572dd40008b70895f2c744548ac6869b05141a684af179e02842958a2f0b1e25145688b6901564af42a1881916ce23fc970903316d5163e9d7852b869a051429584db13c201aa295c4af15a205141a684af145e14ac8a28b66895f0d340a284af128a02ac2ee936f093a27845c392e10b1d12be0a284ae869b0d3434a822f16da182c5894695869a0514517434d828a0d3426e85dd2686203c40890191142123c27e849b081e2f3c0358419143228b419887988bbb2f3c05044af891e01aa1a6c22f0bba20543fd8bcf069a452c51d8add0156024420c80e4869b08bc2ee881111422c7c18a880f15f628ec56e8b43039a09d419482bf095e0d322eed343144e4af4565428181320a02185c30b0bb914be3a785e90a5d09f65c591e3168108be16d827d051608bc01b80a10b8f125c539427d851608bc01b8497059a2cfc5978c76845f0b6c13e822f179e29842e3861d9a2a29d22e3ca730cf64ea213ec2db059a0b5c39c827d045e1a542c385c704ba135419086d70c3a281a34ac2d70e7209f4117869504ba137c36f8a148d2b2b6418dc4a125862b3a13ec31b0b0e09f42e3cd150ced09f627c822f114e1f0c99286d70642135418d82d708ce119460384c9088605fc9e5827d10dd0c6e166822f0cf6137c22786950d3e0c6c45488f311fa1f7c14584df203a171c353813a8b8f0ccc19585c716851a9e80e8751027a054c007469f86922e0a34ac4df15b60c74595467796ea125c5c34653967a31dc5b8463596ea04645a045a3968613d68f1848f16d9032656b8acd01922b4a117c2db045e13d22c3cad9092e2b4a226c44d15b908be16d8bcf045e168a011c6350f52008c688422f8ca619dc34a82db0e7208bc5b68b692766125c5b184df086e161c615469585b61a5433b8bcf09f212749d993af0296137c21b858713811a563298677045e0b6c37d422f845e1b649d7467785b6277c3c546538ca62b4424e82db15b1198e18e91428ca70b6c32946618b760dec1b84451a27248d42288be08ca734540ae464793da4eca320d33b0b4a4bfa31fcc7714b518be23591cd0b020f022e3c9790b8d18a624b8495091e2e4a313c49709fa228440889c08c3b1df433b878089eb2b4424e8ad8894f3be423b8fb0869f20c45d742a7854e129c27a834e8b6f1d042db45fb9bde4e747d145d991b212122e3c4f917891146990800e86771d5c2e3406391ea245a01bc2db010604b407a80a114da00dc5ba832f09be2dcc03584311a2a)) (q (ReplayFast.packedGroup 6 0x41406c84a1028a10440c2812d12362e020c2c4dd09fa2284408889f062a29cc3ae89cf006a041c0c28b80820b041416081f316c22d7400081d71796051453482bf166a437c378897b16be1b9418e8450857f051415f8a68858304145b08105028a07cc5ae8497006e29a458882bf892e2d7c4bd818c83e70414000826308622d740008497093a00ec5ab8b5509aa07cc220870f03362d2c30b83090fcd0416000826308620afc0eb863702c6032c9538407240e0bec602838701fe041405e42bf857e0004218826309f20fea15fc0010bfe0afc2508b1b006e4c9431442bf89422e2425084dd057e22844b942bf800217fc218826310221d749a18089042a3cbc5b4838f09aa4b5421d8462849302ac1248407194a27aa079c3230bfe12fc3d483430ef61a2c34784b30aa218b42df80f3003a2ef434b82fd0f41097621882630c6e032c495833504ba16fc16e8ab8853f0cd416e825c833717fc0cd429584c6073e19185ff0f6618f40e7877a817f026c05f41ff88924b020edc32309aa07fc160832303b509e63c1845882bf35d40af41f384c207ca12ec25d140d09ae2368ac884cb106c3104143866e050a0ecc7410f2500de14580368137026c0ec4249843a271201cc03909b1090620c8240845f044c40888f506b1078e0898358831b48c41a34185923606320b3c84b0005059620c82e4829b16ec1d7411789b6137c53640ed8be22ab206ac41702ce2fd2063c5a316ed002e277837b2712002a060c46b1ea9018e14a81ea80430d1416f401f84ce33e200acb5516be2c4403192728003031c010801f015608bc065801509be030406a8001029a0924562881d1b01000606a8001003e02ac010801509be1eb48388327027a1f8440e91f701d90356000801f015600840658015018210c426a8117098612fc3d4899520e600942c4857d07824d1a000c01f0156008406580150182059408892ff246a1f8440e86e701aa078c00080ed8b3e2b6a06ac015003e02ac01080cb0182059497f881d102204443f08c2b0822161c9618b528183137c11780d5101e407409e8327065e044483887ad1129005600f80cb00420054530818501da298c68a80c114ea29cc24b811714d9096658d84971629039e589849d1635008600f80ab002a0084065829f09be039c197813d103a2044132801f002a0084065829f09be02ac073832f082e1f82101c4df0fc213f419788a110220322088c333065e2bea064c12d26862bba063c0152175008e20c858e804308bc0108a61141a2b1c56b84df0845008601084df098e0d2451a4021840627e444288192579007e00a84f9029608bc01180c90042044426f8431003e031c0a68ac715b22b6c24b903315a623f4961888312e62b3a0a6cd15029a19da124c81111ea47dc4e08ac720662b6a10bc275265e31da088c02101920054530801f0c3903062618b4514e900860648023045e008421880ed02ca04440608ad90636161a060c3330ea60c64615880f1022407480c8153122e4bfc99d8be1251a0f5c05c80b70ade088c30d8477057e2edc58a82770181044601180c9002a0084076816508624aec0f1811105aa11320f1c64918563454407901d2032266499d8be10dce11dc2954165802a4aec364880f1022407445084fd08222d849618b77092e31dc5c4815985aa2d0a088c405042d03b600a92bb14c229dc5318ea9066213ec68a84fd101e29d4208901914d21e3496186e714da00042e340c78c663c8490387ad02b216c496d8684818309e40b240218192097401184f9018e10dc07f863725864bac9038f2119fa004c01080c104920bec50385bf18a60b7478a87bf0e4a1dac4e440c78192097401184f90862058c31b8407240e3c842c68c05165231341e6882f19fa1efc06389a28193008c08884df019203b456b8af5065e34546158b83101e204480e9019114204ec27e841116b64b0c5b8849718ee11dc5c08b3d17c21cbc5c240ed8192044426f8023045e03b44ef8ac717ea201c4508adb102212f44e084a1092e2d4c9618ad281db277c562866b15b901be903806f2185032608884df0046032456b8d1518562e0c4078811203a406445084fd08222d6c9618b71092e2e0487180ed1709032608884df004608bc17189df158e2fd4403889f11422b6c429881109aa03244e0849709422b4c5a9844109de2a9429f846503c60d74361832b04ea09ac318825905bd0cfe437874120e90b8e26f89df15ba105c5fa8e8f113e40744cc933b08ee2b4a16cc49516c2478c59a426598562b5a064caa705aa03220c6d01d0ea60ccc0a98640822300545309281040503460c08464804704440c284df00462b446158d15101e20445b5901d2032228427e840f08222d5400f8b6d22de4cec5f0847716c5008e088818509be08bc24d848f093a034440788111032228447f84fd081e008c0c684af26de2dd40ae92a5042d063626f88a109fa103c00f818d122e191c3308b60831b40645698af116e62d5c5bb81cd0b764a341b8818d0c1e0dfc2ef851883232c4458a848d163d008e117863703224dbc0118b7514422d7a011c63704ba137c45084fd081e008c1328a21122e2d82132cb7316ae1ecc47741919622288458a4185802a08bc5328a6b0b6a4dbc24e881114ea29cc45087b3091e29b40c884fd081e126c53485bb21c2) (q (ReplayFast.packedGroup 6 0x56c21580ff01122fd444f88a120322044613875d025e29d453282e113fe0b5c93e415b828a29a40ad849b14d5056e0008145004202dc07a8a7124e24aec16d8a6501e6201c53a40f383ae03ca07ac1d708620a7c95340b7828a298c07a8a71016e29d43a788f32032248453b88fb110217a420b831d0042295c256811707c6002c53483a50a5d03d6000814514c602dc53a802108622eac53b92bb066203d4535815b05b629920add273091e23cc53690190f3204b624d8a6881eb00040a28a6300422eac53b8331257602dc53a851520321e3437380f5175605342d683bb06ba0df45368307050a2d3a07ac021000205145d592bb14ee10c405b8a7514d2104427e8331113e228480c88f50f1e3cf498d860f0d42177c4dd86890b620da43fa40b780020514010829914ee073c05b40e791ea039c3b440f386461b2c4d3846681cf093479e40c596b6126c5b340b78cd629c2041c1fb15f60ca45a1402181ea137c06280b70042184c5c040218042020c00084f924e2097205bc001004249c407380b7000200840eb82550646031407a808309f21f0c21580cb01e604b497e82d7260a05d2096c42b1636087c5c440f386461354832877d0c0217e43618b9d0049039e00089ff004102de000802104aa020c27c80b704b90316000802124e2031407a84df01e6039c082cb8b13622e12073c0010042095407382d7020a020c21580cb1c3e183c18f80c501ea056c89b8905208627b431a40e7818a041407a84df0002008412a80830856039c0c6812c82b7125c86f84df16822ce41588514825b2e2c5a1903306560b8a082c0c501ea000401081d704aa0cd4166812d0506056c207810482b7137c27e82bf11422c7c81f8b8a825b158c111895d02b90316000802124e2000401081d704aa0c8c04184f9025a056c07987c3018a039c97e930505ae10ac06581759c3e23a41a540e78042020c21580cb22de0962062c15b025a000401080c501cd056e0968001010613e449792c304b104b6000802104aa03d4041849d025a1bec19980f316ce10ac03b412d81060004010832309f2135409687c320ca1df430085f90d860be421580cb173903d607a8184825b075c12a843705de0b4c0cd81750b7e045455c4105819603fc123819d017903ce0008021010613e412e4021825a03cc26f80211702184c010815b171204b45c080f3020a0cbc04184df00022fd420b889f11421f8480e8811015627b45b98c77167e076c16681f316d1056e0968021170219ac082412d8002098c041842b01e6137c010812d163600dc0f38b87045a2e240ad81b9167d08b68f182c0825b00041318083085603cc26f8021025a14f40ad8b87167e4dbc5b492c316e606e60dc8c76825b00041318083085603cc26f80211712087c961812d16e62e1c0918514843f2da49a193af1772203a082c02115ed03ce0c28021820a0084041822d04b102de21b80f2804303d4041821f059e0cbc24e828b000213e415e826304be02dc165849700422d8a165c083093a137c18a92c3092e092452b8b7482ab105c5c140b78002087c07a8083059e0cbc15e825f04c6127426f82e51532260c5b38599082e2fd43f0889f1142229445180ab017202dc80e82cb10221f743ed813b139e164c4ab86a513da05545b142e58002087c07a8083059e0cbc15e825f0516076c16f42bd810610ac24e84df00020b8c81982bd092e092403bc4df082e2fd43f088a10156204403b80fe857b14f433b92c316d5056e31984f302b626340e986890b660af2167c49d15de4b0c16742e391e623f480e87df027a1e1c3ae422da586088a10fc083092e087c37d92c316ed087e10f8497093a020c116866b04932d9c9618b70845b2bc49618aee843f03d426f8083086e0e2c10f822d092e00dc0c88515163908b610f80f5010610dc0008263093a06345b692c3092e2dda0c6c001092e06349619093122e057445f8768831b2dd44c5818c84471274589421f810610dc0008263093a04b424b8b6306f6424c5a583c10aa6111c2d58306825b17fc26a82d30e1e1b4c18382391c5d041624b803681eb020c24e814514d64b0c9d4408380020414938824916ba020c1718249025a03d426f831516b6295c5af40f59622125c07a412d84920414000849d16aa13cc24b822d16ad020e041824916b9020e124812d061211b40418b10825b041412482e3000204b4172826309be0c5424e8aed065e0c6c193875120662cd45aa88f311fe09d4220901d0c6626d4431813d043e088c7ab432784922d7a18dc49716ad0c2624b803716410b9624e8b55092e2a945ab412d825a0412171c249028a29a2124c105000249c417184df0492128408280011702107424d84fd09e62da444f88a1203a11e45c381db167e31dc5b9822da2ce1c64351822c85c712840c242c1859a2cfa124c105094200041318af7028a29cc19784310c66104412487e0849b1a84818412d8a7a0002082c12d16c204b45ae8105025a09340a28b5b14d20b0459a86f1082e3a3a160c001028a29a40eb8255066a105c15f424d825a2d84096810516b619ac576412d825a093215fc4dd113104b626e8001025a04142508b81083a13f444f88a1102206147478841167e40640008255203a274442089e313ca26642358b6905ae07ce9a18b1a830b0514539412d849a) (ReplayFast.packedGroup 6 0x4514005800113ae02e426d8807004502e600080090532002c4eb84db1706108c51c4023848228d2004c00b0172002403584db004628da05cc00b092e02e2062c00b2175002600480008173275c00040b781221eea03bc22100ed025e808875c80ef09d419582ba80df095c8254037862a02642f6829a804309ac5c486f51685005631b81630196334a005c0010042002c12a80f5019649c400a80b709be01bc0828037085645bc04b8021016e002c0008255002a03d4037927109be041401b80cb085603fc044838b03ae0afc19a8076806f00040ae803716d6126c5af406f80020084005825501ea032c00a89ff00de0e2c21580ff011245bc04b8077816e002c0009271002a137c01084fd05b601da04bc417017101de26f889f114220443ae8b0f09ea0642037c06f05b60082037c0b709be0004010800b01ea057427e88a1102249c400a821d01b2019c0ea849b1142204444f901d13062c4c3ae89cf020e025c320403783ae137c27e82bf149a228200ac0010016095405b84df0042113c93880cb01ea005421580ff011200dc3b0831d184e04144078b91203a210406340378002002c00a82550856008407a9271016e137c01b810517060b6c1998077163900de000800b002a0954215802101ea49c405b89ff05b600dc5c28b1f16860cac03b40378002002c4ff8015004203d422780b709be00dc5fa8b3d23c6092201bc0b7002a113c000800b13fe032c12a842b01fe008419190c10bbe1b2c04480f503ae137c44f901d20324de44e880c7048603541a981ca802b0004010800b04aa03d493881d7016e137c0ae80f309fa041444f88a1057e210480e899905e2410c983400b816e137c0108001002a01bc01b80c501922eac00580e717ea02e2073c0010042005403780b7006e031406482d500162eac44f88a101ce4074331930681930b6c2b140c5806e01bc00a80b709be031408b80c909fa05540888514818b00dc0378015016e137c010800104c605342d688bf06f6045c287831d0ed21454482881d02464a3497f8b39055a2bc201bc06f0002008405b84df05320a5401b8b8517ea228440882db03a900de0008021052a01bc00a80b7018a0444407841716ce123c9a180371631044680c89ef02464a345b8861915e1032644f88a1203227bc408928d0192186408840c589be13f444f901d13de4cec0ad80b996ce123c5b8406f8042005405b84df0002113c96180b9018a01bc16a80e709fa055418e812d0b3e2072096c4df14ae031a073c89f1142407447a93070e9e031e1248c77167901be14c806e818b4b0c000809b016e137c0108bab034e05342d68b7717160d7c1bf8515002e40741418c77168502e62278015016e137c01080010f0601bc05c80c702aa105c0628514818f005405b80b9089e137c27e80e7113e031609182488173000404d8021029a16b41af835d06fa0dfc18380170d8246b4225406f8856069c0374015816e137c0108001017200540ac80c708da00dc2b18bab02ba13f4450881111ea019c062874f09362daa063c0b9030a02dc26f80b902b204b480e80150042000427e88a110220324197813b022e031c31a8bab0ba2194a0acc01501720084000829916da126c5b04015817202dc0ac817508da00dc0c6840f082200520c6c4ed0666137c27e82031006227c45080ab0c1e2fec4089207019210c448d80c482eb02e40ba818588222d5c2478b5482eb056405b83330172137c00084fd0406394c401889f114202ac2b7901d102223d499d80c900a2056c0ba8b831336078c5b841758c1e098c2188cd3137d056605b83330172137c010800106460a540ae84fd0406394c4018159113e02ac373860f09da27945fd8c2f0eae0e1c223920701fa279a0aec41708222d6a0acc00100420a5405c80b709be13f444f88a1203a4064408933b0192056c08b8111883e2dc205cc0b709be008408880b9082e13f445088f501ce05643a789611715056605b80210172105c26f84fd113e407408885d116ea045c63b8b40822f0b5401040e789be13f444f901d1332056c99d40b9804202dc08884df0172039c5c2812d203a25845b88c77022d039e05b84df004200041318bab17162d8420884fd01ce228205cc021016e044426f833302b22bd45c1899b16b604b4208901d133213f43f08e53100604ec5b888a1017215bc1174159804202dc08884df08620b540ac8999025b227c09684fc82b31e0c26f815909fa0b6455d41598666227c450901d203204f409d928d015618d43078f21240e1d9a096c5151a4d044626f8001053225ac0d38111025a105c27e889f203a04ec0ad8b7718ee05620adc4df09fa227c80c928f1d1e11dc578412d970a2dc48f1811785aa2cf205bc021028a056c05b8a6b022e002c0964117828a02dc535848f14d902de0a280010042056c14c8a75063a02dc12f8a5b04c629c4297859b14d24b0c08b8a5682b705140ad8a6b2576000405b826314e209545318a77186224243ee8619082e126c32c8a69091e1644215937514d9056e0a292bb000202dc1318a7104aa298c53b815b14ea0c74820415b828a4aec00080b704c629c412a8a6314ee30c448487dd0c32008419190c10bbe105c32b406f8646430436584d508ce11941af8445017e01ba05bc001028a02dc93892bb14ee008407a8a710196))))) (q (q (q (ReplayFast.packedGroup 6 0x1627680f908620114002809d070a0e1c1bd80bf0c660ffc07f80bd08924a645598487050e16dc39140bf8d121a2c0e2855509fd027621884ed1dc612146868449088e02fc0bd8238800b001421884ed0bbe17f42fb820f041a07f402380ff013a12142448d0d088e26741cb911f120102762fb85fd09da0e141bd83ff02e6055c223848703260e5c55c404581f210c40a2805d02ee011404e85fd0cba19c468688bd070a172416b868705a203ca04ec21501d602747718387042602f20bbc43109da1d5c0b985b7042a30bc2448387017905ce15286f902ad0116218937500ba0114344868f0c661efa022c43100ba177c02280891946091450281b8808b17dc2fe843109da026c07f82bd03324a6400b80451e82459c925839707fe2ae207cc4ed013601740b98177043a066c11580f9042a0af4366929905760a9c30a86031b920bc429683cb255a0afc1089166854f026c2ab855908ce0a9c1c382be8577153c09b82ca845713b404d80ff1dc602741c28387002e11241098487194609142a787430b85066e02e817302ee13b40758215057a1b3494c80bf008a15647a086150c0637248b3924b05e214b40cd821184221f1473f8723058a0b4415d42118e160b744d682ba83371d0c8e1417786f610ac8b7822b078203ac0c6821482e705cc0bb81ff085602fc8b7417782e60014276809b00ba3cbc10e8177054e09141c383eb01f214a400b89d90fe6112494c87d7129a0bcc10882c082ef07142aa82ca82e70014008817702f605cc021819b21260b2c122821c85970cec2e5419b898213b402e842b03360fac1609167043e091c10c817104050b0624084d708ce1a5c39e86dc833713b4244924b23ca0a9c0aac1b902aa066a15fc0bd002e08547a080448427112494c894d05e6084a15ec2f324390aee02e87c10563028c0ad416f88ae05bc156d09b04b90aae6028b29248505a61d2886720aa09aa047c44109a61d6427382ff05ce023c26785d505ee0e5c17c89250b0a2022000c00102d10036000800c80bb000402e429f800224c214dc0010ad9046e000811a852b00042b241b7800206da032c00100c908ce0008232851f000444d428b8002286a142c001161509ee0008bba84d70004251425d8002129212cc0010951094e000842484a30004255424d80022cea124c00116a1091e0008b64848700045d6424180022dba117c001176908b60008a78844700045374221800229fa10fc00116f908760008b58843300045bc421780022dea101c001162d07ee0008b3083e7000456a41f180022b820f3c0011411078e0008aa883c3000455e41d580022c0a0e8c001160d073e0008af28397000458441b980022e8a0d3c00116fd06760008a52833700045914135826a40820c8c6d708c9061627285e081d3288c5248a5502e22962073c5fd26c503560008a75031628e45be840f03222dd40cd8b5f085a2e0c0ce81a7171609f40dc80ab012603542a48aa100da03a43fb87fd030a039a0dcd2350dde0b545c3419d94ea138c0c58a3904ca2be20cdc001084e2df20c8c00116fa06442138b5e8323000453a819b0372075c0c8838b16fa139c0c58a390126069c5c5819d0a06072c5b584411332203c475937706222c749e781e1043230b446241cb831628e4049819b0716113c0e590051aea0d942ae86831c7239ec71482931639072e1aa819b031628e46fc806d1542094c7c141b994ea06445c1840f15f200040c58a3916fa024c1328829095a1fe443f83e506a60d545b584d125a5069e83a819d8002141c5be419b95b6062c51c809103220356000818b16fa029430480d50a0e39da0c8c001085a2df20c6c54f1b91062e000814916f906160008b7d028e29d480e92ff01564cec274901909ca0ccc3a989990f1e1e345ba860f0dce11ec81e84b1078a10242068427180905d626987b50a1105969b892fa82bb138c13240c989a603220adc001153901de0008af3028a01dc0ae8ad5039a056c537415d80022bcc537815d00020cbc5b78001162e01745be8b7b09c600348198bd508560b8a0aec00115e62dbc5378b1705aa2cec000811917562de419784e300ba2df43a8831518ee056610b8d57103a207c0e8810b11ea215c0c5933080ef000458b805d16de05145378af316fe2df43a8831502b22cec37e832f042e01dc596415980022c5c537800100ba2bcc19782d502b1056e58b805d065e0a3c5be415980022dfc5be935116f50556000936f171d0536000814900b904d63af81348283000456a82ab16f904b632e88bc824700045bd8b65093e2d6208bc00115aa435458b411182222adc3568a8a82231aac3588a90820f0004519410598fe0072079c001162e2df45bd8a6f167648c45bf40e789222daa06acb830bda2b6a050c7c5014103263da8378818f00040a04075871601d2062c0010d79028600080651465002e51491e313f100060058739000100268f18a288003000406280a10c160022000c0c70012002c00089d7092e137451b869f0a29031e063800b0002275c24b80c91472069c51b40c9801600044eb848f145d031e00580c680130024005800113ae136c06280a11476002400583fd02ca1d72063c009147628d43358a1881734ef44fc400980122f3c062402383ae0c7c12890830b1643a4266827a8013002c0f880c50012) (ReplayFast.packedGroup 6 0x7fe0a48a2c82cb059453441fd896a3a020fbc4e713b907be4c888b30ffd07b63b0864905aa233c0e040bd817a07ae83a8aec817b05240a384eb038629a451687a30e0a093c3078acf017a01aa0f3c1c3123107365148a2f1472148450e4161862e1d440e6816103d9006600c828483cb203c9bb41e38f6e102a0d5cb1903562efc35a8bb083b31eb410c4045808a087a031c06303e507060e0909503b107060ec80d90432087c03b806b25c209340d381c1247a203a0ecc21f03a3017408341c1818e4ddc10141b984ae41e20dbc077029505ee063817a83330c7406388eb2696080a098c131157d04460888199158106d628f850c835f483c79141ab8d5a1ac45d9419d9f3e19347d0419b89a601720ccc76102222ad435a8a8e82632c640b08ae2816f01dc035409584b63c52031c20303ca025408b8063021a091c0da80b718d2211205bc0d903ca029408b80951c62018c0868247016e056c18981ef03d636fc2ef82ed043e33b410b84d506260254098829718d22142098c6a10e6a1de433f8e3480c70c4c0318130816f03640f2815b012a09c410c80b70bda4a147274193885e01720c4c57f2561061679f8b4c82d31ee43ff41558ae647e20a1d34116bd05061b28f4104fd049626891a482472d7407ed29d16c102be2838d0c8137073c19881a680ef051c03b408788aa05a203bc0872296026c07e8077179e13c409281cf034e080c10b8143049a492c1c28611197a087a043c145013603f403b808709e2041c1018217052a048c0a1824705a24d0c0ad881907a623fc0f99033015e087a091d167249614fc233912307e60ffc3df931281fb0514079c0c7020d021e043814700ed021e0a38145020e13c45e781450136021c07e80f32296048c1c2902905e201040928295018e0b7c0aa86110f7e4904130814082ab05543df829b0c1a3afc70d80db1cf505567a083650aba17344d040fda5820d842238107052a10a411c88bc81e713c45e78145013603cc09183ff07e6021c02080fd0b2a041c3df82950282031c9be826105bd03f62788bcf028a026c091838506ca14742ac85cd0fae03f43df81f70287080c1268247130a085a07ec5590aa61a1414a91c3051628d40ce861901f9048e92584890b9a0d92079c0870086026c0a28bcf09e20b4416687eb02462d2c92584b51e820d942ae81430f020c8c1338f3f1eaa03cc0f141438f7e0a6c88a815482472f3c16887eb010e026c8ea81230086026c2ca87bf0561048e04d8122810f026c04381c1089207fc5a58385028623748c58188810f026c278914b20520bec17e9299033206141c38017079a021c0c98d74830b492c0c2848883330dec96190a70bb1064e8b385cd06d1062646e9255030b17341b5417b8406091c9b7821e8137051c16e815b0136051c62084f122ce0b745e787eb05b60b540a281cf020e080c126821d048e0624036810d1b61026e16e8bcf0fd60b540a28743028e041c0ad809b26ea073c126821d0312375a04dcbcf028a0b740a381070e861d0438384f1024a026c23f817b07d640a418084cf096a2d2c16e87070e821d0c0bd92c10e7a1fac0c281d909ae119c79782b0830b099c052924082f71d5c1f983ff020e0194342868d02ae099a04dc741169612d40a387090e7a1d0c38382dd179e1fac16d82d50eae05140bd81d90ef2099c08092851eaa026a0bdc21f040609342908246815f05ec063914b024a14dc12382d5042e127c10e92c1015e016203bc07702f705140834077818e080c5e781cf09e225144f0821700ee01943e28595048e26149a19217049a203c176827305d21c744238b9680ef01dc4e64153979e1d8c0e74005863a054c2728753000905e60bc8dab1d4206ac74d417982f236940d68da282f306c40d74085800602146748dd482ef05dc1d683ab072637f20bbc23d07620e6c7e6417386722e9a0b1c2f120ed054e2729040827b073c197822281fb40047fc86511fd903e623390c7216a0f0a07bc149000103d6269880481e743641cd83b11f0d008613c802116ed01ce7a08072800b17a400240f1884e0612075c7b710e9018e40a88131086213c03140cba03e4c6a062c41b221902f619780b5074235c204ecaa1150e4dbc54c409b80ca079a03cc0930836025a03bc3151d7a0a3a022cd1503e500d6528807925d9001618e874f043628144798035203a054c09d89c3027900060008145000a01dc16b82db059a056c0e78223049a090410b81190dea0adc42c882318ed00560e7818904990006000843104c6001402e81d724e218dc065816301ea4a9c00a87bf080e0cd4629837f0c5d000600281450002011416a807724e2088c1268241040608c40d34045800a0514000807700ba49c411182410316080c10b8b49034d00662f481d080030004002805d05ae0b6c16687c502b601142fd876d261e3ec40bc80190189011616682db05ae0004002804513f64ba2022c05d0f8a011493880c50e4a3ec2022c05d0f8a45547d1842b036d00664748cc0800303c407e800d059a095412f9155028a017416d87c5000a026c0008019013a05e407b8044813b171447492ea808b0c7c90c401980020f041e1837f003222fc15840018b9606dc7f28f091c220eb4000822c800b0174002800d01fa097c13180f105b627b43e2821d0b9606dc7f283ad1c21)) (q (ReplayFast.packedGroup 6 0x222c86b825484b71d041b7855d0246113c131888b21ae097c2b585710af23c8c7938f1307720b0470a41238d2e048c834411b809e0dbc7958473214221ec3f6825b01b230340178ec2804f0dbc1a983bd023610d40138f2b08e6096e244806a804f0dbc1a983bf004e1cb439d8f2908a6307482a8250804f0dbc1a983bf0afa0ef408d84330066013c5208c9704b606a42dc8aab00ea3ca43f187e90d2e435c447801d05963f0c12f82631e2615c42278f2711ee1b842e985db09a60c8401382c90609096e1b78353077e46ec7948453183a21b444782d282370dbc1a983bf0066013c08d886910da21c486b888f0fda428403a8c0d1e5606a42be825b059e42d4794845305a70b2c13142cf86de0d4c1df90d7077a013c3338f270ae2097c165c4751dc9096e2dd873f00c9046e1b78353077e3074794825b0e5a1cec08d8f2a84b70dbc1a983bf183a3ca41de825b03520b0c165412382461b82165c5510b8a46ec2938f2b08e6428443b888f04c6113c96481230db5096e60e8f290066013c03a87e321ae42847958f2d04b609542b8846d22f50a062e98280858719f479642c1837e03f215fc43303c506761bd819c857b284c2f88a58857708b44fe42b7978217c457242b18bda0a9e09581910cb50a9610b8241249e069a14dc05d00890a5e23580a2852b154c3e7428b89d2041a140c58300510406080849300d5040608387ab0516134c2758101124a3f1417890650aae14cc1f884830d320e72080c1070f563ce4514828b09a6113c39686970202009c83286d5064628741408a0c82031a5c38c81070eee251c0808887141a28d43b18a188517041c3d584d301ea1df450e8323141a124c0358f39050228a2143c6a10d621aac50e80f5031509fe13f8a34850b0c8c4a38c5a84ff09140c88a0a84f31d0c3eb420589a2081213bc16703ce1442137cf7903ca3e1a135c1eb1ee909a61c585a084c70e2c135425987160962129c38b04a509861c5835a84a30e2c128425f87160dda12dc38b06e909561c5916a849f0e2c2854037874e00da122c59b006d08f61d4803684730e9401b406d80da00da116c415006d087624f80368437108401b4213875a00da108c499006d0836248803683ff0e6c01b41eb873200da0f3c393006d07961c6803683b30ec401b41c3875600da0c8c597006d01ce6ba8072811f1eac047416589aa06420aac4d502c9014e0298154831b19740c640e784c2039a086c10d12fd062e0c58a3881eb03d40914161a2ee048a09ec05302aa20d416182270ae6173c312400f863a003a07bc39f006d00365b38b1926de2e0a000c53100ee052c951800105ba051416a813d12fa017416d800d043e09340ad81cf03e6080c00a82751eba05840ec404581ee01120dec26901ee09ba013d065004e1de20d1c2d505ba473203dc4ed20120e1c0ef807b01ad067e38386f8833b109c741886a833715f44aa41938d1228d40bbd10f033a443c32786511f4905963618c8c828709141e180368257104c01b412380ba03ca086c19b09a603ca07ec3c102ee00da05ec6930071019e1aa8037847a019c01b814316b500de06c803716c2079c10e4067843a00dc5b087ab00ce229c588831503fe051c04788eb14d22d5c40784e3203a2f1c0f5406796aa087401b8b610f5602f42998b5d00ce2c4418781930385019e01b8b61130a124c59a8f3916ad00de01b80670256087410d80fc80cf019c086878316be067c3de4067821a2d6c0338b11006e229c0918b5e821b087401b84d1132208743dc8b5d006e019c588892316be04343508239145a4bec0f28d15101e29a4567907f20322bb48ee8e2b16ad019e03381a316be04ac01b823902c9068e08686ad16ba067e10e803709a226240918b5a821b019c01b8239021a2d7c095816583ca29a2095c21d006e2124106412384724d04516410d847228b4049926e806f087401b80fd828e29a2033c147043900de5aa8239145a0874272816516ae139c01b8b5d00ce2d7c355803b231e4dbc6b188f316222b3c80e901917f62c9c87384c9045a2bb2033c21d09a6019c32487b70421019e01b8b5d047228b45ad878302ca2d5c19984e516aa03f4033812b059a048c3c689070fb6067c16b8a9681fb1e0c10e84e712f6203c409901911122f84086821301f900de0b28b57043a068c5af917703da2c445ad875701922b3c01b81bc834708e451681a3043a4d044c48b5a834708742738239145a12d499e92fa82cb2d540b28b3508da0874127825516ba0b34588820d034509564828a82849f2d540b28b3510220b340334165847228b4099821d270a124c5888b5d22ee05945af423d83fe087211cc149043908c622088c4845b328459a422b84563fec399900684571cd43988ffc821b407497f933b00a2406408686b109ca0ccc5fd8a9b0f1a10ec1e483c70dda1ba422d835704ee4e3a10dc14903cb08743c181e5166a478c03584e708822454242858926ba38aa0f2c1e504270b3458841e5945a08745ae81e5041f1394199901915061e34373820e842326445ad420f922a01aa106c14714d245dc5888b57041a4e1416a8b34841b0c543da80bd09a607b42718b610ea62d5463c926925ee177c0a4843b03fa0fb42078b5b12f62b3c0ff8893006e30ac47180c50792203c0589301006240744ad81132675) (q (ReplayFast.packedGroup 6 0xbc0ff81e51bbe154c8128d93006619cc7a0805d0a82170c6f686cd08e6053421c8721012628c202ec1ff00b500ce01781ff00ae07946ef9025005a009c6f382150066016e3a58dee806707fc0f28ddf204a364c0f48553156237a42b880332092170c2e58ded0b0206a42398dd102d6016c15c402f80ae00b46f080371eea154c812802f0e86150482482150a2200ce21681f0805f00dc7ba8553005a009c7c7802f0ce63d042278ecf1f2218ec3a581a90b86149446180bd1f1900be01b8f75204a08542888f910e96141c0f8402d804e053c396802d005e06a40df805700ba01d40ff80371f1e00cc7a88f750aa215dc8128ab11f2239247c5867d040214944618f890a22151c0b585cf0746209c37587c880eb015c10e872d1ba237846f685690e62377c6f78deb0aa64094558867d0402364c6f4852500ea230c6f340758af2016c0a7854702d6173c41388ab03761bac8fa405d80ae084439680270a8201746e88de11bce016c2bc81e51bbe40946c982b902d50176396857d03fe00dc7ba90a50e01015e02b8de303fe3e1202bc1e704263782027cdef04263e7201ac22901fe041a017c02f042607fc7c2863b1f2100be6f081e7005d00ce7c687311f1d00b6396802d23aa00cc10980371eee18ec7c140339bbe03dc017cde30c7637ba016c57f0e5a009c0d481bf005a37440178ddf01ee00f42a68de307e6369c01985c30a9e15446f38deb006a0fc46f44035829e15cc02985cf106620ec3529212806719f46f7402f8aa64054396802f1bc6470c6c983df1bce19c46f7402fa38640941f98ab10ce6364c6d38de91bce05ac8118052805b06fc0d4872d042600dc016802f1e9e3d4c33e91c2805f06a40df802d006e084c013814f005e3ddc2bf867d04023dfc3988f810e5a170c2a78f7b0a3e0fcc67081bf043a00cc75281a90e5a0b5c16891051efa092c2b98053044e173c41d86a515d100ce2bf867d0b86147c100803b1ec20b4439384811502249a017c57f0e5a470c2a982950c9219f43389015004e3e542a38f970b9e15cc396814f1c96059c0b583a3104e0aa446087c90d221bac30f91ed1f3500b601b82130e5a009c7c18f9d1eba470c81283f3156219cc72a8eaf005a1f943f19099115605ac0298fa4804f371c01a872d004e076410981ff006e3c8c0018f1f1e3a15fc1618700804f009c6e3804b1dc9009e019803500ea3cac3988f291e5a00bc7918dc7004e3c7c1da83b71e3a000c1bd8dc7004e3c7c2bf8035009e1cb403583db00ba3c9407d867105ae3baa019c03500ea3cac0178f23009e371c02b844f04c6222c44890d70fda428478f83b51e3a00cc606891501b201aa02bc02f1e4600d403a8f2b0e623ca42a881e11e3e0ed478e8ee5006a3cac3988f291e5a013c3968c971d86015c28285010292223403588db03ea47ac869848a80eb371c1058087005e3c8c01a804f1b8e0ed478e803300ea1fa4447826308aa3b0a043c1a91b8e082c0178f23006a013c6e383b51e3a021c7948c1d08a621b44478262810f00bc79183b7076a00d439691bb010e030447b8533057e169a060c5510afa257c26892d30b4d021e0178f230afa1a5c2a8801d1b8e0ed478e8033006a013c3968123089e098c446889120c61fb41308c0d0a8a036479280f30bea293a017c0350b221ccc79580c1023600d4060804f005e0ecc78e80871d8500be01a87351e521ccc79580c11dca162434b8591009e1cb46e381430aba3b0c017810300ea1f8c3f480a9111e048413182a9089e4d7436d8533024503061058dc6806b371c772804b03c23c7c761802f020603040ec8213006e3c8c0018f1d204a0fcc2a98e311d2e01f406d8035228206a40df810902a23c4a01acdc70182076479180371e3a084c00190251c62078478f83f31d2e036c7618ee51e56454c0d781a9037e00d41578f12835f371c06081d91e46084c001863b1e5903067728ec31b8e00bc0f08f1f009603042bf83b5076e3c74001845504a222441ed87ed1e4a01d40d480fb1e5903066e38ec3005e078478f8ee500963c8c1198f1d0766000c0609153023601d43f4914f111e22e4128824f08ae19440d78f2905023c92060cdc71d8600bc0f08f1f1dca012c12c888b112202a43f692ed018201d208dc1a90235030615481a90181082e0138f1e83c3009c6e3405788aa098a027c72d009e454c772404f8422015c6e3846d009d015e1088f230e663cac02b846d1b8e3c8c0138ee51e3e16240f087351e5a124c79491590dee47f43d582a9059a3c4c8909323069e3c720f0cdc7004e3c7c2368f2303b207840e482d11e661c9421386450f2a000c0d78b8083c3371c0138f1f153e046e88c8f5480af3b9423a8f1f0b123c8c236811b0e6a3cb479491750dee47f479382a9059a3c4c2b3820b00ae3d5479291f50a76192c45588b504d1046e77284751e3e046c1628f3304922f3c08c8220823707247aa81e0809f3b9402580271e3e0ed478e83b7000615fc0278f2d01f60f6c792404f83520b44555913f1e51009e0ff82cb06de009c02782c101f9013e01382550352046c1b7804f1e5246ec0a4806b09ce0afc92588f6809f013c12f42c18a0e3cb212ac04f1d8600bc03a87e321ae3b9423a825484b707f428940279e5a013c0138f1d0236096c794825f84be115c761425f84c6) (ReplayFast.packedGroup 6 0x5ec02c8503005210b40a48be50152227419a82d502ae014484482f5059a21549334059815205ec013842d05aa140c0a48be500f613b4166832300b241942438717128d02a60bd802705aa10b40a48be500520b34168860d015205b40ec8e1a8153009c0bd8029085a05245f282d502ae18347fd8111080201b4708402785aa009a04cc12b045a28d203dc71f1da5009e014817b029213b4013850903ee134c1668099032a448480282d1058a06ac0518110804f03bc014817b029213b4282803b004e144c243871d00f605140a187e7099e01040388f4106ca0fdc16682d10cde02a40578121037a08a40c940af8f6e217a054c0a9042607647f040a99c1e070c703407b8052021c0ab867f030a0302013c17b029201dc2628447004e021c0ab867f0ce202bc626807b070a00742a980c0804f111c262817b0a0a03bc00880130052052403b80fd02860b341c2900500820b449ca80a90d5e313406b80e90f7a0a140a0877304e2064c0bb8027045a442c09840e982861edc074825700e503a60a19005099200ec192823f10be061c04e40a9888e050c9ca8041200a03f41ff80e90f6e19b432f8229042a100450689b9015103a607e83ff088e050c9ca804108fe0044074832d202608a413f812681d30ffc020847f02821ef443781bd045203a451a812b21b5049e6f282131f2503be16a80ef02f607f4014812702ae2a54046412780520d9c0a140ef92b206bc0778129024e005a0d7c17b09da00a40a4850906ce06520d5cffb03863fc20cac099028503be0bd84ed090e144c4ac8505007612041e68a44811b19fc060402982f600a41c882cd26921c7c2688ef3088213b4715918701de10fc16890b9028900a69a4871f02f611044ac872909a23bcc0a484ed085a0fc41f5803b09020b3471591870052448411282d112ee09c40464149829205ee03b80fb029505b608882450355055e16885ca806700cc0ec80371f81054e10981e701ee37c20a8c5cb023641220a2c1451a8207645f441458426070c5f6413d941a0af42f8821d14950016199800481e73bfc23b8fdc81370854506407580ea0b540a280f304060c5408388eb101e40645e7809b00ee0a9205bc15303e500be0a5813d005e02da09ec10703da05ea043c08702361f3a00cc0191ea904de7c180371bdd048e70d80371f9104863de85cd0aea0cd481b411f823e07fc01b8fb6823f38040f28df8823b04746f981ff1f65047601b81e51bf5046e2aa81c70b72006207ac6d701e904260e3847c820b22a456c40fb82920a6a05ecb810bda2b62054cfe703863fd2050c46b0a25026604c8f3f0115026626881b68117022c7df82131bf1022e07b80371c15021e33285ca80eb0b5414d80f30406085c03a82410e3a13bc55282472686485c40782ed04e60ba44238b9700ff35140e7407585aa0a6c03a80a1043200bc0ed81f302a6052a03ad1610536041c16a821703320a3a02ec0fd0a0e00c601881ff00b9019e34b939480bb38040ec8fd480b72f3495e405184de08e4135404f82ae0412023c4e7203a271c97f403d8a8611dc2398efc806b365c0ec8e628067384411c8df8806338440f58e00805f085c2498246805b069c37e824c803300b4017857f006600d41f980311d0e301400883ef07d60fc412580191b4e37a46e88dbd044e00f402381cb03aa1d0c23b8dec808f2f7c5ed842d09a210bc267806b088611dc6f687430e4e0b448f2403d952a011c0338dde80333a1c0088037007a006454a8f82807b0fc42bf8c0507e618ec3a5867d040206a42e191c31efe14e47528f7d1ef63d3c77885cf044e04f40ca8783036a3e0200cc03707e20fcc602824b1d0e004400c805b0ffe072c41b8ea51efa089c7a74019806e0fc47438011180a0fcc3a18c79007a006421884a700d500f62178837060601aa018c02f006a0fcc019802d004e0e1c27683eb07e200f401b8051009e0174018874918f201d4715801984963ea4478801880eb10c43ff85bd020e01b40ad403187e200dc1c384ed009e01741f9824b089e00c41f5846d00b610c43ff810700ee072c045806d0442265c12e80b504f6223475585f1023d01761f9824b0afe1d2c33e820123862a047528f7d1e9e089c0e5405180620fc41f9857f029e014431d874b0cfa08040d481bf0b86470c7bf824b1e9e14e47528f7d1ef615cc11380530b9e2bfc419909912a21aa40b6405ba3863e0a028cf3f1f0500f6028803d1e7e377a028cde91b4e2f7c5ed84ed024a013c1258dd1044e016c0e5404f837e1f2c8b3403d88da00f46d940479bd2011c6d3403d9b4e2f7401e8dbc808f092c6e8822700b62bfa01ec455007a053c028810304ba223444588db0f9a02a48f5807d00fe475c08e828d05221d741958816806b00cc06080350426379c2a983df202a364a01ac027006600b401a884b042a013c3a58ad8806b081c0604033805e15fc01680270bbe153c023830d006601d42e185c90ce219740d48087017a0304651805d006a0fe42768f3f089e42f404c82131f323b4415681dc813337ac6d98d93052602640fd83e103e10306060821301ee377a060cde3006e3dda05ec1ef045d021e2bf854f0b861974338846d041a017c0f78f21240e00d41218ca308c501d601780330e96013a02ec3911e8100ce2a7857f0ce604dc340402f80ae)))) (q (q (ReplayFast.packedGroup 6 0x15c366876b054101be00980c700ba153c33880af01c62034301401380de3014009876b02a602bc05b80c7007605140a18f2f1e82328c22e88c50fce19e407f822903923d54500406f818e0032009c0fb010619e432f811b02a602dc06381431e5e3d048648ca308ca051c0098011240e30141c4818900de03bc06b406f8bce0bc4037408382a602bc06381431e5e3d048648ca3028e280c0088c050712433404186cd02fe102404c806b01c61dcc04280ef05461f4c1088a9e82a702bc063857f0a9e19c402b80e30c0606342ea800d17a104760a9811c822b202c5a5401d803a045418541ab81662e820c2c3ff0451060633480c082f304a416681790a36154c1de81c10bb2045c02b417982f212242be82d70b8905e60bc8117038105e6166812902f215f42ec41798252120c45681af0cca488202ac055028e11045a5816d025a045c0d5812922ce16249ae82cd224104b622092c1088206ec0a38121025a2d2c0a2875f03024d220b8c12d00ae13143ec412d8252015c0a889b2808f4064946860f008d015622081ba801b003402a812d26ea0152084c08502f2037406f8d991b1e06b46c84055801a009c084814300aa055c7a04055828a03f40a181ab025205c409093490882051c0b680551072162436384cb217905c67a081428213003433886750cba05b40c2808a813b3acc0ec8da8801b03bc07d85df025204240ba800102ae0b5416d82dd039a003404e81710ac628941998b1d062a03c403680c482e329ac532817114e905063a1874114020a5c07e41098252075404b80c90ed61dcc0a3814103ca04244d28946821303ec07781d503c607ac094809701921dcc3b58147028204249ba41eb8252025c06487730ed6051c0a0855903d6181c2e988bc83d7156485580110252025c064877302924c140eb90cf0b5d07964ba923683c70754094809701921dcc3b581472126050604b814103c3050c0edc05702a218120eac1290d9a075402b814502863d04090823083ab4dd40c688bc83a303ec13840159222005202cc059002902860508014839f468c00a41cb9de600520e0c25b002906fe10280148377461c00a419d833a0052023c047002903ae0758014836f083c00a41b3979200520d7c1fd002906ae0f18014824b049400a41a783ee00520b4c169002903c60788014811f023c00a417582ea00520d0c91f002906664c88014832f24a400a4195923200520c9c5750029061e5cd801482fb2b0c00a417b90ca00520bbc795002905b61c8801482c32a1400a415b931200520abc8f9002905363a2801482971c3400a41498a6600520a3ce2b002904c63ff8014814f029c00a412b86da0052094c4e70029049e27480148243134400a411b8f6e005208bc7b1002904462758014821b1eac00a41078f720052077c147002903a6216801481c71ed400a40c98a120052063c507002902de28280148167140c00a40af8a02005204bc4d30029020e0a686cc80ff379c1098f948013002451d4075884e0052032c5e914e1018e435801480bb017400a40578b96046c2e140458d9a474a00ac015020e074402240519d0e0044898402f84a608d4979402d83fe3f6200cc42906a1005606c814b002a085c032864900ea06640e0401580c601940f6821f002a103c0498050802b00b40318065018e0b7403f822300ea00bc2c885a9010600540d0846b04ae015a00ac15b002a030490f8018802b19fc12b80151bb9020e03182dd018e056c0f98117257a20f40d9402f805a019406c802f018e0b740ad80fd02860aac90f822d010900b603f822300ea0934063820304ea0b7403281ed043e0c740ad80d9005a00ba031c07f044601d412680c7040609d416e806503da087c18e815b01b200bc036802d885216ec1e183c106ba018c1bd817d11d641fc040880f002a020c0168853056501fe06c91b080cb036403f80d90296086404b841b043202dc14f832300ca1f0c0d38075049a02bc06c807700d62f5c2708905187e20442ef90c1048e024c8054097843202bc049841b1ab6025a057c0c7040501ce0398a6b048e49445b3814d145e0c8c26980af16da1eac443906515de106c2ef8948815f29ac123814d145e13949288b670646134c27480b320ca024c2ef85f90836099457780af101e21f49bb83e716260f140b082cd021a2da459b8643244a478c05582c716c502ce19984e5048e1ed45b480b31046242c0718be08167091c928814d145e2d9c8f08aef015e239c465880f0f6a2da4199832309a64cec06482cd166e04643788b6301e2086c16b80b3153103260a68a2f26ee2c4a057c247029a28bc191888716da0ccc272901d20324cec97f80af01564a345f0860f012603243da8b6901c72a0c3788b63166e206c01340c9848e05345178b13062a23ac40a888116ce106c274832309a641943be85df0c020f9c1e28409084e03245b486e12592064486985c31acd032612380c905aa1d5c59b811916c502be0b082cd16d249ac59b40a981c64bfa03dc8d3056101ce0a3824680a3403c613402994d64e34613402782f605240148027085a2f9416a815700a201ec054807305a206f2039c0731f4608e47c140a997ca24d4304826d032d01ee216850317ca227401940598646499c83289470d2e1be2028c17b004e10b40a4805900a20b441384051804e) (q (ReplayFast.packedGroup 6 0x324090804d012e154c1da812b019a01040c68e2d07be3c32026c1c301ee3c2479f8efa80730c745c140359266013471080df1b3d007e1de811c803701d40a14019945204644fc401580ea3012007c57f00ad002e00382db05ae172a003c015085200d400580d901de003c08385bb003600e4031801f05aa0b6c870814308d6487c003863707fe0d04029801900be042497d880f203a18fc549405f897612e49bd8cd703f20a240954019802a10a400790e1000e0ffc2dd814302fa041c01a800b0032331c114405381b2099c6804007802a003c2dd84290286007c083806302fa07b40778035001603640bd86851e42156462582a3000e095c487401f8072003c01a800b01b2005421481770c66145c00f4007801e0b6c16a801503da10a400386e30a6a053201cc2dd001d006e00781ed006a002c00d881d102200a69bb82db1639006e00781ed0036001c16a93068037003c0f680ef14e9003e01a801b002a003c0888117030e10a40a48b8709262daa00dc00f02ee00d4005801b0052024c57b8c27065e00e2014c035002a044408b818702ee03bc0058093092600a4577401b806a03bc0078111002a045c0c38a6b092629ca007c01501de003c00d80eb14ea00d40058093184e203c40c901911fe2d3c81982cd14c9003e00d80350016003c01a80530dde002c049805f015602d401a801501d62be431b8be104fa241419a8811037226da02fd2f50069014e00a80eb1715003e06c800f07fa309c4078819203a23fc63b8b432066013e1668b1e801f0c743a884e30dde0ccc5a49003150648d4482890b10221184411800f0275006e0778035001629cc5c4833300362e1c97d803980362e1c0778a73006a002c4078819203a23fc6b88c8718ee2bdc0558b3f0c6e0cd40dc8104806b001c015c0fb00d5002e07d801b03160054214828b001628ec08b80ef030e27e451784e3087a00ac40e8811006a2b7c1438517146d00ae0d080b8801700ac07782d5001500d618e881111ea24f409783d90ec900ae51b802b01de27e2015c13316922a0c50e890b10460b3405c401b81d600560748015000e00ac00d811d02fa3cfa00dc10700be006c0c0816880570054083800701fa050c00dc199024222c200ac007003600ac00a803501f601ac07d8211146d005607d8e8700be15fc0088127002a013c338867f010e00e411480bf240e06fc10a813c809f0144045402b805603f408e80831e7d00ae07e80070036045c338867f01fa047407d806b1e5e3cfc027822d0055013e07d8277013500ae01e80490349006e00d811d040e03f200dc00701f6006c1c48e870a3640540a1400780a6013c015807100ee3cfc003811701de03ec1b38177054608ac0ca879b0261001e027805300560d946ba8007004e01f434180e705bd01f6029804f005601c479f8077004e0d9400385cd0456046c7a080391aea03ec03e807f006b08b4049803480ff28342f8818a80fb031c1154077800e03ec51b8053009e3cbc003802701f601f408d8117002600ac79f8d7506ce0d9401c85cd01d201dc07e807f0cda25b405582a3046e025412b8a9f201a0adc036808501520aea03fc1850d1101f60418053009e3cbc00380fb1e7e01c46ba8f41039e01f403f900d011a06548dc885e811b36740ec8e7080ff3d046ba8f2f02c6065203ec04f004e014c1b280070b9a03a40d3405381d2013c04580b701d2013c0cc808d028500ae00380e900a9001e0be804f01f6001c01580711e5e3cfc013810705ba1d340748140805703a40838129019209e40a1400785ba001a00ec0710285001e02780e9001a00e40ad84b502fa041c01380a1003a03f40a186851e5e35d41b383ff005608b40018085006a053c0b5809d01b601f44138db5000e370200ec15b009e03a406184b7001a05f409480fb0b623cfc060819f0039013e21492c1117a4dd433281ae809b24cc06e80e11b5901262218697036500e601c81ff009100e601c802d0092084c7e74049807200b46ff81e71c0900b601c804d018e00b200ec6690b7a007402782668073012401c804d818e385a01cc0370071012601c80f7006e381201cc0390092356468985530619012603f803901fe04d402480bb01ae3cbc1f983f1180a01440268052809302ec06b8f2f07e60fac0928d751e7e39bc76f8f431d723fd47838103029e01241498952826b03fc0638fc681ff01fc07f82131f7503fe03f8039017603fc0a281251e7e04d207fc07f007203fc0a2c0510269014e7a18eb91fe63d9c7fa8edf00a6408c0ee40ff87960fdc1fc84b700fe00e41c280bb01fe04d61098fde81ff049c06480fb1e5e154c8988f3f047601043cb8147026a1a5c64190470cfe08541148a0d0426059a03fc039017637dc7068bf30aa60d941b4812100223a1c09491a5026a0fac8e180c90cfe01fa01cc0bb03b237dc5f981c31c0a00e470980d780e2049c1f590bc8073070c7028bf30b2202ec01c80691b863cbc6e581ab180a013404f8db680731a4c39a81c31c0a2fcc2c880bb1e5e372c06b844f0242483402680391b6d035e7978dcb0e6a070c70280fb1aea366c6db8457007203a41228093146902be0578e0103ce382a057c21303fe3f4a04cc1251e7d020e090819880df049c064405da2fa2f845314013818e004c057805d00de021c08e8f410ce2) (ReplayFast.packedGroup 6 0x16e0038608808f001c59e4043800e2d9a019c00714e100b60038af48053001c58c4021800e2b5a00cc0071705004600387bc800303ec003800500222e045388019170a00040a5833f00d62cf457a84e318ee016c40e8ad710220a6401640198f0600cc00440158bda1772008c005003200a402180470126001420d8011021a41d40298af70bbe2392008c00501f6049c5c4875309ca478457b807f16364ddc407901d20324bfc99d8be1251a02ac373860f002201ac010847b207a21841e285d7002a1022008c00f002101fe07d800703ae0c8c1668b3f23c601ac007867b02be01f406381e0808f010c014801901f6011c03a81491712003c035818f1381011e003800504362b640488319017a2704062881511021f741f4823d0cb5010e0198018805300640198a728033001400c934114e900660028017170e035400c8b8b0086011c4078028808703ec00c806b05aa09f200cc0fb000a000419f806b02ba2be200bd34100090026003800517062e14538877f000a001c9a08a2525f6266c5c28a710bca17bc407881909ca0ccc80c88ff0f1e1e343118f3c800b03ec0038017146a006403f8a3101de27e4002818b01c628dc108800701f6020c00b807f146200644898783146a03bc4fc8043001200140c580e3146e4bd492789051212242c40887dd1046124c99d8a2f0226059450e89cf0eba042c2d286190bc60b445004083800e03ec00b807f1462138400c80c70f061d4c51a843b01de27e40218009000a062c0718a370dde4bd492780ab120a204442e8adf21860df4903919b092628bc22182cd128e287403483d90eb901fe07d80070032031c00b8a3501de27e4002818b01c604b45178a37001e087200cc00701f6005c51a80ef13f2001403e818a802f03ec00c8a3b000e03ec51b8a35002e04040cb8a2f143203d450e80ef011e27e45188763056a28340538a28802f001c07d8a37031628d43a788fb0fba020c03a88f3203a17a4043812d010a1824502808900fe03ec51880ef00ea02e414189f90286005c1af86cf0156034c4c38c8680ff001c07d818b146a28dc3a788fb0fba020c03a8087025a28c4042807f0089021e00380fb146e062c51a874f11f61f740418075145e124c035837b00621e140bc859c810b001c07d8127031628d451b874f11fa1f7c47d87dd010601d456f81d30bd2281404488f3203a04b451880ef0172005c2c882cd0196195450e85610c1e1ab41b98172802f049c14180750782050c1bf835d06be05cc00b83f707fe225a041c00701f628d40c585e9054d01fe00380fb031628d43a788f3203a03bc16880b8803303ec51d8019053201fa00cc0fb067e28640c580011462052c00c82db1439006600380fb14520ca418e8751146a03bc4fc80190172138c0ac407f800e03ec51a8a0d0bda0104052807f0c12393c19f826c80ff001c07d8a350ec6065c50c407d812e018c0054037824200da022c007008901de03a88bc80e3025c315406d800e0742030c0070335017e03a916e80b301d49754057800e2972029c0970da1014600381bc809b001c07c404381f6010c1998a3a808703ec4fc404181f6024c4cf403f818e399201dc819104a4ddc98382cd163900de06881ba8023004402340338066049c0ba403380ea0042018c07526e900be07d800720ea09b40528d93181e1d6c03a802f03fe07647238e4900823932017c0fb014a09b401b8d92805b00e44754011818e002a007c33301e1002e00580af0116003c0088fe504263842008c1d90386382a007c05102da3cfa005c00b005e003c0188011006600ec0d580d71e5e3014051802d03b2373c70d809f1b7100b67fd8f47013e3b82008cbff03b2359a007c00b006603ec017801108ee01ac0949167117e3d046ba802d00e2004423b822b001d004670e81d91ff9003e00781d91c36373c6dc87ef02dd003e7fd8f471ce63b840f4816e8017002c1b780e901f600bc23a806b03b61d0c244400b81d203ec017800b001e047c0218edb1e6a00fc03580f30022054201fc02f03b61224008d1e50e7606a404f8fda801f002c00883eb216203a400783f301f600ec01782d50166013402b80591a423ac409284811f9600fc074800f0afe1d2402981231ebe3b6422b82af145500fe017806d01b6396c01f8f311db21d2404f812280b3055c79f405780762ffc04c8df8809b03a400783530099014e03081a2801744c4005811f01d2003c026c749006e0134074811f001e11b4396803b0246114c12e888b11be2ffc2bf802f07d60fc41c38e190166120470e856f0346148c1578ddc809b047c074800f005e00ac23b87431c39002e07480fb005e047c007800b00d611dc3a18fca801703ec08f80e907d6049c690803b024a0e1c059813f002e002c49a80cf04da04da005c11f005e37e400782d501f615fc02c8ed900160b743a481cd0306048c036809f1e6100be0178f0500ea013478481d91b8901360178f0500ea37146478c91006e07fc77d8eff00833cfc028812113a900be0268efb00823c240268efb00a63714003816100c622fc04b8ee90362015c7868cc70ab238b46e480e11e1e193c017405780a63c2407d80071b8a103c3288a3507be037c71681391d25014e02981c31e11014e02680411df5013607d83db1e1a0f7471680a504123be2020c40f024e))) (q (ReplayFast.packedGroup 5 0xb4439240198002124c5b6400980fe016c020803d015200840584007810a4cb2002c0af0012007c0998005000e00640168099014e203c041901d012a02041bd809d00ee017c4578114800f01d400b8af90112028c2718079010200c458e40058012001c0008017003e01d4002800f06f601645c58785168200c44c28b1c800b02bc0008017010a021c00f8081000a243446a88ed15062e2c43786450dce008c166937f0052217c9228aa080470004057833d0c8a21bc00f8081260e2d0441082b50ff62c7401f802280530004322886f002e0214166937f163a2a8492680790bbe02ac0ef8407240e00da003c001003e002403a8019000e02644078819203a23fc81991bd0052010c05f8081059a31dc0234009815e000400f81330172084410e808100a60164021800900aa023c83a4059815e04cc02c4053815e04cc0298059802e2dac06a805480a7006401680890169007e00f8323003a013e00080c700a617e41918211043a00ac03982f9070a072a00ec0af012e01bc0098193004a02f405f801c804b0004108802a803f000419180750292021c00f802b09c601c403980690106028c57d804f01420ad440a8b4311021f74056819303be1b4c3618025053a01640558078815b000404180850bbe18041f4924d06a62a8c0aa839526fd013e0008083010a013c58f8c77264a0b5c41085df147a2a8a034c001012e018c03a8149005601c403984e3010e1d4c05986ef25ea2a0c40780ab011224143ae806906fa01642bd80fc80d302bc19180ad0876110c903885d2466251c034819307a20f5422e8fbc815b02bc0b281b315ce02ec056407189260002027c04f1685007e04380750292003c1bd80bf00622db4041801f163e021403887d4817f02bc02a409d82c241d403a819d06f602744c74031815e0dec0bc8030815f1cb400040a5863202ba035c04100d61fe440884fb014a1b2200ac015004100060778000807b016c00a803c81532b6c00c85ed007b021401e40218152008201fc0ab00d500f601f8e7680771d6c3ac8010807300f4244802a800b00ec0024007800e00e205ec00702e102ee00391de80cb001c03240b9845a001205bc0fb13b502d64b28004816703ec0db40b1944a0012057c0c5000901e603c80048047049c01140a9800e03b2053c77f000900d601a8004810303ec04040a5925a0012051c265000902869bb8004813f049c85e409d81f60a8a04dca890009026697d8004812b35c4002409391d60012048cc730009023e00380fb17c9023600391c2811702c40024089816a0012043c0930009021620d80048107001c5c2407f81f60292035c0e50009) (q (ReplayFast.packedGroup 4 0x2c53280a1062a203c40a9019108601743c682eb252629849bf8a5b00c216646a08e63232e3e4a009c07504220002005c0bf015e0484037804910e5000e00080ef00060524005873100263cf447e87df0131004e0028a748017000c0a480ef0016004c00a81c71f3500560578005008a297c0878056802706a47cd886f00a1002e05780050002002c24980ef14d604840378d4d00760052001c005000202bc005849301de29ac090806f0076004c6a68003002b050c7f183530e6a3c0c7f7846f08e2027c1e28d4f010e2002001c005000202bc005849301de29ac00480131c1200e4781808d009601347de81a9038a1adc001401380020014007c6ef14ed002e0158c410013002405f80248013000400280ef043a29aa002c0050012003c02080b900fe002c0868013011e0054732400f801602bc008800f0082006400f8905102204bc188808f0039007e0008a8317c200ac37880271599006600083190126203c40a90190fba2a0c5f082b100561bc40138046801f00040418add00f61b22004c00500ea00240a4807f0032003400780b70106001c56e4019800a002403f8075029200ac00f8019089e000405b813301062b7436480850bda0294980881500d622043ee808b07d2493435b401f800202bc01586ef25ea02ac04d803500da) (ReplayFast.packedGroup 3 0x3bc00080050066021c042800314ea0c7404885c10b2206441a9801a8007021c0018097021a0524031804f005d000e00280010006001c03a80090de21bbc015802714cd00260028a76800f000c003802b24360022003c001000a003c001c003000a00cc00b8a75018e01f2001c0050066021405780050016003400180070026004453a80651fd5001e0068005010e00cc530807f000d004e0578009001a01541918193006202bc34b86e100ce15440a1400b815e00140008a77006600ac2708087010a005c53a80970eb2004c0378493000629ac39281b5059a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37028 : (runProg 6 (evenMask 217) (s37028,get4 s37028 0) p37028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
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
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h32 h38 h44 h64 h76 h80 h92 h96 h102 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37028 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R Z7845 u64 64),(R u1 Z3 1)⟩,⟨Z1132,(R (R Z4788 u32 32) u96 96),Z1132,Z1132⟩,⟨(R u103 Z2023 103),(R (R Z6027 u64 64) u68 68),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2778,(R (R Z6855 u64 64) u68 68),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z221 65),Z3675,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z5317,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2232,(R Z6256 u75 75),Z2232,Z2232⟩,⟨Z2885,(R (R Z7041 u24 24) u74 74),Z2885,Z2885⟩⟩,⟨⟨Z406,Z3880,Z406,Z406⟩,⟨(R u93 Z1492 93),Z5570,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2471 80),(R (R Z6490 u24 24) u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3021,(R Z7371 u75 75),Z3021,Z3021⟩⟩,⟨⟨Z932,(R (R Z4516 u32 32) u96 96),Z932,Z932⟩,⟨Z1799,(R (R Z5747 u32 32) u96 96),Z1799,Z1799⟩,⟨(R u113 Z2605 113),Z6694,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3209,(R Z7650 u24 24),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3464,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1161,Z4831,Z1161,Z1161⟩,⟨Z2049,Z6082,Z2049,Z2049⟩,⟨Z2809,Z6899,Z2809,Z2809⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3759,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u92 Z1344 92),(R (R Z5371 u32 32) u96 96),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u44 Z2259 44),Z6370,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2946,Z7101,Z2946,Z2946⟩⟩,⟨⟨(R Z536 u12 12),Z4028,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1533 93),Z5611,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R Z6566 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3046,(R Z7504 u24 24),Z3046,Z3046⟩⟩,⟨⟨Z984,(R (R Z4542 u32 32) u96 96),Z984,Z984⟩,⟨Z1830,Z5780,Z1830,Z1830⟩,⟨Z2651,(R (R Z6730 u64 64) u68 68),Z2651,Z2651⟩,⟨Z3260,(R Z7674 u24 24),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3527,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1190,Z4864,Z1190,Z1190⟩,⟨(R u109 Z2110 109),Z6146,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2831,Z6966,Z2831,Z2831⟩⟩,⟨⟨Z329,Z3818,Z329,Z329⟩,⟨(R u92 Z1391 92),Z5415,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2320 109),Z6410,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2975,(R (R (R Z7176 u24 24) u74 74) u75 75),Z2975,Z2975⟩⟩,⟨⟨(R u80 Z760 80),Z4252,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1604 u96 96),(R (R Z5661 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2526 49),Z6606,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u92 Z3085 92),(R Z7545 u64 64),(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨(R u92 Z1026 92),Z4578,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R (R Z1869 u68 68) u108 108),Z5872,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2674,(R (R Z6771 u68 68) u75 75),Z2674,Z2674⟩,⟨(R Z3314 u96 96),(R Z7758 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1240,(R (R Z5211 u32 32) u96 96),Z1240,Z1240⟩,⟨(R Z2183 u108 108),(R Z6200 u74 74),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2869,(R Z7008 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z366,Z3854,Z366,Z366⟩,⟨(R u29 Z1468 29),Z5500,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2394 45),(R Z6454 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z2996,(R (R Z7282 u64 64) u74 74),Z2996,Z2996⟩⟩,⟨⟨Z894,Z4350,Z894,Z894⟩,⟨Z1754,(R (R Z5716 u32 32) u96 96),Z1754,Z1754⟩,⟨(R u113 Z2558 113),Z6664,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3158,Z7606,Z3158,Z3158⟩⟩,⟨⟨(R u93 Z1088 93),Z4680,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u38 Z1943 38),(R Z5990 u68 68),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2736,(R (R Z6820 u24 24) u68 68),Z2736,Z2736⟩,⟨Z3341,Z7805,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3427,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1137,Z4794,Z1137,Z1137⟩,⟨(R u103 Z2027 103),(R Z6036 u74 74),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2784 u102 102),(R Z6861 u68 68),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z247,Z3710,Z247,Z247⟩,⟨Z1304,Z5342,Z1304,Z1304⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z6276 u75 75),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z2889,(R Z7059 u75 75),Z2889,Z2889⟩⟩,⟨⟨(R u14 Z466 14),Z3884,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1496 93),Z5578,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2482 u108 108),Z6538,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3030,(R (R Z7387 u64 64) u75 75),Z3030,Z3030⟩⟩,⟨⟨Z941,(R (R Z4528 u32 32) u96 96),Z941,Z941⟩,⟨Z1815,(R (R Z5751 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u113 Z2615 113),(R Z6708 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R Z3232 u64 64),(R Z7655 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1169 u24 24),(R (R Z4838 u32 32) u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2062 103),Z6092,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2816 103),(R (R Z6916 u64 64) u74 74),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3763,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1360,Z5377,Z1360,Z1360⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6382,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z2956,(R Z7112 u24 24),Z2956,Z2956⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4039,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z5634,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),Z6572,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3050,(R Z7509 u24 24),Z3050,Z3050⟩⟩,⟨⟨Z989,(R (R Z4548 u32 32) u96 96),Z989,Z989⟩,⟨Z1834,Z5788,Z1834,Z1834⟩,⟨Z2659,(R Z6740 u68 68),Z2659,Z2659⟩,⟨Z3292,(R (R Z7681 u24 24) u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3538,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1196,Z4886,Z1196,Z1196⟩,⟨(R u109 Z2122 109),Z6154,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2840,(R Z6973 u24 24),Z2840,Z2840⟩⟩,⟨⟨(R u103 Z335 103),Z3824,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1404,Z5437,Z1404,Z1404⟩,⟨(R u109 Z2324 109),Z6420,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2983,(R (R Z7215 u24 24) u74 74),Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4275,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5669,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),Z6616,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u92 Z3093 92),Z7559,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R Z1038 u68 68),Z4587,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u45 (R u38 Z1880 38) 45),(R Z5960 u68 68),(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨Z2678,(R Z6798 u68 68),Z2678,Z2678⟩,⟨Z3318,(R Z7767 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z151,Z3632,Z151,Z151⟩,⟨(R Z1249 u96 96),(R (R Z5258 u32 32) u96 96),(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨(R Z2187 u74 74),(R Z6214 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2873,Z7013,Z2873,Z2873⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3860,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1473 29),Z5514,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6462 u24 24),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3000,(R (R Z7319 u64 64) u75 75),Z3000,Z3000⟩⟩,⟨⟨Z904,(R (R Z4379 u32 32) u96 96),Z904,Z904⟩,⟨(R Z1761 u102 102),(R (R Z5735 u32 32) u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2577 49),(R Z6672 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7620,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z1114,Z4692,Z1114,Z1114⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z5998 u68 68),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u38 Z2748 38),(R (R Z6825 u24 24) u68 68),(R u38 Z2748 38),(R u38 Z2748 38)⟩,⟨Z3355,Z7810,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1142,Z4809,Z1142,Z1142⟩,⟨(R u38 Z2041 38),(R Z6056 u24 24),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2789,(R (R Z6873 u64 64) u68 68),Z2789,Z2789⟩⟩,⟨⟨(R u14 Z261 14),Z3732,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1324,Z5350,Z1324,Z1324⟩,⟨(R u44 Z2244 44),(R (R Z6292 u64 64) u75 75),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2893,(R Z7066 u75 75),Z2893,Z2893⟩⟩,⟨⟨Z524,Z3982,Z524,Z524⟩,⟨Z1500,(R (R Z5598 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u49 Z2494 49),Z6550,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3035,(R (R Z7397 u64 64) u75 75),Z3035,Z3035⟩⟩,⟨⟨Z959,(R (R Z4532 u32 32) u96 96),Z959,Z959⟩,⟨Z1822,Z5770,Z1822,Z1822⟩,⟨Z2628,(R Z6718 u68 68),Z2628,Z2628⟩,⟨Z3237,(R (R Z7659 u24 24) u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1173 u24 24),(R (R Z4853 u32 32) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2066 103),Z6114,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2820,(R Z6947 u24 24),Z2820,Z2820⟩⟩,⟨⟨Z305,Z3773,Z305,Z305⟩,⟨(R Z1381 u28 28),Z5381,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6392,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z2962,(R Z7136 u64 64),Z2962,Z2962⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R Z4210 u32 32) u96 96),(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u29 Z1568 29),Z5644,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),Z6584,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u44 Z3055 44),(R Z7530 u64 64),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z1005,Z4562,Z1005,Z1005⟩,⟨(R u44 Z1838 44),Z5847,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2665,(R (R Z6751 u68 68) u74 74),Z2665,Z2665⟩,⟨Z3298,(R (R Z7687 u24 24) u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3569,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1200,Z4895,Z1200,Z1200⟩,⟨Z2146,Z6164,Z2146,Z2146⟩,⟨Z2852,(R Z6979 u24 24),Z2852,Z2852⟩⟩,⟨⟨(R u103 Z344 103),Z3830,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R (R Z5457 u32 32) u96 96),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u109 Z2356 109),Z6432,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z2988,(R (R Z7230 u24 24) u74 74),Z2988,Z2988⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4298,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5699,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),Z6624,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7569 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u29 Z1056 29),Z4652,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u38 Z1927 38),(R (R Z5968 u68 68) u75 75),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2705,(R (R Z6806 u24 24) u68 68),Z2705,Z2705⟩,⟨Z3323,Z7774,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3641,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1253 u96 96),(R (R Z5264 u32 32) u96 96),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R u44 Z2196 44),(R Z6222 u74 74),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z2877,Z7024,Z2877,Z2877⟩⟩,⟨⟨(R u80 Z387 80),Z3868,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u93 Z1484 93),(R (R Z5536 u32 32) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),(R Z6474 u24 24),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3006,(R (R Z7333 u24 24) u75 75),Z3006,Z3006⟩⟩,⟨⟨Z920,Z4442,Z920,Z920⟩,⟨(R Z1786 u39 39),(R (R Z5739 u32 32) u96 96),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2587 49),Z6682,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3198,(R Z7631 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R Z1119 u24 24),Z4708,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2009 103),(R Z6010 u68 68),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u38 Z2754 38),(R Z6839 u68 68),(R u38 Z2754 38),(R u38 Z2754 38)⟩,⟨Z3384,(R Z7816 u64 64),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1146,(R (R Z4815 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u38 Z2045 38),Z6070,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2796,(R (R Z6880 u64 64) u68 68),Z2796,Z2796⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z3739,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨(R Z1330 u28 28),(R (R Z5366 u32 32) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u44 Z2250 44),(R Z6356 u24 24),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u113 Z2927 113),Z7087,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z531,Z4011,Z531,Z531⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5604 u32 32) u96 96),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2505 49),Z6558,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3042,Z7498,Z3042,Z3042⟩⟩,⟨⟨Z969,(R (R Z4536 u32 32) u96 96),Z969,Z969⟩,⟨(R u44 Z1826 44),Z5774,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2646,(R Z6725 u68 68),Z2646,Z2646⟩,⟨Z3246,(R Z7664 u24 24),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1181,(R (R Z4857 u32 32) u96 96),Z1181,Z1181⟩,⟨(R Z2082 u102 102),(R Z6124 u24 24),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u103 Z2827 103),(R Z6958 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z317,Z3799,Z317,Z317⟩,⟨(R Z1385 u28 28),Z5405,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2316 109),(R Z6399 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2969,Z7158,Z2969,Z2969⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4229,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1592 93),(R (R Z5657 u32 32) u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,Z6596,Z2522,Z2522⟩,⟨Z3079,Z7541,Z3079,Z3079⟩⟩,⟨⟨Z1019,Z4568,Z1019,Z1019⟩,⟨Z1856,Z5863,Z1856,Z1856⟩,⟨Z2670,(R (R (R Z6763 u64 64) u68 68) u74 74),Z2670,Z2670⟩,⟨Z3307,Z7742,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3578,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1233,Z4901,Z1233,Z1233⟩,⟨Z2156,(R Z6184 u74 74),Z2156,Z2156⟩,⟨(R (R Z2865 u24 24) u64 64),Z6996,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z353,Z3847,Z353,Z353⟩,⟨(R u92 Z1454 92),(R (R Z5461 u32 32) u96 96),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨Z2382,Z6440,Z2382,Z2382⟩,⟨Z2992,(R (R Z7256 u64 64) u74 74),Z2992,Z2992⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4326 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u38 Z1730 38),(R (R Z5712 u32 32) u96 96),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2554 113),Z6656,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7575 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u93 Z1076 93),Z4663,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 Z1934 38),(R Z5980 u68 68),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2719 113),(R Z6813 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3328,(R Z7790 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3649,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u29 Z1261 29),Z5272,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2203,(R Z6242 u75 75),Z2203,Z2203⟩,⟨Z2881,Z7031,Z2881,Z2881⟩⟩,⟨⟨(R u80 Z394 80),Z3876,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1488 93),(R (R Z5540 u32 32) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2435,(R Z6482 u24 24),Z2435,Z2435⟩,⟨Z3015,(R (R (R Z7342 u24 24) u64 64) u75 75),Z3015,Z3015⟩⟩,⟨⟨Z927,Z4507,Z927,Z927⟩,⟨(R Z1791 u39 39),(R (R Z5743 u32 32) u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2591 49),(R Z6687 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3205,(R Z7646 u24 24),Z3205,Z3205⟩⟩,⟨⟨Z1124,(R (R Z4773 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u103 Z2016 103),(R Z6020 u68 68),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2769,(R (R Z6847 u64 64) u68 68),Z2769,Z2769⟩,⟨Z3393,(R Z7839 u64 64),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,Z7846,(R u1 Z5 1)⟩,⟨Z1133,Z4789,Z1133,Z1133⟩,⟨(R u103 Z2024 103),(R (R Z6028 u64 64) u68 68),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2781 u102 102),(R Z6857 u68 68),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3677,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),Z5324,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2236 u108 108),(R Z6270 u75 75),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2886,(R Z7055 u75 75),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z408 1),Z3881,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1493 93),Z5572,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2476 80),(R (R Z6492 u24 24) u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3023,(R Z7375 u75 75),Z3023,Z3023⟩⟩,⟨⟨Z933,(R (R Z4525 u32 32) u96 96),Z933,Z933⟩,⟨Z1800,(R (R Z5748 u32 32) u96 96),Z1800,Z1800⟩,⟨(R u113 Z2612 113),Z6696,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3211,(R (R Z7651 u24 24) u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1164,Z4835,Z1164,Z1164⟩,⟨Z2050,Z6084,Z2050,Z2050⟩,⟨(R Z2810 u39 39),(R Z6900 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z296 u102 102),Z3760,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u92 Z1346 92),(R (R Z5372 u32 32) u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6372,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z2949,(R Z7106 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R Z537 u12 12),Z4030,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1535 93),Z5612,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),(R Z6567 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3047,(R Z7506 u24 24),Z3047,Z3047⟩⟩,⟨⟨Z985,(R (R Z4543 u32 32) u96 96),Z985,Z985⟩,⟨Z1831,Z5781,Z1831,Z1831⟩,⟨Z2652,(R Z6734 u68 68),Z2652,Z2652⟩,⟨Z3261,(R (R Z7677 u24 24) u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3531,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1192,Z4865,Z1192,Z1192⟩,⟨(R u109 Z2115 109),Z6148,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2832 103),Z6968,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z330 103),Z3820,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u92 Z1393 92),Z5417,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2321 109),Z6412,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2978,(R (R Z7203 u24 24) u74 74),Z2978,Z2978⟩⟩,⟨⟨(R Z776 u75 75),Z4254,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5662 u32 32) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),Z6608,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u92 Z3087 92),Z7552,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z1028,Z4579,Z1028,Z1028⟩,⟨(R (R Z1870 u68 68) u108 108),Z5935,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2675,(R (R Z6774 u68 68) u75 75),Z2675,Z2675⟩,⟨(R Z3315 u96 96),Z7760,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3596,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1243,(R (R Z5224 u32 32) u96 96),Z1243,Z1243⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6204 u74 74),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2870,Z7010,Z2870,Z2870⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3855,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1469 29),Z5503,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2395 45),(R Z6456 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z2997,(R Z7285 u74 74),Z2997,Z2997⟩⟩,⟨⟨Z895,Z4352,Z895,Z895⟩,⟨Z1758,(R (R Z5732 u32 32) u96 96),Z1758,Z1758⟩,⟨Z2574,Z6666,Z2574,Z2574⟩,⟨Z3176,Z7607,Z3176,Z3176⟩⟩,⟨⟨Z1091,Z4682,Z1091,Z1091⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z5992 u68 68),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u38 Z2737 38),(R (R Z6821 u24 24) u68 68),(R u38 Z2737 38),(R u38 Z2737 38)⟩,⟨Z3351,Z7806,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3428,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1138,Z4796,Z1138,Z1138⟩,⟨(R u103 Z2028 103),Z6046,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2785 u102 102),(R (R Z6862 u64 64) u68 68),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u14 Z249 14),Z3725,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1307,Z5345,Z1307,Z1307⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z6282 u75 75),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z2890,(R Z7060 u75 75),Z2890,Z2890⟩⟩,⟨⟨(R u14 Z476 14),Z3885,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1497 93),Z5579,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),Z6540,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3031,(R Z7390 u75 75),Z3031,Z3031⟩⟩,⟨⟨Z953,(R (R Z4529 u32 32) u96 96),Z953,Z953⟩,⟨Z1818,(R (R Z5752 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u113 Z2616 113),(R Z6711 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R Z3233 u64 64),(R Z7656 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3493,Z35,Z35⟩,⟨(R Z1170 u24 24),Z4842,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2063 103),Z6094,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2817,(R (R Z6920 u24 24) u75 75),Z2817,Z2817⟩⟩,⟨⟨Z300,Z3765,Z300,Z300⟩,⟨Z1374,Z5378,Z1374,Z1374⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6384,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z2958,(R Z7113 u24 24),Z2958,Z2958⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4040,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1565 29),Z5635,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),Z6578,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3051,(R Z7510 u24 24),Z3051,Z3051⟩⟩,⟨⟨Z992,(R (R Z4550 u32 32) u96 96),Z992,Z992⟩,⟨(R u44 Z1835 44),Z5840,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2660,(R Z6742 u68 68),Z2660,Z2660⟩,⟨Z3293,(R Z7683 u24 24),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3540,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1197,Z4887,Z1197,Z1197⟩,⟨(R u109 Z2128 109),Z6156,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2841,(R Z6974 u24 24),Z2841,Z2841⟩⟩,⟨⟨(R u103 Z336 103),Z3826,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1412 u75 75),Z5442,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2325 109),Z6426,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2984,(R Z7221 u74 74),Z2984,Z2984⟩⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),Z4276,(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5670,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),Z6620,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u92 Z3096 92),(R Z7560 u64 64),(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨Z1042,Z4588,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5962 u68 68) u74 74),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2679,(R Z6801 u68 68),Z2679,Z2679⟩,⟨Z3319,(R Z7768 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z153,Z3633,Z153,Z153⟩,⟨Z1250,(R (R Z5261 u32 32) u96 96),Z1250,Z1250⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z6216 u74 74),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2874,Z7014,Z2874,Z2874⟩⟩,⟨⟨(R u80 Z381 80),Z3861,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1474 29),(R (R Z5521 u32 32) u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2411 109),(R Z6464 u24 24),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3003,(R Z7323 u75 75),Z3003,Z3003⟩⟩,⟨⟨Z906,Z4404,Z906,Z906⟩,⟨Z1762,(R (R Z5736 u32 32) u96 96),Z1762,Z1762⟩,⟨(R u49 Z2578 49),Z6674,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3195,(R Z7622 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R Z1116 u24 24),Z4694,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2004 103),(R Z6000 u68 68),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2749,(R (R Z6826 u24 24) u68 68),Z2749,Z2749⟩,⟨Z3357,(R Z7811 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1143,Z4810,Z1143,Z1143⟩,⟨(R u38 Z2042 38),Z6062,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2791,(R Z6875 u68 68),Z2791,Z2791⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z3733,(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,⟨Z1327,(R (R Z5352 u32 32) u96 96),Z1327,Z1327⟩,⟨(R u44 Z2245 44),Z6350,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u49 Z2895 49),(R (R Z7067 u64 64) u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z525,(R (R Z4005 u32 32) u96 96),Z525,Z525⟩,⟨(R u29 Z1505 29),(R (R Z5601 u32 32) u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2496 49),Z6552,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3037,(R Z7489 u24 24),Z3037,Z3037⟩⟩,⟨⟨Z960,(R (R Z4533 u32 32) u96 96),Z960,Z960⟩,⟨(R u44 Z1823 44),Z5771,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2633,(R (R Z6719 u24 24) u68 68),Z2633,Z2633⟩,⟨Z3242,(R Z7661 u24 24),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1175,(R (R Z4854 u32 32) u96 96),Z1175,Z1175⟩,⟨Z2073,Z6118,Z2073,Z2073⟩,⟨(R u103 Z2821 103),Z6951,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z306,Z3774,Z306,Z306⟩,⟨(R Z1382 u28 28),Z5399,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2313 109),Z6394,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2964,Z7146,Z2964,Z2964⟩⟩,⟨⟨Z724,(R (R Z4211 u32 32) u96 96),Z724,Z724⟩,⟨(R u29 Z1569 29),Z5645,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2518 113),Z6586,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u44 Z3060 44),Z7531,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4563,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1845,Z5848,Z1845,Z1845⟩,⟨Z2666,(R (R (R Z6752 u24 24) u68 68) u74 74),Z2666,Z2666⟩,⟨Z3301,Z7733,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1228,Z4897,Z1228,Z1228⟩,⟨(R u44 Z2150 44),(R (R Z6170 u74 74) u75 75),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2861 u64 64),(R Z6980 u24 24),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u103 Z345 103),Z3831,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u92 Z1448 92),(R (R Z5458 u32 32) u96 96),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u109 Z2358 109),Z6434,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2989,(R (R Z7234 u24 24) u74 74),Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4299,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,Z5701,Z1712,Z1712⟩,⟨(R u113 Z2551 113),(R Z6627 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7570 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u29 Z1057 29),Z4656,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u38 Z1928 38),(R Z5974 u68 68),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2708 113),(R Z6809 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3325,(R Z7775 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z164,Z3642,Z164,Z164⟩,⟨Z1254,(R (R Z5265 u32 32) u96 96),Z1254,Z1254⟩,⟨(R u44 Z2197 44),(R Z6226 u74 74),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2878,(R Z7026 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u80 Z388 80),Z3873,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1485 93),(R (R Z5537 u32 32) u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6476 u24 24),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3008,(R (R Z7334 u24 24) u75 75),Z3008,Z3008⟩⟩,⟨⟨Z921,Z4452,Z921,Z921⟩,⟨(R Z1787 u39 39),(R (R Z5740 u32 32) u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2588 49),Z6683,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3199,(R Z7632 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z1120,Z4715,Z1120,Z1120⟩,⟨(R u103 Z2010 103),(R Z6012 u68 68),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2756,(R Z6840 u68 68),Z2756,Z2756⟩,⟨Z3385,Z7833,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1147,Z4821,Z1147,Z1147⟩,⟨(R u38 Z2046 38),Z6072,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2802,(R (R Z6882 u64 64) u68 68),Z2802,Z2802⟩⟩,⟨⟨Z276,Z3741,Z276,Z276⟩,⟨(R Z1333 u28 28),(R (R Z5367 u32 32) u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u44 Z2253 44),Z6362,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u113 Z2933 113),Z7089,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z533 u12 12),Z4012,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1509 29),(R (R Z5605 u32 32) u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),Z6560,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3043,(R Z7500 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z970,(R (R Z4537 u32 32) u96 96),Z970,Z970⟩,⟨(R u44 Z1827 44),Z5776,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2647,(R Z6726 u68 68),Z2647,Z2647⟩,⟨Z3255,(R Z7665 u24 24),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,(R (R Z4858 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2083,Z6130,Z2083,Z2083⟩,⟨Z2828,(R Z6959 u24 24),Z2828,Z2828⟩⟩,⟨⟨Z321,Z3800,Z321,Z321⟩,⟨Z1386,Z5408,Z1386,Z1386⟩,⟨(R u109 Z2317 109),(R Z6400 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2970,(R Z7162 u64 64),Z2970,Z2970⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4232,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5658 u32 32) u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),(R Z6598 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3080,Z7542,Z3080,Z3080⟩⟩,⟨⟨(R u92 Z1020 92),Z4572,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R Z1865 u108 108),Z5866,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2671,(R (R Z6766 u68 68) u75 75),Z2671,Z2671⟩,⟨Z3311,Z7743,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1234,(R (R Z5197 u32 32) u96 96),Z1234,Z1234⟩,⟨(R Z2161 u46 46),(R (R Z6186 u24 24) u74 74),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7000 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z354,Z3848,Z354,Z354⟩,⟨(R u92 (R u76 Z1455 76) 92),(R (R Z5462 u32 32) u96 96),(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R u45 Z2383 45),Z6444,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z2993,(R (R Z7264 u64 64) u74 74),Z2993,Z2993⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4331,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R (R Z5713 u32 32) u96 96),Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z6658,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7576 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u93 Z1077 93),Z4671,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 Z1936 38),(R (R Z5982 u24 24) u68 68),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2720 113),(R Z6815 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3333,(R Z7795 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z194,Z3651,Z194,Z194⟩,⟨(R u29 Z1267 29),Z5275,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2205,(R Z6244 u75 75),Z2205,Z2205⟩,⟨Z2882,(R Z7035 u64 64),Z2882,Z2882⟩⟩,⟨⟨Z395,Z3877,Z395,Z395⟩,⟨(R u93 Z1489 93),(R (R Z5541 u32 32) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2440 44),(R Z6484 u24 24),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3017,(R (R Z7361 u64 64) u75 75),Z3017,Z3017⟩⟩,⟨⟨Z928,(R (R Z4513 u32 32) u96 96),Z928,Z928⟩,⟨(R u103 Z1796 103),(R (R Z5744 u32 32) u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2602 113),(R Z6688 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3206,(R Z7647 u24 24),Z3206,Z3206⟩⟩,⟨⟨Z1127,Z4774,Z1127,Z1127⟩,⟨(R u103 Z2019 103),(R Z6022 u68 68),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2771,(R Z6848 u68 68),Z2771,Z2771⟩,⟨Z3395,(R Z7841 u64 64),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3422,(R Z7848 u64 64),(R u1 Z6 1)⟩,⟨Z1134,Z4792,Z1134,Z1134⟩,⟨(R u103 Z2025 103),Z6030,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2782,(R Z6858 u68 68),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z232 65),Z3679,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),Z5330,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z6272 u75 75),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z2887,(R (R Z7056 u24 24) u75 75),Z2887,Z2887⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z3882,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1494 93),Z5575,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2477 80),Z6534,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3026,(R (R Z7376 u64 64) u75 75),Z3026,Z3026⟩⟩,⟨⟨Z934,(R (R Z4526 u32 32) u96 96),Z934,Z934⟩,⟨(R u103 Z1808 103),(R (R Z5749 u32 32) u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2613 113),(R Z6700 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3228,(R Z7652 u24 24),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1165,Z4836,Z1165,Z1165⟩,⟨(R Z2055 u39 39),Z6086,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2813 u39 39),(R (R Z6905 u24 24) u74 74),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3761,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u92 Z1348 92),Z5375,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6378,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z2950,(R Z7108 u24 24),Z2950,Z2950⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4032,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5616,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2511 113),(R Z6568 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3048,(R Z7507 u24 24),Z3048,Z3048⟩⟩,⟨⟨Z986,(R (R Z4546 u32 32) u96 96),Z986,Z986⟩,⟨(R u44 Z1832 44),Z5784,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2653,(R Z6735 u68 68),Z2653,Z2653⟩,⟨Z3263,(R Z7678 u24 24),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3533,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1193,Z4866,Z1193,Z1193⟩,⟨(R u109 Z2116 109),Z6150,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2833 103),(R Z6970 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z332,Z3821,Z332,Z332⟩,⟨(R u92 Z1395 92),(R (R Z5420 u32 32) u96 96),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2322 109),Z6416,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2979,(R Z7207 u74 74),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4270 u32 32) u96 96),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5666,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z6610,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3089,Z7554,Z3089,Z3089⟩⟩,⟨⟨(R u92 Z1030 92),Z4580,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1871,(R Z5954 u68 68),Z1871,Z1871⟩,⟨Z2676,(R (R (R Z6778 u64 64) u68 68) u75 75),Z2676,Z2676⟩,⟨(R Z3316 u96 96),Z7761,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨Z147,Z3613,Z147,Z147⟩,⟨Z1246,(R (R Z5236 u32 32) u96 96),Z1246,Z1246⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z6210 u74 74),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2871,Z7011,Z2871,Z2871⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3857,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1470 29),Z5507,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2398 45),(R Z6458 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z2998,(R (R Z7308 u24 24) u75 75),Z2998,Z2998⟩⟩,⟨⟨Z900,Z4363,Z900,Z900⟩,⟨(R Z1759 u102 102),(R (R Z5733 u32 32) u96 96),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2575,Z6668,Z2575,Z2575⟩,⟨(R Z3180 u64 64),(R Z7611 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1095,Z4687,Z1095,Z1095⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z5994 u68 68),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u38 Z2742 38),(R (R Z6823 u24 24) u68 68),(R u38 Z2742 38),(R u38 Z2742 38)⟩,⟨Z3352,(R Z7807 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3430,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1139,(R (R Z4802 u32 32) u96 96),Z1139,Z1139⟩,⟨(R u103 Z2029 103),Z6050,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2786 u102 102),(R Z6869 u68 68),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u14 Z255 14),Z3726,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1315,Z5347,Z1315,Z1315⟩,⟨(R Z2241 u75 75),(R Z6286 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2891,(R Z7062 u75 75),Z2891,Z2891⟩⟩,⟨⟨(R u14 Z478 14),Z3886,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1498 93),Z5584,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2492 49),Z6546,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3032,(R (R Z7391 u64 64) u75 75),Z3032,Z3032⟩⟩,⟨⟨Z954,(R (R Z4530 u32 32) u96 96),Z954,Z954⟩,⟨(R u44 Z1820 44),Z5768,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2617 113),(R Z6712 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R Z3234 u64 64),(R Z7657 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1171 u24 24),(R (R Z4849 u32 32) u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2064 103),(R Z6098 u64 64),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2818,(R (R Z6931 u64 64) u75 75),Z2818,Z2818⟩⟩,⟨⟨Z302,Z3767,Z302,Z302⟩,⟨Z1376,Z5379,Z1376,Z1376⟩,⟨(R u45 Z2303 45),Z6386,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2959,(R Z7116 u24 24),Z2959,Z2959⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4043,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1566 29),Z5636,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),Z6580,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3052,(R (R Z7511 u24 24) u64 64),Z3052,Z3052⟩⟩,⟨⟨Z993,(R (R Z4551 u32 32) u96 96),Z993,Z993⟩,⟨(R u44 Z1836 44),Z5844,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2661,(R Z6746 u68 68),Z2661,Z2661⟩,⟨Z3295,(R (R Z7684 u24 24) u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3542,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1198,Z4890,Z1198,Z1198⟩,⟨Z2133,Z6158,Z2133,Z2133⟩,⟨Z2843,(R Z6976 u24 24),Z2843,Z2843⟩⟩,⟨⟨(R u103 Z341 103),Z3827,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R (R Z5443 u32 32) u96 96),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u109 Z2326 109),Z6428,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2985,(R (R Z7226 u64 64) u74 74),Z2985,Z2985⟩⟩,⟨⟨Z830,Z4288,Z830,Z830⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5687,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z6622,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3099 u108 108),(R Z7566 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u29 Z1044 29),Z4649,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5964 u68 68) u74 74),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2680,(R Z6803 u68 68),Z2680,Z2680⟩,⟨Z3320,Z7770,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z160,Z3637,Z160,Z160⟩,⟨(R Z1251 u96 96),(R (R Z5262 u32 32) u96 96),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨Z2189,(R Z6218 u74 74),Z2189,Z2189⟩,⟨Z2875,(R Z7015 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z382,Z3864,Z382,Z382⟩,⟨(R u29 Z1477 29),(R (R Z5532 u32 32) u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6470 u24 24),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3004,(R Z7324 u75 75),Z3004,Z3004⟩⟩,⟨⟨Z907,(R (R Z4426 u32 32) u96 96),Z907,Z907⟩,⟨(R Z1763 u102 102),(R (R Z5737 u32 32) u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2579 49),Z6676,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3196,Z7625,Z3196,Z3196⟩⟩,⟨⟨(R Z1117 u24 24),Z4696,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2007 103),(R Z6006 u68 68),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u38 Z2750 38),(R (R Z6827 u24 24) u68 68),(R u38 Z2750 38),(R u38 Z2750 38)⟩,⟨Z3359,(R Z7814 u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1144,Z4811,Z1144,Z1144⟩,⟨(R u38 Z2043 38),Z6064,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2792,(R Z6876 u68 68),Z2792,Z2792⟩⟩,⟨⟨(R u38 Z263 38),Z3735,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1328 u28 28),Z5356,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u44 Z2247 44),Z6352,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2916,Z7082,Z2916,Z2916⟩⟩,⟨⟨Z528,(R (R Z4006 u32 32) u96 96),Z528,Z528⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5602 u32 32) u96 96),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2497 49),Z6554,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3038,Z7493,Z3038,Z3038⟩⟩,⟨⟨Z962,(R (R Z4534 u32 32) u96 96),Z962,Z962⟩,⟨Z1824,Z5772,Z1824,Z1824⟩,⟨Z2639,(R Z6722 u68 68),Z2639,Z2639⟩,⟨Z3243,(R Z7662 u24 24),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1179,(R (R Z4855 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2074,Z6120,Z2074,Z2074⟩,⟨Z2822,Z6953,Z2822,Z2822⟩⟩,⟨⟨Z308,Z3793,Z308,Z308⟩,⟨(R Z1383 u28 28),Z5400,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2314 109),Z6396,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2965,Z7150,Z2965,Z2965⟩⟩,⟨⟨Z741,Z4216,Z741,Z741⟩,⟨(R u93 Z1590 93),(R (R Z5653 u32 32) u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),Z6588,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u44 Z3066 44),(R Z7538 u64 64),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z1016,Z4564,Z1016,Z1016⟩,⟨Z1847,Z5854,Z1847,Z1847⟩,⟨Z2667,(R (R Z6756 u68 68) u74 74),Z2667,Z2667⟩,⟨Z3302,Z7735,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1230,Z4898,Z1230,Z1230⟩,⟨(R u44 Z2151 44),(R Z6178 u74 74),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6981 u24 24) u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z346 103),Z3832,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u92 (R u76 Z1449 76) 92),(R (R Z5459 u32 32) u96 96),(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u109 Z2361 109),Z6436,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2990,(R (R Z7236 u24 24) u74 74),Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4303,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u38 Z1723 38),(R (R Z5710 u32 32) u96 96),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2552 113),(R Z6628 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7572 u24 24),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z1065,Z4660,Z1065,Z1065⟩,⟨(R u38 Z1930 38),(R Z5976 u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2713 113),(R Z6810 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3326,(R Z7786 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3644,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1255 29),(R (R Z5266 u32 32) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2198 44),(R (R Z6232 u64 64) u74 74),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2879,Z7029,Z2879,Z2879⟩⟩,⟨⟨Z389,Z3874,Z389,Z389⟩,⟨(R u93 Z1486 93),(R (R Z5538 u32 32) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6478 u24 24),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3009,(R (R Z7335 u24 24) u75 75),Z3009,Z3009⟩⟩,⟨⟨Z922,(R (R Z4470 u32 32) u96 96),Z922,Z922⟩,⟨(R Z1788 u39 39),(R (R Z5741 u32 32) u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2589 49),Z6684,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3201,(R Z7643 u24 24),Z3201,Z3201⟩⟩,⟨⟨(R Z1121 u24 24),Z4723,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2013 103),(R Z6014 u68 68),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2762,(R Z6842 u68 68),Z2762,Z2762⟩,⟨Z3386,Z7834,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,(R (R Z4827 u32 32) u96 96),Z1148,Z1148⟩,⟨Z2047,Z6078,Z2047,Z2047⟩,⟨Z2805,(R (R Z6883 u64 64) u68 68),Z2805,Z2805⟩⟩,⟨⟨Z285,Z3756,Z285,Z285⟩,⟨(R u92 Z1335 92),(R (R Z5368 u32 32) u96 96),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u44 Z2254 44),Z6366,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u113 Z2934 113),(R Z7094 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z534 u12 12),Z4024,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5606 u32 32) u96 96),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2507 113),Z6562,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3044,(R Z7502 u24 24),Z3044,Z3044⟩⟩,⟨⟨Z979,(R (R Z4538 u32 32) u96 96),Z979,Z979⟩,⟨Z1828,Z5777,Z1828,Z1828⟩,⟨Z2648,(R Z6728 u68 68),Z2648,Z2648⟩,⟨Z3258,(R (R Z7666 u24 24) u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3514,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1184,Z4861,Z1184,Z1184⟩,⟨(R u45 Z2084 45),Z6132,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2829 103),Z6963,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z322 u39 39),Z3801,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u92 Z1388 92),Z5409,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2318 109),(R Z6402 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2972,Z7165,Z2972,Z2972⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4236,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1594 93),(R (R Z5659 u32 32) u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),(R Z6599 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u92 Z3082 92),Z7543,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z1022,Z4575,Z1022,Z1022⟩,⟨(R (R Z1866 u68 68) u108 108),Z5867,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2672,(R (R (R Z6767 u24 24) u68 68) u75 75),Z2672,Z2672⟩,⟨(R Z3312 u96 96),Z7746,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1237,Z5204,Z1237,Z1237⟩,⟨Z2170,(R (R Z6188 u24 24) u74 74),Z2170,Z2170⟩,⟨Z2867,Z7001,Z2867,Z2867⟩⟩,⟨⟨Z357,Z3849,Z357,Z357⟩,⟨(R u92 (R u76 Z1459 76) 92),(R (R Z5463 u32 32) u96 96),(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u45 Z2385 45),(R Z6446 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z2994,(R (R Z7271 u64 64) u74 74),Z2994,Z2994⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4343,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1752,(R (R Z5714 u32 32) u96 96),Z1752,Z1752⟩,⟨(R u113 Z2556 113),Z6660,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7577 u24 24) u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u93 Z1082 93),Z4672,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u38 Z1937 38),(R (R Z5983 u24 24) u68 68),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2731,(R (R Z6817 u64 64) u68 68),Z2731,Z2731⟩,⟨Z3335,(R Z7796 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3671,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),Z5292,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,(R (R Z6246 u24 24) u75 75),Z2209,Z2209⟩,⟨Z2883,(R Z7036 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u80 Z399 80),Z3878,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u93 Z1490 93),Z5549,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6486 u24 24),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3018,(R Z7362 u75 75),Z3018,Z3018⟩⟩,⟨⟨Z930,(R (R Z4514 u32 32) u96 96),Z930,Z930⟩,⟨(R u103 Z1797 103),(R (R Z5745 u32 32) u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2603 113),Z6690,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3207,(R Z7648 u24 24),Z3207,Z3207⟩⟩,⟨⟨Z1128,Z4781,Z1128,Z1128⟩,⟨(R u103 Z2021 103),(R Z6024 u68 68),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2773,(R Z6850 u68 68),Z2773,Z2773⟩,⟨Z3399,(R Z7842 u64 64),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3424,(R Z7852 u64 64),(R u1 Z7 1)⟩,⟨Z1135,Z4793,Z1135,Z1135⟩,⟨(R u103 Z2026 103),(R Z6034 u74 74),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2783 u102 102),(R Z6860 u68 68),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z244,Z3691,Z244,Z244⟩,⟨(R u93 Z1299 93),(R (R Z5341 u32 32) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z6274 u75 75),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z2888,(R Z7058 u75 75),Z2888,Z2888⟩⟩,⟨⟨(R u14 Z465 14),Z3883,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1495 93),Z5577,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2481 80),Z6536,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3028,(R Z7383 u75 75),Z3028,Z3028⟩⟩,⟨⟨Z936,(R (R Z4527 u32 32) u96 96),Z936,Z936⟩,⟨(R u103 Z1809 103),(R (R Z5750 u32 32) u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2614 113),Z6704,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3229,(R Z7654 u24 24),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1167,Z4837,Z1167,Z1167⟩,⟨(R u103 Z2061 103),Z6090,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2815,(R Z6909 u74 74),Z2815,Z2815⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3762,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1358 u74 74),Z5376,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6380,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z2953,(R Z7110 u24 24),Z2953,Z2953⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4036,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,Z5633,Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6570,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3049,(R Z7508 u24 24),Z3049,Z3049⟩⟩,⟨⟨Z988,(R (R Z4547 u32 32) u96 96),Z988,Z988⟩,⟨(R u44 Z1833 44),Z5787,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2654,(R (R Z6736 u24 24) u68 68),Z2654,Z2654⟩,⟨Z3291,(R Z7680 u24 24),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z88,Z3536,Z88,Z88⟩,⟨Z1195,Z4883,Z1195,Z1195⟩,⟨(R u109 Z2121 109),Z6152,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2835,(R Z6972 u24 24),Z2835,Z2835⟩⟩,⟨⟨(R u103 Z333 103),Z3823,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1401,(R (R Z5432 u32 32) u96 96),Z1401,Z1401⟩,⟨(R u109 Z2323 109),Z6418,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2982,(R (R Z7214 u64 64) u74 74),Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4274,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5667,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),Z6612,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u92 Z3091 92),(R Z7556 u64 64),(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨(R u92 Z1033 92),Z4583,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u45 (R u38 Z1879 38) 45),(R Z5958 u68 68),(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨Z2677,(R (R Z6794 u24 24) u68 68),Z2677,Z2677⟩,⟨Z3317,(R Z7762 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z148,Z3620,Z148,Z148⟩,⟨(R Z1248 u96 96),(R (R Z5247 u32 32) u96 96),(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6212 u74 74),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2872,Z7012,Z2872,Z2872⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3858,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1472 29),(R (R Z5510 u32 32) u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2409 109),(R Z6460 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z2999,(R Z7312 u75 75),Z2999,Z2999⟩⟩,⟨⟨Z901,(R (R Z4378 u32 32) u96 96),Z901,Z901⟩,⟨(R Z1760 u102 102),(R (R Z5734 u32 32) u96 96),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2576 49),(R Z6670 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7618,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z1112,Z4689,Z1112,Z1112⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z5996 u68 68),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u38 Z2746 38),(R (R Z6824 u24 24) u68 68),(R u38 Z2746 38),(R u38 Z2746 38)⟩,⟨Z3353,Z7809,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1140,Z4803,Z1140,Z1140⟩,⟨Z2030,(R Z6054 u24 24),Z2030,Z2030⟩,⟨Z2787,(R Z6871 u68 68),Z2787,Z2787⟩⟩,⟨⟨(R u38 (R u14 Z256 14) 38),Z3729,(R u38 (R u14 Z256 14) 38),(R u38 (R u14 Z256 14) 38)⟩,⟨Z1316,Z5349,Z1316,Z1316⟩,⟨(R u44 Z2243 44),(R (R Z6290 u64 64) u75 75),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2892,(R Z7064 u75 75),Z2892,Z2892⟩⟩,⟨⟨(R Z483 u12 12),Z3911,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1499 93),(R (R Z5587 u32 32) u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2493 49),Z6548,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3033,(R (R Z7394 u64 64) u75 75),Z3033,Z3033⟩⟩,⟨⟨Z957,(R (R Z4531 u32 32) u96 96),Z957,Z957⟩,⟨Z1821,Z5769,Z1821,Z1821⟩,⟨Z2626,(R Z6717 u68 68),Z2626,Z2626⟩,⟨(R Z3235 u64 64),(R Z7658 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1172 u24 24),(R (R Z4852 u32 32) u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2065 103),(R Z6102 u74 74),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u103 Z2819 103),Z6946,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z303,Z3769,Z303,Z303⟩,⟨Z1380,Z5380,Z1380,Z1380⟩,⟨(R u45 Z2304 45),Z6388,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2961,(R (R Z7117 u24 24) u64 64),Z2961,Z2961⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4048,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1567 29),Z5643,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),Z6582,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3054,Z7523,Z3054,Z3054⟩⟩,⟨⟨Z999,Z4561,Z999,Z999⟩,⟨Z1837,Z5845,Z1837,Z1837⟩,⟨Z2662,(R (R Z6747 u64 64) u68 68),Z2662,Z2662⟩,⟨Z3296,(R (R Z7686 u24 24) u64 64),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1199,Z4891,Z1199,Z1199⟩,⟨Z2136,Z6160,Z2136,Z2136⟩,⟨Z2846,(R Z6977 u24 24),Z2846,Z2846⟩⟩,⟨⟨(R u103 Z342 103),Z3829,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u92 Z1443 92),(R (R Z5454 u32 32) u96 96),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u109 Z2328 109),Z6430,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2986,(R (R Z7229 u24 24) u74 74),Z2986,Z2986⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4294,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5693,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z6623,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3105,(R Z7568 u24 24),Z3105,Z3105⟩⟩,⟨⟨(R u29 Z1050 29),Z4650,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1917 109),(R (R Z5966 u68 68) u75 75),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2682 49),(R (R Z6805 u64 64) u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3321,Z7771,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3639,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1252 u96 96),(R (R Z5263 u32 32) u96 96),(R Z1252 u96 96),(R Z1252 u96 96)⟩,⟨(R u44 Z2193 44),(R Z6220 u74 74),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2876,Z7022,Z2876,Z2876⟩⟩,⟨⟨Z383,Z3866,Z383,Z383⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5535 u32 32) u96 96),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2420 109),(R Z6472 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3005,(R (R Z7331 u64 64) u75 75),Z3005,Z3005⟩⟩,⟨⟨Z908,(R (R Z4427 u32 32) u96 96),Z908,Z908⟩,⟨Z1765,(R (R Z5738 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u49 Z2586 49),Z6680,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3197,(R Z7626 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R Z1118 u24 24),Z4700,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2008 103),(R Z6008 u68 68),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u38 Z2751 38),(R (R (R Z6828 u24 24) u64 64) u68 68),(R u38 Z2751 38),(R u38 Z2751 38)⟩,⟨Z3382,Z7815,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1145,Z4812,Z1145,Z1145⟩,⟨(R u38 Z2044 38),Z6068,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2794,(R (R Z6877 u64 64) u68 68),Z2794,Z2794⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z3738,(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨(R Z1329 u28 28),(R (R Z5363 u32 32) u96 96),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u44 Z2248 44),(R Z6354 u24 24),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u113 Z2921 113),(R Z7083 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z529,(R (R Z4007 u32 32) u96 96),Z529,Z529⟩,⟨(R u29 Z1507 29),(R (R Z5603 u32 32) u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2502 49),Z6556,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3041,Z7496,Z3041,Z3041⟩⟩,⟨⟨Z967,(R (R Z4535 u32 32) u96 96),Z967,Z967⟩,⟨Z1825,Z5773,Z1825,Z1825⟩,⟨Z2645,(R Z6723 u68 68),Z2645,Z2645⟩,⟨Z3244,(R Z7663 u24 24),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1180,(R (R Z4856 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2075,(R Z6122 u24 24),Z2075,Z2075⟩,⟨(R u103 Z2823 103),Z6954,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z314,Z3794,Z314,Z314⟩,⟨(R Z1384 u28 28),Z5401,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2315 109),(R Z6398 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2967,(R Z7151 u64 64),Z2967,Z2967⟩⟩,⟨⟨Z742,Z4228,Z742,Z742⟩,⟨(R u93 Z1591 93),(R (R Z5656 u32 32) u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),Z6592,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7540,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u92 Z1017 92),Z4566,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1850,Z5856,Z1850,Z1850⟩,⟨Z2668,(R (R Z6759 u68 68) u74 74),Z2668,Z2668⟩,⟨Z3304,(R Z7740 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3575,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1231,Z4899,Z1231,Z1231⟩,⟨(R u44 Z2152 44),(R Z6182 u74 74),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6993,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z347,Z3835,Z347,Z347⟩,⟨(R u92 (R u76 Z1453 76) 92),(R (R Z5460 u32 32) u96 96),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6438,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z2991,(R (R (R Z7237 u24 24) u64 64) u74 74),Z2991,Z2991⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4314,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u38 Z1729 38),(R (R Z5711 u32 32) u96 96),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2553 113),Z6654,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7574 u24 24),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u93 Z1070 93),Z4662,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u38 Z1931 38),(R Z5978 u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2714 113),(R Z6812 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3327,Z7789,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3647,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u29 Z1260 29),(R (R Z5267 u32 32) u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u44 Z2199 44),(R Z6238 u75 75),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2880,(R Z7030 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u80 Z393 80),Z3875,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u93 Z1487 93),(R (R Z5539 u32 32) u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2424 109),(R Z6480 u24 24),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3012,(R (R Z7339 u24 24) u75 75),Z3012,Z3012⟩⟩,⟨⟨Z926,Z4496,Z926,Z926⟩,⟨Z1789,(R (R Z5742 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u49 Z2590 49),(R Z6686 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3202,(R Z7644 u24 24),Z3202,Z3202⟩⟩,⟨⟨Z1122,Z4731,Z1122,Z1122⟩,⟨(R u103 Z2015 103),(R Z6016 u68 68),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2764,(R Z6843 u68 68),Z2764,Z2764⟩,⟨Z3392,Z7835,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1160,Z4828,Z1160,Z1160⟩,⟨Z2048,Z6080,Z2048,Z2048⟩,⟨(R Z2808 u39 39),(R Z6889 u24 24),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z294 u78 78),Z3758,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 Z1337 92),(R (R Z5370 u32 32) u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u44 Z2256 44),Z6368,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2942,(R Z7095 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R Z535 u12 12),Z4027,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1531 93),(R (R Z5607 u32 32) u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z6564,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3045,(R Z7503 u24 24),Z3045,Z3045⟩⟩,⟨⟨Z983,(R (R Z4539 u32 32) u96 96),Z983,Z983⟩,⟨(R u44 Z1829 44),Z5779,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2649,(R Z6729 u68 68),Z2649,Z2649⟩,⟨Z3259,(R Z7673 u24 24),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1186,Z4862,Z1186,Z1186⟩,⟨(R u45 Z2089 45),Z6138,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u103 Z2830 103),Z6965,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z323 u39 39),Z3811,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u92 Z1390 92),Z5412,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2319 109),(R Z6404 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2973,(R Z7171 u64 64),Z2973,Z2973⟩⟩,⟨⟨(R u80 Z758 80),Z4244,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1595 93),(R (R Z5660 u32 32) u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),(R Z6600 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3083,Z7544,Z3083,Z3083⟩⟩,⟨⟨(R u92 Z1024 92),Z4576,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5869,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2673,(R (R Z6770 u68 68) u75 75),Z2673,Z2673⟩,⟨(R Z3313 u96 96),(R Z7747 u64 64),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3594,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1239,Z5206,Z1239,Z1239⟩,⟨Z2179,(R Z6194 u74 74),Z2179,Z2179⟩,⟨Z2868,Z7003,Z2868,Z2868⟩⟩,⟨⟨Z360,Z3850,Z360,Z360⟩,⟨(R (R u92 Z1461 92) u96 96),Z5488,(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R u45 Z2386 45),(R Z6448 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z2995,(R Z7278 u74 74),Z2995,Z2995⟩⟩,⟨⟨Z883,Z4345,Z883,Z883⟩,⟨Z1753,(R (R Z5715 u32 32) u96 96),Z1753,Z1753⟩,⟨(R u113 Z2557 113),Z6662,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7596 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u93 Z1083 93),Z4676,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u38 Z1940 38),(R (R Z5984 u24 24) u68 68),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2734,(R (R Z6819 u24 24) u68 68),Z2734,Z2734⟩,⟨Z3337,Z7803,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3672,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1286 93),Z5304,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2229,(R Z6254 u75 75),Z2229,Z2229⟩,⟨Z2884,(R (R Z7037 u74 74) u75 75),Z2884,Z2884⟩⟩,⟨⟨(R Z402 u68 68),Z3879,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u93 Z1491 93),Z5569,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2470 80),(R Z6488 u24 24),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3020,(R (R Z7369 u64 64) u75 75),Z3020,Z3020⟩⟩,⟨⟨Z931,(R (R Z4515 u32 32) u96 96),Z931,Z931⟩,⟨(R u103 Z1798 103),(R (R Z5746 u32 32) u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2604 113),Z6692,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3208,(R Z7649 u24 24),Z3208,Z3208⟩⟩,⟨⟨Z1131,Z4784,Z1131,Z1131⟩,⟨(R u103 Z2022 103),(R (R Z6026 u64 64) u68 68),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2775,(R Z6851 u68 68),Z2775,Z2775⟩,⟨Z3412,Z7844,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37028 ok37028)
