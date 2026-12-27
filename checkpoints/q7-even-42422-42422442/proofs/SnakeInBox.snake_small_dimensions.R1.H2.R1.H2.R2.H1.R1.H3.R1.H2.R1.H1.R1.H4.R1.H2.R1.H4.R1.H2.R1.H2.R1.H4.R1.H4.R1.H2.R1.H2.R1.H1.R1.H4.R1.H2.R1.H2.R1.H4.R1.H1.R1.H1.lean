import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s41163 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2007225) (lf 828753594659684384) (lf 57349)) (node (lf 990895282651824268) (lf 10469269532) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 2056371) (lf 9371900838335818137628) (lf 2056371) (lf 2056371)) (node (lf 104576584825608356753915930) (lf 1130533259983028262) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110512261243017) (lf 3391755) (lf 9002947946860493013028) (lf 110512261243017)) (node (lf 7046766631) (lf 13423370312) (lf 7046766631) (lf 7046766631)) (node (lf 44535120453701) (lf 9371900847131911159852) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925349) (lf 7674476113383164837896) (lf 1925349) (lf 1925349))) (node (node (lf 44531361898505) (lf 3211591) (lf 8781713137456840015942) (lf 44531361898505)) (node (lf 7449468967) (lf 7822122127965194256400) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 138552156323916) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638012073) (lf 1153052355618258952) (lf 15638012073) (lf 15638012073))) (node (node (lf 47832447000599) (lf 3277175) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 6641602569237720039448) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 1130504671069667342) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 1107966880112705556) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 872488965) (lf 14020088513050675347548) (lf 891820483057057824) (lf 872488965)) (node (lf 1351843) (lf 1008898686447255592) (lf 1351843) (lf 1351843)) (node (lf 1135011022027194524) (lf 100066832859176) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 6510321693) (lf 1130512371275055172) (lf 6510321693) (lf 6510321693))) (node (node (lf 42332338626571) (lf 3375385) (lf 8781587019075087368230) (lf 42332338626571)) (node (lf 128104447402149) (lf 16912769148) (lf 128104447402149) (lf 128104447402149)) (node (lf 110514274869385) (lf 7527172397661583638574) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852597349) (lf 7231799291609604079624) (lf 7852597349) (lf 7852597349))) (node (node (lf 79724123619464) (lf 3391829) (lf 9076870070726705397868) (lf 79724123619464)) (node (lf 3154485289) (lf 7527046280379342618640) (lf 3154485289) (lf 3154485289)) (node (lf 7449665551) (lf 9298113888429124780108) (lf 7449665551) (lf 7449665551)) (node (lf 8389500973) (lf 8707691942095406694412) (lf 8389500973) (lf 8389500973))) (node (node (lf 12282159239) (lf 3441023) (lf 12282159239) (lf 12282159239)) (node (lf 135802102669479) (lf 100065759117336) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 1130517865612050452) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 7305793440084505690132) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4764852231) (lf 141304358953199) (lf 1107999865461932064) (lf 4764852231)) (node (lf 1026915284316102818) (lf 11678277678) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1630403) (lf 7896107275837910876200) (lf 1630403) (lf 1630403)) (node (lf 16980353181) (lf 1130538759688732742) (lf 16980353181) (lf 16980353181))) (node (node (lf 112709673787531) (lf 3326245) (lf 1153030368606601272) (lf 112709673787531)) (node (lf 3154468875) (lf 1008918477656555596) (lf 3154468875) (lf 3154468875)) (node (lf 8560226109437932765320) (lf 139650057355316) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 6789140484234552836104) (lf 16443547845) (lf 16443547845))) (node (node (lf 1220629) (lf 3375457) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 112159850332176) (lf 12282388627) (lf 12282388627)) (node (lf 663569) (lf 1130504670667014152) (lf 663569) (lf 663569)) (node (lf 1135037413527748780) (lf 882783596853854222) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10330320810210796666888) (lf 9664225296) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1405154423445291032) (lf 9371909843336049639448) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14430036119) (lf 107756703186971) (lf 14430036119) (lf 14430036119)) (node (lf 69826975031351) (lf 9076897043945958047764) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 8560036937906308562980) (lf 22541666230281)) (node (lf 127004935774343) (lf 954862087988478004) (lf 127004935774343) (lf 127004935774343)) (node (lf 1026937276696404162) (lf 7822230229749414133804) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 53332555735073) (lf 1130534364192292972) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 3154239499) (lf 3211577) (lf 8560226106682844512324) (lf 3154239499)) (node (lf 130303739125925) (lf 5756068777307456864272) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 138550679928886) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 7305793433487435923464) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321931657363) (lf 3309929) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025331) (lf 6346382606463792283672) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912656949392) (lf 137998104789004) (lf 114912656949392) (lf 114912656949392)) (node (lf 1144045712696983726) (lf 8781713106670514438158) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 237595) (lf 10200834072) (lf 237595) (lf 237595)) (node (lf 499763) (lf 100066027552796) (lf 499763) (lf 499763)) (node (lf 15101239449) (lf 1130494776941264932) (lf 15101239449) (lf 15101239449)) (node (lf 140204310192311) (lf 1153030366324899862) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 548875) (lf 1908921) (lf 1044926379994693664) (lf 548875)) (node (lf 14899724438) (lf 900809546141335580) (lf 14899724438) (lf 14899724438)) (node (lf 4094074925) (lf 7379472340983537303592) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 140754334040102) (lf 2056413) (lf 2056413))) (node (node (lf 900812294652502150) (lf 3244301) (lf 8781695104366632828964) (lf 900812294652502150)) (node (lf 3825541157) (lf 13691805772) (lf 3825541157) (lf 3825541157)) (node (lf 44535120453641) (lf 98967723868206) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925351) (lf 666607513789169672) (lf 1925351) (lf 1925351))) (node (node (lf 1140957193) (lf 3457353) (lf 8707908152260916215888) (lf 1140957193)) (node (lf 131403384971431) (lf 6420223621556246741008) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707800064226900869260) (lf 138552693194836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742795) (lf 7305577262904345001996) (lf 7315742795) (lf 7315742795))) (node (node (lf 10256777027746147745798) (lf 3187075) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 31339772698647) (lf 7822194189957278826520) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262509879364) (lf 1130531059349127182) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727329415253) (lf 7305649324896429572116) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1409392645) (lf 141304224719085) (lf 1107993268392067104) (lf 1409392645)) (node (lf 1351717) (lf 878300894926897196) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 7896026211044618059816) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 1130533261996294212) (lf 8389369933) (lf 8389369933))) (node (node (lf 24740957921293) (lf 3375389) (lf 9003056034351061729318) (lf 24740957921293)) (node (lf 101716168319113) (lf 17046986878) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638012103) (lf 9298122879135705120814) (lf 15638012103) (lf 15638012103)) (node (lf 7315693637) (lf 8707538817509052563464) (lf 7315693637) (lf 7315693637))) (node (node (lf 114358941237384) (lf 3359063) (lf 1153056760509939822) (lf 114358941237384)) (node (lf 385065) (lf 7379481334988652527632) (lf 385065) (lf 385065)) (node (lf 12322920488879407022094) (lf 9372081008709192351820) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 139104127639757) (lf 8560226075896518934540) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1253401) (lf 107212852977692) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 112160387203096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641372183) (lf 1130537656821645332) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 8560181044298291658772) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 9597689991) (lf 9445881521099197104318) (lf 1108013059601661984) (lf 9597689991)) (node (lf 30239724216359) (lf 1008901980485607470) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 7822338313941447966760) (lf 46734412161093) (lf 46734412161093)) (node (lf 794719) (lf 1130531063778312272) (lf 794719) (lf 794719))) (node (node (lf 95118293082253) (lf 3260711) (lf 1153035866164822072) (lf 95118293082253)) (node (lf 11611234443) (lf 1144026463994478659) (lf 11611234443) (lf 11611234443)) (node (lf 5167996939) (lf 7822338320538517733428) (lf 5167996939) (lf 5167996939)) (node (lf 1892455) (lf 8707601867903835865096) (lf 1892455) (lf 1892455))) (node (node (lf 46731190509587) (lf 3490145) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482805) (lf 138548129792016) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 1130512367248523272) (lf 6510223437) (lf 6510223437)) (node (lf 1040495) (lf 1071934784021987342) (lf 1040495) (lf 1040495))) (node (node (lf 10330428900450345582600) (lf 918813493921603600) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 101717107974313) (lf 92369446043676) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116066455) (lf 138002668584992) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798700558169410289718) (lf 936831191234117654) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 7674674287159932289060) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 1008905279020490804) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528711) (lf 7896026213243641315372) (lf 4899528711) (lf 4899528711)) (node (lf 12986944728738600452128) (lf 1130538762238869612) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 96216999387275) (lf 3391803) (lf 1153049061109858372) (lf 96216999387275)) (node (lf 130303739076749) (lf 6715299469142098378768) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 9298077847537477845046) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781959) (lf 7674737322161552801800) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108525670547) (lf 3408241) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447589) (lf 7895909108658213191704) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 1130512367516958732) (lf 1728595) (lf 1728595)) (node (lf 7449944145) (lf 675621310113693716) (lf 7449944145) (lf 7449944145))) (node (node (lf 33537319477261) (lf 900809545872900120) (lf 33537319477261) (lf 33537319477261)) (node (lf 516123) (lf 116558702215196) (lf 516123) (lf 516123)) (node (lf 1843401) (lf 936838887815544859) (lf 1843401) (lf 1843401)) (node (lf 16577896681) (lf 8707908120375079010326) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 1335431) (lf 1040507) (lf 140748628738080) (lf 1335431)) (node (lf 53328528777241) (lf 1008892084880957468) (lf 53328528777241) (lf 53328528777241)) (node (lf 8389107757) (lf 6715398561528040243240) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 1130517868027969592) (lf 1728715) (lf 1728715))) (node (node (lf 80396297311661228071944203) (lf 3522833) (lf 9076861023945032040484) (lf 80396297311661228071944203)) (node (lf 57728185999397) (lf 14228676692) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 9371765740242601426990) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 7231790284410349322248) (lf 1990891) (lf 1990891))) (node (node (lf 44532435656713) (lf 3457357) (lf 9076861048134287851600) (lf 44532435656713)) (node (lf 131403384938639) (lf 7379454313390888255504) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436432455) (lf 139652339056726) (lf 5436432455) (lf 5436432455)) (node (lf 16040943819) (lf 936825693675978764) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615582834835) (lf 3416479) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633159703) (lf 95667712540696) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443416787) (lf 140754333843470) (lf 16443416787) (lf 16443416787)) (node (lf 68727329169461) (lf 9076536755975767752724) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630683653) (lf 9445872513900345000124) (lf 1062958370958917664) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 13087637548) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 112161460944936) (lf 17114325167) (lf 17114325167)) (node (lf 15101305037) (lf 140754334285892) (lf 15101305037) (lf 15101305037))) (node (node (lf 42334217674757) (lf 3490077) (lf 1153051258119880742) (lf 42334217674757)) (node (lf 828755251310133384) (lf 954873085252239432) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107132035269) (lf 7379517383576880857140) (lf 128107132035269) (lf 128107132035269)) (node (lf 6778560549) (lf 882780298318970888) (lf 6778560549) (lf 6778560549))) (node (node (lf 82814444134824463330082835) (lf 3490135) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 368657) (lf 7527082309176361648144) (lf 368657) (lf 368657)) (node (lf 6510223437) (lf 138004682096667) (lf 6510223437) (lf 6510223437)) (node (lf 139104127590573) (lf 8707908114877520871436) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 18143619768329) (lf 734170311808974864) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651826838) (lf 138548666662936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672278) (lf 1130511268676403222) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664330421) (lf 8707800032884510294036) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 10134610055) (lf 17249067233) (lf 140753326932000) (lf 10134610055)) (node (lf 88859811084653856798556166) (lf 12080021539) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 9371864816135868874792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1040479) (lf 1130537660848177232) (lf 1040479) (lf 1040479))) (node (node (lf 774704907479523466) (lf 3211569) (lf 8781713129760258621496) (lf 774704907479523466)) (node (lf 8633859947400709554314) (lf 1144030862041055299) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 9298113875234985246772) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 8560036922513145774088) (lf 7449927751) (lf 7449927751))) (node (node (lf 46731190542357) (lf 3195235) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864357) (lf 7822338300747308433424) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750363153) (lf 1130534357481406472) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523735087) (lf 7674593210272011567118) (lf 8523735087) (lf 8523735087))) (node (node (lf 101715094462601) (lf 1008913528579162128) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639145) (lf 9297915703657241051164) (lf 12416639145) (lf 12416639145)) (node (lf 1761493) (lf 138004547862560) (lf 1761493) (lf 1761493)) (node (lf 17114783975) (lf 140747554947094) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 79791760605869320014209028) (lf 3514795) (lf 7305793448880598712356) (lf 79791760605869320014209028)) (node (lf 8486322024707295297670) (lf 13087719478) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 117659287601196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17248821471) (lf 140753461166107) (lf 17248821471) (lf 17248821471))) (node (node (lf 11745222795) (lf 3547567) (lf 1153052359644790852) (lf 11745222795)) (node (lf 1062944631225090188) (lf 7822104113566684741648) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 116561655005256) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 8707800026287440527368) (lf 1908841) (lf 1908841))) (node (node (lf 117110136316053) (lf 3195253) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996881045) (lf 6641584554839210524696) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309199059) (lf 1130534357749841932) (lf 16309199059) (lf 16309199059)) (node (lf 893033) (lf 747678904554356756) (lf 893033) (lf 893033))) (node (node (lf 85837127663781805736280076) (lf 954870333587488792) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 139648446742556) (lf 1564861) (lf 1564861)) (node (lf 1008923978503880856) (lf 1130537657895387172) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17249001657) (lf 828752495148040224) (lf 17249001657) (lf 17249001657))))) (node (node (node (node (lf 1597579) (lf 2089211) (lf 1044936275599491104) (lf 1597579)) (node (lf 1297089471455625232) (lf 900827139132686376) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16980091061) (lf 98967321215016) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 1130537659237564472) (lf 1810525) (lf 1810525))) (node (node (lf 13624270987) (lf 3277077) (lf 8707745999584586399782) (lf 13624270987)) (node (lf 7046766601) (lf 14362894422) (lf 7046766601) (lf 7046766601)) (node (lf 12101532530700077006856) (lf 117659421818926) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1990819) (lf 8707529810309797806088) (lf 1990819) (lf 1990819))) (node (node (lf 79724190736521) (lf 3457359) (lf 8781713156148537688168) (lf 79724190736521)) (node (lf 1071952929991475342) (lf 9371702673355143708688) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7449698375) (lf 7896125307828606435400) (lf 7449698375) (lf 7449698375)) (node (lf 8389501035) (lf 140746883858444) (lf 8389501035) (lf 8389501035))) (node (node (lf 14429659287) (lf 3539325) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123407757334) (lf 7527082313574408159256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295802005) (lf 1130494775867523092) (lf 14295802005) (lf 14295802005)) (node (lf 16980549875) (lf 7231952420594004721684) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1543577607) (lf 14093884496544902529118) (lf 1044949469739221024) (lf 1543577607)) (node (lf 125906229469349) (lf 1008900885470511148) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 138549740404776) (lf 581699) (lf 581699)) (node (lf 16980353237) (lf 1130531063107223622) (lf 16980353237) (lf 16980353237))) (node (node (lf 81000834017446539126980612) (lf 3195173) (lf 8560172056890246201400) (lf 81000834017446539126980612)) (node (lf 1044936279962468488) (lf 1144024269602144328) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15638077641) (lf 116560312827956) (lf 15638077641) (lf 15638077641)) (node (lf 15638241445) (lf 1062924286098145288) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013723795) (lf 3473755) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 100065222246416) (lf 3691421747) (lf 3691421747)) (node (lf 663625) (lf 1130484879457419272) (lf 663625) (lf 663625)) (node (lf 1135037413930598572) (lf 1153051256375050252) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 31338296188949) (lf 810737552788455440) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339772813337) (lf 7896125281440327368728) (lf 31339772813337) (lf 31339772813337)) (node (lf 14430134423) (lf 140754333909014) (lf 14430134423) (lf 14430134423)) (node (lf 69826975260759) (lf 9076861015148939018260) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 140753863868448) (lf 13355901063)) (node (lf 96218610196615) (lf 900818892459933748) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377247941) (lf 7527055302971760164908) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587351) (lf 1130534363923857512) (lf 17114587351) (lf 17114587351))) (node (node (lf 918828892453732493) (lf 3424565) (lf 7674737355146901635140) (lf 918828892453732493)) (node (lf 7315234853) (lf 1135030259721961539) (lf 7315234853) (lf 7315234853)) (node (lf 59928551710733) (lf 112162400469046) (lf 59928551710733) (lf 59928551710733)) (node (lf 6912794663) (lf 7674674271766769500168) (lf 6912794663) (lf 6912794663))) (node (node (lf 83417800140907063963435012) (lf 3178857) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337380) (lf 9371900831738748370960) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912724066449) (lf 1130481581190922252) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144045712696983726) (lf 8781587005880947834894) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10268876937) (lf 878294296514854936) (lf 10268876937) (lf 10268876937)) (node (lf 12416622745) (lf 7822203199355556839452) (lf 12416622745) (lf 12416622745)) (node (lf 1761481) (lf 135247849324571) (lf 1761481) (lf 1761481)) (node (lf 16577781943) (lf 8560172038198548529174) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 110512261111943) (lf 3227913) (lf 8707755005684329529380) (lf 110512261111943)) (node (lf 22542605918217) (lf 1008906378532118582) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 7527172396562072010796) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1153045214564942032) (lf 140754334695542) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9346855575561) (lf 3260741) (lf 1153035867104346182) (lf 9346855575561)) (node (lf 1433647) (lf 6346382602065745772560) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 139651399532616) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257833) (lf 1153049057083326472) (lf 15638257833) (lf 15638257833))) (node (node (lf 954862087250813074) (lf 3342709) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9002857885867424759972) (lf 7527028270378879615000) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309182611) (lf 1130484879860072462) (lf 16309182611) (lf 16309182611)) (node (lf 7986913395) (lf 936830091722489876) (lf 7986913395) (lf 7986913395))) (node (node (lf 103364630315148) (lf 878296495806578716) (lf 103364630315148) (lf 103364630315148)) (node (lf 1564851) (lf 7896125283639350624284) (lf 1564851) (lf 1564851)) (node (lf 761883) (lf 1130511269750145062) (lf 761883) (lf 761883)) (node (lf 2105589) (lf 1044925280483049504) (lf 2105589) (lf 2105589)))))) (node (node (node (node (node (lf 155653) (lf 2105577) (lf 882796790993436704) (lf 155653)) (node (lf 12819030159) (lf 10940022812) (lf 12819030159) (lf 12819030159)) (node (lf 2056363) (lf 9371909845535072895004) (lf 2056363) (lf 2056363)) (node (lf 1827037) (lf 1130534359494672422) (lf 1827037) (lf 1827037))) (node (node (lf 756688309946753158) (lf 3522827) (lf 9076734923155465437220) (lf 756688309946753158)) (node (lf 31338833174537) (lf 13690830883) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 9298122878036193493036) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990885) (lf 639585916024897544) (lf 1990885) (lf 1990885))) (node (node (lf 2214731791) (lf 3260743) (lf 9076861042636729712710) (lf 2214731791)) (node (lf 7449468943) (lf 9297861653864642740240) (lf 7449468943) (lf 7449468943)) (node (lf 130305886822541) (lf 139651667968076) (lf 130305886822541) (lf 130305886822541)) (node (lf 1049465172316979368) (lf 7674485122781442850828) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 47832446984211) (lf 3309943) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 6715389545532692463640) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 1130511268139532302) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 140747420729364) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409359877) (lf 14020088513050675216444) (lf 936856480001851424) (lf 1409359877)) (node (lf 1368227) (lf 1008913530189774888) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 7379517376979811090472) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 936856480001851419) (lf 6241820749) (lf 6241820749))) (node (node (lf 42333143932939) (lf 3408153) (lf 1153035864956862502) (lf 42333143932939)) (node (lf 101716168335497) (lf 16912449603) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027399367) (lf 9371846805035894243374) (lf 14027399367) (lf 14027399367)) (node (lf 7047258181) (lf 7305586267904576503816) (lf 7047258181) (lf 7047258181))) (node (node (lf 936828446616682632) (lf 3424597) (lf 1153052362329145452) (lf 936828446616682632)) (node (lf 3154485265) (lf 7822194185559232315408) (lf 3154485265) (lf 3154485265)) (node (lf 12322920488879407054918) (lf 9371900864724097204300) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7315497005) (lf 8707745985290935238668) (lf 7315497005) (lf 7315497005))) (node (node (lf 14429642887) (lf 3473791) (lf 14429642887) (lf 14429642887)) (node (lf 100617327796375) (lf 7896026202248525037592) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426781003847) (lf 1130531059751780372) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549845) (lf 7674728321559367811092) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 2617434119) (lf 9445881521099734106334) (lf 140751447654432) (lf 2617434119)) (node (lf 1026919682362613922) (lf 11677491246) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1663171) (lf 8265042157312772997160) (lf 1663171) (lf 1663171)) (node (lf 9298167940976408625308) (lf 140750776483867) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 95118293049483) (lf 3162407) (lf 8560226100085774745656) (lf 95118293049483)) (node (lf 7181000715) (lf 1008918473160097859) (lf 7181000715) (lf 7181000715)) (node (lf 1663051) (lf 7822320306140008218676) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 7305649318299359805448) (lf 16443547813) (lf 16443547813))) (node (node (lf 15944596496403) (lf 3408225) (lf 15944596496403) (lf 15944596496403)) (node (lf 16308953267) (lf 116557896908816) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 882780298318929928) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 891790796242812942) (lf 1957999) (lf 1957999))) (node (node (lf 10330428900450345598996) (lf 13087408144) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11511025036863824265240) (lf 9371954879332323426328) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16577650839) (lf 138001863180320) (lf 16577650839) (lf 16577650839)) (node (lf 65427854778423) (lf 828744798566613014) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 40133852274697) (lf 3293443) (lf 8781397866791225835556) (lf 40133852274697)) (node (lf 100617059360903) (lf 954870335466537012) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276964839618) (lf 9371756731943835041836) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1585320401457348688) (lf 1130537662727225452) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 3154239495) (lf 3277113) (lf 8707800059272789360708) (lf 3154239495)) (node (lf 130303739125901) (lf 6198790635077291409424) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947140) (lf 139650191573046) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577847527) (lf 7674728314962298044424) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516071190675) (lf 3342697) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 85772107743256) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329734800) (lf 1130494775330652172) (lf 123159329734800) (lf 123159329734800)) (node (lf 7449976937) (lf 9076861011850404134926) (lf 7449976937) (lf 7449976937))) (node (node (lf 221203) (lf 10939990040) (lf 221203) (lf 221203)) (node (lf 499739) (lf 7527091322972686172188) (lf 499739) (lf 499739)) (node (lf 1745097) (lf 1130504672546062372) (lf 1745097) (lf 1745097)) (node (lf 135805189939383) (lf 8560226081394077073430) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153056760913526968) (lf 1062940778772611104) (lf 77978150488493595035746308)) (node (lf 14899724430) (lf 900827138327379996) (lf 14899724430) (lf 14899724430)) (node (lf 4094074909) (lf 7822194198753371848744) (lf 4094074909) (lf 4094074909)) (node (lf 1827027) (lf 1130511270958104632) (lf 1827027) (lf 1827027))) (node (node (lf 900812294652559497) (lf 3260685) (lf 9003056033251550101540) (lf 900812294652559497)) (node (lf 2751766537) (lf 14227767331) (lf 2751766537) (lf 2751766537)) (node (lf 57729259986953) (lf 100067235512366) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 6051198663690790535176) (lf 1990887) (lf 1990887))) (node (node (lf 2214731789) (lf 3375437) (lf 8781695128555888640080) (lf 2214731789)) (node (lf 131403384971407) (lf 6641584550441164013584) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132620) (lf 139652204838996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 828739301008474124) (lf 16040960235) (lf 16040960235))) (node (node (lf 84023517546404981246148614) (lf 3219847) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508519) (lf 7895981166252251250712) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544200348022960848916) (lf 1130533258372415502) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727329415221) (lf 7674584206371291693076) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 2483134469) (lf 141304224653533) (lf 140750642249760) (lf 2483134469)) (node (lf 29140078370853) (lf 11543085091) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564855) (lf 8264961092519480180776) (lf 1564855) (lf 1564855)) (node (lf 6241755165) (lf 1130534361507938372) (lf 6241755165) (lf 6241755165))) (node (node (lf 42333143965709) (lf 3391773) (lf 1153049059096592422) (lf 42333143965709)) (node (lf 128105521160357) (lf 17046683715) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490512009) (lf 9371954891426951331886) (lf 13490512009) (lf 13490512009)) (node (lf 7315693605) (lf 738665108095631368) (lf 7315693605) (lf 7315693605))) (node (node (lf 114358941221000) (lf 3408215) (lf 114358941221000) (lf 114358941221000)) (node (lf 385041) (lf 7822203192758487072784) (lf 385041) (lf 385041)) (node (lf 12322920488879004368910) (lf 9372081013107238862932) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 139104127639725) (lf 8781587004781436207116) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 18143619768341) (lf 112163272884259) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925158) (lf 116558433779736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 1130538756333289492) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443416757) (lf 8707754996888236507156) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 10134560903) (lf 9408965512754617893054) (lf 140753058463776) (lf 10134560903)) (node (lf 30239724199943) (lf 1135002771931029550) (lf 30239724199943) (lf 30239724199943)) (node (lf 55531042086981) (lf 7896125290236420390952) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523620447) (lf 1130533262801600592) (lf 8523620447) (lf 8523620447))) (node (node (lf 112710479126669) (lf 3309863) (lf 8707908139066776682552) (lf 112710479126669)) (node (lf 15772000427) (lf 1008922871206674499) (lf 15772000427) (lf 15772000427)) (node (lf 876619) (lf 7896125296833490157620) (lf 876619) (lf 876619)) (node (lf 7986815079) (lf 9002749773083725561864) (lf 7986815079) (lf 7986815079))) (node (node (lf 46732801122323) (lf 3514795) (lf 46732801122323) (lf 46732801122323)) (node (lf 29140480991253) (lf 139647641436176) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395921) (lf 1130517864806744072) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523735087) (lf 1107963581577822222) (lf 8523735087) (lf 8523735087))) (node (node (lf 84122774184073) (lf 954842291477438480) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 7379454319987958022172) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 127550328406043) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783987) (lf 1044917583901622294) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 8560118002699601379364) (lf 79791760605864921497911300)) (node (lf 8486322024707362447522) (lf 1008913530995081268) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6912925767) (lf 109962706092076) (lf 6912925767) (lf 6912925767)) (node (lf 1585320401457250336) (lf 140754334613612) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 9731956871) (lf 3506491) (lf 8781713136357328388164) (lf 9731956871)) (node (lf 130304812884109) (lf 83572547584016) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082885) (lf 9298113876334496874550) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781927) (lf 8707754990291166740488) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136283283) (lf 3457393) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447573) (lf 9297861658262689251352) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 1130517865075179532) (lf 5839167571) (lf 5839167571)) (node (lf 909417) (lf 6789077440436839301140) (lf 909417) (lf 909417))) (node (node (lf 51129505521677) (lf 900827138058944536) (lf 51129505521677) (lf 51129505521677)) (node (lf 417819) (lf 117658213859356) (lf 417819) (lf 417819)) (node (lf 15101141145) (lf 936838890701586468) (lf 15101141145) (lf 15101141145)) (node (lf 2023669) (lf 9076861016248450646038) (lf 2023669) (lf 2023669))))) (node (node (node (node (lf 1597575) (lf 1007731) (lf 882806686598234144) (lf 1597575)) (node (lf 53328528777233) (lf 810740302842593320) (lf 53328528777233) (lf 53328528777233)) (node (lf 8389107741) (lf 95668786282536) (lf 8389107741) (lf 8389107741)) (node (lf 2056403) (lf 1130531062167699512) (lf 2056403) (lf 2056403))) (node (node (lf 9597722763) (lf 3391763) (lf 1153051257985663012) (lf 9597722763)) (node (lf 57727112224777) (lf 14362001443) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 109962840309806) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 7305577260705321746440) (lf 1925315) (lf 1925315))) (node (node (lf 5435957257) (lf 3490125) (lf 1153051260938453072) (lf 5435957257)) (node (lf 131404458745999) (lf 7527028265980833103888) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449747527) (lf 138553498501216) (lf 7449747527) (lf 7449747527)) (node (lf 16040943787) (lf 1044912086343483404) (lf 16040943787) (lf 16040943787))) (node (node (lf 118207768879251) (lf 3441021) (lf 118207768879251) (lf 118207768879251)) (node (lf 93694038668630720082395158) (lf 7822203197156533583896) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117112149942421) (lf 81366008160276) (lf 117112149942421) (lf 117112149942421)) (node (lf 64328208916533) (lf 6789149498030877360148) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 4630814725) (lf 9445872513899808129212) (lf 1098987168514752544) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 918841537910636588) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2089151) (lf 116559507521576) (lf 2089151) (lf 2089151)) (node (lf 16980386013) (lf 936857579513495579) (lf 16980386013) (lf 16980386013))) (node (node (lf 42334217805837) (lf 3522845) (lf 1153052357631524902) (lf 42334217805837)) (node (lf 1044936279962468516) (lf 963880284506996808) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912455598217) (lf 7822239241346715402292) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906709733) (lf 891787497707929608) (lf 15906709733) (lf 15906709733))) (node (node (lf 10134659219) (lf 3359067) (lf 10134659219) (lf 10134659219)) (node (lf 335889) (lf 7822230214356251344912) (lf 335889) (lf 335889)) (node (lf 663629) (lf 138005084799003) (lf 663629) (lf 663629)) (node (lf 130307497500845) (lf 1153049057351761932) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 31338296188951) (lf 878285499884830736) (lf 31338296188951) (lf 31338296188951)) (node (lf 9076653868811560468630) (lf 139648178307096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248573974) (lf 1130517865746268182) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 134705544077493) (lf 8781587009179482718228) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11208351879) (lf 17249050849) (lf 1108016358136594464) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 12080930868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 9298113868637915480104) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321431) (lf 1130538760359821392) (lf 15101321431) (lf 15101321431))) (node (node (lf 918820095555379338) (lf 3244337) (lf 9076861034940148318264) (lf 918820095555379338)) (node (lf 1417261) (lf 1008923977362178134) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 9371900851529957670964) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927719) (lf 9002758780282980319240) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801155093) (lf 3228003) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864341) (lf 9298077826646756917264) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436416017) (lf 1130537656016338952) (lf 5436416017) (lf 5436416017)) (node (lf 140203773485231) (lf 1153012773601722382) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268893321) (lf 1144021517400522768) (lf 10268893321) (lf 10268893321)) (node (lf 12416639129) (lf 94568469331996) (lf 12416639129) (lf 12416639129)) (node (lf 14430150809) (lf 130849265942555) (lf 14430150809) (lf 14430150809)) (node (lf 17114783959) (lf 7674584207470803320854) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 84122371432583) (lf 3383707) (lf 7674728330355460833316) (lf 84122371432583)) (node (lf 1384489) (lf 900827140072210486) (lf 1384489) (lf 1384489)) (node (lf 127008023044231) (lf 123156845821996) (lf 127008023044231) (lf 127008023044231)) (node (lf 15101305041) (lf 140754334629998) (lf 15101305041) (lf 15101305041))) (node (node (lf 11745222791) (lf 3178821) (lf 8560226107782356140102) (lf 11745222791)) (node (lf 1062952877763674252) (lf 9297843639466133225488) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871693) (lf 117661166649416) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047028777) (lf 1153035862943596552) (lf 7047028777) (lf 7047028777))) (node (node (lf 117110136348821) (lf 3228021) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702859460773) (lf 6715371531134182948888) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916691) (lf 1130537656284774412) (lf 14295916691) (lf 14295916691)) (node (lf 893009) (lf 828743699054985236) (lf 893009) (lf 893009))) (node (node (lf 85837127663780156267462668) (lf 1008913529116033048) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548467) (lf 7822320292945868685340) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 1130538757407031332) (lf 778333) (lf 778333)) (node (lf 2023657) (lf 882795691481792544) (lf 2023657) (lf 2023657))))) (node (node (node (node (lf 1335443) (lf 2056435) (lf 1062950674377408544) (lf 1335443)) (node (lf 303139) (lf 918826688060915747) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 7379508369780556333096) (lf 12684992669) (lf 12684992669)) (node (lf 6510321749) (lf 1130538758749208632) (lf 6510321749) (lf 6510321749))) (node (node (lf 909820592747806859) (lf 3162391) (lf 1153029267886997542) (lf 909820592747806859)) (node (lf 57728185999369) (lf 15033720928) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614661) (lf 123156980039726) (lf 114912455614661) (lf 114912455614661)) (node (lf 8929278100447367282850) (lf 9002677715489687502856) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114908697059469) (lf 3490127) (lf 9076861061328427384936) (lf 114908697059469)) (node (lf 1071961176664260750) (lf 6641602564839673528336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5033746447) (lf 9371864833728054919240) (lf 5033746447) (lf 5033746447)) (node (lf 68726792478797) (lf 6789140486433576091660) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 100615582834823) (lf 3359103) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957927) (lf 7822230218754297856024) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443416725) (lf 1130504671472320532) (lf 16443416725) (lf 16443416725)) (node (lf 16443662549) (lf 7674674278363839266836) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2617319431) (lf 14093884496544902398014) (lf 1062963868517138464) (lf 2617319431)) (node (lf 125906229502117) (lf 1008900880973979692) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 139649252048936) (lf 614467) (lf 614467)) (node (lf 14832803997) (lf 1130533262130511942) (lf 14832803997) (lf 14832803997))) (node (node (lf 81000834017453136398098436) (lf 3227941) (lf 7674737348549831868472) (lf 81000834017453136398098436)) (node (lf 1044936279962452104) (lf 954875276826345539) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14027399305) (lf 117659824472116) (lf 14027399305) (lf 14027399305)) (node (lf 16443613413) (lf 1107960283042938888) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161207443) (lf 3490139) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 7822239221555506102288) (lf 12282405043) (lf 12282405043)) (node (lf 5436416017) (lf 1130485978969063432) (lf 5436416017) (lf 5436416017)) (node (lf 1067481769849749676) (lf 1153052355886694412) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 31337759285257) (lf 810727102260609040) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772715033) (lf 9298077831044803428376) (lf 31339772715033) (lf 31339772715033)) (node (lf 14967038151) (lf 137999715434528) (lf 14967038151) (lf 14967038151)) (node (lf 69826975260727) (lf 1153051256911921172) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 13356032135) (lf 3195139) (lf 140753998102560) (lf 13356032135)) (node (lf 127005338443943) (lf 900827139937992756) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670172896167502018) (lf 9371729710346070769708) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827031) (lf 1130537662458789992) (lf 1827031) (lf 1827031))) (node (node (lf 1171471) (lf 3359031) (lf 8707755023276515573828) (lf 1171471)) (node (lf 7315234829) (lf 1135030264486920288) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162629) (lf 116560447045686) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040927463) (lf 8560117987306438590472) (lf 16040927463) (lf 16040927463))) (node (node (lf 83418980840616371656237074) (lf 3211625) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 93091568025198314593337364) (lf 9298167898639304491024) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556881) (lf 1130484879725854732) (lf 123709085556881) (lf 123709085556881)) (node (lf 131407344877742) (lf 1153035863346249742) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12416393365) (lf 878296495538143256) (lf 12416393365) (lf 12416393365)) (node (lf 12416524441) (lf 98966515908636) (lf 12416524441) (lf 12416524441)) (node (lf 1761433) (lf 135248185573408) (lf 1761433) (lf 1761433)) (node (lf 16577650871) (lf 8707745990788493377558) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 92919001391241) (lf 3260681) (lf 8560226089090658467876) (lf 92919001391241)) (node (lf 57727112241189) (lf 1135007169977540662) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 7896125292435443646508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 942181) (lf 5239505895649074839560) (lf 942181) (lf 942181))) (node (node (lf 1140973581) (lf 3293509) (lf 8707908146763358076998) (lf 1140973581)) (node (lf 3154468903) (lf 6420169578360718196752) (lf 3154468903) (lf 3154468903)) (node (lf 130306960662733) (lf 116561923440716) (lf 130306960662733) (lf 130306960662733)) (node (lf 128108608430249) (lf 8781713103371979554824) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 954862087519248530) (lf 3162487) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002857885867424759956) (lf 7822176175558769311768) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8929188018558074372242) (lf 1130485979371716622) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 1044916484389994516) (lf 16577896691) (lf 16577896691))) (node (node (lf 120956816359564) (lf 810737553593761820) (lf 120956816359564) (lf 120956816359564)) (node (lf 1564843) (lf 9298077833243826683932) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 1130512369261789222) (lf 778323) (lf 778323)) (node (lf 17248985273) (lf 1062939679260966944) (lf 17248985273) (lf 17248985273)))))) (node (node (node (node (node (lf 286725) (lf 17248886969) (lf 891803990382395424) (lf 286725)) (node (lf 12751913102) (lf 10469531676) (lf 12751913102) (lf 12751913102)) (node (lf 1126004373065187498) (lf 6641602578033813061672) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810643) (lf 1130537658029604902) (lf 1810643) (lf 1810643))) (node (node (lf 900803498022609030) (lf 3178765) (lf 1153035864822644772) (lf 900803498022609030)) (node (lf 57728185999399) (lf 13691543628) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 9298167914032467279916) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876163) (lf 7674485120582419595272) (lf 1876163) (lf 1876163))) (node (node (lf 5435957263) (lf 3293511) (lf 1153051260267364422) (lf 5435957263)) (node (lf 61026049777679) (lf 9371648630159615164432) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 117661971955796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1925227) (lf 666609712812425228) (lf 1925227) (lf 1925227))) (node (node (lf 47832446984199) (lf 3342711) (lf 47832446984199) (lf 47832446984199)) (node (lf 65424767508531) (lf 94568200896536) (lf 65424767508531) (lf 65424767508531)) (node (lf 51132995510293) (lf 1130512367651176462) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056519836713138) (lf 6125057704176870785044) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483101701) (lf 14020088513050138345532) (lf 1044942872669356064) (lf 2483101701)) (node (lf 1400995) (lf 783720897659125804) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 7527091329569755938856) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 1130517868833275972) (lf 8389369941) (lf 8389369941))) (node (node (lf 42334217674763) (lf 3424537) (lf 8707908129171172032550) (lf 42334217674763)) (node (lf 128105521160359) (lf 16913031292) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035271) (lf 7822338317239982850094) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047258149) (lf 7674521149379438624776) (lf 7047258149) (lf 7047258149))) (node (node (lf 936828446616682632) (lf 3473749) (lf 9076897092324469669996) (lf 936828446616682632)) (node (lf 385069) (lf 9297933711458680799248) (lf 385069) (lf 385069)) (node (lf 12322848423588385046542) (lf 9298122895628379537484) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 68726792429645) (lf 1153029266142167052) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14429905047) (lf 3506559) (lf 14429905047) (lf 14429905047)) (node (lf 135801968418967) (lf 8264961083723387158552) (lf 135801968418967) (lf 135801968418967)) (node (lf 47834326425623) (lf 1130533258775068692) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549813) (lf 8560172037099036901396) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 4764917767) (lf 9445881521099734106302) (lf 1062977062656868384) (lf 4764917767)) (node (lf 1026919682631049378) (lf 13087653934) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1728707) (lf 9298059825442386935848) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 140750776918086) (lf 1826911) (lf 1826911))) (node (node (lf 112710479093899) (lf 3211559) (lf 8707800052675719594040) (lf 112710479093899)) (node (lf 90068884478223274941366282) (lf 1008918479804039244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 630859) (lf 9298059832039456702516) (lf 630859) (lf 630859)) (node (lf 15369543845) (lf 7674584199774221926408) (lf 15369543845) (lf 15369543845))) (node (node (lf 29138736029715) (lf 3440993) (lf 29138736029715) (lf 29138736029715)) (node (lf 16308920467) (lf 117657408552976) (lf 16308920467) (lf 16308920467)) (node (lf 5436448841) (lf 1130511267736879112) (lf 5436448841) (lf 5436448841)) (node (lf 8523735143) (lf 936826793187606542) (lf 8523735143) (lf 8523735143))) (node (node (lf 10330428896601853558792) (lf 900809545336029200) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1405154423445192728) (lf 6346436651858344083484) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 135804116164759) (lf 108856349032475) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798732086116386390102) (lf 882787994900365334) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 9002758795676143108132) (lf 40134926016521)) (node (lf 127005875364007) (lf 963869287243235380) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 100067101294636) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600452128) (lf 1108015258624950299) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 9961448974183116652550) (lf 3326265) (lf 1153035866970128452) (lf 9961448974183116652550)) (node (lf 103915460010125) (lf 6346364587667236257808) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 7896107283534492270646) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911047) (lf 8707745983091911983112) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108257235091) (lf 3285391) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573477) (lf 7379400274593406222360) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159329702032) (lf 1130504670935449612) (lf 123159329702032) (lf 123159329702032)) (node (lf 7449976913) (lf 1153051256509267982) (lf 7449976913) (lf 7449976913))) (node (node (lf 1286173) (lf 10201096216) (lf 1286173) (lf 1286173)) (node (lf 1007677) (lf 109961632350236) (lf 1007677) (lf 1007677)) (node (lf 14295834777) (lf 1130511269615927332) (lf 14295834777) (lf 14295834777)) (node (lf 9372058511608756486326) (lf 8707800033984021921814) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1138823) (lf 2056315) (lf 1071947978161569824) (lf 1138823)) (node (lf 122058542596238) (lf 954852741669879836) (lf 122058542596238) (lf 122058542596238)) (node (lf 8389107765) (lf 9297933724652820332584) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 891813885987192859) (lf 1827019) (lf 1827019))) (node (node (lf 1138699) (lf 3162383) (lf 1153049058962374692) (lf 1138699)) (node (lf 7046766629) (lf 14228414548) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874309) (lf 7379517380278345973806) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892547) (lf 6124985639985762959368) (lf 1892547) (lf 1892547))) (node (node (lf 5435957261) (lf 3391821) (lf 1153049061915164752) (lf 5435957261)) (node (lf 105015105872015) (lf 6715371526736136437776) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 123159664394326) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 882782497342226444) (lf 15906726091) (lf 15906726091))) (node (node (lf 10256777044238889312262) (lf 3375485) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 65424767508503) (lf 9297933715856727310360) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308438262509879316) (lf 1130534357884059662) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 64329148440629) (lf 8560027921910960783380) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 4630618117) (lf 9445872513900345131228) (lf 936857579513495584) (lf 4630618117)) (node (lf 88253503491431971867082756) (lf 11544059948) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325175) (lf 9297978760649094119464) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 1130537660042870852) (lf 8389369885) (lf 8389369885))) (node (node (lf 42334217707533) (lf 3440925) (lf 8781713119864653971494) (lf 42334217707533)) (node (lf 128104447385737) (lf 17047249022) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 9372080992216517935150) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 747672307484590088) (lf 7852564549) (lf 7852564549))) (node (node (lf 1204243) (lf 3424599) (lf 1204243) (lf 1204243)) (node (lf 3020234769) (lf 9371729694952907980816) (lf 3020234769) (lf 3020234769)) (node (lf 1712209) (lf 137998641618964) (lf 1712209) (lf 1712209)) (node (lf 130307900154029) (lf 9076734909961325903884) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13745439023113) (lf 116561319460899) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 117657945423896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672326) (lf 140747421474836) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664461525) (lf 1153030366190682132) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11208302727) (lf 17249067261) (lf 1099008059235991584) (lf 11208302727)) (node (lf 88858040197222780681601030) (lf 1144021519413788718) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734412128261) (lf 8265060171711282511912) (lf 46734412128261) (lf 46734412128261)) (node (lf 778327) (lf 1071971067906097179) (lf 778327) (lf 778327))) (node (node (lf 112711552868493) (lf 3326247) (lf 8781695115361749106744) (lf 112711552868493)) (node (lf 11745452171) (lf 1008922877850550356) (lf 11745452171) (lf 11745452171)) (node (lf 614411) (lf 9371864822732938641460) (lf 614411) (lf 614411)) (node (lf 7047274567) (lf 1153011673687425032) (lf 7047274567) (lf 7047274567))) (node (node (lf 15944596496389) (lf 3539297) (lf 15944596496389) (lf 15944596496389)) (node (lf 33538930286613) (lf 7527172381168909221904) (lf 33538930286613) (lf 33538930286613)) (node (lf 5436448785) (lf 1130531058946473992) (lf 5436448785) (lf 5436448785)) (node (lf 909359) (lf 140747018076174) (lf 909359) (lf 909359))) (node (node (lf 101715094462613) (lf 954870333050617872) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639157) (lf 7527028272577902870556) (lf 12416639157) (lf 12416639157)) (node (lf 15101255893) (lf 138004279394336) (lf 15101255893) (lf 15101255893)) (node (lf 16577880279) (lf 1062931982679539734) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 8707691955289546227748) (lf 79791760605869319544422404)) (node (lf 8486285992611741450374) (lf 12215148598) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5839052807) (lf 112161729380396) (lf 5839052807) (lf 5839052807)) (node (lf 1585320401323032608) (lf 1130537662861443182) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 96216999387271) (lf 3522875) (lf 9076861041537218084932) (lf 96216999387271)) (node (lf 846771849111306380) (lf 7379382255796850196496) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306155323595) (lf 8265105215404137693238) (lf 130306155323595) (lf 130306155323595)) (node (lf 15503777959) (lf 1153030365385375752) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 9371648634557661675544) (lf 101716973625493) (lf 101716973625493)) (node (lf 7718232147) (lf 1130531059214909452) (lf 7718232147) (lf 7718232147)) (node (lf 909393) (lf 8707538824106122330132) (lf 909393) (lf 909393))) (node (node (lf 85837127537679366701088780) (lf 918841536568459288) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1007667) (lf 123155772080156) (lf 1007667) (lf 1007667)) (node (lf 1843353) (lf 1130531060825522212) (lf 1843353) (lf 1843353)) (node (lf 17249001705) (lf 1153052356557783062) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 1204363) (lf 1007723) (lf 891813885987192864) (lf 1204363)) (node (lf 53328528744465) (lf 11275624488) (lf 53328528744465) (lf 53328528744465)) (node (lf 12685058221) (lf 7379481348182792060968) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 1130533261190987832) (lf 2056395) (lf 2056395))) (node (node (lf 13624254603) (lf 3522835) (lf 8560118003799113007142) (lf 13624254603)) (node (lf 3825541129) (lf 14362632278) (lf 3825541129) (lf 3825541129)) (node (lf 12101424440460528091144) (lf 112161863598126) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1925283) (lf 7674512142180183867400) (lf 1925283) (lf 1925283))) (node (node (lf 5436088337) (lf 3359055) (lf 1153052360450097232) (lf 5436088337)) (node (lf 855780147877691534) (lf 7822176171160722800656) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436399631) (lf 139653010145376) (lf 5436399631) (lf 5436399631)) (node (lf 9224444023324234301610) (lf 1062926485121400844) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268893319) (lf 3473789) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407855638) (lf 98966247473176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443482325) (lf 137998641659924) (lf 16443482325) (lf 16443482325)) (node (lf 13724936101522781798452) (lf 8560036929110215540756) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1105927) (lf 9335178535360133824700) (lf 1107994367903711264) (lf 1105927)) (node (lf 99517413531813) (lf 954857684640227372) (lf 99517413531813) (lf 99517413531813)) (node (lf 1597507) (lf 117659019165736) (lf 1597507) (lf 1597507)) (node (lf 15101304989) (lf 1130517868967493702) (lf 15101304989) (lf 15101304989))) (node (node (lf 80999653353768227677749252) (lf 3244321) (lf 7305793459875714990136) (lf 80999653353768227677749252)) (node (lf 1044928033423917192) (lf 1008916280780783688) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15638012101) (lf 109963242962996) (lf 15638012101) (lf 15638012101)) (node (lf 16443580645) (lf 936823494652723208) (lf 16443580645) (lf 16443580645))) (node (node (lf 12013707411) (lf 3391835) (lf 12013707411) (lf 12013707411)) (node (lf 1369119578441187344) (lf 9297969740255699828752) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 5436448785) (lf 1130480481410842632) (lf 5436448785) (lf 5436448785)) (node (lf 139104127393965) (lf 8781713105571002810380) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 31337759301641) (lf 878294295977984016) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515577) (lf 7822320290746845429784) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 1130531059885998102) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9298262528114529304756) (lf 1153035863748902932) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13355835527) (lf 141304291885280) (lf 140753461166112) (lf 13355835527)) (node (lf 88859811120685952352403462) (lf 12080144436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747322053) (lf 6715398563727063498796) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114603743) (lf 140754334384208) (lf 17114603743) (lf 17114603743))) (node (node (lf 918828891648401546) (lf 3375413) (lf 1153051259327840312) (lf 918828891648401546)) (node (lf 3020251149) (lf 1144031966183538774) (lf 3020251149) (lf 3020251149)) (node (lf 1679437) (lf 9372080995515052818484) (lf 1679437) (lf 1679437)) (node (lf 7986798663) (lf 1153012773199069192) (lf 7986798663) (lf 7986798663))) (node (node (lf 29139004465157) (lf 3309923) (lf 29139004465157) (lf 29139004465157)) (node (lf 64324987297813) (lf 9371864802941729341456) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223377) (lf 1130538755527983112) (lf 6510223377) (lf 6510223377)) (node (lf 140203773452463) (lf 8707745986390446866446) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12416393367) (lf 734172511369134104) (lf 12416393367) (lf 12416393367)) (node (lf 101716973658265) (lf 7822194192156302082076) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843415) (lf 130850138996768) (lf 1843415) (lf 1843415)) (node (lf 17114783927) (lf 7674674279463350894614) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 92918464454791) (lf 3178761) (lf 8707745998485074772004) (lf 92918464454791)) (node (lf 2751782949) (lf 918834384642531382) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575462789314) (lf 138550008840236) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 17248821469) (lf 1130538762775740532) (lf 17248821469) (lf 17248821469))) (node (node (lf 783705509597364358) (lf 3195205) (lf 8707800060372300988486) (lf 783705509597364358)) (node (lf 8707709974640019669132) (lf 9371630615761105649680) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 123158724870216) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282128667113555558440) (lf 8707908112678497615880) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 810733705035423890) (lf 3277173) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 134702322458773) (lf 92369177608216) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 1130538755796418572) (lf 16309215443) (lf 16309215443)) (node (lf 860241) (lf 882786895388737556) (lf 860241) (lf 860241))) (node (node (lf 103914386137229) (lf 1134996726496591896) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548459) (lf 9371846795140289593372) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 140754334023716) (lf 761939) (lf 761939)) (node (lf 2023609) (lf 891802890870751264) (lf 2023609) (lf 2023609))))) (node (node (node (node (lf 1597587) (lf 2056427) (lf 1107986671322202144) (lf 1597587)) (node (lf 319523) (lf 918841537642201128) (lf 319523) (lf 319523)) (node (lf 16980091053) (lf 7527082322370501181480) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 140754334187576) (lf 6510321741) (lf 6510321741))) (node (node (lf 1155085) (lf 3277079) (lf 8707755006783841157158) (lf 1155085)) (node (lf 101716168335525) (lf 15033172035) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490512069) (lf 138550143057966) (lf 13490512069) (lf 13490512069)) (node (lf 1876069) (lf 675614713043927048) (lf 1876069) (lf 1876069))) (node (node (lf 114908697059465) (lf 3539279) (lf 1153051262549065832) (lf 114908697059465)) (node (lf 1071961176664227982) (lf 6715389541134645952528) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449862215) (lf 9371900862525073948744) (lf 7449862215) (lf 7449862215)) (node (lf 8389501029) (lf 7674584201973245181964) (lf 8389501029) (lf 8389501029))) (node (node (lf 12282159251) (lf 3383707) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091751) (lf 7896017195049270280216) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470204565) (lf 1130511268542185492) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662517) (lf 8781478922788425629716) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4764803079) (lf 14093884496544365527102) (lf 1071971067906097184) (lf 4764803079)) (node (lf 810742502202319010) (lf 1008913530458210348) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 680003) (lf 7527172394363048755240) (lf 680003) (lf 680003)) (node (lf 16980353229) (lf 1130534361642156102) (lf 16980353229) (lf 16980353229))) (node (node (lf 86321394720907) (lf 3260709) (lf 8560181064089500958776) (lf 86321394720907)) (node (lf 1400875) (lf 954875284275494988) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 123157382692916) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676933) (lf 140746615422984) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161436819) (lf 3539291) (lf 14161436819) (lf 14161436819)) (node (lf 12148170899) (lf 9297978747454954586128) (lf 12148170899) (lf 12148170899)) (node (lf 794705) (lf 1130493675550572552) (lf 794705) (lf 794705)) (node (lf 1135037413930401964) (lf 6051198666989325418510) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 31338296188937) (lf 9663963152) (lf 31338296188937) (lf 31338296188937)) (node (lf 31339638497305) (lf 9371864807339775852568) (lf 31339638497305) (lf 31339638497305)) (node (lf 14967038103) (lf 137999849668640) (lf 14967038103) (lf 14967038103)) (node (lf 65428660084791) (lf 9003083046053221351444) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 1122313) (lf 3219847) (lf 6789149506826970382372) (lf 1122313)) (node (lf 100616656707719) (lf 918833285130903604) (lf 100616656707719) (lf 100616656707719)) (node (lf 954875284611965122) (lf 98967589650476) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 2089183) (lf 1130538761970434152) (lf 2089183) (lf 2089183))) (node (node (lf 1140973575) (lf 3424567) (lf 8781541999571487998020) (lf 1140973575)) (node (lf 59926403915789) (lf 1144037459110920259) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 117659958689846) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577798375) (lf 8707691939896383438856) (lf 16577798375) (lf 16577798375))) (node (node (lf 83418980840614172431630340) (lf 3228009) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 9372080975723843518480) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085524113) (lf 675616911731638284) (lf 123709085524113) (lf 123709085524113)) (node (lf 139654017663150) (lf 8707908115977032499214) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 12416393353) (lf 810737553325326360) (lf 12416393353) (lf 12416393353)) (node (lf 833265998702641304) (lf 7379508363183486566428) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101239497) (lf 138005219033120) (lf 15101239497) (lf 15101239497)) (node (lf 140204310421687) (lf 7674737329858134196246) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 110511187435657) (lf 3293449) (lf 8707800041680603316260) (lf 110511187435657)) (node (lf 3825541159) (lf 13422362659) (lf 3825541159) (lf 3825541159)) (node (lf 1035945575395639430) (lf 8265060173910305767468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 106994141370981130044981282) (lf 630578716770140168) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 18143082831881) (lf 3342661) (lf 8781695123058330501190) (lf 18143082831881)) (node (lf 4228243495) (lf 6641530507245635469328) (lf 4228243495) (lf 4228243495)) (node (lf 121510062301325) (lf 117661435084876) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638241481) (lf 9076861008551869251592) (lf 15638241481) (lf 15638241481))) (node (node (lf 954862087519273109) (lf 3211639) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 9002839869819446395028) (lf 7895963151853741735960) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 137998239006734) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 1062930883167911956) (lf 16443662547) (lf 16443662547))) (node (node (lf 120958896808084) (lf 878300893853155356) (lf 120958896808084) (lf 120958896808084)) (node (lf 2056383) (lf 9371864809538799108124) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 1130517866820010022) (lf 778315) (lf 778315)) (node (lf 2007273) (lf 1107975676205760544) (lf 2007273) (lf 2007273)))))) (node (node (node (node (node (lf 548871) (lf 2105529) (lf 936839987327189024) (lf 548871)) (node (lf 14899396750) (lf 13087506460) (lf 14899396750) (lf 14899396750)) (node (lf 1548349) (lf 94569274638376) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 1130538757541249062) (lf 1810635) (lf 1810635))) (node (node (lf 900812294115631238) (lf 3195149) (lf 8707908128071660404772) (lf 900812294115631238)) (node (lf 57727112241161) (lf 13690830915) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874311) (lf 9372080991117006307372) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876131) (lf 5534689829625983565832) (lf 1876131) (lf 1876131))) (node (node (lf 18143082815497) (lf 3342663) (lf 1153052359779008582) (lf 18143082815497)) (node (lf 96218744414351) (lf 6346436645261274316816) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117504253868195217548) (lf 123159530176596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 7231790286609372577804) (lf 7449976939) (lf 7449976939))) (node (node (lf 10256632912558071889926) (lf 3449251) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 65425170178103) (lf 7527046284777389129752) (lf 65425170178103) (lf 65425170178103)) (node (lf 64327135043605) (lf 1130517865209397262) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 6789140490831622602772) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630585349) (lf 114852565098911132447113276) (lf 1062957271447273504) (lf 4630585349)) (node (lf 1466531) (lf 810742495423397932) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 7822239234749645635624) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 1130531062973005892) (lf 6241820701) (lf 6241820701))) (node (node (lf 15944059559941) (lf 3522841) (lf 8781695105466144456742) (lf 15944059559941)) (node (lf 128104447402121) (lf 17046683683) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 7896125293534955274286) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852630117) (lf 8559964864919107715080) (lf 7852630117) (lf 7852630117))) (node (node (lf 114358941237388) (lf 3539285) (lf 1153056760375722092) (lf 114358941237388)) (node (lf 3154452497) (lf 95667175669776) (lf 3154452497) (lf 3154452497)) (node (lf 12322920488879407054862) (lf 9298167931624653324364) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 68726792233005) (lf 8707754992490189996044) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7896026202252887867526) (lf 3539327) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 109961363914776) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907527) (lf 1130534358286712852) (lf 65427317907527) (lf 65427317907527)) (node (lf 16443547861) (lf 7674737328758622568468) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4765048839) (lf 9445881521099733975230) (lf 1071984262045827104) (lf 4765048839)) (node (lf 1368103) (lf 900827139535339566) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 9371846801737359360040) (lf 1613893) (lf 1613893)) (node (lf 6510338135) (lf 140754334302278) (lf 6510338135) (lf 6510338135))) (node (node (lf 112711552835723) (lf 3227943) (lf 8781587028970692018232) (lf 112711552835723)) (node (lf 11745468587) (lf 1135019264605519939) (lf 11745468587) (lf 11745468587)) (node (lf 7181279307) (lf 9371846808334429126708) (lf 7181279307) (lf 7181279307)) (node (lf 9003074085041038983332) (lf 8560027915313891016712) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 29139004465171) (lf 3473761) (lf 29139004465171) (lf 29139004465171)) (node (lf 8929043885775664726162) (lf 123154966773776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 891787497707888648) (lf 44535388905489) (lf 44535388905489)) (node (lf 909415) (lf 1044913185855111182) (lf 909415) (lf 909415))) (node (node (lf 10330428900450345598984) (lf 900827137522073616) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1405154423310975000) (lf 6641584557038233780252) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122609976533143) (lf 138001997414432) (lf 122609976533143) (lf 122609976533143)) (node (lf 13798732086116386390070) (lf 891795194289324054) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 40134926082057) (lf 3326211) (lf 1153012775078117412) (lf 40134926082057)) (node (lf 127005875298439) (lf 1008905283517022260) (lf 127005875298439) (lf 127005875298439)) (node (lf 5839069255) (lf 7822239236948668891180) (lf 5839069255) (lf 5839069255)) (node (lf 1585320401457348640) (lf 1108015258960576620) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 9731956875) (lf 3359035) (lf 8707908145663846449220) (lf 9731956875)) (node (lf 130304812884133) (lf 6641512492847125954576) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 7822338321638029361206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 1153029265873731592) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626131) (lf 3375473) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322573461) (lf 7526974227183351070744) (lf 134702322573461) (lf 134702322573461)) (node (lf 1008921229187940496) (lf 1130511268005314572) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 909421) (lf 1153052356020912142) (lf 909421) (lf 909421))) (node (node (lf 18143888187405) (lf 13087473688) (lf 18143888187405) (lf 18143888187405)) (node (lf 516147) (lf 112160655638556) (lf 516147) (lf 516147)) (node (lf 1745049) (lf 1130512369127571492) (lf 1745049) (lf 1745049)) (node (lf 17249001717) (lf 1153035863883120662) (lf 17249001717) (lf 17249001717))))) (node (node (node (node (lf 1204359) (lf 1024123) (lf 1107976775717404704) (lf 1204359)) (node (lf 18143888220177) (lf 963859940924637212) (lf 18143888220177) (lf 18143888220177)) (node (lf 4094009373) (lf 6641611585233067819048) (lf 4094009373) (lf 4094009373)) (node (lf 2056415) (lf 1130512370469748792) (lf 2056415) (lf 2056415))) (node (node (lf 1006739467) (lf 3244303) (lf 8781713118765142343716) (lf 1006739467)) (node (lf 31338833158153) (lf 14227767363) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 7896026214343152943150) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892515) (lf 6789068426640514777096) (lf 1892515) (lf 1892515))) (node (node (lf 2214731785) (lf 3440973) (lf 8781713142954398154832) (lf 2214731785)) (node (lf 131404458746023) (lf 92368640737296) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898083468) (lf 138552827412566) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 891789696731185164) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893331) (lf 3391869) (lf 10268893331) (lf 10268893331)) (node (lf 30239992635415) (lf 9371720692151699734552) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916741) (lf 1130538755930636302) (lf 14295916741) (lf 14295916741)) (node (lf 68727329300565) (lf 8781388850795878055956) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 2483200005) (lf 9445872513900345131196) (lf 1044943972181000224) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 11543273516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564847) (lf 109962437656616) (lf 1564847) (lf 1564847)) (node (lf 15101305045) (lf 1130538759554515012) (lf 15101305045) (lf 15101305045))) (node (node (lf 42333143932933) (lf 3473693) (lf 9076861025044543668262) (lf 42333143932933)) (node (lf 128105521160329) (lf 918844288233209928) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027399365) (lf 100067638165556) (lf 14027399365) (lf 14027399365)) (node (lf 7852564517) (lf 828737101985218568) (lf 7852564517) (lf 7852564517))) (node (node (lf 1543675923) (lf 3473751) (lf 1543675923) (lf 1543675923)) (node (lf 368681) (lf 98965710602256) (lf 368681) (lf 368681)) (node (lf 5436448841) (lf 16844587035) (lf 5436448841) (lf 5436448841)) (node (lf 139104127590605) (lf 1153035863212032012) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 31337759301653) (lf 123158389325859) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 123155503644696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12617996332616565440534) (lf 140754333892628) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664461493) (lf 8560226080294565445652) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13355786375) (lf 141304359002337) (lf 1108015258624950304) (lf 13355786375)) (node (lf 88859811120685952419553314) (lf 819754099167117364) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681079912863791333380) (lf 9298077839840896450600) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523604055) (lf 1130534362313244752) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552966797) (lf 3244331) (lf 1153049060304551992) (lf 112711552966797)) (node (lf 15772016811) (lf 1135023662652096579) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 7896161325630509187124) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 6789149491433807593480) (lf 7047274535) (lf 7047274535))) (node (node (lf 29139004497941) (lf 3162467) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638464533) (lf 9371846788543219826704) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223433) (lf 1130533257969762312) (lf 6510223433) (lf 6510223433)) (node (lf 8523735147) (lf 7674584203072756809742) (lf 8523735147) (lf 8523735147))) (node (node (lf 10268893333) (lf 1008885487811190800) (lf 10268893333) (lf 10268893333)) (node (lf 101717107875993) (lf 7822176177757792567324) (lf 101717107875993) (lf 101717107875993)) (node (lf 14430150857) (lf 129749620097051) (lf 14430150857) (lf 14430150857)) (node (lf 16577880247) (lf 1107967979624333334) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 79791760605869320014209030) (lf 3482023) (lf 1153022670682914852) (lf 79791760605869320014209030)) (node (lf 8486322021408760414342) (lf 12214362166) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6912794631) (lf 116559775957036) (lf 6912794631) (lf 6912794631)) (node (lf 15101321425) (lf 1130538762373087342) (lf 15101321425) (lf 15101321425))) (node (node (lf 11745239183) (lf 3350935) (lf 1153051260133146692) (lf 11745239183)) (node (lf 1062952877763674276) (lf 7526956208386795044880) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724082829) (lf 112163608428616) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266164902) (lf 8560226073697495678984) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108525703317) (lf 3178869) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025317) (lf 6346436649659320827928) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 1130533258238197772) (lf 14430150867) (lf 14430150867)) (node (lf 7315726417) (lf 738671705165398036) (lf 7315726417) (lf 7315726417))) (node (node (lf 85837127663781805736280084) (lf 954852741401444376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124558540946620442) (lf 138548935098396) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1646745) (lf 1130534359360454692) (lf 1646745) (lf 1646745)) (node (lf 2105591) (lf 747687700647411744) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1335435) (lf 2072827) (lf 936849882931986464) (lf 1335435)) (node (lf 1297054836503805968) (lf 13087604776) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12685058205) (lf 6715425583125804515368) (lf 12685058205) (lf 12685058205)) (node (lf 1126021967398977738) (lf 1130534360702631992) (lf 1126021967398977738) (lf 1126021967398977738))) (node (node (lf 11476787339) (lf 3195157) (lf 1153022670817132582) (lf 11476787339)) (node (lf 7046897705) (lf 14362001475) (lf 7046897705) (lf 7046897705)) (node (lf 12101532530700077023240) (lf 116559910174766) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1990851) (lf 8559955857719852957704) (lf 1990851) (lf 1990851))) (node (node (lf 82209907356971112272592904) (lf 3408207) (lf 1153056758496673872) (lf 82209907356971112272592904)) (node (lf 1071961176664260774) (lf 9297915697060171284496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7449747471) (lf 139654889193596) (lf 7449747471) (lf 7449747471)) (node (lf 1941613) (lf 1107962482066194444) (lf 1941613) (lf 1941613))) (node (node (lf 12282175639) (lf 3506557) (lf 12282175639) (lf 12282175639)) (node (lf 93696104703966975552176150) (lf 7379508360984463310872) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443416773) (lf 1130493676355878932) (lf 16443416773) (lf 16443416773)) (node (lf 13724904574675183108148) (lf 9002758786880050085908) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1006706695) (lf 2089087) (lf 140750776483872) (lf 1006706695)) (node (lf 125905692598437) (lf 954870334929666092) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 123156577386536) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 1044943972181000219) (lf 14832804045) (lf 14832804045))) (node (node (lf 81000833945388945089052676) (lf 3178789) (lf 7674728341350577111096) (lf 81000833945388945089052676)) (node (lf 8560118005452542083208) (lf 1135017070347386952) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13490495625) (lf 112162266251316) (lf 13490495625) (lf 13490495625)) (node (lf 15638241477) (lf 1044909887320227848) (lf 15638241477) (lf 15638241477))) (node (node (lf 14161191059) (lf 3440987) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 9371756716550672252944) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 1130481580922486792) (lf 6510223433) (lf 6510223433)) (node (lf 1135037413930598604) (lf 9076861010750892507148) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 18143619751945) (lf 774698305241579536) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339772813353) (lf 7822338305145354944536) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430134471) (lf 1130534358420930582) (lf 14430134471) (lf 14430134471)) (node (lf 2023543) (lf 8707908119275567382548) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11208417415) (lf 3162371) (lf 1108019656671526944) (lf 11208417415)) (node (lf 100617059377319) (lf 13087703092) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840344261) (lf 95669054717996) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843423) (lf 1130533264412213352) (lf 1843423) (lf 1843423))) (node (node (lf 918828892453707914) (lf 3391797) (lf 1153052358839484472) (lf 918828892453707914)) (node (lf 3020201997) (lf 1135030262339436640) (lf 3020201997) (lf 3020201997)) (node (lf 42336231399437) (lf 109963377180726) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798631) (lf 7231952413996934955016) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801187861) (lf 3342691) (lf 46732801187861) (lf 46732801187861)) (node (lf 93089501971846011145191444) (lf 9298113855443775946768) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709085556937) (lf 140754333794312) (lf 123709085556937) (lf 123709085556937)) (node (lf 139654017663206) (lf 8707754993589701623822) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 101715094446217) (lf 878287699444989976) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622761) (lf 95667980976156) (lf 12416622761) (lf 12416622761)) (node (lf 15101255833) (lf 138004682096672) (lf 15101255833) (lf 15101255833)) (node (lf 16577781975) (lf 7674728322658879438870) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 110510650499207) (lf 3211529) (lf 7674737337554715590692) (lf 110510650499207)) (node (lf 31338833174565) (lf 954863182198366262) (lf 31338833174565) (lf 31338833174565)) (node (lf 963880284776317062) (lf 139649520484396) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 17248821457) (lf 140754334679156) (lf 17248821457) (lf 17248821457))) (node (node (lf 1187857) (lf 3227973) (lf 8781587036667273412678) (lf 1187857)) (node (lf 1062952877763625100) (lf 6198808649475800924176) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323589) (lf 138551887888456) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257865) (lf 9003056017858387312648) (lf 15638257865) (lf 15638257865))) (node (node (lf 954848893111279762) (lf 3309941) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 6936804533563976614036) (lf 7379454317788934766616) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 140754333827084) (lf 14430134419) (lf 14430134419)) (node (lf 1657385143260479568) (lf 891794094777696276) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 121506572181645) (lf 756694358065217564) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056381) (lf 7822338307344378200092) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 1130504672680280102) (lf 761931) (lf 761931)) (node (lf 17248985321) (lf 936838887815544864) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 873787397950750854) (lf 2072701) (lf 140749836845088) (lf 873787397950750854)) (node (lf 352291) (lf 954870334661230632) (lf 352291) (lf 352291)) (node (lf 16980091037) (lf 7822230227550390878248) (lf 16980091037) (lf 16980091037)) (node (lf 8389402717) (lf 891820483057057819) (lf 8389402717) (lf 8389402717))) (node (node (lf 15944059559947) (lf 3326231) (lf 8707800042780114944038) (lf 15944059559947)) (node (lf 92919941079177) (lf 15033983072) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 139649654702126) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726437) (lf 6789077433839769534472) (lf 7315726437) (lf 7315726437))) (node (node (lf 114908697043081) (lf 3375445) (lf 1153052362060709992) (lf 114908697043081)) (node (lf 8781505959233624260750) (lf 94567664025616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6375923727) (lf 7896161338824648720460) (lf 6375923727) (lf 6375923727)) (node (lf 8389501005) (lf 7674674273965792755724) (lf 8389501005) (lf 8389501005))) (node (node (lf 14429642899) (lf 3408255) (lf 14429642899) (lf 14429642899)) (node (lf 101717107859607) (lf 9371756720948718764056) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 1130512368053829652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576181) (lf 9076626827968315326484) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2617368583) (lf 115457101795695841518534718) (lf 1098992666072973344) (lf 2617368583)) (node (lf 8412526040113757855906) (lf 1144008871808360492) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 7822320299542938452008) (lf 1614019) (lf 1614019)) (node (lf 14832738461) (lf 1130537660177088582) (lf 14832738461) (lf 14832738461))) (node (node (lf 95117487743115) (lf 3309861) (lf 8707755016679445807160) (lf 95117487743115)) (node (lf 3154485291) (lf 963882483530252364) (lf 3154485291) (lf 3154485291)) (node (lf 15638012041) (lf 138550545711156) (lf 15638012041) (lf 15638012041)) (node (lf 15906676901) (lf 6125057697579801018376) (lf 15906676901) (lf 15906676901))) (node (node (lf 945853788350218387) (lf 3318163) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16308936883) (lf 109960827043856) (lf 16308936883) (lf 16308936883)) (node (lf 6510223377) (lf 1130494775062216712) (lf 6510223377) (lf 6510223377)) (node (lf 9298226494919463764140) (lf 828740400520101902) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 84626873552489231146975240) (lf 10939924496) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1405154423445291048) (lf 8265105198911463276568) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 16577650887) (lf 138001057775648) (lf 16577650887) (lf 16577650887)) (node (lf 69826975162455) (lf 1153052356423565332) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 40133852209157) (lf 3227907) (lf 7674593222366639472676) (lf 40133852209157)) (node (lf 127005875314855) (lf 918841538447507508) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026932878649893058) (lf 7379508371979579588652) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1843297) (lf 140754334580840) (lf 1843297) (lf 1843297))) (node (node (lf 3154255887) (lf 3178809) (lf 1153030369411907652) (lf 3154255887)) (node (lf 95119232770189) (lf 1144052852273938499) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 123157516910646) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 1153022668803866632) (lf 15638257863) (lf 15638257863))) (node (node (lf 83418980840616371656237060) (lf 3260777) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716973740181) (lf 6198808653873847435288) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159329734856) (lf 1130485979237498892) (lf 123159329734856) (lf 123159329734856)) (node (lf 139654017630382) (lf 1153049057485979662) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 828746454143238280) (lf 878300893584719896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516157) (lf 7527082315773431414812) (lf 516157) (lf 516157)) (node (lf 1843413) (lf 17181925408) (lf 1843413) (lf 1843413)) (node (lf 140204310323383) (lf 8707754997987748134934) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 110512261177481) (lf 3326217) (lf 8781587017975575740452) (lf 110512261177481)) (node (lf 2751782921) (lf 13422362691) (lf 2751782921) (lf 2751782921)) (node (lf 1646665) (lf 9298113870836938735660) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 6789032397843495747592) (lf 1892581) (lf 1892581))) (node (node (lf 1140973577) (lf 3162439) (lf 1153049061244076102) (lf 1140973577)) (node (lf 3154436111) (lf 85771570872336) (lf 3154436111) (lf 3154436111)) (node (lf 130306155323533) (lf 123158993305676) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241449) (lf 1153051256106614792) (lf 15638241449) (lf 15638241449))) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 8264898033328603856920) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135158341) (lf 1130494775464869902) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 1098959680723746836) (lf 16443662515) (lf 16443662515))) (node (node (lf 120958896808076) (lf 878301993364799516) (lf 120958896808076) (lf 120958896808076)) (node (lf 1466539) (lf 9298113862040845713436) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 1130531060959739942) (lf 680011) (lf 680011)) (node (lf 16443580601) (lf 140748494503968) (lf 16443580601) (lf 16443580601)))))))
set_option maxRecDepth 524288 in
private def p41163 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a661c4835324424a62960c0130d82165c23052bf927e232a95ec60d0a094aee34f86f48b7b1b8c3f286910ec116e62de85b90c2d4ae64039084a56f0c0412852b58882128423052b380b646f2481c437008a120c2d592a91206062a958c1b31fed4abe3608597246544fe21f913ea55b0e4494c52ab88fe127437a86a320e5062621c84710312240e44e8902a5531b542d58470a54f4a0c01e896100da4a9649f887ca547074c950c04b01110ec6374804f08f50ebe1d783f907614a7e08c9264a447086c9115299843a4a6294ec2f90eb9231e10e82ff04a20394463897f111d4a6e2e0847aa5331b3c0218252a52f110423a5295843a04bc0d7838904a64a4e0c588c9113b259444e5291855e12fc045438180aa11e21bec38107e60df28c8c05b23214a3e2df847490b31f5442c528da51a4a3c7fc828f20314a3e149829b1fe14a3675b8eaf05223aaa11ec22104794a2e1de83b717414a2609981748e83005406291448e7b1d04340873ca50f0fdc1f8884f10914a160fd813322894a0e36686f4a5031b14122527f8126034293ec3f124f7195c1055279885610bc138527788520ea2863d0c3218e1d8c8625275921a264448b527390321d72938c20924df04cc0bc526d82e60dea935c215172249a61918b84a4cf024c07a5265812603528add15b0c2d498e11192618dd609c292fc0f50592024c17a49a7934e23b61f788f111d923761ca89a1130e2372903d207042a084c5b1525d8126034a2b8c5710f09496e4c58970a4b321043ab5257844a0b2400f52558716094a929c2f90eb54946008869aa49f10e4023847092eb25944ba524d84461b9c34d524b843a06c41c880692493094c923c75f10e9491609d85b90af5490e15186e7009a09b2920c06b117322e491fc98b10ed234e4bf88d2a47b1d7c4ac523b8926121c6a452399c320d3c6d452378b1248d64c98923930e248a919c43f096e11824c7c69b10361e0430b486b931e21ac4a18666a463187c410522f886e113a916c98911fd48ae1c58c22845f086c1175229852a2b8a7b5c1b7036206f47b54821901e20823bec81b0ef9489e21b86a3091a113a912c88911751df63be8616a4470d3c352802f046148861e188df9186262446f521f8f6220c290ec13302ed486e1049219886610bc3ae5217898a187427252158cb60832909c65d086621228a0c42b2281484631b84550a0d483e20887271049483630d8662a417205c31c87a310694826301820aa40f2ebc1078bec906718f441952058a7a1d2488a477b902e20c4419877b0d761a6a901c2210d860dbc1548242a403106c0fc485d8016217442d51ff8e22134a8fec09509de03528f9c05923e547ee40c87cb108e182c3c251f98cd220f48fbc99b128147d64a288a5930e22928f9c4410b921ba423e51f18862212a8f7c6b708b547b635c82a10e0547ae111839f054a09ba8e4c6a5045d47162158208a33711048e448618622466c3768441034a11f242cc42d108919ee46f88e310b221844bd895f0f9219ec37a4007800e00048e251e9868610128f3c6370a15479619d83aaa3c7473c47051e1931225628efc133034d212e40c884aa3bb25944714477888211da8edc43f0442007a8ecc36506e610128ead1d50de9225e4c5889690cb21944bb51d79b1a185a8ead1cf12b5474e362845ea3a324fc47d51cf931622e223bc5c1094611da8e6c4a523971b7c8e051c98b82128c23d51c7826a1012460c37502f121a643488c0a38b1a8c37a918508a1470e2208476a383110423c51bf8dca1bb418b51bd888246ca8ddc3650d861dfc3da513b8d7e1cea48cd13b123146e63858756a36f23e44c651b5903209c437386eb109546ce3768478a3631bac13751af844609c28d6c635116146ae20d912a922b24544ce8940a35305a400f51a782ca007a8d2c2c7063544ae31d912aa347110423e51a1a31a19a28cfc441233b1bb423e519b84461bb4138519990a22134689519791ee22264bf888891f3267448a415d82ba23e444cc9651131465640b8832a327262c47a51918dda09ba494c99d1251463e455894290df21bc48c518da26e250a8c5c929133a2632498c94b126121b6436892ca31323ec49f88bea26318fc898518791b2261c45651838c82460a422c8191089461647a898b12b5460e20f81fea303109c649517f8e161ce28bec8d9130e264a8bdc86d11ba0e528bcc6e30ead45de1638316a2eb0b1c399823705dd45ce34586910ead45c633f86810ead45be438899692d721bc4b55153881e454a8b6c99b131945ae40886510e9220e28b4c3ff063d459e11282270809459616382f2a2c7205c20e87351069450e4079142915726444555161846a457e20a82eca2bb03cc105515b8276082246bc99111ad456622184450c2d455e2b5858ca2ab15ac2d851538c5a1c8441251518676453e1638415080945360f0862d03dd452e0a081c2a293105c8a3c16d03f945160ff81fb082e05e28a1c62d104545060cb8208a27f1b04230513d916e1d7e4c488c28ebb1d74344875e929f21644a7867ca27725b44d151398266007a89bc991131d266e4ce899a90e7266c4d1887310de263448c8825226b17dc2935133882a0bba898c0cf1163106c0ff487190e222c2897c53d225b1924334512b82de07f2336c4cf0a0919ae33685f30cd5) (q (ReplayFast.packedGroup 6 0x37a4139896321061bd44ad895912be262c4c4896512a223d442d88ff11c6113c22884710c4613142c085a70c0224ec4a588eb078a0f1c1c283870f7a0d340a583ef043e002c161867c92c709cc930490386d64abc25b92f8831341a47c5907706d6258c82f804d0312240a4b1d07b050a3b12481cf8b025e41a41b5907b052e3b1482f896316ee12dc839890308f9258e2f7907b20d20a5c61741899f1604bc0bf906920f641dc36682731e3a3b1482f8963031216ac84186eb25fb088c93c820492c70dac7c5906904e63b1482f8223025e41ec5d384b712c53b1683d92bf25323b148415261806241ec35186cd08724bf437a4963a0e6258c481908310fa498297ec95b131623d422885871d89240e1c6890292c741ec1c1825f1206258a78ec36b010201ec7c5907b20ee1bc41598f1d25fa3fdc7a78103167d4bf61b5807b025e4bf4982831120fe1dac83d5305844641ec3669261210616ac0c452fd84ae499a78ecff71e3a042c59f52e9a57241a23a0c63f0e810e8611183a0a51f1ba494752c7928624864c88920a56f1df430b813b0af5467e02d919ea557161c92cc43708a1492e10e8252a367087436792e8a33b03e40354ec58fd642024b1d259210521f618892e488fb4cc4841436ba5720daa23ac21d256d0dae1b58441265a3b1483d829920d211d42ec85bf0b82176c8418fd3036a0e345b991b325f911d68348ec5258e0dac220932d1d8a41ec14c84751f16008c8ce887d08fe178c24e9073260a1fac841896300da00d423e487da33a110443e805908f54676987907a90fb008c834844120f60a647e9803910fa124483992ab264d21f6220907b053201b443e893f11961dac995907f0dca11ea23ac36b08824cb4762907b0532492c23a9307006a00ec8ce905ea60f1274839802720f611fc14c806d12c6421684187ef210911d6220907b16ee1244839859908c219fc23a524b86d611049968ec520f60a642f385ef039e3f4c7fb8039021e492c983802700aa41cc23d867f08c1492e220907b0532043c034887d127e232c995847b0d921ba437690832496417a995d07b00b6015482f92d91e9d4c9e23d930f8dca4b963b5907ea55741ec02d92c120be4a64840496390fe23bc4b192aa925b24b44c38936a55741ec14c92aaa5b31b3c9624b7b80aa468a1b5cec520f60a6483b848b007a2dec4009081266a258449f887d25b200f421c87f5210641ec24582991002420499a8959131223fc9548fd30d9a11c42d08961127e21f499788c302660dac0bc83cd2656069c82f8051258a3d3a5bdcec520ee41ec245932d053241a49878fd3264e4b945bd85d926654b9683d848b0532008c0dd92a70d4242043fc908496f73b1483492c716f50dae01e907b09160a642cc836b20e64b949415325821201aa5bdcf8b1d8a4cb483b9069261e3f4c993803d20f6122c14c86f116ee2df499285e909822dec3268b7f088e15ac30d858b124226444a18662a64f41ec762907709161b349968299035217bc99781cf10fe3e2c7fb88ef0046043c4b192a716224aec34e86a3025641f49719072a61f00f483d848b08720a640da93272552420c3f590810d424a0c4b0893f10fa4c3a99ac6a125054cce9638b7687431bac1d048818a4e024448b899111014cc63759258a65f06a483d848b05324c3a92cd07b0ee21dac83e908520fe1c2c92c532da0f61bc495c82baa65741ec36582990872122c01e8471255216847e98057034e04cc96ccf8b00464b6403652e5804e41ec14c8961127e21f4972806aa653461494152aba0f61b2c95551b380b646ca993d07b09160a6447f898910ea4c3a992d07b091610e42be859906d641cc0138451247e01b2991c8cd0cfa23bc4ab529b80b24a6a990c44100b2172423d529580864a5246fc8df07894c7e36d8702a63b1adc91985e701114c6e35685870f2d4c66141838b24424952446c98911194a4e01e81ad025e0e442d59293259d4c5e0ec8088a5931adc9645315919a1e5c4778978a5cf011c97352c98b324b22473c99d11ce0fba989c36b246641ca988c7130eb54b1610e827f25894c3e972806ea61b10bc102530b86d64b32984c6910eb54c1e0948b0ea60b3e2c834908106fa0d4c981c587183d4c061c492cea5ff0764042447988821b7c2568478a323088c8c852fd8fb60eba97dc1cb01114be67c5906921020df41a98b96911f25fc44780e4a5ef10fc23052f59f164bce0dc8ff6a5cf4b3c92a838325ce420a978c63b03f54bbe340875a9137262444d52e98712094a971c43f25d14b7648292dd0f910dae2cc859b25c641ca1afc36b06be101292ac21d24a94bb6097818aa5371b7c22084a925354bae17c80f4a57f10e41c892a9259e4afc48252e98a06117a280c50109e2185a973c5c3034d4b960878ff6a5c71ab484052e18f961a6a96fc8ef13094b7649f898291f7088c137486590ca23ea96dc98912f54b660db8ff6a5af087401d92558dae4952038c70b0e7501be037800100e10e861d0826ea5ab10dc0138450a5a71c2c3ad41cd839a477a964c43f25914b461678404a47f48fc47a52cb843a1b5c1c88252a0f74b2c83d52cf843a1b6412951eb8dc247aa966c57d0b32114483952cb90064212964c4b508c1492610e81b50712492403752c7837a3fda962c2ff04a14b0e219865d0411) (ReplayFast.packedGroup 6 0x2a431c8630015219e433800aa0bf1a4439c4ff78dca4a5a7e9c1dd25213e2e02392ce870311041c04f4f844649e26f5c221250115c640d857096fb111492249718caa4a1a4b1c44323fd20ce40b883291eb0a44911447780b211da471c43f23dd21f602c919a90931b848f6478590361e12168c22505a1210e40c8842908f2064423483590322122136c22304d909ae111826a89a7110c269424584420912121c221048508fe110823e848308841204269844609a222ec43f08b9118e21f84628e2b207438a4831902e20c2417c817105d20b640b882c88f7110423d4347844e0d1a2bdc4450af519ee40b883488d3104c8a1445f887e117a22dc43f08b51146374932086d7015c8f542c39032484a138c43f23a509be31e9162800f13e422f400587fe0fec1d5400192c641dc002836b12e2011c82f907b00020a5c834839f009609cc111826f0dce4b92000c96320ee0014023905f044601047a7836b12e2012c0008271000e41a41cf8468800f09c4000896320ee0014023905f044601047a7836b12e2012c003838308d1001e4b8887d02660dac4b19077000a011c82f84510b42001c23f804b00020b0c8418fd320f61b3433d83bf0692173c0bc487d9fee00047e98f8b03722dd2228c96320ee00140208f4f06d609c47fb80011fa6011c82f822312e2012c228887d073e41a40dc8f8b0266039c077801f0d1a09b243ec22308d303bc134445188da2df2138c36b12e2012c0008fd30105001e0008fd306d64a844b84001800217641b5896320ee0014023905f0546088c0208f4f12e2012c003845108d221f409980e701de007c346827090fb3fdc1b5896320ee0014023905f054641a47e98f8b03722e9a234c001034a25c2228c96320ee00141b58ff71fa6011c82f822312e2012c83d848320e6114421f859908ba48cc35e8dea800f0dac7e9897100960212000c36b12c641dc002804720be0a8c8348fd312e2012c7fb800700fe00040d381331f1606e42288ba68003258c83b800506d6001c03f804720be0a8c83489711fa63fdc000843920f60e0c8d88469174e4a0c0dc895b12be3e2c4c58965026623d447192cd23f111a64b1907708d20012003c96320ee0014023905f06d625c47e980411e9e3fdc83d86cd0096021423f91b1096e4a0c839895f000e25942be88e320fe069c00a887d01e941fe4b19077000a011c82f836b054641a44b88fd300823d3c025838304ae0efc1e280f5069206e400a81791f1511467c58fd312c641a40dc84509fa70dac0e989709e3b063c00f4de981ce007a4bdc7a310a90bde31d817884a71b3c10e818904a50bc617883f505ed25c66f4836b12e201347e9804512f641da6f4c36b12e20134002897b8dda12ac8e049719fa625c482f430f8c020fbc187893a92e3010c002896386d641ec3b5907f0956254602788ff8dca4702475c04f23790ec625584410b7e0ec2461c70b0e6d1c1636688c323c24a0a230c6bd25c5001695c8004829710a48a84005829641dc83d9069000a11fc241907325ea0dac21f906903521664230845d0d0e1af478e923c800b0014834814b20ee258c97a4005829606a483d907706d6417c111804d000a11fc241907301120a8c834870525e91f1e09c81a68e0b0dac0d48085087e1664230845d0d7a37ac91e430f929623aa002d05f23664ae400243098546013411192430dce0c241878de8800b41a47c5897106d601340a581a920f641dc3668439052e4a0c4ac898911fe11c42d0800524c2420a002d07b20ee1b3421c8971052e4a0c4ac898911fe11c42d0895f12ca238c4bd895b131623d44a8814b03524aa47e9836b009a04cc0d3838320f60a5c4b883bf069205e42cd930b210200143bc867d0f8e1c143a7883720fe4a663738756a4c311f491ed2b11fa511f6099847ca3f30efc8f8c34902f146ce95c814b25e641a28d8c36b20f61a843519081255e41ca1d0c04d05460e82466c8ef1199421614291b29187087421c88c311fe094c238838320fb16840d34ec5885e082a23ec3a7034d052e0a5907720f611f424190730b320dac91986bd1d893c760258deb01093b1683e877120f537ae099921d003e032c31f84d10a1537a6137839b8736101223ec47d20be4ba44b1c97106d6076483d86cd050a1bd44ac8989118646cc7e9804b02664b9a23ed2b920d2258c7e9897120f61b3421c82970dea25644c488ff255211f24b1c36b009a25c483d86cd052e258c37a497186d641ec34e86a32625258e83d829702660dac0ec86cd087225644af898912ca23fc47184710b42069c1c183c4925b12dc951414ba572052a481c65923e1238604c80f48b0b192c8fc414ba0d23e2c83d90770d9a0dac0a5848320e64abc840845103a63f4c09785852109227e14292988b0b1de41c685ab03161f2496f889e88a33e2c834836b20f641dc2419073255e42041a9837d0de2114482f828505662dc2228d08506d611fc83d9077090641cc026808904e641a495790810d421de41e388e113161dc44b8907d0f2e1af42be9232889f00c421c895b12b2262c4c488f511fe113c22884710b0a160442dc64d098a0e1e300892d0b610e161429255031348f437a414b9f160dac0c48fd303a6240c839906920ee052c834907b052e2dd2161c223074e46c20a5c03120f61a8c36684391bd6))) (q (ReplayFast.packedGroup 6 0x121c88891bd224e19dc2b251bd8d9e09f407b811d023e3d8c79b9085811e231a4aec44f21da4abc89286a1096e16e485780470d9e09f437a825312b225741c4875f116a3fac842916303a6012c38280f71ec604cc08c8fb91e6e413c0f381b9042d113e2dc90af008e1b3c13e8e651cce1a8c241928304a60e247f5844f03a6012c38281331f7116e698e911b0b7223ae25d92f88b734c7488d8297237a399473392bf053e424410d86a50b720d441a791251f724abc0ec859b21da05e4019812d02663fac47584370d9a120c022928312b625648c9885d245a48bc92c84c908e2188c2b5864d0b1a2e0649188e88b734c7488d92bf053e4244352804d170216e47dc4b81a57e0a7c848931d22360a5c8de804d11ea22f48ee930f010a4be4848811f1e6e0bc482782d703722e0295fd1bd009a4c5c7dc92bf06a60d3c8929091269b1b0c12152bfa63a446c14b8c19237b4afc8de87fd223546f695f92af21da0d2402683b5052e1a8c8de9091053e4d5c88184832506257c8ee930f01124d64041530f83520f1a8dec6a3009a4d1c98791bca57f0d2402683b5224a4afc848837d05121abc9a682a722364c3c2dcc5b9237b46f488145b9809a4244144934d054e446c98792ff03b239a49a390ed0b3248cc22e867f26b6121c888811d0ab613ac27a85f10b724bf29add28312b6473c118802b26263cda9a3c03309064d1c118530f88fe12ac25b910321da4a0c019930f12b54d360ec9317010612ac25f910326b2446a95fd125069201341da8e69053e4d3488d82970d424d5c88186cd257e4d6404481a90bce0f1c8ee895f0dea120c87686c524654d6623f84bb096e444487692f51e6e046498c52bfa57e021a9abc29f009a12ac3769191254609b419d842907594d5633f91c0a6a719fc1205351882a45929a7c0cd0a11064e0c9813ea627046408f93131ec5074602581d101114d36156804d266d4d2e35c8240a6931dd488d5347a39e256c94153278a2e4c9a9a2c34f11ea478c1e3534385ca08f2475c8eb22054d0627c9110a67f444487686b7000d4cf63b59326a6734ce488d533ba5f2446a99cc76b22414cde37086b9266723ec136824302960902998c6c504854cbe1fd82f2a65b1b14120532ba626440a8eac8f50d4a4752982c38925c94216982908500963faa993c8ff22414c862909102a63b200c89353198a2a3d8a989c51522214c3e8e7823088f3013c23c530b88561012982c08503524abc97f81d326094c1e1da83af071230a2982cfeb1f72227c892530182da105c31f81fca5f31dd488851f180664964118857d23e1143e367828704a1142628486070a1d49863af92eb1f160054930408d8db2011c10e84390ebe48b49758f8b08e202340c18856a5d71b64023875f25d6094297ac6a326524572979c3110dce46ba6f4c1331bd14ba61889072a5cf10ac1d6522792b6464c29a9226a5cb04bc0d78186a5c71e6434d52df8cce220c4a152d9868615c2967c99f10794b368c9922ea58b0b3c34d430f83b20c3a95fc5ef01054ae63448736a32f1b6c969488d8d52023c01682db0172465c91740e5911a039295bc4db244d0c3e2be817683d710b420241e983d207ac18752b1a2e61f92954c63310594a9e1fa81fea543010c84252918dca468a943c4332503197410552798d461bd2930c383034d49260b5813ea48b1a8437a515d805a4572921c515000148f63569258a447166497b521f85fe094290bc60d0cf1484e19e813ea41f179c97b51ff868204fa83bd07720d60a0482e51f98c7e07ea8f7c657040d47b63508252a3d7167489f51e1809e470a8e9c04f1339472615386e10e0546d632e820ca367134404d51b190c6232a8cdc6b30e05458e01f82ff0d9e09428aec4dd244d454e35e845ea2a31bfc3f987fd0f0a1a6a8a1c6db0e0621448b85083817a007a840c04b03a6021283fc42b24f541ee31a81faa0ef0a5c13e9060a0e71b9c13650698dda11ea4cec6df08f52646310866690e7203c439498ba2b24ada463c03f118d262624592a6930f0a0c92443858d9e0e124c0c4b5263925fe01d931892db088c8da4007887e001a23ec05708f9259601b92d892af00ec9624955808e4afa4a9c4392551252e02393009293086c8e4493f901e483a49ec817243d24ee298921683df07840f74827901e209a119c21b046508b610d822c8463086c11841f183c207c20f9c1e103e507b60f081ec88a710dc2294255843a0952126c21d049911c621c847084a30874128424f843a093a49cc42f22b920fe408883e9077204441d4839902220e2478c80f22a5208e4078822904b203c412483d902220f2098c8f1026102464788090916723c445948a791e2229a448c8f11121224e4a588929237252c4a449139296246a477c94b1225219e477886691cb23bc472487f91de21fa431c93f10c5241649f8904922325b4488490992da242246cc98711b1220e4c8888287df26441f7485f9322217a486c991121922564ce889491b7267446d493792ca2602162c97f058922d64bf88b4910f262c44348579312215a33ec9570cf924d64aa867c9267254c33e4601927a1802474c9370c01233e49c8600912b24cc300489392761802441c9350c010fbe47483ee858b233c1624131912a04c242fc8930261024644180908017217c005485790ae) (q (ReplayFast.packedGroup 6 0x494c12840b7811a3bf40108887239e02dc9b1823103ca434c1a481db02f9467623f919ca60b1a2c984519d8a3a42bc0468efd1ec621f488d86cf050e46749b8887490fb4b24252cfb9011a3bf498c90d303761474857828300463d8c01b84a52222040403488750ebe487c7b1808d1dfa00dc28e90af1f72008c98c90d3050606ec2529111020201a443e8feb0db21b3c881929b223521f643a889b260912967dc808d1dfa4c6486981bb0a3a42bc14180231ec600dc07f82ff10fa01a488d88750ebe487c12686d90712440c7f584a526d94c667dc931910fa446a9c6d3871ec54e2e36292f6a71317048d1487d8a3a42bc0468efd050e008c7b18037045a03fc8b188cb254a01a403581ad0926122c7f5911122061b9443e5387811a03f477e533da54a01aa8f8c6b123e1147628e933c8eff1dfc1a35385887e167400f8463018a05ea9c1c3c521a54e06136814b11f54aae34e86c50d864aac876537f80ae0e7c47d537d895e44429bdc6c306ea090a97ec6e725f9147611686e70a3a440c02d92f909464702911c92b0b59449e24e92228a3b1474876808d1ec6145488884af224e19dc2af856509f2048228ec6cd011a3bf424582991ec603fc01b8e651cce009c351806b10ee21d428a851b0a3e464c9169111245e11c426a851d013a449c33b81210ac5171e2e391a2a6f31a949ab53778d8a118a389c09512c50b4638982d0a6bb023477e847f090a4d743815375804e01b29b9c617026e15ea99fd2a512c2023477e933b89164a0a8cec021006e467299cd185245d47368e79356a3970abc03445bb8b7616dc30b5121854a01ba116c22d2671255e088911091d702349a48efc8fff02340888efc8a3b1a8c99b45178b321172116c08d1dfa08b4152c10f209d08b628b93132242023477e8e6912ae440c01e82a511d6121479b90ed00424b247dc851d10ee21d48e7875f08ea42bc02991cb21220b5c9ab822d0d5e0d3c3ff451da5923ee40468efd1e6e00849a48068854b44844ab91030da2023477e803d2626147487686b7054a42bc180851304a2444446584b1254a001c03580211e6d0a9628e90ed2242255c881808d1dfa00f428b93131cd2014c8e582a50a264442152c6b70962001c79b808d1dfa4244012806b10ee473c17882d726ae08b460486af054a4494869834f23d63ee228ed12112ae440c368808d1dfa00f428b93131cca399c013806b0a321474289887710ea464c8e7875f245a11d423890af239a42443589357266f496491786230ad64c862738911119d47360298e6923970a8499b46d38b42468a23ac6d308e9255e890851726861db48884517a242023477e8f6323961d7c4ab90af0a2e1484888910300b647328e5d1cb21a64dcc0468efd01fe00dc989912110ea2214035806926ea3cdc047933b1f724cfc990533ba6ea3cdc23f808d1dfa4ddc87684852676440a9bbd3730d6e4dbc22f909109aa0b5c05c537591d6440c0468efd26774a6c99d5373811a3bf4012802321223ee49b7c2ab0d724da61b68242a397023477e91cb004e008c87692c91f71472e8e5912092af1b4c4ab536386a24da28e5c5170a42472c9b19110a397023477e80ff006e4c4c890852126de440c7f591cb036a016c03490af10ea1b4c9b8c75f12ad4dbe290910326db01648e5536b8d6248ba9a1c6df26854da635782308fff44943ff90d28e2b133c38a536786760eb29b2d1e307854d8e2529102a6c3023477e935f837a413a123c24721a63fac1d7838918450446088904ea6bb1adc8765247a48e0942989d3132236023477e829526b320248695349836e413a9a1c4a507014cfe0468efd035a4a6c7f552aba556449299dc2af1fd54c9e0468efd036a06b4869836d1f714c664029126a627023414c8efc9fa71bb413640fd81fa413a475c08d1dfa11fc2448485267d113e0468efd055f06c4827418986d24d0a046d33b011a09cc22790d303ba0224026935d215d0236046844f21a607740c49103009e12ac042811f023244449938f628313113c86981dd03121b3436c911b215e12fc15785b9809a02220c4c08d089e434c0c4911b26263f4a0c4c08d089e434c0ee88eb001a013402490af1ec6458c46291cf0eea444425d811f01160aa48488189090643b427c845d01aa16641698fb9005e25220c4c5b911d6013485780491ec606248b148eb811a113c86981dd11d64c4c04252678232499a046c44f21a63cdc9ac8feb263209cc15482af0546424488d90af05ae00ac3678043129222dc3af921f1ec601249a4847f095601fc0469102a6934c64139844f21a60a8c85793591fd6010c157911b0d9e0aa48488f3700560b5c4a488b70ebe487c7b1804903ba1dd4888811d01094c6679b844f21a6077498c91110976022c07b811d1ec6023c9a4804f009a440c85786d9118e4d76140935b9012446a9a4d3192222113c86981dd0976022298cc44f21a6077498c8089097e4d2298cc04f00924c648815359a6b24cee25d84bf26754d6679b92a3089e434c13982a9055e0a8c848911b215e1a949ab88b70ebe458c7b192f909760474840535780560b5c117444f889e4cf698e911aa61f1ff489252bf897e0ab495151bd80860e24925444f889e440c02784ab267925762e091e08b731a8c35090ed255e4492227c5b9215e113c87684b712ba) (ReplayFast.packedGroup 6 0x46c97c41118452028405b822d011a1b9402a91a305760ad49798111073a056632d82088223069497940a182b2023477e822d016e0634857803b2626028484880250ffe01ac43b91cf0222225c2548f3726ae4de4358911b093e43b2254c8ff045a02dc0888055112e024c07a811b22221dd425448ff82b2023477e822d016e0634857803b2626028484880250ffe01ac43a875f0222225c17c850f095312a488d47ff845a02dc08888970ffe23ae2519110822323fc0468efd014242440129313022222dc11783311855044661580f7220623fc475822d016e063485786d902b2023477e80a12122009401d93130ebe094417c8111222212bc876875d0866197442386770ac6135491788fd10d20c941174111811a3bf40888c2ba20623fc11680b7031a42bc36c8159011a3bf40509091004a00ec989806b10ee21d48e7875f045e0c9412848ff81424244352911b0d5e4c3a475c8ff223623ac888822d0db602dc0c690af02b2023477e80a12122009401d93130e061a7435b90ed0a8201ac29992cd10ed23ae11686db016e1c0c34e868122e223ac3ad80f7062615948a189658caa211a47fd2f901424244352808d1dfa009498988eb11fe22dc198822e91ff023477e822d016e0634857803b0ebe0cac28748eb82b2023477e80a12122009411680b7031a42bc01d9313162201ac08d8877239a3cda0acc0b7045a023477e847f112e440c24581592235225e02a88fe82b308b436d935c814308b40468efd0142056423f88ff2206122c88d86db055f1ae43814159814208b40ac91030dca23fc123c5d9234505660ac82af26b505660468efd11d63ee401182af22361ae411680b7031a42bc01d93131cd2434c12381bb00da21dc44b8965025a04e4121824104060d2420a815892cb08b405b818d215e1b640468efd007623ac7dc80232626434c0dd806d10ea48b423885a10ebe3e2c1c188772326091c157911b0142069c4b290ed130e4c3a4b2c6b912c9261e2c3923c92cb12d490748eb855e446c35c822d0db602840468efd016e0634857803b26264dbc12190d3048e0d8c1b8813312ca21d49b088eb00d9259611680b7031a42bc36c808d1dfa00ec9898e690ebe094417c820326221012157c08d1dfa4c4c157898718563ee49bd836d224a090c35089649857261c157822d016e0634857808d1dfa00ec989802300da21dc615836f224a1a844c44c2b811a3bf401191932556090a4c3c2af045a02dc0c690af0db202840468efd00764c4c7348247130e3ee4011806d10ee4a948c9889712c24aac92291251ec61a8c876824304820d241b28373233a080c615519d811a3bf401180b71cd2476c101812d02b3413c202815905be079c79b4f63a626023477e82af048e261c7dc8023131130ae04b91d90485261e0509313016e023477e937b02664494350898911d7009c01090ed1e6e024c8ed42af811a3bf4157844fa6be434a157c08d1dfa0abc1b693491f710abe0d4844f1fd60abc252c8eb1f710abe050808d1dfa08b405b818d215e00ec989813304861a7438240a1811a3bf405b80511fd60abc252911b01424be24b2c6c521da16a601389888143023477e80b700aa440c252911b091608b40c690af0db210e40288feb00764c4c06d87431cca399c296887d11963e2c050806f10ee21d491684710b5216940c1896521da12bc0758b1092cb464c01d821d004e1a8c42e9259245e13343118527110321bc46740a1845a02dc0c690af00aa440c0468efd00764c4c0288feb094a446c245887d11963e2c44080a1004e12bc87640a18a5a023477e848b0db210e401d821d26263994733806d10ee21d48c9922d08e216a40c184af10ba43b426686a3266e02849174881845a02dc0c690af00aa440c36c808d1dfa00ec98980511fd6129488d848b10fa232c1288f8b0a5a10e410e80db0e8639944b2806d10ee21d491684710b52060c42e904f099a0b04083888092cb023477e8027004243b479b86c5000d21f6989808d1dfa4a940368027004243b479b851d8d8a12bc0034247845a02dc0c690af0db23fac0468efd00764c4c86983af048e252c0da8389130e232c5b992a50bd601b461580270a7e4df487644a5845a02dc0c690af00aa440c0288feb26261ae41218349264e2024869894b071248820c6c05325d102de43e80b681fb1b3c37a40b781fa023477e8f63006e02dc8768027271a01ac43a875f0a3a42bc0c6838305fe09320c6c18d12ca467410584a5026603f40468efd1ec600dc05b90ed004e4e3403588750ebe1474857822d0cba196c0d3805922061b6494e8250a33b12940e78965840a063690c822c81fb3d8c0468efd01fa08b40468efd016e43b4248911b0db61214881847f252e168494d8feb0a3a42bc7b1803712ca21d444d904f036206341c4935892cb02dc876808d1dfa1214881849122364a6c7f580271ec600dc8e540b7894a1474857808d1dfa3d8c01b80b71e6e21f4964859922364674848802512ca4e1c035847f09264d0422e496590ea1d7c4b2519d894a166405b8f371ec61b149bb912709f24caa43ec4a50a3a42bc0468efd04f20a0c143909121a64dbc88d40b790fa446c252919d23d64494350851d215e1b3c0468efd050e3d8c07c808f006e08b42cc92f708ba19fc34086c509aa424405b88c5110f)))) (q (q (ReplayFast.packedGroup 6 0x191c3258d10a777188410993a0a77310ac0cb8204a76f196c0cc8206a76b1494437892ea767196c0cc8208a763107c0fe9183225605845468a9119f6031400f53af8856068410253ad8c42084c9d093aba31e199a9d4c53f0c924e9e3108213274b4e849d1d18f0cd12246448894ca743103c05481f0a73f280c10989bea1c315942844eefa1c23bbc24290f2a73b18943c88827246a455a9cdc41f10614c9e3209326a6e319049b8539787b64e5a88dc3f507e2096488d53998d8609129c2c64127094e5e12c82b0863b1f4c32c884686330c741fd8318a72b05bc9785357882e4d5a49fc61d1cd224fa9c9c56b11294e4612b83aea71f188c990538d8caa21442188834a70f18d48a4538582da4dc29c1c0cb23054df63198655109e19e29b8c41f03f94d8620f936123054d964d0883aa6c313fc419535f819607ea9aec09d03f14d6e1158356a6b3014c13452e9a5d2264a439c74910e54d5e0b681f8a6931afc1204fb982823ee29a0c629104945f63c0857a847f1afc11f4359a2fa0d6299fc42522054cde1fa83f107e6095c18b884107554cae3938629104d4c9e20f9194a63b18a449f5319883e44aa989c9972623246c987c53d0cc54c260a0858aa5f3131427352f390a6226a974c9230b194b964cd9102a59b098c93b51038ca2440a958c55b06254aae06f8f66a537269448d92538a62198a920c40d0f22208a91ec44f0b6144e6319841d0caa213c2169195108e20d43959138a44306341d75219817e007a907c2350561476e19d837aa3b3183428551d38d7a4bda12ec25d0751473620e88530c6620c28e5c38f09c546763c888ef881a23bc41150ed883643b289cc6e30ef544964cd883ca24315cc09f511b81da0c52888c8b3124d440e3a4883ca1db18d417250d3882618b4857c7171049424641482eea09f08d41bc4feb8192460a7dcc78706f53d8e06481f89e6f13142934efd80a6007a15ac683056921ce439883c9cd3265c48d86629ccf0aa40444e658dc64ac2430c8110f820ce443044cd885e1332615c6e9252d255e32884c511d524c604e871705e524763a8883c91ff053c0f748efa2fa0d6a475c83d1232149a469c3ff05dd23060b981fc916b23bc4d2489b8f4a20c2449c893134921f6491858890f31e8c4184861934e20fa2c8c5910c2d215e3e0883a8cc3102431180b30b3b055c0f944cd81de49ea256c4e7093e07ca254c0ef063512968b8931e84d71b8413541bf858206fa24fc911115d113e49889a4871f23bc4cb431389a6185a172c0c903fd0b0645588a2856b1a4439b42a584ae0c52116c63503fd086602c91c2842f1ac49ab4187895a474a0c1d36306a24d92046d31d0119044609981cf034d02de028913881231b64128408d816e08b40468efd012200d401c803b007a3fac85788612205024688d8091220608b405b88970eea23aa050c135068d024688d808d1dfa1b342458091004e008c01090ed1f723cdc08880a103b6085a088d11b0d9a023477e848b0122009c87680231f72008479b818308e20444848931312b225843af92a5056a061a10bc11121221b140468efd2236122c36680a10b320db410b418382224244362808d1dfa446c24586cd120e241443f896101420db40c18599042f085c9bb4183a626023477e81a92241028608890910d8a446c0509313016e08b40468e69248a44941ba859d26ee085c15c80530305085e12280cf02f9061e43e895700dd060e04986c5087e088400f813502c60594122937705ca0b7c0668405062603d2048c08d1dfa446c24586cd022242440509313016e08b4152887510f24a943af922d1136234c4b08471056a113c0bf80910a1e42bc14e81e921a60e0c92291250d86060c0ef904f06ea043c12282d30669060e97281871f7204b40c141e980a64bca0c1c59b118102460889091011a3bf488d848b054a21d491686cd0ebe11c415a887b23ba028498980b7045a413c04890af00a64bcc14e83832705024688d86cd011a3bf424582a510ea48b4238844f0b4a1d7c15a864d10f222d421c9313016e036c11687431cca399c10e8f8b08460e3c0c18857099a0b04087809103d2085a048c4cd0122247430085270cc20862227d04f016e446c366808d1dfa122c1528875245a11c42d08feb26261d7c22790af1f160e0c0288879116a0ad425290d3039a3ee4254849f03aa069a24fcf371fd64c4c05b8051002a127c97544a983ce085e0468efd021e085a252c08d01420ed415c444f816e01440468efd2236122c15288750ebe1b349168471056a21e445a822d25e60c442278fb9033a0444848808d1dfa446c24580b700a21194110904f021e129479b809301ea476c00f811b032e13044f544a583ce085a227c11121224c4c0468efd2236122c36692a512c2491489286c3016e0144110837502664cfc12286a321da10fc9c2859d24ae0bcc20d817a856b168408890910142023477e82b509523fac252829d089d129604680a1262642bc15c8f8b0706073425244a981424c4c0468efd036a06048698f8b053a42ba15ad313016e014c02890af1fd606047c542a5a626023477e82a500d5044605080b7011a08a40888053056904460468efd22360444881848b007a4c4c2548f370fff0094084924126f112a604682292236028405b822d01260ad418880f5093f) (q (ReplayFast.packedGroup 6 0x1ea411c837caa0745643bd55018e5e19eaa7fc4310eaa0c5ca7ec6eb290553ee218865d22b21a6ca5f8755063d53663a187b729052476328891c9dfb10cc32e94d882bf0754104415b87f20ffc77e400382be000c0ad54f98c0a184428654f7844e52d28a3c415085e4d5c8a380c30c06182449c94df003d53d604e882529e745bca1454f1a26e22ac3169429104a027438b9350a3b3180c8ec4931a26e22ac20a862d1f7250a441283ff1261531e40e94c6a9df105411d87a906f13c760ca8f1ca9db1e1c1be54eb8092021aa55c0cf295551d62199474a9d308ec3d4837ca9cf063c89054e58a76119c29254e38c5a2092a70d1371049537e19e914ea9b718b420994db03dd52fe07994bea8fb0cac64d438fa63a0e3ca3e54dd8566013415d54dba2de11a2a6cd4d526ad535e3bc8864a9ab082c0499498a9a7015c13654d18cba4502a67c0972931533605594aca4db105c936547d8c521c9ca3e528189a252624b6c96d00a64a02977c67f25dd532e02b820ca9930274a1454c78596101222bc73308ad531682a904b0ec64142a61c3ff07ea4b12a60c3ff07ea0de2a5fc0f1003d52f60b1801ea97708248ad81a6a9730cfc3c254b786224a02432c865130d28f61208378947328e451e869a98fb1c8463e51fb867e1e748fd49038fa6240aa5ac33d003d52ce3d4880aa96310548a79167067e1a6aa57d25d041552b6488947aa95718fc10054a9a81a0dfa3efc78706fd1f763ef87dca94f09640798318918318fc20b88c103fa24e43a094a582ce007aa51c31729420c6a962d167258a1012a50c05311f5527e93281fea93b0cfc202549ba8ca0dfaa43c415290d5266104820b00a203d2a4bc015034d52561988c72a927158c8215491809246d2a47c3d7291b0ccc61b4269809a09a2a45d43f28120b0aa44c5412085521e177948586ba1012a41c65d0866212aa40c173040151fe3aa869a8fbb1f7434d54558c765152a3ec0ad28f714d497c547985961c52a3bc41b019e0bcaa3ac0db250151ce3a98714a8e31f54a1f546f882e2302a36c41502e6033c10053418e3e4d0222bc4570d8d51ae478862d22de4e82a34c69b28c209941d5546784721a6aa32c3ff05e9518e1b182f4a8c31f3c3ec869aa5cf0cec973545f882e07f2a1cc235057516164088584a39312f48e4449f881e127a3ffc28d0ffd4d1e3589346a5eb121c97a53f58f564fd2a0dc42712394f9e3239154a7bf1a849f353cb8d5e506a9cec40d27394f0629893c0a43f08449e5504f80464f7a446c0fb111923fe20588fe90bf105482741e3807e487a098c1e302610b160f1885e843f087c162489f835e227a9e8c40f27a1215e2128856a86b1064a1c5429882650d2a13c04f284d4dae019936a8123011c04852418c4a49024c3c031130d171e37285c6a657104499542e588360b92460c63b1181458e1409162a51f11049474953808a254a1ccc6bf07310d9e1b39428a73719049cd545d855a4d2a834c05b20d1516e218875504b645daa2cc61d28af152433453d18c564f42a2ac1fd03fe024c8d453f5867605cc9fa4fb9882618b4455913703de3ee423454538c4a054420981eea8a3095c93b48578c9e215aa27c655085a211aa26c627274150be315942e9dfb0cf477e544b81924d5aa24c7d50759511e3238990a88b10cc10552218cba10cc42583d3032e48848da54438cce51068fb883a854b10a4152543f8cba10cc423543d898a188c300543b832e10ac1d454398f4a20baa1bc3ff07e608d41774efd862e0c6c0498efc91a710544698378a86b18b40f854338c7e07faa18c735106550be05581f0a5c31f4497051b5886646d21ccc2e904890e5e1cc83e7072d0fb67a7820887d70fb41f588cea85b0f941f188cea76b19342b593b50b5d50ae01286a5131150a609a877e8a1f00ec2875427894e5012a12c6bf05ce09028f8d193239e47c2a11c0330d624962a10c04b0266072c0d3541f8e1650763728756a8370d5411842538712094aa0cc4f70e6d2bf63588afca82f033439b4afd80662bf2443c6d9008e1d7c443525180661ac411751898026494257ed22f231208ba573d41715ce054457e541782ae054c570541581fe01aa9f5c6a3245d126e24d93eaa827126ca0851a1a3422092a08c4f704e1503e400880710612196432931aa81b1afc1748240a8171e941bf54098dc61d6aa03c80906f5501608f8086a80717ac2eb9296a80318b420988249fa7016c7e953ff89ae22529f1c0330d624ffc10b44b38d7a12cc9f153ffa31248ba9fec7db07594e760a9939ca7f7213441853f98f3220c29fbcb27064a2c7a912d22501714fd61e6837aa7e71b6c3ab53f190ee01a29bcc28d26f14fbe01e8470a7db1c2c92653eb8d7a4f8a9f4c6890e754f9e36586f4a7cb1af425793e389ee117a527c38b149d4f861a7838b182d4f7e01c81ad00d14f7604780fb01714f6e33b855ea7b348fc035488d89c22232468d1cf11a14bb601c81ad25d94f5e0a18862a7ab16fc1d6493d8c72106449e53d384b2096c8d153d1816607c224fc5310c3a02cc0f8849f27814f3e40e87110c2d4f3631d80990126185c1fb81fea797188447f53c9833e068c00f53c78c9620440f0862111054f16166831aa78710fc2218504a783187497c479f8f3e1ebc34d53bf8856196c0d28208a77b) (ReplayFast.packedGroup 6 0x565ab02c7a304dd580e2069340ac03573c8b79240a59f32f4686914d0c9e4b3aaffc22104460aca43cc63910f157f626285350a4d32ae3a4874d195557160ab95c4abbf0604aef55fb86820eb2afcc8b70ebe02428d8c439236157de2a08522abeb0f441d555f3a5c257be31e95eeabe318aca3d55ef8e5e54463d0882ca5c710b4a8848338c7a20cc41887290e5e4b8aaf6c6df0d3557ae1f983acabd31e8c41655e7909a51c2a9ec42b2a7946c602391b10121579638082b8abc70a941ff9450abc30ee466f514d88264532168c30b05a1577e21287c111ba215aaeec14702aa219a910c7d5244152b69dc8197295a50eaa66d4cd1329576e1a08404abb31ae4121479b8f3615c2aebc6b905e1575638b8508a29b22ac89b914d06a611a2ae9c4590d8d1e9e3d3879b28fd574637094a0ab9f102c313815703dd4676316815723395736a7a95cba2de4d02ae4c04901e9571e66f83b7197957168c3835aab87003c04155c1a69a0bbaadfc01701a5226e20c889aab7b1e9431e95b6ab770544744547f8ea651faadcc6a5046156de20c956d0cf556d690e9574ab670c5418d9553249956c600680d4ab5f10643d886390cf556ae21795aaab5b18dc28686110b3d56ae04180f32b53012c102415b82b65252ad3ccdf175e0eec61b4ed5850a3b52ad2c2cd018a46caad1d45d06f94b360d092ccab430e3c67f559f865a30daacec0570631566e1128223062d566635f8738ab2f1f0441f559586761ea43ce9468a5a3207496855938342067400f5591ab1a563e02b8314a93b206ca4e558d86360c54ac5c6e711f5562631e93fb88321e949fd558788665352168c09705a1540e32093272a061c2c16155858f4a21349cd55838c7a20cc3949502ab03524404253a191564e82abfd46f0c7e4c043a094a528bd55f63c3814122ad547e215951e95832b04562801eaaf7193cabcc7c110ae15ac0c0923caaef456431f8ac4aaeb55cc1208376aae70ddc361837aaae301640d3425d88560972985c33b261555be3db880aa8cf05cc936837d067e519aab6c3790d7e28f2ab5c2b3057601348d75543aa862092ab4c0490105547619d951caabf18dc28255438be620f2a9ec65b034a0832a58c871134952b6aa183ac9d7f3b3c75f82911da1523ea9e8eaf20020a1c80c415ba91a0f5c20a947d291a523c40b94ad0c82557c33d872b0e62217c54f833d07f2089c1638415046a0bb4a6e815b0db652c2a6ec0c329ba007aa57c65d22b152b65f6948f295e1c5caaf826f291a08d467f862b015652b4a5b814107ae0df2a57d48f2abe52bca4684150cf618e41eb823510be0df419e8176aacf0b1c17754af97da52341ea8235291e1e94137885f06fa530467f81410c5602aca5b88af122252bcab2c71728f552be1fc948f0f4a09bca468235082a03dc17a94af0cf50b0616081c8aac7189cab148eb8ca223aaab1c15103dd5586024804d0629557e3d2948eaabb066c966436587fe0d941775503902e50fc161865d0dc6540aaa6c41506ba5532aa9c68d0d261d5aaa8c01d02ed54d63738758aa53196c0d1820ca96f02ac0f6548fa91e10bca5b55278c1a030c04d54f5882650baa78c295053209fc84a54b7a91e10cca9a8d148f9b104c8a645758aea1f343ce94b8a91f51f4a4794f529e252dcaad54f1a9ea0f34a7a948f28fa0b1ca7886e7290f521c3ab54f19a2a51f4163831b19be1094a7854f59a2651f4a47952910322a6c54f9551229e0964a9394f517d954a654d8a9f28fa542ca3e82c71a2a337c21294f10636523c689948d0dce2a6c54f82c7082a08d4a7a825905de2fb4385952729de54a2a78d47d1a261d242a094f0a91f523caa9555b85861fc4a415553a8fa0b1c18a8a9b153e554c40c94df297d554e54f8a9b28fa45dc16383150a821d0c6898d1522e253c42128cdf06760eac3719552a9e3194406d8a9b153e105488188eb133e1314a788cff17da52ac0b394beaab340441c5901eaaaf1d2482a5487903a521aaaacef9051a3b32a43c70b290d554e0a5881b103a1a6aa94d52924995546163881929fe052c9c094a100ae46d2aa7c4831dd153c620994f0a923012ca48552787fe0cf4a9347df88261f7aaa6c2e10809552e1048051041555264c6899b10ad551e6a082971a9953d611a8415082653d442f83770f0e0504234916f229953d6316841307fe50dc8b0871729e9551664d8327186d5466a8c8ed4a8db18eca3655438dd6014c13655418af6185aa9fd53f051e0a0c7f7553f9d5a09dc755553daa7a0a141418eb6aa7b402414d8eac837f104c0df914caa770d8c2025539a12e3b541479066aa6f0cec3ea83aaaa6b326c3a5950d90aa5432a99c57b279d54c6a8a952f8096069a498c413126154b611d88d2aa57013447d5529903652c2a93d1610186007aa92c81b0d35498e15d82b3009a498aa91d4c70d36518412f83aa84bb068412e48a191b62282a90c42f229d547e3ed951d834a0eb2a8dc17f0411520631d948089bf18a426f8824aa333b3413d8ef8aa170ceca77814b1036542a3efd14d08d205043ef5517aa2a069a4b6c65d086625b2a8ac33d02660ddaa89c3ff06fd54463f0884aa95f180ca57550f8c9e506aa86c75d20a9542e19d814b08522074a345509a65a0df2a83c6e30fc9519620a946506ed52b6a5688aeaa0b))) (q (ReplayFast.packedGroup 6 0x2a6c54f937105c6058400f93270e564e6c35d864103360f4c56b94610d36099c1d742e3a92a0564642932723060b8c20e881727364dc493a8367080a10bca3e5275902e10ac2028341067621e499b4c8582b2525422b8cff0a9a10744088c85240e2fb40f080ab0c5649d466f842528fa10bc9d986510e9213146869597133e243444184e70ad61c5c683863923291676205859ca4eb4ee48a080db0c0619148ca87170e9251ec93a95fc95b74dc40b094bf27711676313859c82b35234a3e9495190a150454d8adb085e4ecc328810302b21d246868cdf267e268c437852908ce17bc67a415982b250ea56dcc8515b6481aa55c41b29553216642948cac3b1094acb561b813a460a642c273190958661a09450ac2f0874991824e931f1ba44c752818c1a4a02b08c15322ad583615f840907dd57d63a895fc904f103441355d38cfe1afcab5545187a251421adc3b906b550c60dd91569a4f1d743774c85826a3214a4a8d2727f34e6c20f8641102e51f421782c7080a0d9c0fe533782f24dc2904c5d90acd349e09a8c85292a056c65e932727361aec3c3841f0c82115c67f872b15362a7c43c8ad707a25184683869b0c461be412f83af02fe065c0d28baf1a1a054c8ab8927114e070402e82b8990b2b6c09a4c7da26e4d0256dd4951a26345407b87490a8244c467f85630e3e44542b8d11322e2230a23ec47d1a4e1c8c642447d8e3e31f222bc41d286104d6a468457026a466409a947d292a115c0ad8cbd17da4b3cb008cff1a0e2a6c54f8bed28b64a1c23e875310821e9c56d869b0ae20d14a5f4adb846e1bfc39995d288fb10c432e8209153e2a6c56d8cbd2906556c48191770bce2ebc23e9209029e3dca56dc43104ae1e143ea83d12bea4cdc1a1917528fd2b5e20e93f888af51f4a4a813502b6115c40c843115ae0b0c3a9943f058e51c456d928725c20c4411b86ff0fea0aca56bd167083a2b5a56dcadb2c22582e20e840488af04d4a3e82c30ea650fca4a815b01ee32f45f68a9f15361504b0092cf1a0e33fc82192e10f4e159411b86ff08ad50ee12b83cf287557e609d8616aa4718dc28695230a15578635f8736ab8b102cae295ceab9b005400780f4ab671f544255525899e185aa91c4550ac90e561dc8394a98b18dc30b84f10b3d522638b82f0a30f461c47f52cf8826573209ac1351a294a4e20e87352b8209ba09ac135186d4826af08bae9fa30d0c1d5478584ae10a48bb45798af21e1246ec4252b2e1f040c088dc99db1fbc3fc8784905715948214135a8fa525409a841d10aa0fcc217882b25264b3c9048cdf084a3f448d2874319d93f46a3e9495026a107442a83f325264b3c415920929123f42904c2a924113f46a3e9495222e10bc8bb955322e6337c07888552022407caac838920b63f4437193c90fc95226173841d10aa0c4415094c4a59f445c21782c704ae0f44152945122ee554c0ce94bea5275254a3e8135105610bc16382f12b665254a3e813510560bc420e8855085e0be494991770e16507c3ab86f920223c647ff904b206e57e49bc52938622555a904cf1902123af2415c41d05d620aa88bc42f0d1e1a543ab959a99db21546764f5b8a823d6c07f8ef299db056c80f820b17da344c32d92ce9057215407b92930e021594a44477f8a823cbc0848ef2827b10bc9689525080904d6a3e842f292a0b1c09a8817080a459c3bf91650e56056409e91a52a460c5209ec15b085e0b1c40b84052c221cc4395873522ce03dc07894bf09a6158c2a0960b027a04e434d825b0df245dca0f86e3222e20ac30b865b200e40b47e490410b560e44676511790f2445c8518fe7221a43e42318955090643920acc42f058e05623bfc15b085e0b1cb069617234a0c5412d877f0e561d5a3bfc2c7085e205c202877f241219ea3bfd6190efd585e07b925d286258563fc826eac1b10bc40b9167058e10140acc257054a0d04b069176826b2a7c0ac949528fa0b1c8b2842f026a56ce8d283150e16548e12d8756826b2154a4a947d058e0bb411b9165085e056c07b81350ac6150439b8f2f0e160424b0e9176826b0b1c2178221297e582c0798855046e585439691772c2e1a6c09c81352c350566a4a947d2a462a6c54f885528fa10bca4a82c701ee0564ad991a5062a158c2a0917322e23d6c9f680ff2ace587614f8ef2ab6703dc92e4159a8fa10bca4a82c722ea031c0ac91a5062a45cc12c95b3003e4b44b0cc13904090566a3e9495058e45d442a842f297e582cb0a91772c2e04e409a81590e16507c28187570df21b8c825905b20223f4481b902b090625520acd47d085e52548bb80f310aa056c07b95672c3605641559293a0961dc4828415990aa056407b91a30fca586438082ad0aca15047798fb52146445c87c92931fcd586e37c86e30dca58641549011206e416c75e8f8325263f42b0cc2b910161ed42f385e30109585e2178ddf08095856163825b06221a6c3968714ac17206c1a28404aa4710bc1638257054a45dc0788a9f2a464594176870b044208dc1e8960aaa470b1c15280f301e210bc12b917701ee49748ba955322e6548cb09c68f0d2a1d5aa91c3d1003e0d04a9156118d2e00741a3560f802a034ab06d553297d582ea3095932721582609c820891df1e44312815311dd581e3a1883886af0ee41ab55978c9e) (q (ReplayFast.packedGroup 6 0x8843db86d707160eac646869b0d3a1afc3618e571cb61de4b0b8e590da65ba617c87608da737fc1c586d7009e09cc12788c9126e1b4c3e4561786021c1cb0b4c8d9bfe0e2c20183fd0dca0c5c72c830109563232b71c4411bfe384c40e84030c2a206c30783fd0c12100411086c50942263c34d8e5d07561b941c583171cb20c04646449b903a206c11096e3088249e4362869b0dca1dc43b587751cc2126c72752798882207440d82212dd21a6c36486e524f25bbe3b58e2aaddb1dac73056e98d7e1b0cb7486cf2dd71dc470056e98ee2491473156e3adc65b9492296e91c7e1fe472356e9a48a5b3471696e78ff238c2b72c6cd0d9e37eab71c81d1036088421f86c50d361b243b89245096e4abc22f8e6309ee1dd472856e18ed638f2b6fc7751c9d5b7670a84b31c215b6e71c8e27090a3532b6cc6a30d4238b2b6bc6d904ea078c89e9250adab013414f8086ada7258c30b56d18a921c7c8d056cf8e461c845a956cd8d46120c94156cb86c60282b64c74b0b094bce20887212341264620c863325e51abe48d89908467054410887cd231e511a017c02f0d5e08ca45cc2d9051622e2b63c415229e531c3ad52fb80964beaa9cc0f70ac13b36a9c828304ee3b32b62c58719655b0e0658508ad83012404256bf804209fc99256bd807609fc035524f8db2493ab5dcff1200209e475756b9806608cab5bc43304115ad645596b3928644bab58c6370a195a163259684ad5f153c2aa8b4cad5b003c0bb56ab819a0bc28abc61b0c8e455c9638664a937105411a949aad5318b4331918d08d157564a188ab226e50a4a00809d2ba95a9e19c95dead4b10bc32e92870412063ca5f56a38f4a5a1ab50c62115fd1e0e42695c70f0650fa422c43110895a7e1158000934f1b7c94b47158e521c523d6c72f0f5a19ea15fc811057e269ca0d52e9a4821e449745537881607baa73c3cd2a6d52de31594b6a8570a4ca1553f9883a4fe2a39c16529cd4fd61679472923b109c48e53cb882e4fd290fc02f279515e6205921e868b0d142bc45c780b2171ab4ec02500011c160238704a4c3014493053b18c824ec2430c42510c14c1e0bf93069bd301446f451518df245428d0c61f23415a6e20b94a529ee0dfab4cc425191554b635a952cac632a2455296311461449632591250ccd591e2e09646ad2f10444115695a63a2f4ab39c40f2ce5064e2f785db08f5058e0b18192ad271b0423156918b2e0deab47d16f26395a3698e8b1e820b03fc07d81051d015a2e4a186689cf7044c0868e7aac8f016423d4f458dda1a6a741d6471d06044c7a2564bac96167ab44c67f08f55a1e20c867aad0b51043345125a24a2502b41c32318ed5a061fc83f106f159fe00a80d4acfb04dc0bb566b844259aab3dd5f5138559e6320867aacef025c202567587fe0ceca515673882631d2794cfaf03ce3ca2b38c33d02d655d2a40c417290149262b99248acdf018c0e35547aa8e0a5414c8e12acdb52940fe566b844a0bbab34c61d0c3633ea0c9c5770325599e635844918dd59965e9966386462f5ab30c61d0c362d42b2fc6b50d720de2b2ec64b127d596e35b92f6acb3187c30d8d08acaf084c59c565597e2340c0558b4aaca7188430e861b17ed594673f810d1db10d9620a8364ab2f10643cf867aa887192ca2154f1822a565a768d4f11da20a0414b8ece9da353c4768827d1db5550619e8401067e5502b27c41729ee0dec1bc82212949593631f8504ac7f0884b1f564b84e20df2924c33d2491064e19e8192ac934cb42cf564781fe041475a47b38f660de25fdc61f0c4218745fd45958c3e18745a945918b2a1642b22cb3f04262f92b21cb0f04262f225ffc61f0c42186c5ff564180fe04a2b1fc223056158f645593d0ac771af422d5639a97a022263cc4e118f15216027808686d30da4a4241eb90320cec0f5506b98ca2ce49d68be09d8f072c1044ebf9d8e58e4835827b05263afab1ccec705360a1475f506b9d820a1c82e4ec79d8e41ac13b828f1d7d41ae84a82791db53b1e835906105063b1ab1bc65f240e2bfc1088aeaac6b0ffc1fa837eac671a2c2bd56318a8624fab17c61f0c3a3402b16c417296b459ca5a8404ac3f013c094500d86060bfc8064321ac5a587c1908c06ac5b315c609832d164d50ce0659432ac570a04048432186420c8c58756298c3e187430d8d20ac4f181409f5625923619aab11c0630aa21252b10c6470b59525e0069496ac3f0c9c1908b1eabeb08544f355f38c760b92a46c3d300f61be4a464c8588663212af4c07b0251571e31c95e8a4eb49d410654e3882622ac89b942929c60274a445583a83645b68b69340a92b0ce4b06548d84be0ae2a3ec6b322fd22e603688b9045d00161e88257000a0a9293ac2e3080905660ac948c8617571c61b415982b210cc32e8209250e560ca8182c3287e2064a3e94950ea60c2c20d913122ce10141718139286e49d43428736aa0b0f5ca8255038866206420f91672a050e962199471063a069a171c3a505c5565e087810b1d01560e0ac8135086619741049207153e2a6c0c79287297e51f209ac13504e65232a1dd5c32a5d4fe639887a1105d49d6a5f9408990b20648b395828f071ca4af942e38272099e3c1834682b3056468a419b8ca2037cafa415982b2525464293f9292a32140ac91830186) (ReplayFast.packedGroup 6 0xff43809375062e39bc1808a46adcb200c71852b7a56e02046a688031aad57b640e881b088257b2b6ec1bd1b854c5601080231ab5293636f82b88df71bec70586d7256e1be470946fb81020ae40408d41262a383c2428df708060ff440c82210d72293437d86db062e385c1808ca38e92328a526cdf7103a100c40d83fd10321a6c9ba83171c2e0c043a48a4ca6eb2064aa95315903a206c1108441256e384c35c95eca56f020437882b8a3af1b3c01d895912c21d7c91692a51f1611c40c0894aa2bb5a449c54e1b89221bd2700c4e1245d36ae6fe8df91bf6504c7004d31903a257640c941c929712449ba48df8b7e1f92430c48b092238822d4c6a30b511f662cc8da28da738c42428d568b9f37dc70b96f708e9172672084831c5d09366d88df91c164a841c481b311bd078e3629126810304f4040847f2df6078a122c76b1c9d078e14f82a90102078c139847f049a17249c590810b86166412245c988fe16f41289080849b11fc1fe8401049a0eaca109081048a09442dec5bd090e123471045bd9c6a120c71242518c1e0ff41a64245adca11fc20183f708021b149c5845f255e15f41bd8245019a0bcc38b84b30b7a121c72982512dba5bd46fe8da11ca20e2c3bc924b06a64c522dec7751c69093612687ef1c8d0936241824d0dae1fbc718424d8dc61fbc12642518d3e1a84b6c8e510966398a126c76b1ce5078e04082a9053e0ab41398e131bfe078c12682510716585a24dcdff08060ff418b8e590602322a128ce391c2611fc30783fd080209441d587d90dae389c2408e4921020d3608e820a84a337fc71c8f8b119247746e683c5077e06a40dc83491b46508409985d102f10936156829f1bfe078c71c82a91c2609cc6da894b071223248ee8e131b9a06cc1e241e3855a0a7c6ff808108fe0aa44ae81e306020bfc72c88971b11078e6ff8e131b6a0e2420083fd075211fc20181e3112e0c5c64541e39bfe384c6da838908020ff41d48403062a322a040c2ad0102078c1288e3883c7020415682730da61d7c1548e13053e37fc1268db5245a206402386d901223e2c927847503c60be41c18dab0b4216f472c4251855a0a7c154808104e61b4c3af8e131bfe09344ae8db4849f1d9c72b424d903a206402191bd071211d4364824d2dd23962040c081027b183c1fe8208810309cc14f849b12b6464c04086c90d9e173cb72408184e60a7c15486d30936257c8ee875f10362064127813d22c6094492582f9070636ac04086e90b921f92040d22d04e61d7c23a924b0706386c12882fb05f2458c30a881b0c1e182440c8613256e50843f286e31c7a34c48eb8da7249e19346eb81b922ba0f1c040834d10c233e295bc81d1032168423896f89c37206c40c8e170dc61f942d085c908e2383a6d5c38304e61b4c91682a9103236ac70d8d8112ba383c92785a10f82074c930807f19f136ae13986d30ebe48b41fb860f07fa182492a8d8f12ba3774720924f0b4250846d581fd03724574040807b17ca53540f38d74a2bb48b492785a104e6498403f8ba6827b093c139829f05521b4c24d895b232648b440e840307ee0ff440c8401044225746fd84710b425bcc95b83ab284245746cc86d70ec237e40e989872a5e381400e86c302794ade40e881922f1457614f94211b320aa46fb8273055a126c4ad925b2326381c37781d3292e5bf403f84b7097637e46fe803122ba4adc9f58d631c02135417480d4adfb074c40c90812dfa37e4351803124b215f42f884cd0eb95bf69c592af0afa3814350877906a61e5ab7dc5c10431173e20083fd053e0aa41d883ab0882207440d82210dae1a6c6fc86c31c0a261c6cc85c12841093eb7d91f32df609cc14f82a90da61d7c40e88190b9e011cb7f824f06025be66468e3c849f011cb7b8273049e0e0cb7c96fd0372367c2e19420adff100c40d83fd10320be418b824f0dc60e0c2e187e48b9f0a7c15496fb103a100c1fe88190442173c8bc83168b9f173c6fd80411afe012cb7c97012dfe2a0404280e72b255bfe03f93bf0c1e0ff4a6a8d63021611b45a245cf9bf601046bf96f70c1e0ff4b7c85cf2e022e9c03f96ff15d55c0630783fd010201ec59f96ff821653546b156fd992602045c856fb84e60a7c15486d30936257c8ee875f04422574b7d96fd1bf601046bf56fda2c6011c6c256fbadee09ccb7e82f92df6011c127838b1c815beeb7e8e072dee10041fe83ab04e65be4b7d96ff03723664a1080ef0bb24202b7fc8192dfd5bf6b7b840107fa0eac13988192df25bf470396fb0b9e5bfe942808117661f042ec8baca50b33e45d387c1033233ca2e7c04b035206e46cc94210b9e2a0404280e72791173e30783fd0c1201fc2e794d5250a4872b7dccd7078a06e4b7d8d98adfb011c720838b19ae0f140dc8d9f2df71764a1056f99b8e011c6de56f79c1e011c6fb56f59bfa011c71a56f38ed6380ab78c60f07fa082ab71c6e50ec12576255895c8da72564154829f055a09cc1fe84010936384c6ff86d31c72011cb7187b712aa0e2c92a83ab1b6a232c0e98905249e1684a108da31c2637340dc8ba0adc70ab4139829f12b2126cb0bce5d0fde397a646c6e30ec11b5e40e881b044210fc362869a8da70ab436983b11cb91b4e156829f05525b8c7138437088237fc7098273103a206c1fe88190802))))) (q (q (q (ReplayFast.packedGroup 6 0xe4433e88cd04a90dd6368847f06ea3534027935500d21b441ba8d4d08fe013c0448441103a185440d860f07fa18242008221074e263c34d8e5d0dca4a8c0ee8db5075a384c1c6849a8fb3100c30a84010c26047408f809b003e58e4951813e8da3088435c95ec86eb123c23f806908060ff472483750fea397423b8db50da246446ff83911a62396418b827f0df70c0460846d18fea0ff420092b307650dd623f84771c2601a41fe84011b6a06d40e68dff07520e241508e5d0506205c0348c2d16e625fc2f38349184e4d343c88e5a8543206c40c86e911bd07368c893d520d101a60e682a100d21b4471c83752dc11bae01c81b512951b460e686ed00b64e2409e45a98ee2392a1e2d185130d0e9e40e881b08823d12040c8190ead01a60408069039a0a846a6881d10321dac94c8d5084bf34443a88c9880df4e2c2cc969080d311940e6829d054202041fb840100de01a423f84892db64e2c72485970b320dec6b34069839a0a84037803d08ca207440d83a7087e1b149268e5904be241c43f8069004235b428e92b684bf01bc0e682a1074e1b5c375881d103610fc362924d1cb2098412f825b0d920a74709827327de168428986fb1c921f6443d8d6723ba0d241e343a7839a0a84037829d007a1194713802700d221d443d922d23ba0dd472c85211b120e9c6da89532c2d0e9e709827310321f641e2838303d2396436893ef0b420e9c72e92850f8217bc5d94069839a0a8414e8e132df201a21bac81d10324a62037c1cd04e6207440d86cd09160dd421f86c5249a01bc40e881725761dd43b58e4f28323982037c5a9039a0dd436b86eb04c2097c12d881d10361b1421f924d04e6122c3668959245a4fbc2d08961254a1bec2458961254a044c289806f037a375a37dc03d1a5a00840118b8102fe203403781a9034e1bec099851d1b41203607b80ff021e20346b0851d039e36825c0cb811aea254c6af4b819702254c28e8e529a5b01b403581a9037606d407b810901fe1bec4068b818a3a36ca406d497034e03d40998d788df7356c8ef8d5e8b5307341ba881d10361b1421f924d053a1dac70b4375891600f40e6829d04e61bec1ba8e0b1c3238bc11a96cd004e256c4b09193254a4fac03584d501ee042407f8d6524ca36021bac6fb09161b34139880d1a5e009c1ba8d330b5206ec5c043758d46009c1398e2f06ea2624013848b0d9a20340dd8d2d17035b344ad8959232648b469393eb27de188c2b5858d098a19345c04e2f8d86206c40b87b50afa38b6b668e1ba30a349a697c6fb1c5a1b0c0e6881b10321dc4714876b1c56554c9f643a79036206437583a70fc91bee24586cd039a0a7413986fb248a25849528d2f00de043c6e14d2fadba382a37dc273039a0a7437d848b0d9a00f40138d2727d615fc99a895912c248b495293ef129601ac9138d2f021e36fa697c1bd021234bc262864d0c46203444a890b0ee2139a37dc6a109164ca20e6c08104e61becb7b81cd1a7e386c6fc8491100238143fa8e0727be256c8c98d270afa183c1fe89871b320db40ed92709c370734b7b87751bfa12bca0896ea839b073404086fb100e355a6d8c483130d1d8640e88170eea1dc46a594191a9d0736b7b86fb039a23148c98e1b1b625bdc70d96d92dee07343af895904e64cec3b04e1b8df65bdc0e688cb254a1d7c4ac87610916200401d96bf0ee25bdc37d827325061a843ba96ff1ace39426d8c81b102e0dbc36187b50afa1fec7188d278d46124496a4761adee1bec3b086d71a4e0f5c6b34d278eea38d437282448ec3073446592a5118a464cb7b82730ec2349c24984911c49349e69387751c49349e01d8819004e4fac035854d1c6a1dac3b88e4f283e392a3b0c6fb100207343af895911964a94462919300765bdc367881d102e1d8423f84a31c425afc3b8802727d635a471d84d50d7e0ba439f4761adb209cc70d8e210ec25bba0e6c03b2dee1bec13981cd08fe124c248848b07ae458c23a8d271ace38843b08e2a9acf32346f54d279c9e38d444b8d86991b100c1fb96fc8d3f1a7c3508e631ca2504c71f41cdadee1bec1398d27039a1fec718802724e50736b7b8d272dbe5c0401d82730df65bdc6938961254a5afc4ac922d08ea458c367924b0706143c17c8e2b1b06359c0498c8d255a36c40288e2f1c42493c97585a101ee073403580231b3938be40e88192dc53236715881d103232347175701adee349cb6f8961254a143c013832b2d795b7eb6c827301f949ce351881b102e0dbc36187b50afa49648c280fc9a4f00ecb7b827308ea349c93996deadff1b1440e881706de08d47318d730a061cfa939d6f70a1e0be49394d2784e600ec23a86d72dee1bec15587711a4e1b8c9f28e609a4f1dc401d84750dae5bfc3728d26adff1b5c37794131cc1349e36b850f05f220646934761903a100c1fe88190dca225c18a8760adfb14749f282f2adef1bec15596f6adf3043c6e656f7900e397a127c6d70dca3964b7b8d6d05d2093ab7bc6d70dca396420183f7013a0bcca0996e58eda392237dc0810df60ae295bc5131c911f660de8dcc80d30204139806b00d211fcb6d81bb0fb24e2a37dc6f904421ae4af692b70df6207440d86d70d365b94b79c8031c8d5b961fe84012dca12143f983ab2de61c04539838b10063822b79ce070806) (q (ReplayFast.packedGroup 6 0x5dcae18c2d1aca35cc6b68d5f0d5a01141298513184e358c0c68d70985b01a4a0681190a2a362a60ac0690c1e0ff460a808300921c1a613c5151ab13056034937b0c1230b434282e504812ca60348609047a05f40bc82e52b85075e034937b02c61194001881726d20db435f823d1cc635bc59484c103b6075c064817c96272e040b1850508ca000c0348609187a3124589936f06da076c260823d02fa0b940eb4b139702058c2828069143a205c6278003187a4dec232881d103608846138791183a17642f485ef189631345bc8233179a2c4c60a84c0962717a46268a1d185a14fc5894c2d87ee182403b964f017a07fa613cb8100d2058c282881726f620746128e5b0ede57847314c259c3201a450e881d10360ff420082210d721a6c37086dd0756381473a838b1849305635c869e97032e044038dae9703058c2828da1170230543fc8dae982b01a41fb840106f6090a5c0c06907ee182440b84010c261afc36195731b4a36a42cf84db1892313c3c88c1c96e70a646a74b4f823e07fa375c281052e37da1c3c95b12b225848c9922d254a1b3401392d50dd64fbc917856b0c9a131431183869653311461f87911835075e1b681d72b8605e228cc519112925fe10a866482c722640b1497387560a0c9154385808e0e120b1c97302c6397c7398e3112fe26263b88e6a92ff1a8c0018069103a205c40c940d0d7e1cdcacc8d7709aa0b4c016922f11e623dc3af888927ba36440c6875d1c120be4b1549738ed6058c72f88999032205c445c67710a9173e25d93168a3b0a6c01381bd1311058e25c816284a30a0c96b416382c6094403486b9263e000c20183fd1032212418b831f0a3a0ccc594451d90321d2c1998b4e863f311c3a58c1484a3094403486b9263e058c00182211bae207440d810f1622271c13f869b0dc2380a0b1c0690d724c7c128803d08ca000c1fb86092de2046c0ff81630dc21b7418f8e031cde35c46eb827f2d7e2f2c43a81e70ebe369c92a936f0b9d0c7eb78800310321d340778ca284a3183c1fe831f069a01a418f95d9097a094218fc4b90d72000c034840307fa4c7c4248d511a7e0c5c1808c1504fa1472128d4eb0116021c025860f08ca01a435c931f08060ff430987f310920c7c1ec85cb04a121ee20183f710f51a7e37b869a8a3b35044028d56855f207440b8736849b093424484851c4909366a584811a89058e03482ae8007000c0b18069266211fc9c592c90175058e00181632de6000c12688030da5141603486150c12141ca06850481770fdc20087ab280d000e34f824d02c611fc03496db1a9a38e4996933104e24e2c24482d3069213542be8e490a3a16646b68da3262a373408381e7036e02ec0018899111521864308d49090635124a5d2072c6e2d1a46fd23b1a96122c71a469f82c6093491d88df0916120c6a2869f1a95237e0b1824d2476352471a84910d3e388243dc11f05e520362898d8c849b0ff412680490c1e1c1e025820c8d3f01a4646932c88e736242908e5884a30ff420083b304a236dc2908d7a84a311cc6bf8d8104a2363a239c4731bee381c70185ab071a0c0c64744738a42385c737825184fa16ac983424d82c601a41268685048611fc0448087087e094423f83f7080216f438387fd06eb38e471384811c91093623f806901120fdc200824d0d3e4cc2126c06908fe021c126801501120fdc2008221262e07741ba92192aea08f21bac06908fe022430a8403010e09341ba81dd262e20741fb8609102e100428382552aea55cc39b82f286eb501408e809a849b01a423f84010c260884126801e839b08748d8416388fe11cc1ba8069009e0224a4284410806185411081cd284e047404d801f04aa058c8f0425580d2100c1fb823d04861afc179424da5464c5c09f41cd88fe09542398375093601a4027808907fa100440692a303ba07347058dc31bf20a14126480d88fe0954239837509361b5c372877504891a7e9578706893701a4a4286d108060fdc713932d0dae09c437280cd1cb20bcc25996e488e7095436884731c4e093e3688069049e4cb2004c96f12e6253c4448009017111ce12a847f092611cc379844108ca01a440e86150c1e1824110849b0d8a4cc436b938b074e263c1a486e50afa1a7c3b58e4f1cde165c73687790f2e25bc3af874fa55a11dc6db469f9b561d8c701449b9a625bba239c25508ca11fc23996e72db111ce034933127161eac34f437584aa351436b86e51aa211fc3688d4d0ed2352c034932d0d8a100c1fb9413000e0bca12ac441103a100c30a881b0c1e0ff430488190802088421b83750d46124424d83a7131e1a6c36486e5101a00d402c8055009e11cc69d83b3063e34dc69f8d551aa20e44182821d191e324412a874f0f724c8a406c3750922088424d83a708fe12344068d3f10362074220869b0dca183c3048615131e35546a5806907fa100423b8d3b07660e4437dcd511a7e100c1fe831705021bea406c22110362074220869b0d920e9c03484030c2a1004309948501120904951931703ba04fc00f9219013604748f08dfd1b66368470885a105024a52383d31703ba0dea24dc375092211fc36186bf0cfe1a8c21b83fd08020e049aa803500b2016c0278d3b1a7e353c6a98d370d9e34c46a88707060a126c6aa87f507520a8224dc21d0ef2) (ReplayFast.packedGroup 6 0xc43688e570eea021a018c0ff00ba021c29685050062000c0348e2102c638e426083c51c7650346b484dd07410f160188e2102c638e4043852d01fe01742608505000601a426d83a1853230f20b1c0312de503fe01880ff0da2021c29685050ee6147471d40ff810e00c407f8e39074e1dbc71d40ff81fe058c1d083a7103a257473043a7810e14b4282851c87431da4043416381fe1104043852d0a0a000c034881d0806206c1fe82211cae389c6a6940d0d7e35b41d3869b09ba37fc3728e59062e0c042558ca081ff03fc0b183a11cb2183c1fe84ab112e082a1d0c76f010d094e0ee808882c7021c3b78d4c81ff1d94043c03101fe058c38b83a1078a021c71c82531a99021e3688d49097a517443d8086878b0e8407f8031078a38e425f88051c8d12fe01884bf0dee00c40b1881d10321d9c3ab8e3c897f383c35c800300d2207440d8221097e1a6c14a8a18897f383c1fe84010dba1b8472089731bf50f1636883a11a62396407f876702c50e8607f877102c5021e034860f07fa53ac383808684a701a430783fd04a50abe180850e82c700c403481631c4238eca068d69005a0abc71c96e100d24d24169940d1ad200b41578e390d46000c28e84d527d623dc8c9888912b64f746c2818d1bf60a0407e431fa47e5af2157c069281a35a435f8003103a206c40c8221055e0c7c6a48109074237ec37088490d361564aa989d30e9238f21d0c109103a206413f803b2d7a21d43af847527e638f218fc00300d2100c1fe8819097a472498f8dfb1c7a0c5c18f827d1c8e20147074163800601a440e881b0442110436881631c4e395ca0686bf1ada0e9c34d802d1bfe1b243728e59060209546a6804f094e52143ec824284ab09fc084803b248e5af20b1c81d10325074110816304aa0e9c35f92b3094e2dca12ac0690c1e0ff414082991a7e094e253834d2909058e001822102c65bb435f83a724f1058e4ac875f0882207430a860f0c1208843b58e610d7e0e9c4c78e030e9e39ba07fc81d102e14141e280311c6a1b44626403182c600c407f84bf0d3e39243dd8e51136a000c034940d0d7e0a6414b82811a9638446fe83a126d2095472982531b4126d625f81631c961a7c62647bb85320a5c6a592031c211a7e0b185050d720abc25f81631c9602043b38e4e8103207436d8080897f207440c84bf27e6058c282851d0d3e1dcc72b469f82c6141428e84bf00d2100c1fb88190d861a7c04e82f322e20902361c81d08060ff440c87570eba1b9c18a469f806201a40c6869f0f760a6414b8d3f0d8637da3ddc28100611b0e024811903ba020a34fc2811ac512fe28981630a0a14743b98e6084a70d24a6b40ff82c6141440e881704a6389c35c80ff04a6389c0b18e25103a20643b293f31c55094e0b18e25006201a428985151c56360c0c682811bf103fe39b8e288063058c0188505103a205c07f95e11c5103fe0b180311c4a03fc3b78e2681ff1ae40b180311c4a207440d82210eca38ac36d93750d3500c60b18505000601a440e881b0442094c01886b901fe136c34f8c3c81ff00c40b18c908063094c07f814102c614140348609102e184c01886c30b3e12fc3b78e510b0e30b225fce491cb6136c2c38c488063094c35480ff0062058c2828439000601a440e881b102e206411084bf1c92136c6278a1d1436314491787190d3623cc3b286c90ebe39644a7924d0dc637fc72e87bb1f1512fe3b8825382c6141440e881704a60f16af08e4a84a703fc0b1850504a62e041e28bcd097e1ab42c3851d1cae26d46974bcd828201a41fb8609013a13741008c49179a161c0ab81511cb630745bc83d918490f1607f8b8100064bd4b6683c5097d2e063fc87fd1cbe4bd47358069281a35da129c1630a0a000c0348d3300d2000c29881d78bc6177c62140ff82c61414001806903ae03fc12984dd1a65094e07f80691702075c0b185050006309c034937b097e094c2be8c4b0bc63052625cc4b1a9e38b472b4c4b800601a4a068d35189635b225fc0691cc650346b942538afa01a49bd8d2d097e094c697940d0d5a398a25fc0690c1e0ff425f92bf262e01241064d2f800601a4129940d1a9e00f401392d502264f62696c00300d2309e26d8d3281ff01a45c0937b03ae15f40b185050006100472886ad1a5a39249b795d91a5e49b47258d3309c235ac6138d4b007a009c96a88fd10fe01ac07b80ff24ba361a696c1630a0a34b2699c5e3187934b628e85a89897386c99a41d782c6000c0eb8c4b1a9600f40138d2d1ad6324472496cd12c24a949924d2f8d720aba34fca1d0d3d34b60348163281a392c6268c9190063952626c7711c91312e0eb81630a0a309a616cc530e3e3122613c51d0c1e0ff42d48e49257e0822589c02d1c01147640e88172bc1075e5c081630a0a207440b8b1309b613740eb86b90a3a1cdc4dac6b9000601a440e881b044226d434d86db0a2639824dac4bf14311476034934b0d72000c40e881b0442094ca068d4f0226144c73086db0d36007450c89b5019217bc0bb42538d72207440b87371add075e26e84db00d2000c0eb8253187e112c2268c150a3a35b469a803d2d9a2584913933c8a3b01a4a068e151cae353c28e8dd0982b01a430783fd16534bec104425389b613740eb806926f6058c2328003098207645948c15243a))) (q (ReplayFast.packedGroup 6 0x265c43887cd27a2050451c8415046a544c8b045fd8d261a34342869728024c7438b846f1471136e221843f088a18dc2cf850d02821c5c1e2c69f0f990e9eb4793d0873b25ac3bb40dd89b603742fe83a7078a07941ce86431ef217bcaa84643959a05442f789f2873b03742fe84db159a5804355839d078a104c31681e503c2207c40786930d0a007400980190ab22b043218737098a4d0438f898d132e374443891590f9a1914362c581112917f61d384bf897e372436890428bbb10bc10444db8bc60f12237c23505e103761d3862d225a177426d839d074e0f1421a843f1282250c47c88ab226e14743e6942908d250040a0809d00de1e1c38b88f311fa56b428489ad0ab22734a358719013e192451b80dd0f16298ca4d8333143d03763568865129e57743a380dd08de14a22eec39d0bba250c455913728521384a0045dd874e18b489644db874e19ac1ce83c512861474364439d878a178c2fe84db074e0e742ee8acc8bfb1b5c1e2855909b60e9c209862d03ca1a3400e8013088610fc25d84b90bde178c362866b02ee27c44e68649128651ac8d096a9115628dc38b8787285223fc04e8a630a1a526c3048a1f270201842fe8ee689b71b5c1d3839d078a18b43468013088610fcb0084db0ab21aac3248669128622ac89b87cd2852514c2349401028202743c387170a1a182425d84b90bde277c4d9946b13b6526c4ec93810bfa3b9c8748287213517f6403948e89b70e9c1e2862d03c2203c2fe86490cd225044a188ab226e1f34a1484692802160c44a84d909b517762ee8abc8bfb0f14209862d0d891776209862d2da24d0438f85fd23950e761ce85dc8daf0e9c2eec43f20450e9e1e284130c5a0e9c2ee86c58bb217a42f785e315a627cc566856b0d891b4633a867122b11b16ab18151115a248c2c545dd8c5a177426f96b28bbb18b4b59852d087e22aca14809d226e500438b85090d92136ea2985ef13d90e9e1e284db0a5a1b142ee83a70c5a44bc4a19137280210fc4559429013a1c5c28486c98bc62af22eec52d0bba1b2455e43a7959a2b1431b83a68d8b136c1e2852d082618b4349868d0d0a1a5c21f96010a3a250c2f485ef225e2b1435589f30d8a558a364c631074d1b164598999280223c438b934f14711aae4e8815b14d5137e20988ab226e137ca1444db89ba136c1d0469fa2de500228ec8ab226e1f342c384688937195c8ac44738f0e0504a6d43c58826079400c83c5155e126c23989c701a602aca1788ab1166250c4cc944728022ad428e86750ce235848ac451d887e3c9426d84bf1e5d11ce24d83c5155e11cc209881f0d261a1439b871f2da24d0455a898d0a3a2ae4282867520a114764cd950f099a291a28ac8b32879141640c865522b1126e1e28aaf08e6104c55985d52da22ad2239c64d1566175423943c5878a126c25f847289370e9c31884738c922ad21e2c62d08e614b41e284bf156a199cb54849b128618dc4558ab10b0e1f3225fc6770cde19cc6ef9158893718b421f84450cce5aa44a1878711561f340a085870b3e2ac21e2c3c508e718b421f83a70c622ad4aea8666878b0f1455a839d8cee0e721e2c4130a5a19ac4a188ab2d521e1c3e68141087e44dca00871728520274ad68ab12ac627ac2ed8ab32c02296c1ec84430a1a180c4a0899b202640ac8a087ef14e640a442b838b1572400ca4181e9250d0e9e221843f2786141c38b809d074353cca00439d887e40aa1cdc6112abd0e1e24886a3070d0dbe35588b8863f0e741cd42558e161c3c18d424f8cfe4fa2123c153029e2f3a0f1cc1f178e05445b8406d807201b20b1c349077d01b601281b5051e01b2043c4110e42187c412406f8d522c4a034c5151e9500c614682892031008e14490c2800701a4018933107ee10040118003095e01ba001c163010e000c7244163804601a4018933107ee100425a92c922b9000e04381631ca21a840014163810e1fe472a40038046021c70880310dae01a4998800307ee10043c3837b03c638d43b58e4f0dce1b8c6fe83851ca5008e04380310d8a10fc40e881b004649340b182450062008c40e843f10361b1492688071ce600c49f2880702c61d8c735416380621b5c01186e1010e01a49968c8d1c91008e043803100d24cb4646802310123922011c7f5010e01a4018932d191a394c998836f1ca21de46fe86c526d2368436b86c90692000c350828101fa256c4ac896124b61d7c91692a50f2e458c956857d1b0e36cc9c5923303aa12746a58e352dea008c9f7806b0177168407b9260810f1dd40438031096e021c12780310dae01a4998938b0176058c12a817101120124361824684ab0fdc20087ab06f502ee018938b010e093c03493310d8a4da40ee808900921b0c05d84731c71093e01884470942126a0ebcd5507161bea043c08700621b5c3ba824f02c738e436d876d1c79021e40e8031087e206c3628163249a1b5c3708775010d058e01886d70d8a058c3b0876d1a9a1b6c6a841638ee600c400180690eea1db412a8e5902c614f425a81d72715095601886d70d92000c03488190db6395c6ff940d1ada008494e8254848f1454406416384fe380a07fd4b11239021e2898e58806300c404386ed00b6091c959408782c600c436880ff010e000c3b78e271bfe009c35484db02260c7c9174163874e) (q (ReplayFast.packedGroup 6 0x203620c837a8fb30cec21694488f7710cca4c478f8c921d86298893e8e9f08444f34747888240dc364848320951c1e1eb823506f91bee8c7866a83b70dfc0ed83788dbb1104723843f1c620fdc00984810da639545a780848da33af413c90108d5754fcb5d46a9928644dc920469f885a539a34bc54b0cd1190e10986648b4f270c28ec0ef0eb514168fb866289b71fb4a4144d78ad62a6224dc6350a09114e3198817093510d62908f6484370b5c10d8216877f0c4407a43858fce0b0a19ac42f27650c3e544844915210aa630181fc850b4d8c8f183be8437234419a41f7a27a4de2037c7f9103e1a4c342863f03ee01bc39b904c83ef07dc31f881f15021a4c342843f0892086a0fbc63f151101be40f82850c7e1a4c34281f70e6e01ba142c63f0d261a1414285870e6e3df2142c63f0d261a1421f821a83ef18fc40f86930d0a10fc0fb821b8e6e409a0fbc57d003a17bc0bc81f70bb211fc31f878f0ff2201c40187ef01ba186440f86930d1a1a1434b857f04362b4c142898d263a28e439b830e850b03742ec8ad30fde207c40786930d0a110439b90311b9e023478a85a727fd086e32486190cce0aa44a0406f8f1e17bc2ec847f0afa1fe440388030fde037430c86090c06007421f806f204e161c7be955102f218fcabb8abf0c8e0c3c3338a3312861044a70406f8f121e3c2f785d908fe15f440187ef01ba18643048603101e110421a843f043640948178dcb2092161c2bf86d51ef655440fb863f2aee3c4c4d58abf00de191c4798667129e25043848894843717bc2ec847f0afa201c3f780dd0c321824301843f050a086c809901d0b0e3dccaa8863f2aee2afc4f686470b56199c8fa81c2850b1e243c7857d088210d421f9021206a161c3658f772aa207dc31f8f0f135601bc4798719129d086e2f785d90ff2201c3f786cd0f121e443c7847f0afa03740188435003a1c64390876f043618fc4d489d702ee27f44fc894f082a25641bd92bb06760eec4ff421b8d9a11fc30c86090d1a10d400e8013087e006456089ab157e297c4f68a330cd6253c49a856b128625144ac89051242229495d821b04e60a6c1428587270207044a9900e861f18243468441003a004c818808d208a406c1c285ab20163f349c081a70746217a154c6930d0a207c31f87370c32203c21f871f204e373c2c3857f1efa07dc78a84d70c92225210dd0232026162c25d81bb1d61037601885e9026a282c31a80dc82bb1d2481e40dd826a141455c8443088a195c30b86930d1a1d5c3a48dd6806303740188135826a05742208dc709061b246e6415d8da2190c25f4135887e370c368902a8063037423f868d0d0a1104009843f0d3e1b2409a8dc32042408c812848b1d620574154866b128622ac89b87cd08d250040148787043606a40ee81d320263f1444f9003061e4ccca958ff3070600c40c1430f887e04d4220902101ba1a7c3649025055219ac4a188ab0f9a122c758847f2046057489b940108d21e1c10d81dd2026074c7e2889f20060d4c0a0829f29c60df416d8a2884371c5c0148141013a10fc2209021086a004c0428089023a3d0416d8041011e147410d8863028e050c4ef949b13b5086e10e821b08a50aa60ae8135087e110481080dd0d3e1b24812848b1d62408c23f8435002626bc15486ab023a3d04020808f061e02244f9851d09b63dd401493d689b7004c06e847f087e04d422090210d9240942458eb105521aac187808914d6057404e81e52aa2166c26d451d919622fc8b1937908a7400c14f8ff2861f10fc0ee807b20260a5c51142a9826a10fc220902101ba1b24812848b1d6207941a49601159a0c3c1548f74861f00740ec81748553053c2f389f282bb04d421f84412042037434f86c9204a122c758902308fe004ca148f0d115622cc08f894313324bfc042866b08d23dd40ee86ab06a6404a09ac0dd0d3e1b2423f8013061e121424190391d6e0aa480c8135013a047ca1492ff115622cc7bd8943133219ac23483530d5504d606e830f09061a7c364847f2072121475b82a92032207c0098f13005a1b7422992ff210202147bd8fcb035204bc0ae89430cd604d44e8415d8a3a45340ae86fa88a70374364830f09063c4c40f86930d0a114c16982db0e724112229c0dd061e120c34f86c9090a3adc81c811d1e8e207c78986dd005a1a4c34686850d2e4f7444488f70df6250c4b4866b1472148482387770eb61c5c354935108a6580453546fba26e147423486ad08a51b76349868509aa138439b90448553004c0ee80850112047c08e82a905463c4c7a38ff920121b5e16b96d6861f037423f84410d3e40b4364902f206e1244759844100261fbc40387f9206a4054819830f01124c5c2f38f770b0e0a5c50f430f8ef21b2c35181e5088209cc1878ff5053e401436b844100264bfc8408f77113e3f1a36bc44101ee047c08e8f0f210a3d0a187c441003a00cc1a89363117a25d498d8797061e3dda364c4410d92200c81b46c98d9211fc3468685090a200c75e87f30ffa202482d90590e06407c13982ad054e3ffc808955900663e2c89e93628d9310fc401902a8d3f03743218803088210fc34f9021090e409234fc481091a40ba321c441087e40ac24090368bfb1244aa7413583ca04d226dc6930d1a1a1400e80130d2e006426d8ac10bfa) (ReplayFast.packedGroup 6 0x39ac0018df5080618541fb86091aee0bd428682dd18f11a4e09b915b0d0b0fc40fe46438a7e44b20f6c15103d917ae1ff83f506ed147600980c1003d14660099082848f091c7e18eaf035a3dca123cf6b1d1e06ac74f41e3848e078a26bc2471ede3dfc1a88f72897f004c35f93ec8937093475b827f2011093614c82811d590076b0a8456802700742f7801280df4c249b84013803a2a042ed806f0bda2a7c56a85e715222a6455680130a9e48344a0899b2836215c5228a71026b03bc9dc40199246243a009c01909362ab400e8837026a2a64009864f049a2a7c4d793b901b612fc548861b0cc6250447c85ef13d6309c29444bf8bce0072229c64f102215ac30d86631282266c494883b107216b41f48518826b176c00e401394e22a643278857133e269489b891b003200740098135153e26bc331861f0c3a186c9d88aa4826b00749c385e108a6295c54892411549006600e8a070032288c5394019826a006454f4135803a17ac09a8a8080331a1440b806f155a281c4e1801d00260064310864b0aaa19a44a08943133622ac9dd8a310bb62a6442b8a71277203d40a5864280df01bc00e424d8bda0072037c06f14e5007626b8a9f097e18d432b91590bd2135c54f84bf0c6a007400980851502093433b86dc897f135c54f851d097e281c00e8a288a3b150428e4685939a281a28ec01d1385135e26b801d2cf5135e0378aad0c9600744e185550cd625044cd84d7184e20f226bc06f155a192c2aa866b1282266ca0d8a450a3a298c1998331142e1e1451844a98f6e4f9a222c5550cd5110e077842f2349110621784a8887f1f6c4ff430f8c9603762a78c1e803b0c3c54f801d01ba11fc2f8806f15222ab430d864b0a9e198c4a0899b28362914018c65b147100761878a9f00de03742e88ad50d261a1400e95f3006228ccb1880cb0e7228da018c01d0c760c3c54f806f10aa460c0658a1a803b281c1878a9f00de03740f286210e9e11042e88ad50e8e199c3fc89411286266c455803103ca007421f844515322ab455288170c72167c0a0817510ae07bca878a71081e29140a58a3088830c3c54f81e50e9e0374220801d087e05dc4f38a9102a23dd47bb84830d923dea187c4530cae03742ef847f0d261a1400e843f13ce2a94221863521da45148ac8a3101962a24187873f0e4e38a2221c5df1522195c2ea847f08822ad4503815108860c3c318915913d6367a221c47f088210fc4f58fa081bb110c26b80dd153d161632a884281bb17a422980dd156d135e221806f1502135c28e8c270a7a40f226bc06f155a192c408851d0a5a15646138a891ba61874a2c84c50b0a250444a85e314c62a449df84d6987b2154aab4c2d8e9244924d6c751224926a68c78ac4888730b454f806f0e9e2a043248443135a26a4301861914721414556891d148926a63a78443003a0b9461e93711352178c0bc49a98d261a144d44c3d8e9e110c4d68649151228c449f8aa4888715642214c2d8bd22a02126c441087e0932613c74915591d3e3a78a06984b4c444d24c1f8a0a506a60ec64b2835305621396c8979f032417646978c961a5a5e6c14103dd2f1e207956297032e0483682951d912e06144828b1db92dcea8c8279052642aa368c6d11ffd2dc69d08942969f41dc144828d04ea4252589c5ef0ac90afe21382be95ab192c3238ad495a739a40434acd8ffa1302562c2112ac52b064358824957f443c3b59108957b109c3a880df11d5287e2018a1e849b093471a8d49091e388255cc6570cf12ad600e85ed0bbe05da559c6250ad6054c9744ab180060bb2557d05d04fe3b02539c5ed153d29ae077953c861f0c3c5404a63884a29c252fd08d0502419a52dc4250b09190e503864314ad291e7738a471dd928e60778ec48b4f03bcac64443888610fc2d3497590a219e228ed553086619744ba801d0026082451c851c92eb554c4ba86750a39291e2418ef8947317b41d24a37888610fcb58449b89361472519d39b0b364dc2514c9c3041e279a511c2131385287e00182ee943b439487c84832219286e3498685083e3fac39d867b0ff246524dac3df268123f643096da8d1b000c20183f705dd127e391849e8b4f18fc47e451d953e01be28e85a712ea10cc32e8819003a004c10483a5109a2a940188a07136a18ec5448a910e3e01ba2d3c9f90a3a1a4c34695f50b4e4a1a50cc0ef250d282e31089c693ff0f449c844db89b60b0a4fed3a32b9d27ae4fe8a988e8f10fc3a3902a8a3b27ac349868d250e14744fc49fd88ce2a024fcc2c30fde520a4f6c5492d5d27ae4f889ed086619742f7865f0aca08240e989ea93e7122c77149eb8a7a2a0423389ea93e3200c3f9943e93db176c54c49eb888210fc86c85fd21e50b06ab181510581277e4a0866293b70e94b5b49d988ce148a4ebc9150cc5274eb1e8942938f08444e3431d88660c72011c28d0045274626085f0939b00c455246438c42084c3218943115615e4ae789e70bce2a424e3c665231e15e24dac63f22b126ce31b859e935f14fc4e149ad8a622a224d5c003266526a639d96a2931f10ac0cb9366917f50cc7f588be92eb2064a574973a50e1474161495dab9e44442c648fd8196141a47bc53325f123ce224902291a321347c148bf8e764c9a45cc41f0401227e21993b290f718fc9af48658f4a)))) (q (q (ReplayFast.packedGroup 6 0x69c2e68178860b000c1828de31be20d4c6cb4305a4720d441aa8d9a83bb1acc39c418382be016c0c18375069e07740098da3000610041fb83772bfe384c30783fd0c1237340fe81b917b62e540f3807b1ada2cbc0818d8901263c7410441dd869e060c00183750566183c1fe8ec707fa0134307808503ba0d3471383f7000637b420186150c123924b7881191ada0bb428382d709ba31b20eece1307ee000c6f6840103ba47ac1bc8c5d07520b64182434f800637b4709818306ea57fc159804d06920d3c1c48da2875337340018ded08060fdc3048d6d05da07fc16b9289170a06cc6da438987ee183c1fe8609041204cc0e59289010a14640ff4375800637b4709828907ee10043fc83791cb60d4460c4183800637b4709828907ee10046a682bb004a1fe41bc8e5b06a24d8c60d88b70ebe060c1ba92b311f90dd60018ded03ba301416c82d706e9060e6a680031bda384c144881d103237fc01d925508ea397472c81830dc638e4b748090830737fc0018ded004a384c14784511b6a06d41c487e70306396a1bacd6d060b118472b42dd8b7a0dd2150c1190a15085e3ba85a883bb000c20183f705da118450f415f900e016a036c74d1945016e036805b0fea0ea41508e47000637d473c81dd1aae009401e848b02be36e44a98901120e473c43f8949066201aa0afc2a11c8e07746ab848b02be000c6fa83a90d4a085c7049283091600f40018df5004a1b344ac89610ebe48b4952850f27de01ac2d080df01ee49846c842178542391c02d839f0916000c6fa86a52506122c0018df5007a1ffc6bb80250d9a256c4ac8961239e48b4952894927de01ac16982d90b4203dc0898e6b292e035427f8e5483bb39e41d4805b08060ff40ee83b10096085c151839f0116169c13442178542391c704804b00b607741d480031bea207420183f708ee1dac73983051c621dd472a82511aee0bb416e93e3042e135445b824f110d0c1602581dd000637d435292af1cee4f7c382895b0266473c1828dae88ef0a847238483090e38c472a84b313110ec673c82a11c8e000c6fa840307ee183c1fe84010c2636e42e585ab076238241d989550722120c2438e311caa12cc1778e6b05b231a21d8c05b054616e21d4c003051a37d2182c0031bea487c4008e7682bf016c30783fd02bd0a86150830508ee36e2182c60f07fa546a150c84300db01b472f4251823e0212036c80900b738741d88d5700da0c1472f805b0542000c6fa86a5051e0094245928312b6473c1d4405b800637d41828e5f0d4a01b402d8e1d0762355c1478e790d9609449598e47091650ac94181a9036a06ec4ac8db91b5e48b4099907d27dd09461828e791016397c70e80031bea0ec46ab828f1c120adc12886c9118a12448e78e3111ea47ac6d743058dba004c036805b1c3a000c6fa83b11aae0a3c012881d0802184c3fe8e7726c622dc3af82511c12088c370915111f501b603683051c8e41a437683fd0802591c9fe4305802601b411183b11c3a000c6fa881d0806206c1fb8401060a397c370869b0d6a1adc359965f1cee1b4c73582ef06a20b6462f43a9935e08c2182c0031bea0ec46ab8e1d285606f46ef406d870638740018df50762355c147802507fa100470483ab075211442cd405b9c3a000c6fa83b11aae0a3c01283fd0802016c1c1806d060a38241d480590b37391c7c588c5239e4d8c73b87e9135e56e472f43058c1e0ff402994ca80db0ff420083ab00ae0eb202dce1d000637d41d88d57051e207440d860f0c2601b402d80571c8e36e40da83051cf2172c1c685ab1852339413086d30916462435b8e5e860b016c7238d57000637d43f9942b1cbd01b60368e79060a0a861508e46860b382436c806d1cf238740018df50762355c1478025103620643f58e7726c622dc3af8091237a36e402885c31b221f9418286e31ce501b670480351c3a000c6fa83b11aae0a3c012881d1032495446291cf26c639dc036805100b2364472387470a421b2473993f3056d01b670e80031bea0ec46ab828f004a382401a9255118a473c9b18e7711964a946dc806d0e8e166c7234747a5821b4a2cdc60f07fa015410643b19c3a000c6fa84030c1e0ff4200861305120ec4024804d009e012c6c883151c12391c6dc83a905fe0e243a38e790b9616ac64743b19c3a0ff420083b10e9e166c3f983ab075a0a9c951474f800637d41a887fd1ced166e1d880031bea387414483f70c12100430987fd1cee0de42cd9317130236bc718859f2605166e00987f31cf220742008613054e45445278e088763387472f859b07621d3c72349af800637d41a887eb1ced1d3e3a788438eea39522cdce5f000637d470e828907fa100473c880b255e38c442189af075a166c9a38e470dda591a2cdc1d3000637d41a4834f1b5e166c93749afa55e38c40018df50512100c40d83f7102e270c6d781d90b3626bc1a487b502f21aec0998e6b05de36e416c838d18c926be00189af1be9270e0018df505120d3c4d7d3472566391a421ce79000637d470e828907ee0ff42008e0905660eac1c593171b5e0ddc1a78c168e9f000c6fa82890e9e473c4ad96cd0ee238c42598e6a8e9f000c6fa937911ea35dc6d7811f25fd1d1e0018c110fe6498a39fc04b0396021236ec7f31cf11b261fe84010f6e0eac91542dd9c62) (q (ReplayFast.packedGroup 6 0x6c32b89da9643294cb018a8495ab10bc4fd4ac19ffe09d48084ab98d2a1a1c898841b0e6e59aa4fdc32b148127d61988a2c93d30f6c50a49c587b601ecb1f49b990a20c724c0c10713ba27d4b0089d4820f177c2ea810710a61a6400d857b0c66205c4c049b182a2054c4fd49818d2a005c55c866f2561041e2ef86870bd24bdc00d85ed02f2214c0088221010a4cdc560810713d226044e28a09041e3dd47828e891ede02ac054806115f9041e42985ed0036177c99b8ac10bd200440428ad50d1e175423d868725ee05e411089b913ba26c44ea815716422ca42428f75020e3c1a594cf77020e3c224dcc2211372054c5908063137d2c867498e911d16120c74b88090ffa3a3c1a88e9a937326e44fd8063041e56ea56dc8091d2d2b562ef8a8c9583005c06884572b7d0ede1db8a6c956f006c113822106f20ddc3d58176956b205c20f916681f303e475e4aad85b60b5c7fd4aa5844608847f8827520010e5619c8394953f14cc79b4a998d8e4a1a548c25723c904160828e7b1d0a04247814a89ad9e2c8438f8b248963158c2b284b10a192a0618d850f062929ce18d959b0d8d28a60068a2894e31cd4a3b4a63901e18944414a578cae2302527c42f24f52916326853b146f119c2944715859e1c52519c42f01de08123ddc65d0f7528c621789cc92eb19544ba4a298cae1e5c07582069447082caa585a6943f191c4804a1b802a003c43f4511902214442898883133e20e2435c64b0c3621ac9204a17a58e163225fc2c7097d281e16391a5097f0c548b284bf05d927ae38b920a93cf195c49c49cd8cae49ec00982088bff17fc2d741838caa18cc423818310692576313815712b90b9e17082e70809270e4188603108e459c2cd43bf80a60efa4d7c20b13130fc40ff498194b2053c504450b8d120f3419d868b0cfe142a4aac6330cae107c0fe822d24f608244a9c0930025252620e8ad727f24654395815e83071b8c8ca870b030524b63ea944e806f00dca0a490780aa470a480c61b0ccd23f640c843322b5237e2b586470b5d1006200881707ee000c1bb87b4918318c42ad86789133254c2d592dc8d831b0433d40b78e1a02542694013802602da3c1c0130f05222e00996a4910f004cb36487f8026593a439c0132d35218600995969087004ca7b4833802652d23ffc0132c591f7600994bc8f4f004ca52479f8026564a3cbc0131e391dee00988328e9f004c56d474780265652382c01328fd1bae00987a68dc3004cabf46dd8026519a369c01329b91b2600988c08d8f004ca5f469b80264b1230ac0132985172600991468b7b004ca8545a980261f722d3c01328a9166e00992e08a1f004c9f6450b802651a226ec01328c112ce00993c888ef004c8d343ab80261e7a1d4c01323510c1600992188543004c89c4291802637a2142c01322a1085e009925683af004c926418380261dea0afc0130d35007e009801e801300243cb413da45e4e3c92c405b80b6060c15087ef0ff204f40af83a90b91057e09e82a10306057c10b81d705220a141d48860850b1bac30783fd060a2ca43db840107fa0eac1424305800610041fb83790c12184c70c8e0b0906383c02793170b3e0c149818d9a85231bc400182b2850b000c20083f706f21bac30486130b3e0c141488d971b3236a46ce803307160a12148c00303724d146f08de51be20e2cb62413d82be060c10b86f100060acc148892d02790a46001840107ee057c1bc81830542075c09e84752df60a4223ac599039e49ba1d4d6fb02790e268e9850b08b909162cc817883af016c3f783890542057c0c182170dd61bc400183f707fa10041d582b3075236f40eb8049262e0ddc6ca8dbb1b7e4f846ee41d791be225c0eb84930489075e00186f1056610041fe83ab03ae35021d4c89900b50e260af8183042e1bac378805b0006100c1fe84010fde1fe41d582b3062a36f46df800308020fdc1bc838918220bfc6be438980060e2c6f98e751b1e0d4417f8c0e86eb187c3258ac08543085c0c186f102be000c15982a085bb2e9c59f820f17c90a860af8183042e1bac617421783061bc40af8003042e0a84aa382bb185d0a8610b82a10306183c1fe820908ea013495992a304e65bc43b580031c7a37bc352928312b6473c9bc92671ae10a4600182910916383c6f383751b3e06f49a24291800634f46a08d39052206e49a242178712016c0c192b30de20ea433b85df05ba48cc35e821688eb207440c95348713016c0c192b3102e206444588de8543016c0af818325661bc440b881905420e24aa38855000610041fb815f00b61fe41bc8183102e19dc2f685d50bbe237c5bb8c41187e306c5598c4488a315ac1d8c62525d10e261fe82a100b6100c30783890636205c40c88550bda03bc0454389831a082a150c05b02be060c12c825b0712100c1fe831b11321bc400182bb04ae10041fb87f906f2182415081d925fe04640ff817d0bbe0ea2150c01302be0fdc06d881b103a088c34d80030802016c3fc837903064acc30a8609060a07f41d485ed0bbe0ec435e8085054211721d8c6f10006205c40c86c705ba1c5c6628cc719622f7421284130ca21dd443943a980b6205c40c88548713004c40d881d0446096c34d881922e10dd60018e0f0522379a1a7c133039647c20c1c05b1006060a1a6c04b0266) (ReplayFast.packedGroup 6 0x2740668a8516421c7c4c689972162424c43882fb05fa07cc1a588e68327089c4ed841515420884112875914061c5ca00898d1336041c54d8193183a2aa21dbc3b706a30be41a843b7844e276c20a8107044e276c11082250eb20be41db84d6844f0894113817b05d50ede34a868f0446088420e88550eb62714aad9483142a1fcc5a7427793ba3d9c17f90b2821b0434516827714be0d464fd89be85d7205cb0542778e2e28b434a868704ee0bac5508a210e6d0bae1758225044e0eda13bc717021a28b4112822105da107420d84151542280c529862d2802265c43888ff13c629044fd832906a226fa086ca2d044a08844fb810d0eb2280c5468277019a2a8417694e30c5a10544a1912f020e2a6a546ca5f0d2a1a1c1128221151a0bb420e8736951b088411287591406297c38b8227013a0bac1d08aa1076f205c1db4a5f844208943ac8a032cd60bc4899841d013a0334550942911662664590410d844a08844df8ad515420434b3591330836280ca71862d1286041c3218a9a821b26fc38b8ad515421a543438223044a088439b8333142a288417683f108360c5c501874329c650044b4899710e250a408687770de20f6caff4a21813a033c1d08a0293ef28b45108221044a1d644f18a0313ee2a8452f8a8d11662a144cc80cd291250024fbc225044e27da546c4132b96297a510ca2d044a088451081e5181e2a844f194e31286297c459899928021c5c8998a532c022a3408385d11536511c54a4a5f8c5a0894110942911fe02748af8a529443310c51686950d0e08941108a03083659ac17680cf0e6d27de40b841d076f0edc20248bf886210123acc41b179d1a663a69054845f2a6c0edc3d7020d00ae0159225045d05ee621817b076e28540ed8c110d31076e0bd8a1503b60fc462186950d0e19047f594330e76297c33d4699938a135a1dbc3f108661a543478c4314261d6411182250442290460b900d1e9227dc13b82ed150a046c299903c83b70fc40bd8c4303b60d464e28a1483b721e460888bf0036089c11084d702ee3e0ca05869882f70fc41118221076e22fc608817b09ae2b020bdc68f04e61a1c1a888790e0622fc6218227044201f4546817b0f4a076a0bdc01b02f50d46111835104ea0a348554973823a47ba26bc4d713c50ede42683b718861a543478221100a284c3ac897304ea0a0460b908892e71a543478759044625cc1468c17214d25ce34a868f0eb2088c11090630ed641821dbc3f11886088c1138221169e1fdc608837912e60edc552828904fa3fba1dbc68f0d0e09cc1108223169e1c0c26b842b076e288403e89e29443088c1108aaf04ea0a2c76749738c823fac51041938d2a1a3c4b9417b82f6064a45fcc430d2a1a1c45f48f38a8a23ca621c9bf15ab310c56a8ab4988703dc6074c3f8f4a09ba617ca9b01ee4e7a614c6212749309e455894328b1306e205942e876f0edc52943138af60c4a607c017181e27d413b80d2982f29043a58aa8982326440834c0f844a08844fa841d05d92b6e2aa96c895231884897495d8ad62572536c3c91521299e111822513ee584c18b4a658cae0822530c61f0c85297e3fb87fb2bfd296650989f694431a54343841f0cf650cc39d48ef867223ba509c223044a10bc2c34a0f8c9620f24f7c7f5287d275640c843322cd26c648d86428d331a644ea89ee8d3326c434c8a609173190445c49f593ea26fa504c4112da127de52089e9864a28b24eec30306023d4a4c0c339057d161e077831486a3088c1108a5e84f741b416b8f2084ef1cd420e966a8327088c110819304ee1ff44c042779002064e13b819314a60d444f189e9044608842c38e8b1d1a09ec56d4587844608842c38f85050e30422c3c2790526306a1a8c9e303be176c1118221152a065c536898104421fcc4f88aa90f823e447cf83511f81064e13b89d50326077c2ed85ef02fe161c0ab8a028b0f041c5338a6514b2191c233853711be21b44a2920c832709dc4ea83db13ee294c111815713ba284c2c3868f0d0e004411081930bb617bc50792f71412119c8384a1384460884765906510120a1c84549dd86aa27741498279101242a24eeced3101209ec77b49d593aa27724fbca1302ae27da13bc2231362288413b8f709443041c26bca9b0422280a13bc9b104ee135c11182211ede3a247bf8025007628841da9363056e22dc3f9875f24aa3e02510c9b1051f0a3c7b944d79362041c1108a21142627dc10884d7051f201c7c1427784420a3c6078c171d1609ec13b8e9710123a3a60bc1bd182d0a3e11182211f0a3a34149828f1f2a20247c94c1b90123e5260bc279050e3e1c608c8091f19303e7b782791d1127560ab89d4941b06e474349db8d2a1a1c11282212cd6505c1764699829e2832083c9db181e1a6408389bf14a62a848768a2d0e42177c2ea8a8d273a2a524edcc0f0d3217b400d817514a6280c4df86950d1e08840a784cd1482276c55487590e963efc7c788070ff23e741a88fbc93b721444ed4c0f8bda278a602c3f703f91a662f6869901ee088c0088221100e17a4401808513030adc75f8a148d3303dc4c086570c6a17542f6801b0d32177c33c8179228a15ec0fe83f7083647f430b49818bda26044f18b29841e280a4c0c5df0bda006c0ba8981151a26c47c149818bda26044f749db8022))) (q (ReplayFast.packedGroup 6 0x55c5da46ed829e054c5f946eb97ba2e5c0a88cc28d77046404145b9853e16e2034c6bb0e1a057a008c01100d11b860088a068dbb00444a946d3802228a2366c01112911b260088a308d8f00444e641838022060a34ac0111531142e008850a8d1f004451145198022146228ec0110a39004e00880128d0f00443c145c98022222a2dec0112bd916a600888868b4f0044439459b8022218228fc0110fb9146e00887a68a2700443cf44dd80221e5a26bc0110ef512ce008874e894f00443a3449980221c1223bc0110dd50eae00886e08753004436e43a180221b4a1c3c0110d910da600886c6869f00442e4431f80220da2186c0110b510c2600894fa860b00442d342f78022166a150c01109b90a4600884b2850b004423b422f80220eaa113c01107510896008830484470044150422180220a420edc0110509057e008815e803f004400f410d85ce0902021c0432595041e0fc81fb07e2180c104401180220cbc08640118022041c11282210eb229620bdc7d32905041e08682d313e9006e2ac812a8023004408381db044e205c4f18a03003605ec8b3841902ea294c533814f11a1076e50180110d2a1a1c1108aa105ee28b439c8721155a0e82083c011142a27146218a03137e2a84a35810c802328540ed8223044227dc9cf89bf13c62a6c32b822f05660ac408382430fee1fa4a1f91170021090eb408ec706f908be9cf822e83b7284c50a8a41138a135c08381db048610544f442f785a60432170c417286500ae047802a855f0bdc0fc42a9a50e215213ccecd212e41bc13c8ede84db2dcca8c9067050e4232129c42715b5090e55b810683d7155497941898c3e39a49204017882a07aa008c6950d1e1d6c5208011002e0b0c60b80f5255504f621782ea81f33d3407c8f1881fb18f433d40bb90a64aa2035c6f300ca1262034c0f301e2007c3cf9618808b088400f82cd042e4d4c1364033956a412455490290066124475d848d2082120c5579034807759fc99b403785520822019c03b201e2ad4824876b20a61b9c560808d0e1600cc188875a80672ad482480330eea410425190350d9a416c33b8ac1155240a40348ebb004e01146ec8ddb1e9600dc43b8875232648b428f851b1a4e4fac9f784d50c4615ac2b19321013a048201dcab520921dd482080330076128c81a403b80d23aec01d8ab520921b3c5549029004e01146ec8ddb01fa25644b091d7070e1d7c91692a51f9e40748b193ef00d6075405d8f4a81fb2ad48248045179d01a655a90490eea410425d8032808b01a475d8ab52092303c022808d027a403c02680fd20a609cc55a90491bba1afc9a482431356509417082970dda407481a85bd063e1484134830d1e9504f655a8281209103f61398ab52092377414c8281051a0a5c75d900f1ffa4074a128308808b09cc55a9049155240a414c8281051a0a5c75d900f1ffa40740228f17111a1d9c7a5818d20a501160198ab5209237740c4830920a6011481a84a715710116019851309764102019c0331d760114034cab505324122022c04512c24a944ac875f00d240d4554902900663aec0138ab5209200dc7a588970702414c37682af201d01a6554902900663aec0138ab5209200f4b66895b12c2464c95293eb00d6135407b9227165101165549029156a412435192830dea40d455a90490d9e2b52019c0fd201e013401993171f02094c54a9035156a412455490292d9a256c8c98987164100ce1298ab520922a5481a86cd01fa403c5549029053e0a8c7fe901d00665b348ea834e80670a7c7fe8fcf008a2ad482486cd155240a43b880330d4637646ed96cd12b625648c991cf245a4daca11937924a211c426a84c50ad63c5c169864d253e01a409e4c0f851a3ff2129c0fd201e013455a825320912a5656a80fd956a41241408aa920522ad48248a951e961a8c8b1875f12b203f254aca95208204742b2867720b52a5655a8a94979f2aa481486a301f92d3e348873a96531584820420380a2080a14ec29d26d12c8682b87f920b52b56959900e95731dbc820425384e60a5c129420381ea080cb3b4aa9956a41245548ab520924f9455c4ac1956a1dc48244ab98ee20232129c25320392ad6401905a955f25443b5905295531dd48204aa58ad6220254ac77520910d3e7c0834f12b51f3e3e7834307592a3631381570b192a1620f96789313081c1028603131113d622f92f709ea13ac2c7861694bf15e48c789dc8047008c0004a0788520b1c18a8263102e107450395db0609281e20e881708520b1c8f48a0694435ad4ae749fb88520ffc1a18a808e8f0f343a349f7965226fa200c81b08010b9e00182e693bb0844a2348fd8cba23f20f6c62703d917f624685fc92ab0ee4b53492d956a25523ecc3cd0fb11eb631e87ac8d631ac4b5c402f86aa00ba17ec3fb05f913ce428892c816f13cc05b49db8e5a51e24a8c4a712a12756aa594ba8d934c04364474788521d1a443c417110d21c61fc96748c2b1accae945bd800655321dbc64d29c90da61e685bc86a31acca96434b80060da217ec4030c290bee42688788327187c61c4183909e060a086ca2d044e064c0868a2d05f629044ea911685f710545208a131572041c61789be832704345168223044a08841db83510eb2280c0f0822713b62a842038415101e18b4529819305e2) (q (ReplayFast.packedGroup 6 0x28d60b6877b146a28fe3128a68946b058421c88df02fe26264f18988944b1dec56589e3140e4a1c53b8ad10e4f1f0439341fb8ef610f421c81fb15962b3c55d8647144a07e4083841b02fe28d42d7918b263907ee3bd81fb1539289e2c49235265507ee21b8a27158e07ec04e80bd09ba28cc9618a4b15362b7a0fdc439087607ec0fc81070c060fc40bf820b01b614c49da4a278c8e10f421c8a2526ae07e420d8a27125616bc0bf8106944f10dc21e8921226e16243c88a5d263a289a512c09d017a032426e8a3325862a1c21b8987144a28fc54dc93b116a24724c3c4370876261a54cc61b0c3a2aea274c437087628bc2748a8690fb1dec565887d14d1258624e863f12c2032c43d8a1182c207fc1f889e3040a26bc0ca8a1109b9278e07589e2940f4ee443989e381ce007a4b0c49d12c2179c5478aa32602189452a49ab885e0da410246258c4a284a43ec80f086e10f421d86250f2221f24b0c77b153a12740d489c11292186c4d58aab0c8e1554331894111f225824d5c61b0c8e10dc21e85550cc6250c426892113c64e6a24ec49d13c92346439842b0c760814105819d0c1a14643d38a5290e703ac9d7449d893a2812393c647087a10e4b10887310da0fa49b2457d87c6225224ec5a112d2191c393857d030205fc5478a6f258610ac555820510222344551861f093a08544e095f301d6039c4d58a2f044e2a1c503893e893b10dc21e843908764b7c6e08dc5093a241a468c41f26e20c1402a804911a1299e3c3826e91a310dc21c8a6703622342533c4370872166477048d18b324082393c57d12d2281421c843d0c8e16bc4368945125644dc48684370876299c10a8a9923060274468861d0a921392274c72709d12a663238a8f15462704a37861f2be629543318a2f081a14b498e8825150e1c5ca1980cb13560fc48ec820a952b26ac9434a6792d2191c21c843d0b5e21b44a28a598a7a19aa529c22725e128c642a8158942318343d349ab81d628c22bec57d12d31dec54e457d942215f42d0877b086e10e44d58a531c3e17c425589691a85294e2be85a10ef6294c2f8496992d2299a529ca111356296430d849d14a525a630d8437087a10e40d881b712d2237a529c43914a60fa425a8e370ed2390c8928807037a3832529c49d096e351a4d5c61b0c9e204421b843d0876294c4d5891f0b1606ac96f4a7f809e5a2495a4a598c3628443278811086e10f454a8a5914a626ac48f8a7e94b315f42d0877b086e10e452c8e231c3e128c2f84a598afa16843bd8439153229647194a99895e15f42d0877b0be12a56508861b0c9e15f42d086651282299c529480d879a2032533c77b086e10e46e28a591b8128463bd8a6715ba284494380db258601440bf877b087210ec4978ad9276a18945098a69075614cc5614a6794ce2aaa53fc1ab0b15299e30d8647086e10f421c92c302fe237c495886d124225142c586630282281c5024a59893a17c2503c53f0a62270443d8a86849309241cb492fa586213e8c193710dba4a1a00cc437087a10ec00c47e991a22a8a3bdc77b0bda27923bdc5d5152e24bc50281e114ce189c0a88437087a162c48f843b0ef62a8c407864d11291dee2ea8a97125e28140f08a670c4e054421b85e914fe10f42c5891f14a62aac4928909035215f49be884f0a5a281c4e084f313221fa42ad8a6f14aa05f43bd83b91f31294e21e843b1022193c44a492f94ce17a453f8437087a079454a8a59125624bc49089090b16188c3128aa311a2294c5034a598baa2a5c54c8aab0c9e10f421c85af02fe060432b8a5895332a5453385d5152e10dc21e843908664b0c496817f154618942c5891f125219342d74a958c6a299c0a0815328be2952439c43d087221ca533c5df151d29668e28a6e8033188c27280190b15294e2f4853b14fd2906267815e935710f421c89aa9463039c113887a945b53642914a2990a2295a511c85308ad117e94b867f08bd26fe408843d087626fa50ac41b235a030c36481fc942710dc21e92410f2248da439c8732445258e96189d5292e258a503c4370872018c24a4a038c6a195c2ef85ed102e460c9b88853132205e499380b70d2527de42882c293eb18d420d91ad13d31b740fe49e38f0e16224e6c8ab2991271619d951e91d714cc47549bf923a194444949ab90e624ac2d74987a63a1c9c4ca891109d125a649589679242162a4b0c651087210ec3a495f692a7195c31a86788a9b15342724535887210ec29a8524929327945479319140916d621e84390f8216d2474c71f2801234654389c12706281243ec87d11d1072603083bd03910b7e16f834a911b0da4106488bab5e1ec4a544283a19e3be414190aa910f221c874848521fd221e248848b21bd203619d880c8bef094c2fb8abc90ef1d3c43ad18f18351a5e314869690e710ec21e888290c3104c8d045fba4820ec44cb85fb123624023f4c84f0c6620043fa883107e225923eec05513391e9e28c92a701351e7e0b085188f2f583c0bb47838cae144c10443518df208d4899835111a60b2c3ce815e8ef718cc3ac951108b51d6627b963a850b065c9dc81df01ce03ac14246938d26185a37dc6fb28a51d3e30e869680db28cc036474787f245a239cc0ef06310e761ce89948e0b21442c246ed92ce25a44cd91372a851bae37586ed16ca) (ReplayFast.packedGroup 6 0x12644a44a138c3e19a48c6931c869f2d1467e8d0d259e2fac2a581bf0ac6192450996d1069e103465d4933a662143210fc21f12650a6e14d8ed494271cf4509903a942b1d6ca414a138e3e1c8463d41bf837e343a508c71113a928161639476936b18d450a40198bd21582005c0190015219e00c8866926700644994935803224d233ec0190cf9253e00c894e90c70064431485d8032217248cc2c90a251e0e20d8986837f2eb41298b45140a2fac4e5891918e217a432b842f041205fc93d80f113ce083c679805b00c6270465d814f037e0ee43c18cdc92171c7c314947b121624444cd8995136a440a502c25313eb272c5a28a4f0cae10bc10489f5061127ae20b898686130cc463842539a1a2eb4687830904a527968988cfc935b108c1ca4309968a0854324853f139626b463882c714c225044a1899b121a44dc4f58d11061232ec20689e48613192430f880f061233f438f96d1098a4f0441084e307c6027444a94810afe3412184c42f1032537c163841b293a005c202865d019e52ac31f946d2d9655041b482f509a2133c8da87331066015c18449eb858e192488183df13cb4684b68871728ee33f24e9c41706760f348ed92cd1436146c4e7c3692b49272e5a289c9865632624d6c215136d094e5d68d0f168a481c12988190cba10cc961954b135a2fac48c8a6118e2250c455857919762706a6f814b034d26b65a28d0f04a6481c5f58b45123227246384253a40e21546ef82530a7e26b430f8beb18e24ef468889c10e9215e452d8cbb02963372129c61f1a22094c64c49c9a50e4b0c219865d168a526404b949714c2250c4558579002e32ea4e0c61f27552466107946a8337066c48c891c937f531c93a95cd068d26ee20696d0936f19240f549ad842a07ac325946b180517de29f85f68687459417684bf06860b9a4c3c22d12f710ac3c1809324f525a69b886dd2305255e3a8853112ad258694d891c830710740c1494985ee520a3c2c2c70f0a0a943a180db153d249622b897b04dd0e8e1d188cf82721ba2440d37102c2460c4d580c509b91ba602b81a68b6b1b8c96994348a57109c4d644e58e42104429e91a0893b0b1c538443d93a6516221cc6e91249006621c8019155510ee32496d0803325a400c8621093a10f421d93c72d65127600c89690426270400c89690c42078421c8aab093a26fc521449d887a10ec4b48019278e24ac325821113ca28cc018813502fe2a5c2da8a6e887325a432480190c42078421e843908764a1c06d849d058650fc3a187d10a5621bc467831d124a391224ec9690c9220dc00c862103c210f421d84e5154614f44078881093924968d191f300aa46d2487c24f25a521f64f1820a8fd3213418e477b828222e2100c41b01920802312c513040910de32d8291041907ee062801e820f21ec065863f142101be31281068033006450281fb12d201bc54b84370bb627920ccc41b1ec5041e0cc93b3276e041c1fc83f101d607f4b1385188aef196c4f182070aee26ba312c16113c64eda21bca97086e18943f4821514aa270432d84170a6a50cc543887d03fe181c3bd487d8c3e02740648987145d1fa630f843d0c9610ec40892df07c60dd41f48767224910de54785d1152d01be55181fb12d228143f48a870c3a107c3258437087615240378663151e250c48689eb09c51fa6502918309aa28143f480cf066228ba3bdc9e31312082c14883fb01351c9e99387f9150915de05e82908a9b10cc3f0951c89d34f3452941fb940a00643bd84e915562a8c54e8a970fa6187ca4192870e86036c32481fa8a6b15dc0cf8167242513a62729503155513964268aaa80df187421b843b00de586c272406f886e10f4487892300dd127621c843b0c9214920fdc439087614ac29e89d680330064502416f8f6e2134a1f4019893a1dec4b081fb0e4e00644e7816f263213a20b7c77b158610f421c816f11f224a432685350b5e036c06f817f261a29220b7c641086e10ec485891f02de24942a6416f8ef610dc21e814102de162c5654019893a25840fd872700324dc443e8647086e10f40a0816f09d22aec2c58921128614fc3314019893a25840fd887d0e4e06a42a593710282460c04e8019129121f639389c90a624dc40a0816f1396586c00c4727954621f439389690c8e284c4e48531086e10ec331893f128626ec4db4a138c8e21f421b843b150e152c331893f128628bc4ddc90d08364d7427249258ef602740568201083628ea393caa302da05bc3bd872702de05b4492814110fa2a3c3238437087a162c49089431426198c2a589ba924b2aec3128a5c8e4f28fc56541fb893a07ec895939507e60fc405e872690fb1dec30f862915851c9ea3989e309ba08120fdc49d12c207ec9b8816109d221f4492892f140e2b4453b88110e4d24969b88141086e10f421c858b123e249449489112c424dc40b09183013a10dc4978a07144a1f0449d8a74944b10dc49d8ac890fb4dc40b081410ef610dc21e84391596162c4978a07123e2b7453c89290c9e1f042d644e98ef62a645658623158507ee3bd81fb0c3217cc2fc9629229221f456c41fb8ef610dc21e843903f605040b084e915b22b3c4f18a070b164a1c53d891f15be24a43e0962089d307ec0b08141086e10f44078a250b16247c4928929122228d4064809d09d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ad247acd031982306c5f8455182fa410c2a88f8290d333c45f28cb52c0233da2a8c5510dd51bbe57f95cf165d0d4e15682f084e305f432f85a113da159c3778f790fde215440187f9100e1bac019881f207240fc80b86cb0d421de41a9879512de25e496d88690f9223d41c6838b00023f2480382712daa17042fe48cd956e031c00f48bf95ce2c04578814f166511c640c82c7117d014e23885d115b2014c898865f0ac620dc10185a10fa600cc2ec853d1f92410c3fc8803100e40fc81c90170ef21b2c3e2897d130a260c49b9193119a24144af92a1200e4acc816803508ba408a56dc649153d2b66029841b0866067c37e81a315b22b6c10b8ac305d92b6e0cf817895b31bf49004471913e014a01ac4832d9a36c423893ef04e63de401a93171d692b5e8cb82b68e231c4404c84d295ab06341d9405380a62d2c02991311682192c10194591282266c47c933f167254f406d8749153d27161e689c495a32d0c5a49241165d2b3e1ff946287670cec1d9472d8e661cb40af4ab7956e007a14dc29b05052b2e1f18a6295931fe4403837a958f1f9c3f8837a9587000ca9d49f38c96510432145fd9dde17f44f990d89583109cb4c4abb83460a4410b809a8dfb030c14846f78dee1bf40af4a47835a06bc77990c907a2022a446c42f111917ee0a985fa910f221c5234ab98cfe1ed255bc21723652ad6303809a955f030c00f4aa38c362a8a556c34105d523ce2b388f29557340467d9241196d014e2ed80528ddf48248214053a262080c32f85551556174432d864126e2460c0618a7b05220824103875d01ea27d402a80530aea1e9444d96a30e621cac174815f2d021f5c40286ee95572154a494aa987f6552c10b4a7b8cb629ea551c61d1a452a8629e8188953b150c9064a9b8a622d5254cc217080929e63248a78952723e451a42038cb6080c53dc42f04160824078829094f315240c4457d884e255a1b1c5550311080e54985db14f244c420d93bf0cb62bac59c8b410c3a2a6453d8b4b103210cc49792c32a961a3c5a48b43101e23bc59794d5040607e41b186490a62131492f86630e2e25044a1890d226e138c91888250afe15f253dca9901b62c9c9df8b39084644c441b8a7a9533196c105820707f60a4454bc0c30136181c45848ef877223ba549c5db042a2a3e1958b90950f066c5d44a7b964e2d2c4ab8b4094f3176cb1b4a7786522c9a53ac7b72c0e0c62538c5eb21220df2537c23522c20bc441494c094d310141b3c36701422a143418b4e94bb47dc60e49f5801e05e226bc64109ad16068fa81c887334e641cc8a84861316041848b4513ea17b45f5820f1759252639482a0861325242c081bf168a214c22b830893eb27d42c04a55883a21e24e5c0ad09cd2566217892c929f253c4ac494993962d1467e8581037e10bc4968beb0c5602ac3198853132232ec60d88af122251ec38b8723232a10746384845919e0c523e8c86311951e1617b88448b0334343c281bf168a16041098beb0fa232641a783088fa324bc4a48d108b032d142aa87d114aa06fc5a28beb277a1884614866918e2250c20e88ab0b0233f439a826f24161e9468295cf1975160652a8beb168a16040df4a55968a0c243c2834f1395216642682c3287e57bc51f484f909a4fe41618a3f287d1f465a2884f17d61f449d48c7089cf1c8c27347d1909e1f444e545818c42190c4a08943115624342c047d1837e2fac3108b450c8625044a188ab121a160467e863d14a91606324862103c202aca178c1b296e4f0449d84c507ca32ec38b88952b5e160468244d794aa10c420f88172b0a213426b939b264e1e643d0824f09321a6c42c8367068e59fc45c44d7883e21349cd95ef09ae1e643e84a55909a4fe43668ad70fa312643e888448f0b2d143c28308947f1f2c24c4a3ba36a2726ad285129217054c0e147818f0204ec2bd47859a1a2d144e48a3f037e295451d8d11168a4ef44e4890b037e28fc24e8cfd0e9e25044cd88f919fa4cfc3c28cdc94772d142aa8a3f147606fa52ac53f102e2eb45f5862114aa34443a4864314b6250c66e88ab029615e465d4a55858e10bc175865d258624e409c95e7034d292e03083bd038d292602b89c094871cc4395815e947f343410a8bac84bb0f2411a833b04ba4c2a51dc84d08ae524a12ec5eb04ba0b2428d484f8cba10cc0df884f041128d632480df043f1d3454f41bf9a1e087c2f681be92170ccc61a4697842653d48c78696869f10bc163841b006e26ac1b484dd2a4e082a01bc18f02c200da10fcb45066231c448589c91a1a2fac109821f069d242e0df8b45139244c42b185c91462215429f9043021633f44858d1083e3102c0f84a2f8d06417a512c71729f12796209862d0e3e53349a049498646066c4f28c7091db26ac305816123fd20ee0cb92210faa27fa3a2c8631269087e6868b45043e26dc638421f837e44c45f5821f07b232ecb008a24843f06fc8988beb1a1a2d142aa861f129234449de8669128622ac89b9429013e28bc30f8669128644dc23489411336218438c871d129a104c0f082d315260be4407831f082a33747dc842514b60cdc41d88ed0e8a1de410f4949a2622fac6868b450aaa187c324864310c2250c38b88ab226e4fd43e68141129228be65d9241144b179c6824949858e10bc20a949d29d2) (q (ReplayFast.packedGroup 6 0x30545f8446581521fa430e93bf08ca0c9460a8c7688cb1fa42bb865b01521b2c3f4874d083a21e4324861d0cca25044a188ab121a119460a855088cb15d444d943515ba18143038717278202743eb88f9098a192432d89830a46036c23285cb033e2aea365c4c50c92078430e94571282250c4a2899b11f222ac452874d123a23fc2918cc119c611942e88d0b02a207b4ab1809d07ca22542b486cb02fe070c1da83bb14de30ea393c151197115de0548ba90aee2f3c5d8864909ca26ec5c28b9512ae00d22bbcb630c922ea40548bcf14e22ec2148c291041100ee9df865b102e00ea18ecce316ca345a054c7270aee197c9df831d0152255c3968855157b255c9df865b2c5e05ec219928725861d0caa580db01ce067c28c8a5317ba33646808cb711de33ea396cba917621cb45ca864902f64a1c206874301b64d048db8a9e863b15dc393831d0e5a0854b178ae7063a2af42e889570c962e5c64e8c970312322255ec215277e2d2c6718d1712ae330447785d11a15255e32d853512ae02f44f18291040d255e32d853513120a444f18a988e5b4efc32d8ba917222e845d88bb3084613143248751107a2af44ab899f15d6036c89b820b040e4c741f8819f03462e1428c85d10e5a07e45d5851b24822e52393c5772c5e1c9c0bd92870e86036c56c821117ce2f7632489d793ae2a7a56ccba917622d8c4c1841318fa245a393c5772c5e1c9c1088bf1172e2f5a393cba917222ec45d98b63123a104c8b64577902e196c9df8bdd007719048c1803b015215dc34980b70e4d00ee8c1841f0c822b6444d8879006a00ea5eec7e9179e08445f88be7176a2f5a5e7c7e917522e445d98bb58c3a2e5e3248c1e96e7036c4c14b659a1623bc6604ad98cb6205c9938641230602dc349857681532b6401a926b0a7e02a2590c32b0662315a054c03501520aa41988b20956b0aa42fb8ab4815302a406d8035109a05ecb1787430c86250447c8983169f0cc46364ab5956a3272594c61d2d092ad662b8ab519292c862fb8c5695cf00d45a08b491696597458f4adf8a622d0255ac64914252a6610583fb156a26ba154d683193d02a62ec865f0ac600d429e80a9006a0aa420f8a99055200d456c865f0ac60414ad88321100e200c39382b9049e46ba56cc03527ed2afe403880305652ae60848eae953319040ff95b101090aa632f82a8815358dc06c8f1127ee599405480ab18d9126e041849a952f08d4a1c82b3009a21fc06188f294e3104cb6849fd9572202a133c2671531273614c828b2119260e3248f368537099414d48918d66575a3f1c60325790dbe32c92e2822f19ac448811685371f8c1d74287846a29c2012c02506dd0a0e141829b1dbe0a1c84b497d836a3a224afc67f257124de341868b0e05241655f89038ece1dc488548f3846a53048b048998c3e18745dd486985e61afc1764827a14609fc77947c5803e2abc04d472d85922a5a365c7ef0b951ac6206840b17dd160631089fc86b30d64413435b8672053c1ad456782a61604332427197e2345cb2a9428806b174401a420390d2412a029c14b167100d653d8053040609c457f8b27006a2d2c32586af183900d601a831c84e300d4138845700a6080c18e85db0aaa2ffc335894311560bbc60a8bd7192e3274a298b9085df342c5f88d1728a62eca138cad9006b1744177805315fe5a8401a82c704e21054101865f0aea159c61f88551692240c3aa8499225e1cb411d8943139a0bd22b3c5d905de2d045a182030cbe2cfc22e88f285df0bbc2aa85d90cbe09c442a87a5187e207c2b342ef8bb209c401a89030aea12643d4823b058e1054101865f0a7e159400086b10e660bba358c7d3106e0d2416985a108ba00cc81f90230ef21ac445b92db0f8a1b2c40190388d5f1abc4d248979202463ca29403584e2197c01a8c3f10aa225c29e8899113e2baa44cc271187e2d240298aff04061bec44c48978cbe09c401a85d1112e30fc44f8854912f176401a865f04e230fc42a80530406197c961853f0aca487444b8f7917ca33c40a88ba6806b014c10180352d422bfc5938b410a9230545a5884d169210ee209843a806b155432f8271006a174442a881f0f4a17642b347c9a43a21922b3c2710692080c2d0865f0ace117481f90230d5a1fbc40388030066405c81c87790d961f243ca40358bb2155432f856704061f4c019883704e20d2402982d30b4217443fc8807100619ac22e903f2072250c81187790d961a8445587c512fa260c49b9193239e496c482895f0d624c6c3ca803500021f348168235290a2b7c5e44977a43a0dea4b7c53d2c4920ae32f853d10551f264b7897724b648b496d91d112b600d43e4902d071a17047e44adf9fa6523a56eca4328692b66101865f0ac614f4821493b8132185a2cdc63d0b3522662e88b428a4b192426285310a491b565f0933f17e109c62ec82708d8b1b5444c45d38c420784324942f01561314a5b83e50d8a24ea138c053040609c4b508b3f165e2bfc29b86490cd2250c45595cf0af22d0c2e98aea956f187c3108bee930b188430d8be890d3120c81b45519a163304ae78bf084e3174429f865f0aca014c10185510fd209c22a8c65f10d2225c42a85db0aa1225e3e992872906225c44f902d13e22612138c5db003a09c209ec2c70279261681c848b2b02) (ReplayFast.packedGroup 6 0x85c9854ab186d21b2a48cc0ef068523d620a82c715625482307c33b08560bac1648415298e183a21ec7a50ef65a8a138c91925cd098e01d843d06124ef45658b4b04e2098c47a8bb518230cc463b4bb58c82106430e8309277a2d2c2a5897f128a229410a87a52d462ed46718c27187608d41eb96812982527452186f9152d2ed610a8c9091eb10f401d8309277a2b2c13882630c3a2d2c2a5897f1286243445582152caa2ed468595652b5d098e21e803b06124ef456582710c3a2d2c2a5897f128a22944a1890d1156085447a8cc11822098c5cb8c7698233304671818107723044b3785e319f1098e30e93bd1696152c4bf8945114a08546518c9f04c6323461d4ca38c3a152c4bf894f9526250237ac94f0de909c630e8b4b0a9625fc4a288a5128644dc45589411252085432f88551a2e09c449f96030e3e31dc66088210f0e32446718181184e30ec11a83d706fa05040b981c11a16455403187b7194333e4380880a99230cec1e6804510be30ea5dacbf12caa07b23bdd30b079a1c3c89d94c08e9f1d3c4a08943133623e45da426388560b1c175834103921dec163842b155e0da41318314991b0044365480da4de57ec0bc44018f4a2032022c42b079a0ceca778415298e0a849b3819d034205fc8f2827300c207040a091db06ee1eac20080452615309e0c08c2687cb162c1f293fe98fb25044a1899b226e215c58e931d1679317e3e0923c82bb1d740ae4acb887a1524565864b0c3a29225dac61d07d12b2e01d8308887b00ec21e8bb5277a344430e85490cc6250c48684c5159631dc391893f2782586c68b4acba26e3facaf98d171a164d042b58aca976b10f430e803b0c96317c2a48a4919ba2ed464c8a390c064cfc172899f18e2243489b8723263a4f04b0d8d0e976b15245da4c5f8c9610f430e803b0a7a29243258c5f1416326253ac25714ea0012505c0ef1895183e1e694ef0542144c9b3443d8076183c3238c7d17e2078410889dd087a15244a18c77141644dc66088e91a2e205c646842f01de28cc1638c8fab1e2702646cc9f0a92191c30e865f0eba1d342628dd5207a4b7c2af856b0bc6342a63ec60f0c8e187460ac5491493198c4a08943133623e41f4c811098a1d248b591030a46168c1f488828c1f00ec688861d0076192c5f58549042210f43348c1518e2250c64c88ab085e03bc51c8a33058e23fc3078315149232ea63cc20718d350840904c4b8856082c10286031895317e30e896098a314c4627c7c108a5313607795911465312e43988d1033a14648a24c49a4de4dc2622c07702491bce3798067092d310eb5a8578985f23fc65b4a9b97ce340c6368cfb0c962a6a614c53d010e19247344c2780c20eec0e34b7196e219aa577cb8715de4e9c5b34c17a34a089420e9173097d30466718d0b1982242e1dc890a981f2bac1c78bb09807187463a8b1f0e3e44bc4a0894311f2243456d80fb27812fce5ed88e9197d00ee53d803a887f069421f49c7a67e31920d1c6e7242a067c0d1841d22e6271a5e7c07f02552e5e056872328f52dceb468b4896cb1444adb40ed82d203a4076801e868710a420d82c701920d0c8d24a13942626ec62e4b21859e1d5a573c8f9153d2b7e612891c95bb14c44ebc74d13ad2b662099582959f036c2be4ac38c96141441c4abd91562f1a55dc3bb038509261dd8248956b109c4089494953724048c78bc694ff17642af4983a4de07e2181c649184d0c064c1830306023d42539c6e729a529b638f87231719271e1128a43042e0bca4e1c22f2971260e85082ff1eb1225e1088896911714fc56f47c5842e1f1212ec41b04b91bee10886fa90ef084c43b45538832222a1a8c3d706a101ae2a9806a821b1afc08649038ee6240a1adc40b06b50dc61b88ac28faf1054567472d8c921392392c213259d1c6e01a83088943128453f46bb80921aea365c2c7054914462148a6c8a1710a428543a18ca214421a6c84d1385072e0e5834c85d30ba41d045cb885e29ca0f1c1a903c515fe29f8a9a8aef14fc5774575974e08445f24465889a24bc108853117cd00ee29e803a889b14c45d440afa852500405780a30e361c943a2444b889a112c3a2431d99c24c7463242ef8c3a186c5db40a9a7a223fc62e403b807658bc054857f05de15d464a42ef8afe1194324803b01520bbc55a8b4914262c7a177c2ef0afe00ecb1785770152174418e457f88ca0bbc01d8577157a138e59093f688cb0bbc01d8577015200d4af98957157a11946818d0119f621ac65b4465815258bc18ed3bf12ae1924a2b831d12822b0497242ef807658bc2bb80a90c92119417784e31a024bcc6364575982a340a271c64928ae250c45585d10c9215d45f784e517a511963248c95193a29c45eb42ef807615dc05482ef17ce3404324962f0cca250c45594530ba233ea177c5d1015258bc23286490cca250c4558c1505dd11963248665128223e4262817b08ca25b43a1898301b646d40bf85d10cca250c89b890d0b962fbc5f493410e3e0f8c91884e30afe298a2e5c665128a22944a19137138e23a465f8d0919c205440e181c1076a0eec02e920f187115d6b3993d12ac631ba232c65b25c654f43a18b72807700ec2328be70c4232540548c150fd2340a232c0a90fd2119464f861d0e92296c9df8c8a88cb1fa430e80a908ca))) (q (ReplayFast.packedGroup 6 0xf401d864b08ca10f42b6821119fa33645f3895508764dc465b856b02e633ea2b6c03d007633f466c84d98c9610943e0843b0bea510a21ec03d08ca10f4108821517ce2d048c18feb017a31b42898a33064a325221ec465102e1364320841f0ada183c21e456d88ca1364264803d0b4a59a41318b41065615b464a45a5807a07344a0899b183a325426f8b410adb2d3c1998c8d1861137e1318c49146513662648465102e00f421584d908320cec98583cd0c1e12a454d44d9807a0f843108be687c307344a188ab07c1132601e803b19f912a6ad787b10e1e0de4173913a88cb192c01e803b08ca084410a8cfd2c5e2f9c6808b410952336442b895503021f044d08cb710da51bc263d15519f512a6325826319f614f45598663196e2504565899b183a325224fcc2510ad1196b17803d0076197c67e81cd1282266c42b846510aa336401e8d01007a07344a0899b128644dc60e8945114a021c6368c9512320c7c01e8b410aaa197c65b8aab0ac6323461885e31496291c0e44465807600f467e81cd1282266c42b89431a02336489b88ab183a021c5f383e1192a31b419d814b082a000c186443b90ae060462f43e5923a32521d3c3a711510f8e166801e87c330bc5f342e3909e10cc161943f258616d4a0482e3298d0e9e4949154872f24ac2d8430388ce335a158c417143621fc28c89e303fe180c54c427183021f048aa426390e62344073830514a6089c1f985190a26448212ec41508560f3419d91db06f2531ca778371054209c20f6c8190faa09743ec869f14e6520a0e6c6470ccd04c620d843a816310cc42291b4815f10cc40c82c729be03bc0a591b50dd20c5201ec2630c3a00ec01e80f7042a152c09883090c8e25fc4a1890d015e24bc2a580f70c3a13144e580b1180502be01d803d01ee0c24098854b042a098c32f80a5015d050e32e8433299e4a1a098c263007a03dc30e871b0a96191c4bf894111f227e43a180f70e36191ca3a95fc815306044d640178592005ca4b40a58ac62134821403d84c6187401d865f014a084494380db007a1194497894b17d6286432389d717ad00f601d8263007a02a4323928701b6187429e8663128223e456d80b18e8627e2054cc710f1e343a052c03d04c600ec05280a9016224bc20b861d0152191c3338943226e250447c865d08662dcc943954b098a14c406d80e70a4e146c3a194830586210c56340b18c3a191c33389431156250449480af083202c49e895e717c206044268879287e12a45f440b1815e106430e86470cce250c49088ab12822f4c0f682fb18dd02be30e86470cce250c89b88ab015e4f4498e8bee815f18743238667128644dc4558941125223e45158bd318ea078440794010f9a50a426f84d902864b7c2b680b1015e28b42d940af88da11ac05740b182fe16948da80db0a4902a663880a9093e2faa052c03d04c600ec05280a9125e18743238667128644dc5b98a190a62284c63a8325193902a6638892f1a1e192450440a580762fcc01e82630c3a00ec09883030c8e199c4a188ab01522f6c5e9861d0c8e199c4a089290e4625144528943121a236c19293c117ae029405880ef236a05fcaf3884d17c250fc1dc87b70386071c2d98397028a09fc0e641318c3a04c43238667128622ac89b80a92d2a2fba098cbeb18e20e9c687403d84c6206430e803b007a0ac409883090c8e10cc32e92872586552c06d89c115ba2c9a098c03b04c604c420a843a856300f4131803b0262106c1588309165e10cc32e892f0d1e2d241efcab316850ac63e382628263084430e865f12962fac50c92870c8e2f5c06d8adc807b098c30e803b17ba0f941588ad506122ce432381810cce25044a18945129a236c4909137114a24bc5a4871f268220841ef83e107c61e1c01e8707161e0eec0e3827f072500f640789290302191c4de861d028205cc0e08b430ad6237c9f387890b162254098803d0f86131c264844a95ab1054131843b81924b0c943822103f10ac65ee83e504c6206401d82b108661974961954b292e2704a4c42b184c600ec961843310320ac416380ef191d0ac6219834d082a25b421d823507ae0ac21a6c415103221343d2943527f21cac1a6443b92da187421d86470cce25044a1894511f244dc4528ad51922328c1dd81c700ba27bc4f88ed0994730e44748bc893df201c4f74c9197c223a46704ad582fe06048da8c8b1307036c10f443b97d610ec68742b1aa620ac21f2cbdd04c6187401d83e50836260c3238667128a22943e38b39165e06044858b4308661974347498387ca2d143e3c0c908364b0caf9898287cb18745f9830315aa191c16384310cce250c455913701de46d418a83e500ae1f1c1754bf386122bfc52f8b2e95ab187418186470cce25044a188db125222ac89b8ad503020f944268a55287e1edc8aa8cb90af20e542118bd695ab32bc2bc8be08fbf0ca4587430da26e22ac3ef423b846a206420a930b059210b419d94c704760c34289948315aa46d2181c61d060632425eec2630faa520c3a182630c3a14f494380db17b90f965f985792c062fba0f6c1e10ad6558c0f6815107c932465f588ff197531e61b48a80976b059c4f18c78959703bc51c88731466180c306819d0f4e16a21bbc33b079208d41bb957d10bd085e064841b116207e4439860902ce) (q (ReplayFast.packedGroup 6 0x525c1eb94a7034e210c0b58864861703bc50c8031147228cc09a8d151a1a19140bf8195031e337c3e0851d067210943a4883f11d62684185917a94e700c4aef8d0c8c4b10ac3124a6391a2057a515c07f1455291ea1f82c30f9650242f39532800b03bc12b82a5000a1ce41679178946f1cbc504c3cd141108fe6f5823f0a1928b603e8a2b8ab2048a50dc539146d284eaf484ff11d528263d2833b05422d923c2c6890eaa1e122cdc72f0b352626301820c923f0ffc414c33f1501094e26282528823039c03d851f03bd01ce67f80bb141201cc6898411268226344cd86512b06326c19a81351a1a215c66f4411881a104c2088cbd17da512c63947c585ca106c064860703f2058406489e3131206543e24073941220dc05d80731052247c47bcc370652326a414cc7307330cbc61b4073941220dc05d8073123e02ec50480731fd62fb431581e119361d2c26286510732337c2f38d071052176c68648b591ca19f2039cc730e46224c64d807317da1c143158335026a343466f874911ee22d4b0e4893864a31ca414c8110ad6224cb0e43db905255b21ccc3db083a52348a081970856180c3e786cd14861fe433d4073a3064dc49c2839900e61e7a504c0bb12fe3452501c21f236e580a4ecca19139731cc4dec325193526b61638a33026a10bc077818f032a313411288ea885b10b4ad9497fa50e4b0c07580e7031e007a4b8c5ef0abd247e519842f01de063c0ca8c1685c7213420e82e291d701ec090407380e64e5a42ec85d27e11c1663980b317d90f86209841116c1060eaa4931c81772ea45d780bb0cae060c5758705176227941f08b628e0b18cc3824183975e02ec26690ed17222d8c315818317662044262865111d62b645d848eb83c24734429899114aa1e1c2ea8b9517562eb42b58253123e2a322d2c4130c9e560a0c1d0ed16c618ac0f084cd17224a1c21989b901b6060c2ef8bad17622eac32684c5101e1692423c4c50e9223aa129c64d272502ee5d788470176207c1298ba8908f2ebc2668248817702ec4238bb0847713cc11d48478c66195c382c853003219e205dcba9099a2e145d880bb17662044501899116c617542ef8b95175a2eac32785148dc70c945c240bb90a2195438283f112e2211c37187eb25a602ea382c63310a24654418824f0fd64b4c382452f8c9a131429789d88523196c148451583c219842b5851492c723dc48889952801253617289198c0628e2468c42904ae0f441508fd0872f298c1cb4473846a458447984730bd51ef63de92968a33105ca2f816703ff14640ff42eb908a0baa124c249170920862d88f188fff107433d95af2b810d961b295c08fb347041c0961e8f7b241c3de47d5858e10a455647c796c62eac0ab8b948f7b1b9495983188e1f2e44374c32b15d516d61948b748b6316c405680ab16c116c657080b315c91696552821e8b2b106c347423b90a20b0c4dc86350475132620d8470898f303c5d443e1936a2a3a129cc0f170909261928b9084771974219881912c5045e21e83e1022e561401e85a507c2045c20c843d007a132432385b5030221349fd82fb287e18643db81cd128224a42634117807a340432f803b0492094c01e85950c3e07344a191370b6200f421e823b07c2197c01d824904a616543748cd90302187c0e68943226e25144528b41184e30c438783d7082e08d408b91b5292e545400f952f00ae27c415b411796821554618823505a6165430f81cd128a22944a189210cbe036c08b814102e6070467d80630ac615ac2c58afd0001045e11a83d70c3e07344a1913712421c1c3c387ab246233ec38b943128ca027408b474588664b0caa595168e1f0f5c0e3966f00ba33bc38094390b611ba601e82490b2a197c01d825307c208ec21e8bfb039a250c4a29137114a4a1c96194970026034c66c8d010b2a191c5a08be7184e4eb4a008469186231b438b8787293509261f0823b087a00ec124860f882e2064219865d02624b0caa59287292e210c3ff851b05a20b0c5639482849300f42d284c917f600f42da8d01030207344a191371156250446d80f707c20d2421e803d00762f9c541823328521f34a008469013a053438b86a70b621c8438c80af08de32541248c308b6b00f411d8cd88b2b08545a043e1887a00f401d83e1125e33f465b8a5f17cd0f8611d843d103200f401d84330cba0f8494385950c76275438889f887c300f42d28bfb007a0f84264423b887a00f411d82150b662d022caccfd1a0232dc5598cfa847710f411d85952b0a08ec2ca946f2c5200ec21e85b3061207344a19137007a340423285b08b674b0c943819d13c5165611d843d125e08ec21e803d007616cc2ca9629039a250c89b8aaa8b2b098c2ca8945114a250c89b865d196e34045a085b108360cac64a8471191a0d04618888d02fe292a2d9c1bf1a4a332c13185fb1a3d16560e6866b0aaa165211dc03d047616961088be6847710f4af3823a8adb15b45ef815317ed15b60a78151199108ee01e8be717f600ec01e843d0ada07342d28d01128644dc11d85b1810e31b2186c46b08da1d1211dc33b0476105418645a597f600ec01e843d0ada07344a188ab185d15b65fd8d2517f2310c66584650e5a31ea232c7d529061a7c373833b085a2064b63443d807a10f4681424984921ef43e18008887b) (ReplayFast.packedGroup 6 0xd442da436f8b661054961928701ce10cc32e954b06de15342328351034e210ca63948b107e0d341948aa486df16cc1a692c302fe255c1b785d106a2261453982110c9244bc4a288a5151a34246708c3902a22aea546c897153529ce1948bc88b671b8c2d98a730a9a263c5418a8d0c8e4a1c06d89dd1282250c47c91370bc62af40438aad19ed2af66358aad8e9a286a546ca8304222a32539c5b312ae1744541898504225acc5419673042222ac89b95630c9229cc6844aa5979230cc61a823318710d46232896d06a12a6e1948c32935326a44804a998bfe148a546c647130a07344a188ab226e29cc5f78d09178e31d2539ca83112e021c63747b384721eca512d4292802027451249b7936e2d82522ced12922020a503cbff039a06044a08943125244dc9f38b01164623c45ab48df82da197421992c3293217dc00b84e28bef00d42714351846a0f5c15984db232e0d420e0c38312da06049f381c10f6e017456b94828b5b2c3c60381eb187105b62fb816d07f216b45f886210bb634442088ce3277a1d743a6853d11be340c4ef88f90a5e17bc67c48df8a7a1d3432f88df140e215246fcd11277a0f642f3911521ae342c2ac856b19f2198c23389411252237c1c6962093470c94637498f864a31c22d6c4110a7a176c2f383f90b5a18849de8c1e8b5b2f845f5898f17d10e8631081e10ad6114c1d085ac82db17dc0b6832b169505b6520816c9227246c48991350cc505b60b68bf115fe29cc01a8beb0f6a2f8442b89a310de1f043a8853f01be114c5228be90bca2f92539c32317a505b61ec87b102da5a0c5a5416d8bb64ef498083d9270a1ec42ed81bf02da517c3019141063a105c89593012cd223764458662863b25044a1899b226e215c18e8cd88bef23742fb8a7316c62ecc371946f05c259a45d48957175a085c5d0874b0a922a1e3e08ac294e710f453982e1187e2a0e1928bd294e710f41708bef0c3e10f41708bf10dd3192c56f45f791ba1ba408b85f7187e138a2fbc5f716c62ecc5758a8715d644c493445f794e62a0c08b85f7169230744cf91372262021c58f4a838bee2bfa539c11717e22d2c10a8d1714e600d453fc9b718ed29ce5a585550cbe215468b861f042a06fc9de81cd03d625044a1894518ee24a449088a5295651b40a08d0b22ae15ac3c3858b04ba338c0c08c2722aa237c0e081c318761edc24283b5194117de10a85f6948f2c0c0438af891bb237452386210422045c2958a07864a281a46ec8dd148f2ecc520c91d134a246c51bc6490c424c3a46ec21111b9285610888ab226e28546958bc7190d28563108413112e20943908c809427215c5d04a07987e31da4ecc62113970844897490f837e191ca2393ad12862d5c55e8af2905f213431e8a468fc31884b5a460fa7a22e2a208c42b06764ee41e58197295a21cc20845b388321e94426882f05863214487447387ae11ca2a6c5b30c1d0ece0ce924886df10cca9e836f0a9a1f840d283b3079206324decbf917c62fdc4c7c7c10a7a114a46ec65f0d3321543ae86989127192444b42c9859246ca41fc16b15910fe68a49357017a0fe2227c7c110ae113c9f347bba586063c943889f0cba206431f85e70f76026430b857b0d161a443e58a148fff15243e096848f6b10541ec842b0676263ca7794c705411ec60b6935728be030c30184dd040e57240ef47af96b2215c59d477ba60249949ab434d88660d32391d4ab114a452a382c63d113512b65d28bc30f822efa22cc07b032e077c0b08a06845714248f38459148108961f9813e83474c1497787b480e708ac00e822b083a205c0d18073058e1104077842f027a527425f831529be0894373825900ae290c44683650c065a1a138c271089e5872039c07311ed098619e89e3250d01ce0d18073035208ac3d283d70e0e217c479833d019205dc49e95af0f6229bc42f8225067e01d45218261241d068e039822b095a213c38282c703521104077842f027a0c540d188cf14651c1611580ef0dc112b665e870519be0ce403983b919fe326c0d484ad17da053c3918d150e962374686875d0a661dec2e8817c8ef729fc7d9472385c608aa382c22b0e0a326c67f8feb277e194468684c517da18ac0f0874b1022506c4cf89a3110621bc2b5852f1a0e178c67a4705abce3452039c22b003a01ca302c67f22e2528a2e7c6390ffd0fe626e86050c06082410383f901d6278c28f813e895b3fac11542718c9e09c2204c3d3295905961a0816522410e662ac964086171944573422b98e608ac0d480730c7a26f411581a900e632f418589ca845731cc4ec8d150456337c2128409197a272c077842f147200c451986030c8a34340bf96a30f821d2441f89a110da4554683839907ae2a0c12a917122e6143c3ab8a810db60ffc15c942110c910261158cdf13b234545d783b9067229cc4e5423f956a267c99f422b902e08ac20c930b139628e416786032d4628dc20c88170e761ebc3bd422b93b234543a493bf1a1a21cc5d78c73197a102467f863d27062fb40a789cb01de28e4519860d033a14740028c37047e08ac25685e32df633d429c846700ce00047c485cf1d8512b60be8f8f1e7a171c2f88f890ab2490a204cc73197a10245d78723098a14cc4498c9b09be2fb4382814f0c5612b24ded6a3137a03bc50983989507)))) (q (q (ReplayFast.packedGroup 6 0xcfe1e6833b2b7a1f24a2840138692005c19f88190cba562450c928725860e1c49c87b100260f5c4028725093619f2009c33f13e20cfcac48349002e19741c387d70692005c1ed928701e2197449c8387258610bc50a87ed0d2a004c421837d06f60a7c1fa831710820d1424c47ed8692005c94382b9062227e23ebc349002e206450c92c30cba24e43d892870e4a19f4522808326961aaa3d8c42f006a27021edc7a90f3a1f9c3eb433f8692005c217865f07b60f5c42a863d2d461cbc19f80ef14660b8448f87c8867f0f6c32f8349002e215431e96a30e5e1ca41eb87b10fda1be43ab815f294e0cfc4e183ab2cfa21923d8c65f0692005c42a863d2d461cbc61f87a50832205c1eb842f151a29ec5488205041203cc4e5860d010a49fc3d884b70a0d2a46a979421067a2192546c72f0832205c1eb842f0bfe0ae4102891f00ae0eac3e44a7390aa1e94b51934906f919f633e85f687b7201c32f8349002e2154217863d2d4630fc20c83db0e5e291e48f833d06d125f60d7897c94830f3419d853510aa106431e96a3000a0f6a50ad21d2a09284e26088070ff25422503c7ed0df20d140af49d99706215c5c7490f94262eca2d6c6470b59208657a8af115d22bb430d854f14b508ce5ff81cd128644dc32385a1148e20844878a150f8208cc59d49cb81e203cc43f85a707ae0902498c93115c23ee45794931926222ac9dd8fb9171920a612083db298220a2410cbff039a250c89b8a07167a021c58e46fb8fca04441bd469ba3761a6a33ec53d108a19f435793a90df630321e4c57701b2208457741a183420f224dfc0d9136f2bbc2d88f1087c70f8cac6490f921e2c924d0cfe7219206bc7da427985064d2c13c497796be2de49e88b6e87930f24af141a1854a06840ce83e28b67467c2d9831887c3045c4bb83e1127d17aea1085ea92ef045c44c853d0cd2250c89b893f26821cb45c3493f822e2ec2498c9b716d512a620c84a912ed15de2a4857681630ffc19d80b091272c3442b8b1890cf04a427f8120845f10bc968822f06f521165e8872d178920beada87e587fe21123ebc49929051ec625c84bb0bfd1c9618894fd29411abe629872d181519f658b8b150df62bda2ffc0f301e210bc15c8307106517de571833116dd16ce18a917322e21b9417e453581de10bc163841508860334a4e84be89cb0b348d9449f88d22fc221bc42f0a6a0da4ad2843688e7191c2aa85052a1d1196341867f0fc91006b24837c804f1a8cb66802726710fe65c284e517610e8608b8bb880fb045c5d6401b80fa006a0a4c56b02921e2418688672c421f0c33e43778c3e021c2a78e688287188430d8bd8807b14fc59340178286005c01e8c890bb610441fc8bd719163264310897f069b327c179c647093d099e2828856807b050c00b8c89007a2c9c64a861d0a96099c64f83d905e600d43da87b10612322c5608bd70f82084cb4242f384ce327c3258b27007a32542a58c5705e64e9c5eb42f384ce327c3258b27007a32542a59385127e3272133c03d192a2c9c77e8bd709c60d343928c9c83db215c3e089a110da0e8201ed301164e2f5c109803d193e192c9d48c570f6a1c6c64580458d5e215a01ec3d9164e4c045eb82130c42562464e803d0e36191c179403d964e4ea462b40178286005c6448045007907063249312808b0b845c88bd70422011464e81ed193e192c44b8c970f56070462b825d1916174426c8c988383070464e41ed97220b845eb8211008a32740e08c57019a11942398c8b18260eec0f68c970ba232645488181128a22940e385e300ce324a0f6c893172107065c882110e5901161708bd70c4218f461f93fb18ae327c20787490a7a44bc52d8943191622ac5e68400802f050c6448017007b2e4401e8c94802f2e4402285f70612191c32e8433164e155410a866b128607045eb92c32a964eb462b8333082a0d3400b8c13193a210c1eb8fb883832514452894112522e441848647164e155410a892f193a07ac62b94ab019e51b40f68141192e322c8ab8181184e1e1c0e18c13076a217c11a81c10fad01165c88c9f087a192c5938555042a17dc18484d90cd6322c4a183cd008a2f5c9d68c57187e24c464e4045964e155410a85f7061219ac4a288a51286248426c8c8b082e4f2c64b861b09c601141bb8c1282db1974417414382da050c4bf82668287099c0b68143172a237c2d9913117b6084431080cd05c632fc20986490a7a1d348978897234225044a1894719721c5c47c8929115644dc48481ef104617440a087871976178cad68cb5088e119c24a8523035a17fa46fcb95007a32da133c14302da099c660832518ba1f145208bda84cf050c6608c1d134a246c4cf9137172a10f41338cbf0c3e021c62e913113962f6a133c143172a10f46608c1d134a246c0b6938313b22f6a0fccacf276d028620d80372282552cac38aa904ce07e42029483260a02823efc33118b916ce1928c5c85972064a4582cb137d10e6233962282db050c0b64351a1020ae20b6c32b165d050e0b6835112fe050a0b8c4392522520a0a1c4e302da0d44195814302e21eac38387de8287227c18483d90f62050a179c53f12625a2a0a1c34d2cb2191c20a865d08660cac57f8b490a7a198c4a1913728021c5ca6a814305e50dbe4a18a1e86a305b446f836f0b66) (q (ReplayFast.packedGroup 6 0xd2400b802314320092017c84d286900960118047002600bc08b853d007619241a48017059a03bc217865f0b6601e439e83e110aa28e482190511e9a40dc301855f008216a4a2f847f00ee0db475e80251ffd01e603c8807273501e61e680ef085e01e433f91710e7223ec9bf96ad041a58d430193492d4501e6167873b12325a8a023c013005e0fd41ff8349002e03bc01d842f097228f402380790a9a56d48da40798692005c01d86490cbe0f8442a8acb08ca202a023c3f507fe55b454295b72b6a2622017c7a5022e19241fc40238026045c2bb802307ae0d2400b842f0c9200bc02382c7082a08d48b091332ac2527404287010566096c52188990cd2250c89b80790e0e2a5c3cb40798e2e1e1c918893e808f00bc00981170076192432f85630aee008c1eb8349002e10bc03c9561008e030c082824d885e0c5415291b5053e50841be40c380460f5c0178013022e15dc3248079008e0d2400b842f2ac2197c2b180c3020b03c494f887f136d030e0118349002e10bc01780792ac20f5c00981170aee00ec3248047010a1c0432f831b062a0a94361917322e2399414f8a8110160df442a8419150a471c0bb40478046004c08b8349002e1e1c3d487a50f3a226433489411336030c02380fb87b6126416140c380220a9203cc02f0026045c324865f0ac615dc01183d70692005c16780c3298208e4156873b01f64a1c03c40fb85a2241203cc349002e0b3c009802307ae045c2bb803b0c92030ca6082390e7600bc14f83f507fe0dec166842f0cbe0c643ab850b284208342f886030cd601e4b5189430a3624c2061c349002e0b3c00981170f0e1ea43d2879d094e226417e86691282266c02383db0f09011e009803b037e045c07d89d8805f004c01183d70692005c217802f008e0b1c11a88f30e0e09343cb80c301e6169a023c0130692005c01d80230cbe158c1eb8047049a09045bd81050e0217c2082c03b0cbe0412126c349002e10bc009802306360c5415292870692005c01d93d30e86197c2b1811707ae04143808e831041041615d937713a1011e1a48017085e004c011865f0ac600bc1eb83f508060b3ca608239008e0da42ff89cb140e0412023c349002e004c023402f87ae09043d487a50f3a057c40e802f0ffa0aea120c25b0df20ae2119c2c71381041601d83090c8e045c1e440fb80760c243238117113219a44a191372d2e2ec2011c0130076197c2f880130076008c1e68349002e03ecab4943b261903ee009803b0046045c2bb8349002e10bc32f80fb01e203cc2b18801108604141a580590b4e497447a90431b9220141af8a12820b197c08b85770ac60b1c18380d5100e209c3bf8ae281f7008c1e680130692005c32f85631382011e08b82c7059a03540828aea8047004c01d865f0be2004c08b857700760d2400b842f0cbe008c07880f30ac61924ab48843008e21fc92e88f50bee2bbc2d88f1f052a3a02023c7a50f3a5a4c0238acd00b346fc5bd4047858e0b3c168873d0dee2412011c349002e10bc01195a90105008e00981170aee00ec1a48017085e197c2b1804700b20c6c18a919f01f6200c32f8563022e15dc260937708c6008c35e917116f244cc4268c0f16dd03ee7ad8ef32452432202cc2c7059a12e4a6080d526ee04142608ae3233e3b42023c7a90f3a5a4c0238315233e2b32023c2c7059a0b3c12080d50dee04140118ae2805f1e741b9869a804f308c62384d916ed004e1a48017004e197451c8013004e50fc1a48017085e47ec16184990fe6197440c8705250e4b0c1c3893920960c4450a87b10106093433e402780261c141a48017004e0c7c19d89c5079a142c966802f234640dc02380ef1466067428e84e50a25011e1e6901f07060d2400b882b08fe016413982570a221c0480887eb2096011c8f6905880b31fb432486af108a2404b39894311562b145ba402f867610bc20b89d325a2129a013c0130e0a0d2400b802707ae00bc51982e10a6a48747c18059012328e4519809120960dac3e4409185320a3475e8fff03a24d2499685590fc50166357884502a22dd2017c02707ae004c1a480170e0a00bc07d84370c7e56aca2f83091d7a0db47ff828b0b5900be1eb8ddf0692005c21782f905a60b1c8a794df006a0d2c1af83611ffe3e0c82c802f116e1d7c1b489ab119a50ec02c88cf0da240dc048901081f7004c1a48017004e0f5c382842f01f619f440480f3085e412c24d828d060e0d2c7ff40278026377c1a480170e0a1f5c119802705c20eac415825900f25792119c42f058e105411a917529be527463c9566804f197c01380ef00620e642f8402784e61354415847f0e02412c2ec8309046614fc82184af0976128c8158ebd004e40da07dc20b040a3d3432d94970612034478c80fb046708cc57547d78026377c1a48017138620bc07782e10fad20be1a480170026377c4e1901f0e0a20bc21b95ab06123af414a85ac938710bc16394df06d227062179591040920be80f867d0fdb0a5c144829520963ffca2e8ebc8faf10bc10582050cb656441fa882e8f9303bc2178739062a1b6c5904725939a555234fc51d09c919b618c83150db60bf225cc3ff07ea12d6b2f8a3c867f1b6ca3e84a50eae12e425a866c80270d2400b865f00260c7c19d83cd259a0eac19f88550cba4a1c34f83110859) (ReplayFast.packedGroup 6 0x180c086d265041503f619d8197079655748a093b90c1603c428f813f1355030e00980c30cbe17bc42a882a81d333ac42b8d2a8187004c40b841901860cec0cb83cb2aba4c2c93b82cd04ca147c11740c3903e004c32f87a50bb603a406185e70ac617bc4f68349002609cc1ec81a9202e410c81f85ef08ba408c35687ef100600cc81c87790f2a25e492d88e512b60f0cb66838d205a08647e440c38a7a197c2b1904300260f6480b83090c8e179cb298669128622ac4a0899b0bde200c22e87bd2072408c81682970906224c0618c0881d314f41a480130f4a03a4139870507b2207c0d4865f0bde1fbc40185650066405c81c903f0ef21a843ca897911ca0f1a074c4190f4a03f403a801307b210bc52395bc81af340c42b8cd881874eec5e440c18f4a2a1420c842906760f341bc92d10d7e142c1e6833b0f4a10645318a3c817f192448040b1884a186c61640af80760e843078b68813715646224091859a03a426880c1013501de2ac921080eb19fc340859a804718fc3a085a880270d2400b80130046024401d842f082a0b1ca4e807501de02bc2218315097e1b9c05f9487058e10bc18a87ab00ee217c12c884280ef0c7c21782c7062a1b9c3d5958d2b2246e4007888d2266182c30183710bc6592a03ac03b063e105416387ab085e01d407880f300ee0d2c17685a724b901d618f807507ae08ca03ac03b063e1eac03a40918692005c0118535002600d43d5831f02e601de20a82c7085e01d407880f306d220cc92480032a2901d6163842f040a27043f2885e804b188430e8b66804700941a480170046004ca3780770c8e045c077842f012246d429e8075079a0f5cac883f505f622643348943115625dc03cc32f170901d60098079004a008ca37803b0692005c0778091236a0684a4b80d70cbe03bc0d091b50f5610bc2f1855f024a01d412683f50df501e60128349002e10bc00987ab004651bc0778091236a00ec05880c30e7a045c44c80770c8e197c29e8669128622ac89b897700f229b42f189f10abe442414b90c48187205c20c84a9080902460128349002e008c009946f00ee191c07787ab085e0f8420c95af0c720954127873b23721afc220940f2981009e996859906f900960118349002e286401288090692005c0098023004a178c1eb802703a228ca013c349002e004c01283cd085e17442f1865f018621543d583d7012214b408687250a6e009a086c63706ba0db4086932d0736167a048c349002e004c0118025079a10bc2e880ef0b66178c32f80c310aa0f5c0b5809121f23bcc886848b0532009a048c4f9110e0244013416b8692005c01180ef0241009e0138c40804b0d2400b80130046174417080ef0f5610bc32f8025052a08e48da80b1292e064c0b582c323f612643d99505223604420b5c65d10321eac07785d10c6e090400f883f0ae605ac1fa94c50bc6167ca8284f5049a0492120d11b294e1ecc24c88410f35064e1a480172b220fd425c967107c60deca97805702823b440c988450c9259cc9d581ee847310bc3d580ef052a00942e8863710aa090411c83ff067a1f9418a820d04b2183400f851d013508e621787ab01de0a542e8823902d6178c1be837b07ea0c5418d8849053d08e607782392236096a11cc42f25a20dec1bc8371059a007c03a8238852b03bc19d83b3259a096e34f801e8483090422083ff07ea0a52120c33f053d009621787ab01de205c20c893d2b5e0bec3d680fb123e20a420282cd003e01d4a5382412371008e012825b0076045c2bb81bf0c8e008ca378012853f39944054295947a12d423294b284b7004c12d8173900e05ca12dc02500260d2400b865f04b60ecc34a828b90aa05ca12dc65f002618dc01287ab0692005c12d83f307ea0a2c0b988550d2a53fc47e857302d6133ca828ced02bd0a2e4e083690ae605ac200425b8692005c009865f004a05cc42a80fb0d2905ce2f1882a81f70cf441f40258832004c17d95af0f560d2400b8025290205cc07d824f2cfe46e412d83d707520b3c2e5425b90e2154a07dc1732b5e24f420c87ab085e1eb44e5891f1591009632f80c3022e15dc2b186490049030e00986392b5e24f420c8349002e1eb43948a090ba203ec41f80c3085e106440b8405059a0bec1eb88651356007ca108239a94e09043ab40fb88321eb4ad7842f148d030e20c8639281e56f203bc03b00f9011e3d480fa804b045c4df4023822e22643348943121a2bbc2d88a6d2781004e1a480170046004c012842f058e10540778443063e00ec05783150dce1d5c40e94c729be233c4d540258692005c01180ef085e009418a8441002600ec02383d70342096403b80c3056219241f0410589a657e2061c349002e00ec077844100ee192421783150dce1ea43ce815f103a0f8420b82050fca101203bc42f062a1b9c40b8419080a233c058820d0eae180c12a96a2808f0d2400b8023004a01dc0098649008e0f8203ccb87177623c45b34077885e2b2c626404781de205c20c930b138100961a48017059e0fd41ff802301de004c01d842f0cbe00941eb804729820dec11c873b00ee01e42a6921d236901e61a4801707ae03bc0d0853d00761924217865f07c2215410282b12086508412c95e50abd01de1ff96a3150a180c254820c808f0f5c3d4879d05fa090403f85f0804b))) (q (ReplayFast.packedGroup 6 0x4ee40cb88f9112a036c1db85250d8a35720b7c16f14320bec17ecc6f064a325a17dc16f1432227c07e965305f60bf4638832519310bf650c92c3250e05fc06d8647047e5344961801702ae15ac1d881e102fe33646368c951a020ce4211884d287e1edc9f3892b2c1a073c6d642fb82de0bb644f80fd2ca62fac12fc649258605fc94380db17ce08fe29884c50cc6250447c89290a4e53649f3416f81fa05bc11f8d0b19f634149db833501b615f464b423f82de03f4b298d0b047e191c60a423f8c8e08fc56f8ca4847f191c06180ef026a339c09488570a5a14120b7c0fd2ca607b40b741f9864a320a0f6c1ed05f6192c17681f927724efc06d8cfd0afa32620fcc02f05fa078411f825f18e207e462b425f95821984454899b141e176c12f423f99b231b411f8c9485db00bc17e833519fa0bb463842fd802e0cd465d42fb83da344419a829f853e327a0f6c2fb05fa00bc0f688110c8e2b7c64a851518ad0bf601781ed1022191c519813502fe113c66c851518c907b63238017026a07b465742fb8c8e00bc6818c7719820bb633088ab1286494a0b7c0c101fa0cd409a810d97d61924b29853d0cc625044a1899b11f22fc41f489bc81fb261407e816f04262d0c07e816f0426043444f92c3031e00bc5a2856b165e055c1d88b4910b205b216ad3bf061104360b7821301fa04345a142b18a7a1d24561410d81fa05bc086802f042609545978b490c962a82086c0fd02de084c0f0802f04aa2c7c597864b081e043418493bf066a2ce44c08b26821b192c0178b2f0c7a15ac0868857283641ac59393b9032e10ac29e82b082df03f40b782cf84ce2c0215cc55515a505be15c80fd113e05bc44f81bf0c8e00bc5ed8aa117dd05be961817f0612191c0b793e710da2514331855515fd0ae607e82b916020cc45ea42b981fa0ae4184833501810ae607e82b88563114c3db82b085730954325853d0cc6096c4a0894322824ee40cb842b133644dc30184530f6e0744158891d17ad0ac61e9818c83a307445e9418d8f9e4e441d783ad031a09941f9871502be1e84a8042418682278a086c157133e26944558921278e246c2ce858b0986198c04e84470a5a141a07ec07d002e03f408689a30c920c945508c748383345c2288d10821b005c64e8c970382490207ec07d01fa04340d0c64903424ee49df824115be0a7a120c0db0c92327c64c853d0e92198c4898941134a23e48818a1b0bde46020d0c0170342090414fc32518ed090637481a18816078464f8c8b18ae325c4088ac106724cfc4cf88ab07de0b542ce410da586227c0c7816c81fb01f4060cbd3064a2f5a03ac94113361b52017c0750c42186c30e80c1005e045c5b3946f176d00be07e946f00ea188430f8bef0692030400b802f01f600c450c80fd28de01d431085f50be6197c49e8a4117c22d8c5f8843b17d503f6060802f00ea261417080fa8183179c03a86192292261203ec0c3146603bc0ca818f053101d601780fd00ea58dc07d8117170a01f449784c680fb01d407e802f01f600ec1848349002e045c5c2963728de01f406084c681f758dca378349002e0e1c01184370c8a197407993af061201f410a8b4b167255e45a1407d95d62ecc5d08241175501e608b853d007619244a08943133623e403e8ba907d22eca03ac0fd00ea045c1a4801701de03ec0d0807916e903ee1a480fd002e01d408b853d143200ec03e8bb317421d2454340758692005c0488a330a2600bc1a480fd002e2864018864905c214f403a86631282250c4cd91370326074414a8211121d01d6017834901fa005c32f8031146628e430196a301de04349a487a51136106450c82e100ea03ec14f85e324390a7e539837f100a0cf4a979571142503ee1a480170cbe00c451980ef1472180cb51889b08320b8410c85750be203eca9781230a06200c2fe4075869203f400b865f006228cc51c86032d4603bc08693490f4a226c03a8419143219242ac85f101f6069ca97940f1006015c3318a3d0e8e3afc4a08743186a30ec610899b2c3904361eb8a9110cd03f61a480fd002e030c51980ef032a063c08682998a3a048214ac0871a1d08be99f8cd68327271c63b410d8cbe03f41a48017052a04d450c842f2766192429e86631286043489b8193063a08bc687429587b228cc0ca8a390c0604d40778a190f4a5a8c12791b912e257a4adb88fb0e8d043663b831d18e103f607e930126ae45243018349002e10bc08640fd8692005c2e480fc84cf084c5f440fd805e0d2400b842f276603f412a83090a7a096e323826720d509565a5821317e109362128749141d090629f8c4e84732f541098b22845f1d8467e402f869200bc00b41d1810e2fba0c9c0871a2d05ce2128c2c82d7301c9d48bc8827f0144ace40278b2e009a017c02f027e004c5198195031e03bc475851d2bd2197c4b8413f802600bc5198195031e04d421780ef07c5030e5198195031e04d4077842f00f60f8a017c013018605ac00983d90186011c94380f301e2147c1be877b027e27e442c802f0ea644ea023c79d008d04fe061801307b2197c07880f30a3e176c4f889f90bde0c240b883110a7a15943238ed1057204fc0b988450bfa5aa499694ec82e72f4460693a9162d05ae0e992c2827f2c4460493ad1795030e21780130186049698093572292) (q (ReplayFast.packedGroup 6 0x1ec120840886f7345c5388d0281c70384071885c86f30f9468143739a16325c2be8cfa86e3179c5f442fb8de21dda171c06f05da1f144d682fb17ce2f5c3248371250e036c10f8917226e580c1718bee86e301bc3e289ad17ae192430e896117e10bee26a806f22620bec17686490bce2a845f440fb81f6004a1b5c64904710d963268a1a86c72b2c26f436187fe0d921afc64f08750bf600682fc83f318740fc4023a8de008a1aec68311a10d1e2bb80ba868314f405d42ef85de02ea012c117004904d609a8410867f226405d42c98352004a063c0c705910cf61a48016864706a421e41178352045a18ec2130ba50c4630d8566850f1054143406da58601b217ec0150f4d0bee03782fd0c420bec680831105c6340a188c06f135a1ba464a42fb8c420bec4bf83078a7a192403789ad193a307c68b42fd97ce2fbc17dc01d00dd0bb64d6801685a3191c1bb42cf8a964e8a166c64903110aa61098b708533055c228425f8d52287a12dd2411362265a11cc53703110896684872d18dd07fe00b95cf192d064648a81a0814b2164052416583220592056c54b015907b601781ec83f3192492941a18c924c3a0b6c63d0fde1facaf789491059048e09184772905048e23b838481d32c7c3968b48815b21d43344075909a0b0ca45870b2b8d01be2f3807500de24bc05680e91a1233ec3c78c6e81d301d4037892f113e02b40748017024605b432481f90bde29e40c485371a3105b66538a791951048e323807500de4b0c94380e9002e186c056817f01b624bc11f853d03123402074c07500de227c50c8309015a24bc29e92c302fe186c3238663128644dc94380db005e08fc55540ad820e00dc3dd406f80de02b40b680e880df02b40b6806f16460c9459540e9992e0c8c63740ad82da01d401b806f066a0c2401780d5034202b40ff8123044a03a411c8857133e44dcb014239871e319a074c03719f502b6112806f02da01d401780d5066a0c2463f80371a4202b4262853f2c52048c074899f121a139a112c06f02da01d401b802f01aa0cd41848b2316a22d5c98e898d1336048c3d741ff96663184664838f19a106865ac8d2b19020e3c69140d5806e03520b6c06f09c606840b6806f03fe01d419a8309085e192c30d82250472048c29e8663031225044a1899b11f2215c1f48ce88473192c29f8663128644dc0178cbf15564c7462e4225844a14c429b85ef16990896112864b0c36198c0c48b5318fa114c8a0819727720f4c3db86032bd6527a112c02f16362cc43c78b3483ff01d403781a1005e03520d0c07500de138c01bc037031e273c26e4037885e26ac1048161006e182c112416d80de05b419a82a9169505b60d0806f00ea0c2432381ff002e08e430d857f02da198c0c4894116ba2a4c694423980ea01bc0d08309230602749b8814103fe15ac323861b0afe198c4a0894311f22434490858d0f0e2a1438b82391a0628d464f4239a7822d520ffc647005e15fc06a81ff0312345a0ffc02f18c633343c78cd481ab10bc40b9371230612cc20f80d5059a29a20d0c06f00ea00bc32484e311022d2c66083631a2d05b659683631959048e8a0819711d903f664c81a1191501be0378c6f00ea01bc19280fd192d01be03a812301fa01bc324810703fe31c430d816d18ee258463641ff80ea07fc11c806f131d08e607e806f193107fe1928075024603f4645807501fa041c0d0cc9f18a232520b6cc5b18b2314462a412381fa4504439842b07a6180c22c94ad07e60d040ff40fd947228cc07786030c1a06540c787a7003d01d607e8c6f00ea03f45a193a917d103f62ed807501fa048c1848647143e250c45595cf0341048e5e981232cc605b2091c16d024601d407e8bd3005e2f6c30d8309143e250c486913724822fbc42c8b9717cd05b603a80fd005e2d1450f894311561bba091c16d024608e49d48c6e8473048c03a8b4282db2fa4091c07501fa186c0918a2102da192c0d041eda75231720d0c02f165e4eb462e416d805e05b445589430c36190c5a5416dab9e2cdca268c628247048c03a80fd2cca186c582852b15f505ae1e79390824701d419a83090c36192407e80750cce25044cd807d032e2f4c57f8bf10a7e114c3db89ff065a05aa03ecbf110ae2f8203ac07d00ea286417e407d80ea03f403e8a19024501f603a889f17d6186c03a92872586227c0c7817f0866534450c881901fa00bc12f8a1f128224a49f387b729060b449828347080a05b4210407580ea01f431081a080eb01d45f4407d80ea03f40178335018603bc09a864917d2188403e81ed02520484296809d0cd2463c0f841ed9966334c6678cc9084a1ffa0b7c5312d090436685824d19b501d607e8075021a048e00b80bfab9e22ac4a180be821b030403ac0751466063c0ca80ef0186186c14c81ec80eb28cc0c78195066a04d407780c30c3603f408686490a3a048c29680750cd103f60b780fd060e05bc16780fd84724b0c0bf928701b6227c0b780fd2ca6096c1098b450c8e08fc5a0425b85da08e612d816f04720bec183c21316850bee1988b0084b705bc12d80fd2ca6084c0178255163e2cbc5a0864b0cc222ac4a188dc84b705bc12d966515fd096e0b78335061219240b780fd2ca62f9c2b580d904aa2bfc5e9888b102202b426284530cc6096c3e087b91282) (ReplayFast.packedGroup 6 0x27c3c5830d250e036c079852902e21d0c3b1955b09b642f20abc5e701fa01bc38d83950656055a1b8c0fd00de1c6c1d8825f01420dc21d8c0a1069201bc07e82cb17de179c11c42cb88662134af3841d109e50fc3e582ca814b197c29e80a48757186c50f856b142d0e862e88308844b46ac0374221a5864a1c0cf89e28143028403a92c3250e088443d40cf8e5a2e12050c0cf0142196401a803b00de10cc49792c3250e552c9df825b033e07ec112856f09d1089603783a115d62d0c4778b388143033c32e8433125e028412d82250d1e106c1b583a1842a0e1e1988b8486d7187c6148b1e844b0c24323836b042a14fc112436b87be2baa12dcb49042a2ec2112c1891755033e06785d1125e033c01a80e92cb2089412d892f075105a65a48aeb0bf62d0a067c3ab0612191c050892f0cbe0e6c067836b0aaa0e1c1d0840d03d629848d08b85128e1c5c4848169088e115421c8c6a82d3048c1d881690d290ec64d985e30c221594b2643a1925e02841d583090c8e0e6c067836b07520e1e219865d295613240b48369111a28ec3f2436b819e24bc184864701420e6c5a480e9081a14f48d087171409033e271892f0612191c050839b07560d2432f94ab019e05a41c38555074210348d08717048a0daa1c3c6470cbe2d24593861f081a1d3429e912f2342250438b88f92a46130c291836b08ce0e1a1d5c309125e191c1ca80a1073644c4112825f07530cc463a43a186563272050c4330cba0d2440c806f069e02821cdc117175226ec5d84399a26201ba1cacb4904be2d0a1c6d131022d0dbe455836e870f115459f438596c6306c5d4403b807600d4037434380de2e149d68b6284031bbc5a140ed840203b41a142cb8cba0b2a1bfc6470c962f021bccbf112ba342a1b5c5e321c10d9e8988b1e86ab4a5c615868b13f90d366918d1b0c92153c2c042c5867a2d8c5eb8bf117b6045ca38943f0d0e2f843db8be90302108c48588a1072907ce40b8b6317e2045ca38865d058610cca45863d1421028e2b584c503c24ed454f846d08d6245c4558921058a220c0f9858b10262054051844a868315ac297844912ce245a187c61b0a86112433289431242162c2c4835500024ddc81143078f8e0bbc39343018f8e0bbc1088bda8433470c10c805504090bbe0a7815317d107fe0ff8bd685db015409042e38f22289a142d38306450306014801714be2fbc014801714be01d4b0280c0805303f40148017172a038e03a8535005d00a603a80fd05c6090432e802922622a5451c887b0282114414240298482286417182ed00520a6407e8baa80530bb417782e30482103430f86470b4201d407e853d225e46844a189470e2e22ac89b914d121250a43e68823013a00a40a081470f0e56b4223845501c60bf631b84330cba20644ea84eb13de405a071c53d04821974171861f01fa03dc21689e117222e9c3a1846706520644071849485df090494380db05c6187c07e8b910e9a09e6180819183220d92120c2e300ea03f4120913110f605042288bab170a0c945c880fd0b42090403a82e310f628cc51c860d012250cc32f881f10aa44c4065834904c6294c03b8b852842446c02b82d107ba09e45bb424181fa090417e8b6305c6097c206861f0692191c03a80fd17662eac3a4853d0e5a44bc31b91a114b62e144a18717174203344559137000a0bc43e68823266205043c38a250b3d0906171881f05da0a6417e8a39146603f432f8bb310aa14f45d5824105de171c87c84670603178c2ba42fd85c61d7440f82ef81fa197c5d9885504824812176c0fd16c50b8e17182ed01fa2ec2176c65d0b4201d431e88590d0e2134a4582c30d22133c9e788fd0af50bae0668735083a4592171c07501fa0b8c9c18bb085c703f45d88bb301fa14f41208b630c420d2432386630562307c4a087c11722266c5d080ef0dc229d45c2823d2d3e2dd2120c0fd16c6188432380750a5a15645d38749061e119c3318b91128228cc47c892902fe2a6203cd38300eb01d41208a390c8a286407e811705de01e2120c07504810a165c98325171109a632e842c848303f408b82ef00762e445d48bad0c8e0904943844d01b6275a120c0fd022e2e44177811700762eb43238ba912c209a203ac07501fa286408b8a390c8a090419f8078848328e4322860d0c0628cc077842f143203f401d8241005e0a1413182fd083e4dc41b3822725a204fc8b8873b24150a1607e828480eb005c07e82e3250e036c08b864917222ea403a8a0317610b8e17180fd2be6045c12442e381fa00ec08b8bad01fa191c142c025022e01e603c83410cc509a608b8bb284830b1c37082ea8473342405f8cbe82af005cb008c96821b1d749028c9e81fb01bc4d6897f00de03f406682e30c42197c176801b0bb6192400e8855060e04340ab8cf90472179c6854157884e1d4441e89a5123628dc171410d80de0bb43ae82e30c42327c6498c99069a119c1b587491916441c64b83d323c20a1207ec5ef0bb6090403d865f0abe14f4324815704d20b8c31085e713be19243ae899b11f20de408680fd13060c02120c65f0abe14f4324815700de0bb4171812b0252027406d85e706e603f42ce88a91156266c4a18c1d06f22a7467c415785c601bc176840b0c4210ac9dc85e701b6198c1b9894302ae22ac0f9809d0256))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c3f3815713fe31bc1968c328163017c01d8323014a050c05881f3074102c60e6814301d2017c01d8323014a02c40f9d38303e502c659c80b1168507360a1803b014a06a40e6836303e700c468741cd80be0c8c5a4849d163e2d1421f81cc828f0ef49ad414381d2017c01d832312aa050c67093831671050e01d805f064602940a382631692127458f841f0f5a050c90541f1802207361978b0e828f00ec02f8323014a07345a181570f0e051a0e6c03b00be0c8c05281c7812203bc3124147969212745428b1f0e5e050e394832f0542004458740e9807603a402f814319c60ee40a38b4b03e2187c02f803b0646191c0e68181057225143918c76828f14f4052805f028e00c4688414780be00ec191864725e6051a0a1c05f01d2050c5a581c703e31c6c53f41c780be2d2c30f803b0646191c15c8147a26231da0a1c05f007603a42fd82631a1503a6074805f00760c8c0528d17093a3042074c1490076017c19180cb2306345a01dc14301d2051c32581c700762ec40f58b84807744c401d41c7814a050c074803b093a0e1a008c3d1002227249c8403b81d2050c07b8347028603dc01d8309028e192c074874f1751051e07481468383017c68581c11981050e0e3814301fa02940188bac83d300c45e041c78052050e57580e9814a03861a7806e814b02940a180e9002e03845eb40a580be1d740a183230cbe071c052938318790296271805f014a050e07481431722057603780fd0e35050e0748b91038e057401480e902862c9a01ec03d193a0b3464b415d81d205741cc8b9082bb071c014853d0cbe158c02f815c838f03a402f8c9e8287179c07481430c9615543348943115607fa0e1c943115615e45f485fb17dd03a607484270ea2283c4b789a4834733ec43b8be882e3017c32f892482af054c1d540e9865603a40ab805f002e03845f8415780be03a4191865f02924e0c34c40e9828e05c4074805f002e2fc440f815682ab017c03a8155169505c602f80e902e22ecc0d1806f00be581468b41a3802e03f4037871b00be345c5338378830b017c5ac8b0502f70dbcae74171802e03a40bd80ad82e2017c03a803b16da2ef457a837f015905ee03a801700de1c6c3238155029105c602f86210c3a2ff20aac05f00ea2fc4b2a8d030c420b3c0f8414980be2d2a0a3c05f176503a602f80e9044a2eca074c0e900be44c40378bb281d3017c551807500760c24323857f0cd2250447c805f00ea340c51a8b4a814b44c419140a180be188430d8c0080bf017c40c80a1014a00bc2198017017f4a1ca6f8368814b017c0528a19002d029605f805f014a03a40378b2f042a2e52074d28701b64b0c0bf805f002e10cc32e9131006a106c1a7811706121924347833f173208fc5cd40bf80be005c50c892f014b2f6c1098b2e8143028405285c900250296050865d1472017c0528cbf0142197c5978555017e1924530872d1282250c62e88f9125222ac89b871b01d22f6c430942908d21f3438b871d0e320274053809f0f0e05040a38307250e548cad680db098611541db8cb4828f017c65f8a51107632bc0a285e719710516324856b029211b40c285ae81d3017c0528cbf01422cbc05f872d2262317205fc05f022e32dc5ca92cf00de0d3c5ed40a58142216402f8117172a213c03740a1802e017e05281a9014202fc02f8211250e286429e80db17ae19243a680e9156e2fbc0c48be90ba209e45f540e9817e017c05281a9014228641088837109a1fa40f9405f814a017c070c7e10af1017e05f80a5022e0284219805f01de216404891b50a7a1ac45f786490e5a17ec8d08bd317d21c5c0668443058e048c9fa875505e20c540a3805711f608dc00f81d705ee0d1202fc0a1017e02945eb80e90d622adc5f785fb17d214f45418649225e46844a1871d0e3244dc411878b00be17445f5405f8142029408b912f128223e4066874d0c92017c06d85270322130c03b8be480bf02940508117225e2514452894111b61d3450091b502fe051c5f085e306720ee405484230f860e4c5f281c7038624d4125819100be05140708862828f031c28991b481d302940d480a1106e21343f482c517d502fe05080a5035258dc08b80e910b22adc05f80a1014a045c07488590d6206a4961865d2c6e0d2440c8aff0a7a2fbc324872d0bf646845e98be90e2e18dc09183331792516c34a9289027604e447e85e3298a167c275882b19da08aa074c0a501d2297c38d84e281d3028406740bf94be15e438d88ab1286190c07440a5814219740529287017e58dc51c8029175a1f4c0bd87e9277e07a42e88ba106722d8c5d8834906022eac0be81a30f2246747e0838b1f2d02fe07e80a5028e084c44f830901420d2403782cb017e0a642f38b42828f028405280fd069201bc16580bf15fe155416685e704cd033e57f832b17ad02fe5f78213169102960a380a116c61884205817115d6055496192870aaa029407880bf176219245308bab2342033c1cd894302461c5c01a88ab229a54dc0f88141013a56b428982fc82e302840a38b6300522eb43f48bb12c0217445d541558e1e051e07e806f06920b2c1d8837102ae179c1b880fd00de1c6c1d8825f01420d2416586b1156e191c01a8395151614fc53091a11282250c38e871911f222ac89b914d2a6e07c44118155028e) (q (ReplayFast.packedGroup 6 0x940528555234219a465b87171282250c4a3899b115644dc48488570f9a50a42348caf028202743c381650bca56b465a844700d62ac460c40a1816202bc01280a101da192c0aa93ad11be31740b88cbe81db188402f8b3719aa2e7c2aa8323055205c463140a1816202bc012815d288e25044a180a102aa32fc47c899b02ba191c0378621004a05c42aa83e9196d02be05880af015a192c0128cb9112e2e5405780b10c3e02b43258667128622ac20983750f9a44dc23480251972160c9e387090d4e25044cd815d10ae14f46578cb90f12192c44b861f103e29441e982b101da1efc45a83c082ab009459740af816202bc31080ad0c96199c4a188ab00be0c8c0128011040232fc00e81ec815f02bc0128b94815f02b405886210c96199c4a0899b02ba215c0128caf02aa029403782c70472115c057826e82ab18843258667128624344558941004a00441008cb9063a32da058c02500222f6a056c0250143017c6604087884a1f044f94025814a009405080ad1022192c04381e10c42102c3338941128622ac2bc80b101fa017c1208031174502c62128339224a239c3a182bd0881021e01280a1015a02c40088155010e13640ab85d11309055e0088bea82ab00440b98be0815b01f43108c43004a03f4052805f048207a2050c0250142192c05686210cce250c455857901fa029402f824114d62eb2058c0fd0022029402f824100622da2056c02500ea02c431b80a50852017c00280ad01d303bc06682c708860c548b9917103ae143c26789332d5502c605880a10c96009407e801117fe05a433340b1804a01d405282eb00be0014056c01117a60cbc5e440a180fa188462180ad004a028405240ad804a01f452f8028814303f402f8a6b178100ee0ed8350804b009401d805f0cbe0a2a043c01117c1009605080870c96004401280ad0c42199c4a188ab0af20d0c310864b0cce250c455857915d502b6056802500220cc45e940258142021c325803b002205c408b80250cce250c4558385022e2baa056c01115fd02862f3803a810f00ec03e80870142004438d8a5f02e202b2043c06f02ba191c008817102a901f602f801117e100ee008803b17fe055c043864b0cce25044a1899b115601f405895cf01d105a600881c316c5055e008803b17fe021c3258667128622ac03e85792a6e1f1c008803b17fe021c3258667128622ac03e95cf226e2b44684914d07a614fc076c05f0cbe215458990c880fb004401d808717d200444358bee80770044043803b00fa05740be864b01621c6c076801120d60bbc1dc828e81db00445b1407d80fa05eca238941133603a642b8cda80fb004402f80e900fa2502074c011143e1114580407d933601f2058c71b02ba00443108667128622ac2bc95372b9e22fc9d68b8880770b54058803b14be05ec5d5403b802202c40be80870076168432588110022197c4c28a0116c62bfc5f4866705de055c2b58943128a3e0c6c987930f1a220c45285f102da200c26581c908fe00cc7bd87bf0de902c601d806f04de115c05282c7015f1f9c0cb89ff2525021e043871b0143004402f8bf116964ea463b40878022028402f86470cce250c4558550807700ec00896530c96199c4a188ab010e045c008815d0e3602ba043c03b0022594c3258667128622ac4a088f9133608040d1855502f60fa45f3403b80be004408b80ad02ba0614b2986470cce250c455865f0ac617bc01d808718360d32043c117002202b40ae864700be30045fe856b061d00ee008805f17ea05ec68e4011802200ec16480b1197e187c02f8cc10c96199c4a19137071a021c62e40b1807602c4074803b0592004405280ed0c9615540b48cbf25e6317438d84d9195e32341998c1882d303a401d82c90022029402f8323093a1f7a076c05f064644c41988c6281d3004401d82c9165d02c602f8284802303a432580b1007603b4052805f064610341ba87170c3e199c50289411336004402f81eb03250046325861f03d6017c01d8323014a0ac43db80110666301a0a1ccd705a23192076c0e9016200ec206861f103e192c02f8323014a199c1ba894112861c5c4cd913702d2063406585e30a7a0734076814325e6064a076c63f01da174414a8c70839b197c02f80b1103e2154074803b014a16844aa842f04c60c0c10c9036831b02c420680e906ea00ec02f83230e420d9a0b4c717007602c42fd881f00be0c8c0d480a502d21c840658c6f0287106c8b240b1828602c407b818d0e36017c52c894113360cc40c9418d828602c4074805f00760c8c052895519c212741988c648287050c05880e900be00ec19180a5031a15543358941133645ac3db8011066630e20c6c03b00be0c8c31f80a5083e12743d6853f0cd6251445287a324161ca415092d90022057c13281f3149605fca0783ae828702c407b803b00be0c8c05281430e360c241d4953d034a10a431f841f0fb6503c0c64143816203a4325803b014a050c6848555062230e464683a88287029401d805f064612740a1939b0f0e055c1988c6e828700ec052805f064629644a288a5093a050c0a081c9039a2a143978729054200440f9c331180d0736052842900760b240d487e70ff620320a1c0a50076017c191849d083e10a431f88b9018a144c0a18a850e5e1ca4150940f031a27ec1d64143814a) (ReplayFast.packedGroup 6 0x4c001801103ca58da00bc00300220844009862100be2e443748bb2802703f400180110426079402f825500de00d45a2862100260bccb2b40138006017c0f280fd04aa1d24109806f006a2d1431093b901b606442f796448023005c01280130c3e207c001805f2c6e2d8c5f8807500222f6c0178bd7147200c4217860317d625540d08be11286001489b80e903a100be0098017004a000cb1b801117b6017c5f8864b0c3e506c4cf913724822fa42f180dd0ae9005e02f803d064644c400b80250026207c022803101de00bc6888c71052a26344cd933f18963372017c05f007a0c8c898802f0026187c0298c2918b9014e009805f007a0c8c89880450196005c0188a390c1a21ec0a08053146604cc4aa807904c601dc0a14079805e00940bc4053805e207c02f81c118ee0b4403b8cf8808b000c02f803d064644c410a836b002500f600b8025007a00a60188029175900f60128aeb007a44c41c3403d804a14f432f805f0026207c42a8bb31752158c38f85712409005e022805f007a01d43249131067a004c40f865f10aa005c0868c570ab20ddc649401780ea50cc1f8887b0196005c206861f084e1d44507899f226e209438b80530a5a5b0c8ec84750411014e2138751141e269448d86490c3e198a022c03d00ea44c402f829e807b00940228013002e103401e913109c50116001805f169608545d9403d8c96009400981171752560c5c840258026187c02f802517e20ac4009802501fa207c0378035037e2bfc02f8bf1000600f43db87c117c2065c0b583332c8500f607e8013019e0096037834f00de44c40228025235603f440f8035037e005c03c80df007901160379131235603f440f8035037e191c30f805f16962d0c5a085490312198c59789412292266c304941b10ae014c5934013808a004c03e8bef000603dc12d80f700de00d41849131235658a40708473193901f602280f70026000c03e963700de021c050801d17cd028602280f7000658dc037803506121554009864b1491027e2128103108d021e30e898502e22f9a03ec003042a03dc03e8087061229ec54740878006085403e83870b42000c20f93712306205c10a832b172210bc163813d238e2abc1b489ab275e1f9203ec00301ee01bc8d59131006a0c24070810300f303dc32f856300be1d742aa96690c9620441b9866308e6250464a87491c9a094a035c3f104110116009804517de004c022864b15fe03f45b1801117b601ac5f0895517d600c45eb8a5d183a267c03c8bd3156a17e4987407980ea05c44c2930e80d701d49df8beb0a7a071c009864b17ae03044c28c1e808b0114325805f0cbe21545a480fd00ea50cc1708bb12262101c65f8c750a7a1d240358ce112aa0ce46878031193a1d7473882be80d701d407e887b028244c463a82e1197e50cc1fa84071762192c13196590cc6307c4a08943193a266c46b80ef054a283c61c83e7028d011603c805f008a2bac191913100d62d1453d84e280d701e4022805f15d60c8c07d8b2f22622c7c8c180c50c96255459c85130856081406d853d0e92244c4d28c1d22d62c9c3db81f0808b01e4325806f235644c401a96611682305418440138006004c07b805f04aa004c012c003042a017c5d9806f069e0e6464f8d03129e07e2009c05f1a2e052402f807917e10046071833c8013210c47a4003804a0024009815d00d6187c0088045010e0094008806b0cbe017c004802f0026029440f8855008a1a5c30f82c701fa10bc3da815d0c8e105466c855510c219a438b89411286266c4559137285211a404e878705ea000c1a594df06d2031c26e888d0c0618348ec916b096255ba022c009005e004c07e87b502ba191c0228b38802301ac30f8025001200bc00980fd0f6a05740088be1010e2bfa035c025001200bc00987b502ba01ac310807d013e021c670409f80fa01ac3108025001200bc00987b502ba191c02f8c3f0aaa19a44a08943133623e41f480d680fb01ac3108025001200bc00980fd0f6a05745a48b39187e10943e0816f168101ae0128009005e004c07e87b502ba00445f78be115fe30fc21287c10aaa2ca45f34025804a187c40f8009005e004c05282c701fa10bc3da815d0c8e1054008805f0cbe2fc45a58aa719c60dec2aa88610cd21c5c38e87191282250c49488ab226e1f34a14849f013a029c04f82f50006537c1b480c709ba223430681452a46342a012c07d0c420024017801301fa0574323805f1a2e2d2c61f85551a0619a44a188ab296e05043d28707066630ea004c0ad00d6029400480a114d602c4310802502a902860128cba801302c4056864b01da104c05089a90c4201ac03a84d501ee009405289dd06ea25044a187210e3a1c644cd88ab226e02bc0f7942908d2110c0a68743107229443df87b9001103b60128cbf015a02c4310806b004a02940768a6b02ab14f43a48a5b195d03b605880a1015a192c052806b00ea0bac057840f13521884012805f0cce25044a3899b121232e465d824d0a7a32bc2f18005196a306423386f2815f009462e40a180d603f401280a5005200c45ce406b8142187c40f80af004a017c32f885500d602b432580b10826237c333837512861c5c45591370f9a50a42348141013a1e1cad68455105501ae05680b10142055434b841302ba191c037861f015e))) (q (ReplayFast.packedGroup 6 0xb1c18a8a812566001442a81450abe14e4889871f0285001616980a300da03dc26a80cd2d5616e442480271ebe43fc7998ef90082023c01080c30171000e002807310aa044407280a300da0574076809100e605148b8917f10aa28cc01892890a2639940868721011a3eec001814f022d0446077842f00e6028c0368031129a312c102815d10f6032c63440e580e62154036844308821ce40ae83f5256650cc221807310aa044488380ed01ca29ac233814881cb051442a810d0e4203943ba813fa22a5004891899509ee25ac87884830eed001600281118e9203a2002c07300da2154002875d026a0444083c107021904461708165046a044209ac55f034504460398107021a051407680e9010e18b4209891d0ca2560c4cf8143226e42bcb554107864a021a002c07310aa028c036800501de0c649599107085e0c6c5198031027e041c09481211e02157c27c848521e1041e2dc808904ae0a8c2f540e5828a03b4074815308261c8429c84250dda1dda061c0e51109009e3b891050ee2122c77f4005a2e645c4077842f00b60014163914f02962a04a1b8c4c800b28cc0518027009602240398855006228cc8b985f107ae1eac00295072842568c4054027946628e42e3860b006245cc8b880ef085e01cc42a80a300da009c09481210abe13e404888870a2617c433687ab04b204444d94027946628e42e3807310aa028c03684a5110e4cb4018842f0be216640138597079a58d462640a38bda01cc4bf8107026a028c3ae80c3146606540c781d510aa0634252958b050603ea0d1c5392229028e2f680a30345041e2f680a30bda25fc0d1875d01de0cd40948075020e157a0d1c97f0bda068c0b4842f01de28cc9e284dc834725fc2f6807310aa01b478081a321e2123c2488485222a447c88393430dbe4edc94b41a392fe17b403988551e0201b40d1911f09261dc488a912309ee157a0d1c97f0bda01cc42a90550d6e4b247df81a302563cec2af81e7020e03b20d1c461000e448c3b99114831b03bc47595e90a3a157a0aec15d0e7a157c29c91128147030c03d816480db04942f68125014618c4036855b12e9028e6778125174e01b453e92c302fe4a1c06d80e1031a177c4dc8be519e233cc0a880a280db01b40d1819d024a10ac4f1927a834704940708cf90e96068c66b406d824a195c104842b19ae33e403681a38bbe33c40d08cf304e217b45d341a18baa04920c9c64d153d064636986570c6a1e7c4f189ae81c3038426685df192d03862668657032610ac9df820924f632640bf80db09e6327c3ae88110e92064464a855b0bd2324cb7d80e0832315ac32686230a66131454f93b5122e119c0c88882832717b42668b911916068496181928343133464585ed1722064c26681a114ae3254a1f8533098a4a1c06d84cd02fe170c64c93b50bd2119c64941a190a2133464585ed1722064e64f85d52af632620c8cc930aba3932011d3870caa10cc11d954b00450636514823a83133f8c86181af1f5d06161238185141a3a720c2c1bb1ed63da20bdcb070e422c5a0b9c33301f505c6898894a82df0ce40a78356812f20640d48159240e105c96192870a26025c985416d920624143b68775223105ae94b90691499000e00184ac82d3000c6554165800623da039c00300e502ee00180ba82bb000c23e415b8006569a0acc00302b5055e001954482ab000c8cc41538006337a0a6c0031a0d05260018d0c828f000c5d741458006344a0a1c00319fd04960018cf4822f000c65e410d800631ca07ec00316fd03ee0018c3681db000c5f640e980063452071c00f055e22c206fcfa31f5e120c7d340d58006344c06a800301c6340468984cd193a037c67b85df1a1203a4311874d068103a60018d130bbe34242f68bb1028205440a98bef00ee32fa071c0031a26038c2f68bb081c7000c6898a570ab6133464e85a101be33dc2ef88511a12345c2b5874b06be3384215875d04320386233853921ed037e00185e91a25028e3a6864d0c4e15ac29984c5043e21bc1f5942d014503763158533098a148c2d1860081af14e42fe40d58baa343a067c65724f64f3436340c7903620740af40c187762ce2057c32b015d02c61998bc8815f0ccc60940a790a2029c05640358c6600d2056c43112c9029e51f938c814b2ae478540a187e24cba043c003193501f6027847a808f000c20a823507aa03dc3da807d250e4b0c219865d032a056402382430b9225b492f87ef056e465c4254047846a011c3fb896d056501f6001815900fa1ed40438415046a0f5407b806f0f4a0a1c5378c3f11a65a04a60925d293a081452194210df250e2043c00327660f5411a9681113e1e94518407d81ee00a203cc27b05b20b6c78d40778c6a517a03ac0031a1a01cc6898cbd17da179c14c8d0680df000c5184053800631ccacf8b46806f000c65e8d1319be103419c83588053014c01b8029085e049201bc5ed006d017e0018158807b4a5c36f8354806f000c0298b47007a00a401b804580065684639403d800600f441b804514622d6a029c34f005100f601e8028808b00a41a780d4807b000c68984d71a2900d642986cc805f47bc10483f1293d00a62f6800319360096001832b168d005e0018b4680271c8438f8c6c8023000c0ac8b468007005c0128013000600441088028804b) (q (ReplayFast.packedGroup 6 0x432008c0dd024a17b406f8cf319e22e9c008957b19ad00465d380d900da0b740928b3f022e004467b411781b22f94678815101be33cc0368b3f1566536ca358cb50f0e097463540df81be043606c806d167e0494008c01114460cc463540df80da2cfc06c80df05ba0cd41958c9281bf03645f28cf7082633c406f842f27662e9cab188a91336580465a89c5045d037e6498cf701b22f942098cf1021a037c5d3410d8bae049206ec5df024902ae05595f081b301b459f80d9066244c463540d9824a036406e8c9281b333bc0868cf701b226d41c78c6a821b214c036856112a503fe4c380ed87ba3aba06fc0ff2ac500761cf831680232f944c885ed01761bac0be8cb519e233bc06c806d0c46083c60d80ab115a248c06e8c93003a03641078991196a473401a813d0f0e0cdc00896112b8a335c67983b5034a0a6a06ec32b01b301b459f400da52e1a2c344800c81a706340698fa309263e92069c491091e3eba006d1c3001a003c18940c1848e06140d9897c817f030458740b3877632ba03ac07501bd027e1de8b2e80eb01d47d484811f4901d6243848d1f41017e2e6845c80a31334001403182b2005a00ec0d91e09006e9618051250d00468c3835a800b000c002801b103e05540084005800a043400d801d01d2050c01880b301da000c00b805f00ea481c0cb809f02a502ce0188005021a006c09e82c7085e0d3c32088b112d21bf41d18314806300c44d5407582b2306c08b405f83c21d2432888110006005c45488b3133623e499f88392bfa054c06e80db2a7a0522018c005021a006c40b8003002e10bc00a87d529be054c08b85410062197432d80e902921d244aa87c1028e00a4076801d0286158c06980ab1e5a39947954031885e0014086801b2c1204f200dc005021a000c00d80ed002e01bc02384c90cba4b0c49c88b102722aba00dc003002e01bc40c8005021a10bc05f8003002e01bc0f28541022e006c01885e7028e053c96192890bc615947bc401b885e006c9d98149005203b408b81450bce02ca00dc42f022e005c0a3920700ea4efc0a48123029a017c037865d0b2a006a091cab3028901d60a38075002e048c32e806e824710bc347841b020f00140864047802e011c04bc32b14f6021a023c01700de180c0a48097022e0014086804701df05cc00b4097802e051404b802901da03bc4f2814281df18dc059c2990299025e0a38ab3029a18ec31b80ed240e4b3c0a14047882a08d41eb8047028e025c3a240a9a37e4702051c1b11d31027631980728137026c1448297210d026e865828d20d9024677f87631e0101fe22d963b0d8101d608b8145029a23bc0a94045a8de252a01bc157002d00c608b80ed029a58040a2401b88661974aa592c3250e03c4529822702aa197440c8045024607ec09d94c4800b000c1988016800700c40838031000a006c01b80750006021c0a180e902921694076407583320b94064860300ea085c4ab8bb4800700dc2ec800280eb00c401b87c52be6006c05d819900e6215400181690eba54340b2807f1e0206c49378fec806f006c018800500e6050c38f803712be01d4969826880eb10cc039815301220b9c35f88c329061edc3e98149026203b4a00898d11b60984043811700ea02a40a3409192da197421981650122057426d82b2812301cc09a4037806e0324076809d0036050c0028629027d00de01880910062021c03a81470e9a00da03ac7c5113e01d201bc005022e103417882290036050c314871f00e6026c0a983b9006e1e440a695f301da05bc46c899311d1026e002801b0286580c4c688f9250e4efc06d81930291006e066803102ca028c00180cd086600c40b280a3024a021c3a6809b01ce036c002913101da104c316801b0e2e20944c688f906ca0a440a440a38ab22f3a00dc0cd258610cc0188165010e1d3404d80e701b6001489880ed0826006c0a396ab08de08a408b82910a2605240a98ab302de053446a85e311f20d94092409b824e4a1c2ac8002812311bc0b2401b8036028a018c031143210bc077800501d204344a682c701da02440a98003267e267c89b88e90286033404d8a2b2b190246018810d01de1b2c07d8a6b0292110c21782c70b0e1b9c002894d01da18b44d6814700e6286442a800322e245cc8dc80c70296045c1de8ab3029e053404881430e3e04fc86a8fbb013a0a741784091819a15641154031943203bc00280311466000c0748149031e051c0c18153141603b405981430122144a0c1c00503064cfc4aa8143133e045c89b82e111e203b20c7d3b9032a063c0a981830286147451640b38c5a02cc09f41c9873a50020e3d0c7038e43443b790cc838f431c0e387692195071e3b290c6838712ac8f041c18bd2116a0dfc599243906be9458b9483473f3475c81ad1ef906367488e95091a3a5a0aec84b0fe220d209fc71f12c504d697788c282231d243a68c9e81cb278c8f740c38c0e485a05cc85310f1009e08e9286800b01cc0a2400380e601b442a800302d21d74083813502ca44c429c9115000a1c5c27b84fb09da0514076813f2802441c4ca896b05f643c402d911f092216ec8f08f00800b276c066807310aa448c05096ab0ee208dc88f8849055642cc86b87f30df244a40af838b1fa2054a001c07310aa01b417c842f01de03948b891730006) (ReplayFast.packedGroup 6 0x5a48104089a18642dc0b090ba80e71df4405406fa05a408c0b0903880cb3bcc0b290f880c33ca481c40538006005a022c75d21ed00ee5d9814708661974aa58209250e025c40c80bb0c6213cc2f4885113ee069c4ea949714ae25944f789f1077e560409d8139099e00ec7688b7480771fd401d4037929622c48c18046804b050c0cd80e8803f0e1c5754011866603b40b98011015e007c00481a1136a2f240128c3928a622cc4cc804500a6105401b4053858e10ac20290d30d19011619d8037ac023062012c9b51792205c319813d083a052c60c95cf115e244401281510cf50096163881702964a4c0558c3080230ccc057801f001210ac00880fb186630e440b892d17920684163813d0446052c2e79293187630643988c31081627eca1780db11520664185401181f602bc00f81a5001203dc0df8c330ba20c240d089b5063e2f2460c862d11fe053c45783c512121dcc3b885e300c60434008401f834a002407b801f02ae0c843c181a9041e011200fc005034a06fc10781a1136a02c2004c0090bd200940d28053006e019400f403781ee05c42b1401f80e603dc01b80f300e606940ad80f7006255a405280931d5e00dc02982c7004a007c03780bb00c203ea037d29309fa13bc47e806e80e703dc01b823300a5009607b8089006e014c16389c10206069403986bb0112056c0124103834a01cc35d808900a603dc01b83dd00ca043c08a842f06d2352ca6f4073834a02240ad80f72ad201cca78806481db06940df40898bd20022012c0250112405a032c0f7034a00c41ee404596ea0c9c5c840258226045475780090bd2040a004c1a5032a04fc00480bb00c6019407680250306073a012c1cd021206941ee8025008a002405d813f19f630c46808be7082606420e7c1a5032a019408480090176018c75a41cd82e601940854109834a05cc022819500ca002405d8063022a083c22e8ee30212042e403895282132fa40368be6808b069407b85df02120f740228030821301940d280090176018c09f819501db02247574065aa72002609f8195034a03dc004806500a605c401880ec8113043c08a8ed88013068405782c70cae002421795910419002605781a1027e06540d280f101e6022400483dd014a043c0858e7e811302bc1b48089034210bc32b863109de13fc346915a8113068405782c7027e06540d280f7011203c421780f30212073c0e881cd012e0c2404e810d2175073616386050399074616383dd05be105489988430e6611c40e6c1cd0381073e039800907b9073625295d122ed070606b85df25ed04fe0d2813f037f0ccc5ba413f815e068407b81a5020617541848063016606543de809d021a3524774866f1d6606cc21789391d46537c0d340b3827e02cc61083b9183102ce94580b2832b03dc0d2808a820706940ad408981123a0c08181151d09022602e808881571c5c0554095812a06520d7d039030a408a0cbc1971d623adc0b08eb283532f241938bd6834b17b40d2832b010d06962f6800483430ccc0f941998e9230ea0cbc197204a0594817419782de0614810419589de134a0c9d1e1120e04a207ec5e903010196032806301f9064603382c0831f1aac135928c831b02bc53b8b0e8023125c008418589220042032c0650021060e2a38010830314e4008417d891e00420bac48d002105be245801082d712240084169890e00420b2c48500210586241801082bb12040084159892600420aac62305c5045e8df811681c7106c071405381ee014a0a9c161032105461f98360829b073c0df41498d220d720a2c5c50f0103860708002804b2644012413f835e2dd2098c1ab03723f52082c6352289037601a873a80eb01d40ba40979372088404b801681a7177c339866f26e5018e0318010813b14ec0084089821e3a0a039c0dd2ca100d604e841d006a01cc33b91950e5619bc2ad8089023a205c93d82070856074c2ea8099292e041205bc3291929026683f952e811302640448073006a156c04e841d102e19dc337919510621cac03f86170b221df45be857b026e077c06080ba813317540394089813a1074a07407f816e134c04c812080eb003c0444035883a0274a0780731322214c52a90ed0bda288c05d841d0baa47349fc803500fe1ff487681c1035205f403a919f0bd200448f0813101a501d60d4817d00ea17a4008407f80e6027437c85d51322214c2f685e9017605f4008807f00ea47840b541358a8a004203ac0750ada151450e41319da2078a012c0730049049600882032055048e35e9232822f467c5bd8314821b119c0084109885e46fc05487bd070254a2068c20b0412275406886dd18090346a4b80d081bf0b5c16d907881bb044c0848f1e80cf019c00840d78982035c00840d986560362012c02501b30014043406d8892004600881a119e5004600885ed024900465d38125002233e442880d917ca01b467b841301be19342798cd7030250fc3db810d01ba33c2086c3a72ac5037e092801119f221440088cf9024a195406c80df19de23042f682dc81bf004467c943f2586170c67987b702fe049432a806d19ee03645f281e101be19e43178cf10ad61314326839681bf04940088cf90caa511416184d50e2250fc96185c319e61edc0bf80d917ca01b467b862d101e20640f086730c2e15a442d406d81ba)))) (q (q (ReplayFast.packedGroup 6 0x16d428496ab16c6007c156806080c70174029805101c2092401a8b6317621d340e4401f805212dc96485992466474c33f868112ea007a02ec029019602ea02cc5df0051015e2ea802880a703f4014404f81760334124404d8bd200a2023c0290bd2016a01bc0d71006007200cc019005100c67eb8fdd02c23f8a017c09d026a2d02016c6e50057470402782ec8053036402940259d6a06cc76c4023a2e205b200fc75702d9007605c8064802f06f40dc81b31dda3eb439f8fe080235ab497f40098e92441a002d0e901da3be2001c005000603bc002c005019600a40029131019618fc00481fd045a0314364832080130014065802b2262195c31f83f107ea0fdc93e954b041200240fd80752b9a067c349895309e2045c0234009a4fa00140659131001203c41904009800a032c20b91f907e2195c1048133009a552c93e80f514a600242ab863f226208f420f83f707ea00ac054801f002e0f741cf84f3003a1294008867704da05ec0524017800a18fc32b913101960fdc20f83f10412105c004954b14a6007c11e8016803f13b45178b7d0c2d005e00f801100c601e458f4009882e00148fc83f10cae0824099804d083e49f41fa80cb005644c431f85d5006d001600280090cae18d4014815320f607f405e84dd00d500260168005802e001401280030061001600b80770046059c00280d512ae278c0728099025201443ae805701c219dc13b4005802e01dc0b389eb082e08b405d802b005e001402c89b5155e01748f79359001202fc757900104fe2c3a02ec9b500561b7402b8009017e3cfc80082ff161209fc7574059802e105c02c822c800b005c20b822d000a0162017c0190215005e00880bb00f600bc033801680b30c849328a4e805f01ec02e8059005e0324028823d020e25ec1ee818f180e0c94609407b80b200bc04180c9020e18d44bd807b07ba02cc7574083805e005c015808308361e0c05980fe8107005c015802f0642256439e8a891d7101660178059010646b4015823d0022021c73e8eab05ae2c7a043c0bb00cf17a40338b0e810703bc02cc00320f618d432b89af01ce08b41f886c6805f009432b8635005e0164116907b135e0fc40844059804a18d44bd805900f71aec93e91ef039607f202cc07b03ea009401780bd00b218d432b808301d6046c18289530baa17a4401800d08ba035a041d1ef0bbe49ba03dc025005e02f402c897b0c6a195c0fe83f124fa0a4408d89d512a6134c340868916f617a440181c080b318d41fe83f70d8e07f2017c005004a00bc0bf80bb0642256452789e701e217a403d830924ca0162040c113027901660d0806320f6294c0a0805900ce0714451913715a101ee00281a1004a0c840158959047a4efc1ee807a80c7027c587405980c6016203dc73d15122e04587402f8c6a195c01740758c6a195c0fd84ef12f604cc0cf868501a1018e619806d18610166619856b1862188c2c58927114e07140318b07162e0554585404d82f2164c06740479006035a01bc5090a0e133c0ee928100b2035a015c02b0096020a015d56923dd00960838005883644c40158003002e00b401b8005010e009449792872586011c4f4402d800600a2015d0ed136a0632005c003001625ca00ac6db0055002e00584bd0db6000c00a802b8e0612948a187f30229005600580030102156c08e807b0baa19bc3398099002a04ecb69400b807e002c4a8811d005600b40268f5d02c23d5a026c951009a074c025811f00ea399c0478f3121f61b5c843408f82c2458c79381f720f101d64a8804d023e03dc03a8f3121f6432c04786d904fa231a03ac95102c2441433b80410abd01368528161213901062ad8002805b047c08e81468057002c4a881d30082047c08e80f70dce16e4026809b00ea00b47aa8f2320ea1a9416b802b09aa4f6c877402d8b721b9c026809b0096254408f811d01ee1a8c0b08f571e4e41e406f90bf005a023c9bc802b117622f426a821b1112477405d82f9016a06e4839956b03ca3eac1c18163251101d6001867722390136151937e8017254408e800b009a4bf2020d027208a0584818400b823e0474005803f8aba000a005c14701ee00fc005804102c23d5c793909d011e1b3c0a1404183b203dc7988f5d21f6429404786d9118e09f4139827521964c5c843836d047a038c03a403f807e05840208f5c807f3d5c01f909c801703dc0a3814b1e623d748528fe91f6e00b404782ff043a04bc447800a829705847ab8f271f5642747ef9163005a023c10e812f0fa1051e07b8f551e46436c84c90e7011e1b640a1c281118d04fe878910702ca3c02032c06521c904f687190f502ca3bc2093cfe5207606c477841158b0a02b49774113822605740b58ee48227436c0be8eea821f19dc03740cb8ab650cc065887b07e2049c084c0e70d8d040e03690e481f73ac40ba8eb681e703ec079817d02ea3b6a07dd0b71db2061486140f39dae056485c40ed82ca43fa074cfe302fa3f6206ac6350a3102e605c815d02d63b9a05cceed02fa437a058d10902fa3bd2057c175030a3bc2055cebd2056059481b40a59dfe44140b290ee8147043488240698cae18cc42980b9232a20c4127879900d2262a009c01301a9025e0d18097036e06ac754409781463db2049c1af1d6901be0378093204a0574817409382ea) (q (ReplayFast.packedGroup 6 0x40108eeb1de205a477a4021804205640b590fa804344240b790f4800f000403c800500ae028c184400180be000400380211dea01e404880571fed0086b7d81851cae01ac050800500a9001e02f8001015e02c2000c02d0002010401a92b300da00e4852827f2566429402996fb251e3fa404683910086231446491cf113a001c2d080b50b6e027c976850127163edc7989087224e008434e867f046247041a489f4800f4a3c04692b3214a5bec7f4804311964a940039109009e241c2cc8f5d1f6e04048274039807201b600090e700bf015c4d3402d8002017c87389a726da00b202fc05f08bd010672b8e290d6e16f2016c09b005a02ea01cc6b7134e027c97b4001800200d6772805700d900060ac8035000200e422f8007009e16647d881ad2df63f9201cc00102b2170401c8007024d00e628b809680030564020800700a601b42d0809f0b7e17049c5808d1fca0004b4e92b300721a94149909f0722010c46288c9239e227411892ed03160d247d8812d048901b602c804f809e4a5a029c09d0192013e33f92f6808302ec04e845c800f01ac05084eb000e02fc2db803fa3864a5c0079632806b0564871807921dd00b67ed902703623b92015c4b708b900a6014816902ea3e82014cfa902ba3e92009c057000a064c00940278db61acc96980a72371004e00280a8801743fc0ac8eec800f023c067400580b2018c005801f000a0104003801302421c4403580a100f220243f980bf017202b48b94013804e002e005804100a6004c014815f0e1a001403580a100c6202400f80bf01722df408e80bc8053010406e400b80f2002c01f80410026116c002800700561d9c09f8f3b21e2047416d84e100520d4c636402b801600fc020801308b600ac0529105023a10d2015c00b007e0104009845b000a001c88090eb1e6a059477d811d1ec200a415382ad215a1b5c847400b800a001c23c934302410016005802b000a01e4016804e800b00ac005803f0082004c22d8079009e009c0028ef521ce059487d402b8082014c015803f0082004c22d803500da002c071911e801700fc020801308b6002c0368053006a00ac3b58094806b0104461803500e1002e01f80d90ee2002c03c802d016d03663b880790ed6448a027c0692239004e027917100f2004c034867f007e036488f911d0eb200ac071c0b721fe04742908f5e81b31dac027917100f2004c034867f007e448c3ac802b012b43c40b0910680d31dc43b3911e802701e400386b30d6a224407580130d6601e401f800711221ae435b8041212643bc79c82d72cce31b2009c041002501465be80be809f27e402892ee804f0144013875c805b001c01f802c8057001c01f802a800f0284035803f00d20254344800700ae4a5a003c069007e047c003807900821c4c06c8005009d02de05b90ff21be0614776404f823e0104034804f00f2001c07140d980f21fcc06c8007023e00fc0724069817e01a4003811f007e01e402b806310121fcc4d3801f01721a2c34880ad0eae03960288111027d01a602b806881c700fc052406981c601e40348007023e00fc052803f023e001c002c7710009038e05f803f252e470c345800f00b215ea056c0d9015a4c1205bc0b702c205bc77340dd8d22037415a40b980b2015c30980d316fa0302034c041017e046c0348035056a081c02c8b7c80d302fc30980410e7a046c0208057017201a41034007808200fc003845d0d02023c04a80cf8142163c05fc0470c2d02de77c816521d102a60c090f9021a033c02c845d1a0a040c67e409383723a52041c9e3013101f6a10842b033a21f2030c0611f5d01d67528ea102ea3a9a02ac0bd04120154483842f11c216ea036c0a901061cf44af8075005e024c8a9806300b2015c40388030176022c03e80e7010a003c025806d02ee0ba4072409380ea00bc041895f00f2018c02c8807100602ecb1d80d7012603ccb2381bd03663a92054c56100eb01e4041895f0fb2454c40180d701ce02a403a880700b2018c041873d017e257c02d80b70e6e03b407180bd07e20fec08c886881db1afc0548075100e016402d92a300962afc341805107da3d3c30a8b7d041624ec28940b781761a44386861716fa59f40c0806d831204c4030cfa702c23e8a02ec1870fba04a2014c05d00c201b461880b7065e0c64636884905e1005600a802880d301a401440eba55200a2073c10f0051039608280288133026401440d381a600a202fc05f0051030e061802881c72994014407780ee00a2053c0a7005102b6056802881c325d401440df92a600a206cc58500510356279802881a3279c01440cf94ae00a2066c8c10051032e52780288193500c01440c5845a00a205fd0ed005102f68f78028817349f401440b58ca600a2054c671005102863378028813f1734014409d8bc200a204dc5d70051023e3178028810f195c014408390a600a203fc851005101ee33c802880f319dc01440758cea00a2035c6730051019e31a802880cb18c401440638bda00a2030cc33065e0ca46378c970142469202ed19b00a7093c01a895e809f1c3403f401f805202ec2ad801f0256033437180e0808b1d2401d401f805217a402b91e1003e00a402980bb0ab618c43b58051175a04344ba8044803f018c38b802900ba014c05d855b0c620144070804f0492) (ReplayFast.packedGroup 5 0x1d2409f40278142019405f4015800e004405080650db600543ab84cf017e004400a9173014201645be921a802b01340038011004e005437f86db0fe6028403c80650036015c0318059106e029c056803b0eb6133c9e7850d017215ec0078250802300444018021000d009637c86ff018e021c032813b027254940ed401f93ea4bfa008c01b009a004406b96fb009a015c00d801101ae006648380bc80230064008801b009a015c0e180310072007c0318057009a006c0e18039002200c400c80370266020a00fc73f006d00660318057009a006c0e180110062012c00c4011802201240bf80bc8023004402680630033007c04240118036013402b81c3007206cc03740078036013402b8063017600440168019005e01ac00381c301e606d40d980fb004900be023804d00ae004402c8087001900b602696fb0021001e0268057002226740c3806300b2019c03596ad00ba001a00cc057003201344d380108033004400d804d00ae016400c8043014201ac023800c803b034c09b917d00e50066008805703850046029804d00360064401801d00a6018c05d805b10060064016804d00b2004c008802f1341016e02988030032037a029c01900360134037804d0036006401c802d00c602ec0d98031830200c2016c019005900d6023806b014201e402b805900b500b6026802d006a420201bc029037201ba01ac02d00ae00d4043807c806b006c0268037006a00e201bc01b009a00dc01a806e806f018c05d801b009a06e4014803590060134009402d809a00dc00dc035008e01ac0508079009a015c02c801b08560824016845d09d6016a016c04d0059006e02680592cb600d40358079009a015c031805925ee44fc22e880b09d6119447e92c300360e9201ac04d00b24e2c043805f006a0184961805321020aea030c059009a021c01a92f723a6008a01ac04d00b2200c01a88e280bf013402c845d23a6596c04380cd00fe008c97b404180761f045744019800a0062005c807001500860328040800f02ec01780070041016e30b898b028a202a029c0d500be016c06187f900be016c061805300b24e2c03191d325ee000c0708807029a45c41be80b3038d017e029805900ca117202dc05b00a601641c4405b80a6016422e92f70d062df402d80870a01014e9518052805300a40304053adf6035a021c07501d206140ac8fd68017014c005804302d63be2029d10d21f205bc779404382d2002a020c08700f500e6044803902ba05d485e4039a17205a485a403580ca01ea010ced901263ad2003c0071f3606f47bc4007836e06ec80b4001804200040038081005b0164b2d4021800e))) (q (q (ReplayFast.packedGroup 4 0x6c026805700c6016400784ef018a105c01e801f032d005e003801100f24d8400480030036013402b805900ee00f4092400f802202840038065017e000c023807900ae016400e40098022001402b8309009a043400b80110012018c01d88370eba000c02b800506120284296804d00b22eac90d80cb02fe00d406d84c3006d002602b8011000a0c24026810d00ae01340038011002a000c03c801b0012003c00bc04d0022001403c8007002a005c860400f80c60112004c00f0011005602380a1000a0194b7d8054801f43f40c290dc8013441c0e18f008007000c3f980152906015c0268011134e0014184807900360444883813f00123fb42d591288013001c0088005009a015c031808b2d82009404c40038fe6015c02680110ffa02840318003068a24dc0a485dd01a2069a001c057009a00444d3800500f2006c0178003210202aa001c02f02fe0044003806300ae01344d38015005a003c01384cf0986001418480790a5a016406580db000600e401d810d001100e601c8037168500e61078be9006f04349da4003800603141f981da805f004405085dc801f005402b804d0022269c0238079000a006c03180590c22003a016c01500ae01340038011134e011c03c80050036018c02c84ef004e003e5be857b01a6003c04280c10076) (ReplayFast.packedGroup 3 0x5d40ac902b09423af2002c0010006201c404804d2086412c0b4903680030004026805700b201ac0508047002a0032000c005009a018c00080072d8202f2000c0a10006201c404804d00b200443ac80010012486c03440118006201c404804d016d003e001804d00c6016404583d7003d002603580a125ee117434184eb00a1001e02690808007013400d801100f2000c00481250022001c02b804d0012005c277800f000a0c2403c806300b241a40e196fb2386241c61596ad075e00cc06080f90081005e0048003000e0044050807900ca006c026805700b202fc01f8124801f005c003801100f24d840048003000a)) (q (ReplayFast.packedGroup 2 0x1940708022800b00140008003100e2024026805700c6002c009800f000e004400640138006013440380128023070c01881ab0051002e00180011012035c005804d00ae0062006c0210175002e00080031012035c02696fa8013000402680031012002a002c0010006201c404804d00ae016400290432096) (ReplayFast.packedGroup 0 0x4002804d00ae016402780088003001400080031012016409192330056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41163 : (runProg 6 (evenMask 217) (s41163,get4 s41163 0) p41163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h24 h32 h39 h56 h64 h66 h79 h80 h96 h103 h108 h120 h124
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s41163 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 (R u108 Z3094 108) 124),(R Z7412 u80 80),(R u1 Z3 1)⟩,⟨(R Z722 u77 77),(R (R Z4145 u32 32) u96 96),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1495 93),Z5177,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2312 45),Z6432,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z187,Z3363,Z7543,Z187⟩,⟨(R u24 Z996 24),(R (R Z4516 u32 32) u96 96),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1819,Z5493,Z1819,Z1819⟩,⟨(R u113 Z2507 113),Z6723,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z360,Z3644,Z7787,Z360⟩,⟨(R u24 Z1155 24),Z4761,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1968,(R (R Z5723 u32 32) u96 96),Z1968,Z1968⟩,⟨(R u124 Z2674 124),(R Z6880 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z522,Z3855,Z522,Z522⟩,⟨Z1359,Z4953,Z1359,Z1359⟩,⟨Z2145,Z6128,Z2145,Z2145⟩,⟨(R u113 Z2933 113),(R Z7200 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3179 u64 64),(R Z7444 u80 80),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4294,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1552 u96 96),(R (R Z5352 u32 32) u96 96),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2333 45),Z6536,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z251,Z3432,Z7608,Z251⟩,⟨Z1019,(R (R Z4546 u32 32) u96 96),Z1019,Z1019⟩,⟨Z1848,Z5542,Z1848,Z1848⟩,⟨(R u49 Z2524 49),Z6769,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3708,Z7844,(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1202 24),Z4804,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u39 Z1996 39),Z5800,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2749 56),Z6987,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u79 Z555 79),Z3883,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1395,(R (R Z4991 u32 32) u96 96),Z1395,Z1395⟩,⟨Z2189,Z6204,Z2189,Z2189⟩,⟨(R u124 Z2983 124),Z7248,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3242,(R Z7466 u80 80),(R u1 Z101 1)⟩,⟨(R Z932 u66 66),(R (R Z4378 u32 32) u96 96),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5376,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2365 109),Z6596,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z277,Z3496,(R Z7704 u64 64),Z277⟩,⟨(R u29 Z1056 29),Z4602,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1867,(R (R Z5607 u32 32) u96 96),Z1867,Z1867⟩,⟨(R u113 Z2556 113),Z6795,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z459,Z3758,Z459,Z459⟩,⟨(R u93 Z1292 93),(R (R Z4850 u32 32) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5988,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R Z2786 u120 120),(R Z7072 u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4007 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1436 u32 32) u60 60),Z5046,(R (R Z1436 u32 32) u60 60),(R (R Z1436 u32 32) u60 60)⟩,⟨(R u108 Z2224 108),(R Z6309 u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3018,Z7290,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z158,Z3324,Z7495,Z158⟩,⟨Z972,Z4442,Z972,Z972⟩,⟨(R Z1762 u66 66),Z5436,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2450,Z6676,Z2450,Z2450⟩⟩,⟨⟨(R u39 Z316 39),Z3582,Z7742,(R u39 Z316 39)⟩,⟨Z1128,Z4733,Z1128,Z1128⟩,⟨Z1943,(R (R Z5661 u32 32) u96 96),Z1943,Z1943⟩,⟨(R u113 Z2605 113),Z6839,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z486,Z3799,Z486,Z486⟩,⟨Z1337,Z4906,Z1337,Z1337⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6044 u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R Z2839 u103 103),Z7163,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4077 u32 32) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1469 29),(R (R Z5127 u32 32) u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2281 108),Z6352,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3044,(R Z7369 u64 64),Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u124 (R u108 Z3098 108) 124),(R Z7417 u80 80),(R u1 Z14 1)⟩,⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4150,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1505 29),Z5317,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),(R Z6448 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z191 u66 66),Z3375,Z7553,(R Z191 u66 66)⟩,⟨(R u24 Z1000 24),(R (R Z4520 u32 32) u96 96),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1825,(R (R Z5510 u32 32) u96 96),Z1825,Z1825⟩,⟨(R u113 Z2511 113),(R Z6749 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3656,Z7803,(R u24 Z365 24)⟩,⟨Z1187,Z4785,Z1187,Z1187⟩,⟨Z1973,(R (R Z5736 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u49 Z2687 49),Z6908,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z534 u15 15),Z3866,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1368,Z4959,Z1368,Z1368⟩,⟨(R Z2157 u44 44),Z6148,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2952,Z7206,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3195,(R Z7451 u80 80),(R u1 Z40 1)⟩,⟨Z883,Z4320,Z883,Z883⟩,⟨(R u93 Z1590 93),Z5357,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2337 45),Z6552,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z261,Z3451,Z7620,Z261⟩,⟨Z1029,(R (R Z4550 u32 32) u96 96),Z1029,Z1029⟩,⟨(R u108 Z1852 108),Z5575,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2528 49),Z6774,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3716,(R Z7851 u64 64),(R (R Z404 u80 80) u88 88)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4816,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u39 Z2002 39),Z5816,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2768,Z7010,Z2768,Z2768⟩⟩,⟨⟨Z565,Z3902,Z565,Z565⟩,⟨Z1407,(R (R Z5003 u32 32) u96 96),Z1407,Z1407⟩,⟨Z2207,Z6224,Z2207,Z2207⟩,⟨(R u124 Z2987 124),Z7259,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3261,(R Z7477 u80 80),(R u65 Z115 65)⟩,⟨Z941,Z4403,Z941,Z941⟩,⟨Z1723,Z5383,Z1723,Z1723⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6608,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z287,Z3503,(R Z7711 u64 64),Z287⟩,⟨(R u93 Z1076 93),Z4619,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1880 45),Z5618,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2575,Z6801,Z2575,Z2575⟩⟩,⟨⟨Z466,Z3762,Z466,Z466⟩,⟨Z1307,(R (R Z4857 u32 32) u96 96),Z1307,Z1307⟩,⟨(R u56 Z2044 56),Z5996,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7078 u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R Z591 u44 44),Z4015,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1441,(R (R Z5077 u32 32) u96 96),Z1441,Z1441⟩,⟨Z2235,(R Z6320 u80 80),Z2235,Z2235⟩,⟨(R Z3023 u60 60),(R Z7299 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨Z162,Z3328,Z7514,Z162⟩,⟨Z983,Z4451,Z983,Z983⟩,⟨(R u39 Z1772 39),Z5448,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R Z2459 u64 64),Z6684,(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨Z329,Z3591,(R Z7758 u64 64),Z329⟩,⟨Z1140,Z4739,Z1140,Z1140⟩,⟨Z1949,Z5678,Z1949,Z1949⟩,⟨(R u113 Z2615 113),Z6848,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z492,Z3827,Z492,Z492⟩,⟨Z1344,Z4915,Z1344,Z1344⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨(R u56 Z2846 56),(R Z7173 u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z685,Z4082,Z685,Z685⟩,⟨(R u29 Z1475 29),(R (R Z5141 u32 32) u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6369,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z3080 124),Z7383,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u45 (R u29 Z3121 29) 45),(R (R Z7422 u64 64) u80 80),(R u65 Z26 65)⟩,⟨Z790,Z4171,Z790,Z790⟩,⟨(R u29 Z1509 29),Z5328,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),Z6504,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z218,Z3399,Z7559,Z218⟩,⟨Z1004,(R (R Z4528 u32 32) u96 96),Z1004,Z1004⟩,⟨Z1834,Z5531,Z1834,Z1834⟩,⟨(R u113 Z2515 113),Z6754,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z371,Z3675,Z7810,Z371⟩,⟨Z1193,Z4789,Z1193,Z1193⟩,⟨(R u39 Z1978 39),(R (R Z5742 u32 32) u96 96),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2719 113),(R Z6938 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z541,Z3875,Z541,Z541⟩,⟨Z1380,(R (R Z4968 u32 32) u96 96),Z1380,Z1380⟩,⟨(R u108 Z2165 108),(R Z6168 u64 64),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2965,Z7213,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3207,(R Z7456 u80 80),(R u1 Z44 1)⟩,⟨Z907,(R (R Z4328 u32 32) u96 96),Z907,Z907⟩,⟨(R u93 Z1594 93),(R (R Z5364 u32 32) u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2357 109),(R Z6568 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z266,Z3456,(R Z7626 u64 64),Z266⟩,⟨(R Z1036 u88 88),Z4564,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1856,Z5588,Z1856,Z1856⟩,⟨(R u49 Z2532 49),(R Z6783 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z429,Z3722,Z429,Z429⟩,⟨(R u56 (R u24 Z1217 24) 56),Z4829,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u39 Z2032 39),Z5938,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2778,Z7022,Z2778,Z2778⟩⟩,⟨⟨Z570,Z3974,Z570,Z570⟩,⟨Z1411,(R (R Z5010 u32 32) u96 96),Z1411,Z1411⟩,⟨(R Z2212 u44 44),Z6256,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2991,Z7267,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3296 124),(R (R Z7482 u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z959,(R (R Z4425 u32 32) u96 96),Z959,Z959⟩,⟨Z1736,Z5389,Z1736,Z1736⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6620,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R Z294 u66 66),Z3546,Z7723,(R Z294 u66 66)⟩,⟨Z1091,Z4671,Z1091,Z1091⟩,⟨(R u109 Z1906 109),Z5636,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),Z6812,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z472,Z3767,Z472,Z472⟩,⟨Z1322,Z4869,Z1322,Z1322⟩,⟨Z2048,Z6016,Z2048,Z2048⟩,⟨(R u39 Z2807 39),Z7099,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z599,Z4032,Z599,Z599⟩,⟨(R u124 Z1448 124),Z5086,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z6332 u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3030 124),(R (R Z7306 u64 64) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨Z167,Z3337,Z7522,Z167⟩,⟨Z988,(R (R Z4472 u32 32) u96 96),Z988,Z988⟩,⟨Z1789,(R (R Z5458 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u108 Z2467 108),(R Z6697 u64 64),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u79 Z340 79),Z3620,(R Z7765 u64 64),(R u79 Z340 79)⟩,⟨(R Z1144 u88 88),Z4744,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1957,(R (R Z5710 u32 32) u96 96),Z1957,Z1957⟩,⟨Z2628,Z6858,Z2628,Z2628⟩⟩,⟨⟨Z501,Z3843,Z501,Z501⟩,⟨Z1350,Z4939,Z1350,Z1350⟩,⟨(R u109 Z2115 109),Z6088,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7189 u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z695,Z4096,Z695,Z695⟩,⟨(R u93 Z1484 93),(R (R Z5147 u32 32) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2290 108),Z6392,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u124 Z3085 124),(R Z7400 u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u109 (R u93 Z3147 93) 109),(R Z7438 u80 80),(R u65 Z30 65)⟩,⟨(R (R Z802 u15 15) u32 32),Z4276,(R (R Z802 u15 15) u32 32),(R (R Z802 u15 15) u32 32)⟩,⟨(R u93 Z1533 93),(R (R Z5341 u32 32) u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2329,Z6524,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z233 65),Z3417,Z7592,(R u65 Z233 65)⟩,⟨(R u24 Z1008 24),(R (R Z4532 u32 32) u96 96),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1844 u44 44),(R (R Z5536 u32 32) u96 96),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2519 113),Z6759,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z380,Z3684,Z7833,Z380⟩,⟨(R Z1197 u88 88),Z4798,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z1989 39),Z5755,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2736 56),(R (R Z6945 u64 64) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u79 Z545 79),Z3879,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1385,Z4982,Z1385,Z1385⟩,⟨(R u108 Z2177 108),Z6184,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z2973 124),Z7238,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3232 u64 64),(R Z7462 u80 80),(R u1 Z90 1)⟩,⟨Z924,Z4350,Z924,Z924⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5371 u32 32) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2361 109),Z6580,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z270,Z3489,Z7691,Z270⟩,⟨(R Z1040 u88 88),Z4588,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u108 Z1861 108),(R (R Z5601 u32 32) u96 96),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2552 113),(R Z6788 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3738,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1255 29),(R (R Z4838 u32 32) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5964,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R Z2782 u120 120),(R Z7030 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z577,Z3998,Z577,Z577⟩,⟨Z1416,Z5023,Z1416,Z1416⟩,⟨(R u108 Z2219 108),(R Z6292 u64 64),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3011,Z7285,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3318,(R (R Z7487 u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z968,Z4430,Z968,Z968⟩,⟨Z1755,Z5422,Z1755,Z1755⟩,⟨(R u109 Z2420 109),Z6660,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z299 u66 66),Z3566,Z7733,(R Z299 u66 66)⟩,⟨(R u24 Z1108 24),Z4703,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1934,(R (R Z5654 u32 32) u96 96),Z1934,Z1934⟩,⟨(R u49 Z2591 49),Z6831,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z480,Z3793,Z480,Z480⟩,⟨Z1329,Z4888,Z1329,Z1329⟩,⟨Z2069,Z6032,Z2069,Z2069⟩,⟨(R Z2835 u120 120),Z7148,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u108 Z606 108),Z4060,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u124 Z1455 124),Z5108,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z6341 u80 80),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 Z3034 124),Z7356,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨Z177,Z3353,Z7534,Z177⟩,⟨Z992,Z4495,Z992,Z992⟩,⟨(R Z1814 u103 103),Z5464,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2485 u80 80),(R Z6712 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z354,Z3637,(R Z7775 u64 64),Z354⟩,⟨Z1148,Z4753,Z1148,Z1148⟩,⟨Z1963,(R (R Z5716 u32 32) u96 96),Z1963,Z1963⟩,⟨(R u124 Z2663 124),(R Z6873 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z509 u66 66),Z3849,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1355,Z4943,Z1355,Z1355⟩,⟨(R u109 Z2128 109),Z6104,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2895 49),(R Z7194 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4132,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1489 93),Z5159,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2301 45),Z6412,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7405 u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 (R u108 Z3095 108) 124),(R Z7413 u80 80),(R u1 Z5 1)⟩,⟨(R u79 Z767 79),(R (R Z4146 u32 32) u96 96),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1497 93),Z5182,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),Z6436,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z188 u66 66),Z3370,Z7544,(R Z188 u66 66)⟩,⟨Z997,(R (R Z4517 u32 32) u96 96),Z997,Z997⟩,⟨Z1821,Z5497,Z1821,Z1821⟩,⟨(R u113 Z2508 113),(R Z6733 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u24 Z361 24),Z3647,Z7789,(R u24 Z361 24)⟩,⟨(R u24 Z1158 24),Z4766,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1969,(R (R Z5724 u32 32) u96 96),Z1969,Z1969⟩,⟨(R Z2677 u120 120),Z6893,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z528,Z3856,Z528,Z528⟩,⟨Z1360,Z4954,Z1360,Z1360⟩,⟨Z2146,Z6132,Z2146,Z2146⟩,⟨(R u113 Z2934 113),(R (R Z7201 u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3181 u64 64),(R Z7445 u80 80),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4296,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z5353,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2334 45),Z6537,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z256,Z3433,(R Z7611 u64 64),Z256⟩,⟨Z1023,(R (R Z4547 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u108 Z1849 108),Z5550,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2525 49),Z6770,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3710,(R Z7845 u64 64),(R Z401 u80 80)⟩,⟨(R u24 Z1204 24),Z4806,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u39 Z1998 39),Z5801,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2750 56),Z6996,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u79 Z556 79),Z3884,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1400,Z4996,Z1400,Z1400⟩,⟨Z2203,Z6212,Z2203,Z2203⟩,⟨(R u124 Z2984 124),Z7249,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3258,(R (R Z7467 u64 64) u80 80),(R u1 Z102 1)⟩,⟨(R Z933 u66 66),(R (R Z4379 u32 32) u96 96),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5377,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2381,(R Z6597 u64 64),Z2381,Z2381⟩⟩,⟨⟨Z281,Z3498,Z7706,Z281⟩,⟨(R u29 Z1062 29),Z4603,(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨Z1871,Z5610,Z1871,Z1871⟩,⟨(R u113 Z2557 113),Z6797,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z460,Z3759,Z460,Z460⟩,⟨(R u93 Z1293 93),(R (R Z4852 u32 32) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,Z5989,Z2041,Z2041⟩,⟨Z2787,(R Z7073 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4008 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1437 u60 60),Z5050,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u108 Z2225 108),(R Z6312 u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3019,(R Z7296 u80 80),Z3019,Z3019⟩⟩⟩,⟨⟨⟨Z159,Z3325,Z7497,Z159⟩,⟨Z979,Z4444,Z979,Z979⟩,⟨(R Z1763 u66 66),Z5442,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6680,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u39 Z319 39),Z3585,Z7743,(R u39 Z319 39)⟩,⟨Z1131,Z4735,Z1131,Z1131⟩,⟨Z1945,(R (R Z5662 u32 32) u96 96),Z1945,Z1945⟩,⟨(R u113 Z2612 113),Z6840,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z488,Z3800,Z488,Z488⟩,⟨Z1341,(R (R Z4910 u32 32) u96 96),Z1341,Z1341⟩,⟨(R (R Z2080 u103 103) u120 120),Z6052,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u56 Z2841 56),Z7165,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4078 u32 32) u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1471 29),Z5129,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6360,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3045,Z7371,Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3100 124),(R Z7418 u80 80),(R u1 Z18 1)⟩,⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4152,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1506 29),Z5320,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2318 109),Z6496,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z193 u66 66),Z3376,Z7554,(R Z193 u66 66)⟩,⟨(R u24 Z1001 24),(R (R Z4525 u32 32) u96 96),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1828,(R (R Z5521 u32 32) u96 96),Z1828,Z1828⟩,⟨(R u113 Z2512 113),Z6750,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u24 Z367 24),Z3671,Z7804,(R u24 Z367 24)⟩,⟨Z1190,Z4786,Z1190,Z1190⟩,⟨Z1974,(R (R Z5737 u32 32) u96 96),Z1974,Z1974⟩,⟨(R u113 Z2708 113),(R Z6935 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z536,Z3868,Z536,Z536⟩,⟨Z1369,Z4960,Z1369,Z1369⟩,⟨(R Z2158 u44 44),Z6152,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2953,Z7207,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3198,(R (R Z7452 u64 64) u80 80),(R u1 Z41 1)⟩,⟨Z894,(R (R Z4325 u32 32) u96 96),Z894,Z894⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5358,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2338 45),Z6556,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z262,Z3452,(R Z7622 u64 64),Z262⟩,⟨Z1030,(R (R Z4551 u32 32) u96 96),Z1030,Z1030⟩,⟨(R u108 Z1853 108),Z5580,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2529 49),(R Z6779 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3718,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4819,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u39 Z2003 39),Z5852,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2769,Z7012,Z2769,Z2769⟩⟩,⟨⟨Z566,Z3938,Z566,Z566⟩,⟨Z1408,(R (R Z5005 u32 32) u96 96),Z1408,Z1408⟩,⟨Z2209,Z6228,Z2209,Z2209⟩,⟨(R u124 Z2988 124),Z7260,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3263,(R (R Z7478 u64 64) u80 80),(R u65 Z116 65)⟩,⟨Z953,Z4415,Z953,Z953⟩,⟨Z1729,Z5384,Z1729,Z1729⟩,⟨(R u45 Z2385 45),Z6612,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z288,Z3505,Z7718,Z288⟩,⟨(R u93 Z1077 93),Z4655,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5619,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u49 Z2577 49),Z6803,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z469,Z3763,Z469,Z469⟩,⟨Z1315,(R (R Z4858 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2045,Z6000,Z2045,Z2045⟩,⟨(R u56 Z2796 56),(R Z7080 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z593,Z4023,Z593,Z593⟩,⟨Z1442,Z5078,Z1442,Z1442⟩,⟨Z2241,(R Z6325 u80 80),Z2241,Z2241⟩,⟨(R u124 Z3026 124),(R Z7301 u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨Z164,Z3331,Z7516,Z164⟩,⟨Z984,Z4452,Z984,Z984⟩,⟨(R u39 Z1782 39),(R (R Z5454 u32 32) u96 96),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z6688 u64 64),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨(R u79 Z331 79),Z3595,Z7759,(R u79 Z331 79)⟩,⟨Z1141,(R (R Z4740 u32 32) u96 96),Z1141,Z1141⟩,⟨Z1951,Z5691,Z1951,Z1951⟩,⟨(R u113 Z2616 113),Z6851,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z495,Z3829,Z495,Z495⟩,⟨Z1345,Z4919,Z1345,Z1345⟩,⟨(R u45 Z2084 45),Z6072,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7177,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z686,Z4084,Z686,Z686⟩,⟨(R u29 Z1478 29),(R (R Z5142 u32 32) u96 96),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u108 Z2286 108),Z6371,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7390,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u45 (R u29 Z3124 29) 45),(R Z7434 u80 80),(R u65 Z27 65)⟩,⟨Z792,Z4262,Z792,Z792⟩,⟨(R u29 Z1510 29),(R (R Z5329 u32 32) u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2323 109),Z6512,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3403,(R Z7560 u64 64),(R u65 Z221 65)⟩,⟨Z1005,(R (R Z4529 u32 32) u96 96),Z1005,Z1005⟩,⟨Z1837,(R (R Z5532 u32 32) u96 96),Z1837,Z1837⟩,⟨(R u113 Z2516 113),Z6755,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3677,(R Z7811 u64 64),(R u24 Z372 24)⟩,⟨Z1194,Z4790,Z1194,Z1194⟩,⟨(R u39 Z1983 39),(R (R Z5745 u32 32) u96 96),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2720 113),(R Z6940 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z542,Z3876,Z542,Z542⟩,⟨Z1381,Z4972,Z1381,Z1381⟩,⟨Z2171,(R Z6173 u80 80),Z2171,Z2171⟩,⟨Z2966,Z7216,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3208,(R Z7458 u80 80),(R u1 Z45 1)⟩,⟨Z908,Z4336,Z908,Z908⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z5366 u32 32) u96 96),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 Z2358 109),Z6569,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z267,Z3458,(R Z7629 u64 64),Z267⟩,⟨(R Z1037 u88 88),Z4568,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1857,Z5591,Z1857,Z1857⟩,⟨(R u113 Z2549 113),(R Z6784 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3733,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4831,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5942,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2779,(R Z7026 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z571,Z3976,Z571,Z571⟩,⟨Z1412,(R (R Z5011 u32 32) u96 96),Z1412,Z1412⟩,⟨(R Z2214 u44 44),Z6264,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2992,Z7268,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 Z3302 124),(R Z7484 u80 80),(R u65 Z126 65)⟩,⟨Z960,(R (R Z4426 u32 32) u96 96),Z960,Z960⟩,⟨Z1737,Z5401,Z1737,Z1737⟩,⟨(R u109 Z2409 109),Z6624,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z295 u66 66),Z3547,Z7725,(R Z295 u66 66)⟩,⟨Z1095,Z4676,Z1095,Z1095⟩,⟨(R Z1920 u103 103),Z5637,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2588 49),Z6815,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z475,Z3769,Z475,Z475⟩,⟨Z1323,Z4874,Z1323,Z1323⟩,⟨(R u56 Z2049 56),Z6020,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2828,(R Z7106 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u108 Z600 108),Z4048,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u124 Z1449 124),(R (R Z5091 u32 32) u96 96),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2272 108),(R Z6333 u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u124 Z3031 124),Z7312,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨Z172,Z3341,Z7523,Z172⟩,⟨Z989,Z4476,Z989,Z989⟩,⟨Z1811,(R (R Z5459 u32 32) u96 96),Z1811,Z1811⟩,⟨(R u108 Z2472 108),(R Z6700 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u79 Z343 79),Z3632,Z7770,(R u79 Z343 79)⟩,⟨(R Z1145 u88 88),Z4749,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1960,(R (R Z5711 u32 32) u96 96),Z1960,Z1960⟩,⟨(R u56 Z2647 56),(R Z6862 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z504,Z3845,Z504,Z504⟩,⟨Z1351,Z4940,Z1351,Z1351⟩,⟨(R u109 Z2116 109),Z6092,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z7191 u80 80),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z696,Z4104,Z696,Z696⟩,⟨(R u93 Z1485 93),Z5150,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),Z6396,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z7401 u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u109 (R u93 Z3150 93) 109),(R Z7439 u80 80),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4277,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),Z5342,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2330 45),Z6528,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z244 u77 77),Z3422,(R Z7596 u64 64),(R Z244 u77 77)⟩,⟨Z1009,(R (R Z4534 u32 32) u96 96),Z1009,Z1009⟩,⟨Z1845,(R (R Z5537 u32 32) u96 96),Z1845,Z1845⟩,⟨(R u113 Z2521 113),Z6761,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z383,Z3686,Z7835,Z383⟩,⟨(R Z1198 u88 88),Z4800,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z1990 39),Z5760,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2742,Z6948,Z2742,Z2742⟩⟩,⟨⟨Z546,Z3880,Z546,Z546⟩,⟨Z1388,Z4984,Z1388,Z1388⟩,⟨(R u108 Z2178 108),Z6192,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z2975 124),Z7240,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3234 u64 64),(R Z7463 u80 80),(R u1 Z91 1)⟩,⟨Z927,Z4351,Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5372 u32 32) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2362 109),Z6584,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z273,Z3491,Z7697,Z273⟩,⟨(R Z1041 u88 88),Z4595,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u108 Z1862 108),(R (R Z5602 u32 32) u96 96),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2553 113),(R Z6791 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3739,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1281 93),Z4842,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2037 39),Z5968,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z2783 u120 120),(R Z7033 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z579,Z3999,Z579,Z579⟩,⟨Z1421,Z5027,Z1421,Z1421⟩,⟨(R u108 Z2220 108),(R Z6296 u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3012,(R Z7286 u64 64),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3319,(R (R Z7488 u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z969,Z4432,Z969,Z969⟩,⟨Z1759,Z5430,Z1759,Z1759⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6664,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨Z300,Z3572,Z7736,Z300⟩,⟨(R u24 Z1111 24),Z4704,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1936,(R (R Z5656 u32 32) u96 96),Z1936,Z1936⟩,⟨(R u113 Z2602 113),Z6833,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z482,Z3794,Z482,Z482⟩,⟨Z1330,Z4896,Z1330,Z1330⟩,⟨Z2071,Z6036,Z2071,Z2071⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7151 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u108 Z607 108),Z4064,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u124 Z1459 124),(R (R Z5116 u32 32) u96 96),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z6343 u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 Z3035 124),Z7357,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨Z184,Z3355,Z7540,Z184⟩,⟨Z993,Z4507,Z993,Z993⟩,⟨Z1815,Z5475,Z1815,Z1815⟩,⟨(R u49 Z2492 49),Z6713,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3639,Z7782,(R u24 Z356 24)⟩,⟨(R u24 Z1149 24),Z4754,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1964,(R (R Z5718 u32 32) u96 96),Z1964,Z1964⟩,⟨Z2664,Z6874,Z2664,Z2664⟩⟩,⟨⟨(R Z510 u66 66),Z3850,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1356,Z4945,Z1356,Z1356⟩,⟨Z2133,Z6108,Z2133,Z2133⟩,⟨(R u113 Z2921 113),(R Z7196 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4138,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1490 93),Z5163,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),Z6416,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3091 124),(R Z7406 u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 Z3096 124),(R Z7414 u80 80),(R u1 Z6 1)⟩,⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R Z4147 u32 32) u96 96),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5314,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2314 109),Z6440,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z189 u66 66),Z3372,(R Z7545 u64 64),(R Z189 u66 66)⟩,⟨Z998,(R (R Z4518 u32 32) u96 96),Z998,Z998⟩,⟨Z1822,Z5501,Z1822,Z1822⟩,⟨(R u113 Z2509 113),Z6740,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u24 Z363 24),Z3649,(R Z7790 u64 64),(R u24 Z363 24)⟩,⟨Z1167,Z4767,Z1167,Z1167⟩,⟨Z1971,(R (R Z5732 u32 32) u96 96),Z1971,Z1971⟩,⟨Z2681,(R Z6902 u80 80),Z2681,Z2681⟩⟩,⟨⟨Z532,Z3857,Z532,Z532⟩,⟨Z1364,(R (R Z4955 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2154,Z6136,Z2154,Z2154⟩,⟨Z2942,Z7202,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3182 u64 64),(R Z7447 u80 80),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4315,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),Z5354,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2335 45),Z6540,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z257,Z3434,Z7618,Z257⟩,⟨Z1024,(R (R Z4548 u32 32) u96 96),Z1024,Z1024⟩,⟨Z1850,Z5552,Z1850,Z1850⟩,⟨(R u49 Z2526 49),Z6771,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3712,Z7846,(R Z402 u88 88)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4811,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u39 Z1999 39),Z5805,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2751,(R Z7000 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R u79 Z557 79),Z3885,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1402,Z4997,Z1402,Z1402⟩,⟨Z2204,Z6216,Z2204,Z2204⟩,⟨(R u124 Z2985 124),Z7251,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3259,(R Z7474 u80 80),(R u1 Z103 1)⟩,⟨(R Z934 u66 66),(R (R Z4380 u32 32) u96 96),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5380,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2382,(R Z6599 u64 64),Z2382,Z2382⟩⟩,⟨⟨Z282,Z3500,Z7707,Z282⟩,⟨Z1065,Z4604,Z1065,Z1065⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5615,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2558 113),Z6798,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z462,Z3760,Z462,Z462⟩,⟨(R u93 Z1299 93),(R (R Z4853 u32 32) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2042 56),Z5992,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2792 56),(R Z7074 u80 80),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R Z589 u44 44),Z4010,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1438 u32 32) u60 60),Z5073,(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨Z2231,(R Z6313 u80 80),Z2231,Z2231⟩,⟨(R Z3020 u60 60),(R Z7297 u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨Z160,Z3326,Z7498,Z160⟩,⟨Z980,Z4446,Z980,Z980⟩,⟨Z1765,(R (R Z5443 u32 32) u96 96),Z1765,Z1765⟩,⟨(R Z2457 u44 44),Z6681,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨(R Z321 u15 15),Z3587,(R Z7747 u64 64),(R Z321 u15 15)⟩,⟨Z1138,Z4736,Z1138,Z1138⟩,⟨Z1946,Z5666,Z1946,Z1946⟩,⟨(R u113 Z2613 113),Z6843,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z489,Z3823,Z489,Z489⟩,⟨Z1342,Z4911,Z1342,Z1342⟩,⟨(R (R Z2081 u103 103) u120 120),Z6060,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u56 Z2843 56),(R Z7166 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z671,(R (R Z4079 u32 32) u96 96),Z671,Z671⟩,⟨(R u29 Z1472 29),(R (R Z5138 u32 32) u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 Z2283 108),Z6364,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3051,Z7372,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3105,(R Z7419 u80 80),(R u65 Z24 65)⟩,⟨(R u79 (R Z776 u77 77) 79),Z4162,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1507 29),Z5325,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),Z6497,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z194,Z3382,(R Z7556 u64 64),Z194⟩,⟨(R u24 Z1002 24),(R (R Z4526 u32 32) u96 96),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1830,Z5522,Z1830,Z1830⟩,⟨(R u113 Z2513 113),Z6751,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3672,(R Z7807 u64 64),(R u24 Z369 24)⟩,⟨Z1191,Z4787,Z1191,Z1191⟩,⟨Z1975,(R (R Z5738 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u113 Z2713 113),(R Z6936 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z537 u15 15),Z3873,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1370,Z4964,Z1370,Z1370⟩,⟨(R Z2159 u44 44),Z6156,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2956,Z7209,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3205,(R Z7453 u80 80),(R u1 Z42 1)⟩,⟨Z904,(R (R Z4326 u32 32) u96 96),Z904,Z904⟩,⟨(R u93 Z1592 93),Z5361,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2339 45),Z6560,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z263,Z3454,Z7623,Z263⟩,⟨Z1031,(R (R Z4552 u32 32) u96 96),Z1031,Z1031⟩,⟨Z1854,Z5586,Z1854,Z1854⟩,⟨(R u49 Z2530 49),(R Z6780 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z406,Z3719,Z406,Z406⟩,⟨(R u24 Z1213 24),Z4825,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2030,Z5886,Z2030,Z2030⟩,⟨Z2770,Z7014,Z2770,Z2770⟩⟩,⟨⟨Z567,Z3946,Z567,Z567⟩,⟨Z1409,(R (R Z5006 u32 32) u96 96),Z1409,Z1409⟩,⟨(R Z2210 u44 44),(R Z6231 u64 64),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2989,(R Z7264 u64 64),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 Z3291 124),(R Z7480 u80 80),(R u65 Z117 65)⟩,⟨Z957,Z4420,Z957,Z957⟩,⟨Z1730,Z5385,Z1730,Z1730⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6613,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z289,Z3506,Z7719,Z289⟩,⟨(R u93 Z1082 93),Z4656,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5624,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2578 49),(R Z6805 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z470,Z3764,Z470,Z470⟩,⟨Z1319,Z4859,Z1319,Z1319⟩,⟨(R u56 Z2046 56),Z6008,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7081 u64 64) u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z594,Z4024,Z594,Z594⟩,⟨(R u124 Z1443 124),Z5079,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2269 108),(R Z6328 u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3028 124),(R Z7302 u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨Z165,Z3333,Z7517,Z165⟩,⟨Z985,(R (R Z4470 u32 32) u96 96),Z985,Z985⟩,⟨(R u39 Z1783 39),(R (R Z5455 u32 32) u96 96),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R (R Z2461 u44 44) u64 64),Z6692,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z332,Z3596,Z7761,Z332⟩,⟨(R Z1142 u88 88),Z4741,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1953,Z5693,Z1953,Z1953⟩,⟨(R u113 Z2617 113),(R Z6855 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z497,Z3830,Z497,Z497⟩,⟨Z1347,Z4920,Z1347,Z1347⟩,⟨(R u45 Z2095 45),Z6080,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7183,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z693,Z4088,Z693,Z693⟩,⟨(R u29 Z1479 29),(R (R Z5143 u32 32) u96 96),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6380,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u124 Z3083 124),(R Z7394 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u45 (R u29 Z3125 29) 45),(R Z7435 u80 80),(R u65 Z28 65)⟩,⟨Z795,(R (R Z4270 u32 32) u96 96),Z795,Z795⟩,⟨(R u93 Z1531 93),Z5330,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2325 109),Z6516,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3410,Z7582,(R u65 Z227 65)⟩,⟨(R u24 Z1006 24),(R (R Z4530 u32 32) u96 96),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1840 u44 44),(R (R Z5533 u32 32) u96 96),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2517 113),Z6756,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u24 Z373 24),Z3680,(R Z7814 u64 64),(R u24 Z373 24)⟩,⟨(R Z1195 u88 88),Z4792,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1984 39),(R (R Z5746 u32 32) u96 96),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2731,(R Z6941 u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u79 Z543 79),Z3877,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1383,(R (R Z4980 u32 32) u96 96),Z1383,Z1383⟩,⟨(R u108 Z2174 108),(R Z6176 u80 80),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2968 u60 60),Z7221,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨Z88,Z3209,(R Z7459 u80 80),Z88⟩,⟨Z920,Z4343,Z920,Z920⟩,⟨Z1659,(R (R Z5367 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u109 Z2359 109),Z6572,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z268,Z3471,Z7688,Z268⟩,⟨(R Z1038 u88 88),Z4572,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u108 Z1858 108),(R (R Z5598 u32 32) u96 96),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2550 113),(R Z6785 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3735,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u24 Z1222 24) u32 32),Z4836,(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,⟨(R u39 Z2034 39),Z5956,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2780,Z7027,Z2780,Z2780⟩⟩,⟨⟨Z573,Z3988,Z573,Z573⟩,⟨Z1413,Z5014,Z1413,Z1413⟩,⟨Z2215,Z6272,Z2215,Z2215⟩,⟨Z2997,(R Z7271 u64 64),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3314 u96 96) u120 120),(R (R Z7485 u64 64) u80 80),(R u65 Z127 65)⟩,⟨Z962,(R (R Z4427 u32 32) u96 96),Z962,Z962⟩,⟨Z1749,Z5419,Z1749,Z1749⟩,⟨(R u109 Z2411 109),(R Z6628 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z296 u66 66),Z3563,(R Z7726 u64 64),(R Z296 u66 66)⟩,⟨(R u24 Z1098 24),Z4692,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1924,Z5652,Z1924,Z1924⟩,⟨(R u49 Z2589 49),(R Z6817 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z476,Z3773,Z476,Z476⟩,⟨Z1327,Z4875,Z1327,Z1327⟩,⟨(R u56 Z2050 56),Z6024,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2831,Z7132,Z2831,Z2831⟩⟩,⟨⟨(R u108 Z601 108),Z4050,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1453,Z5095,Z1453,Z1453⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6335 u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 Z3032 124),Z7345,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨Z173,Z3351,Z7526,Z173⟩,⟨(R u24 Z990 24),Z4479,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1812 u103 103),(R (R Z5462 u32 32) u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u108 Z2473 108),Z6704,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R Z349 u103 103),Z3633,Z7771,(R Z349 u103 103)⟩,⟨Z1146,Z4750,Z1146,Z1146⟩,⟨Z1961,(R (R Z5712 u32 32) u96 96),Z1961,Z1961⟩,⟨(R Z2652 u60 60),Z6869,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z506 u66 66),Z3847,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1353,(R (R Z4941 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u109 Z2121 109),Z6096,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z7192 u80 80),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z714,Z4114,Z714,Z714⟩,⟨(R u93 Z1486 93),Z5156,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),(R Z6400 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z7402 u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u109 (R u93 Z3151 93) 109),(R Z7442 u80 80),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4280,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1535 93),Z5343,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2331 45),(R Z6532 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z247,Z3427,Z7600,Z247⟩,⟨Z1017,(R (R Z4535 u32 32) u96 96),Z1017,Z1017⟩,⟨(R u108 Z1846 108),(R (R Z5540 u32 32) u96 96),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2522,(R Z6764 u80 80),Z2522,Z2522⟩⟩,⟨⟨Z386,Z3688,(R Z7836 u64 64),Z386⟩,⟨(R Z1199 u88 88),Z4801,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z1994 39),Z5773,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u56 Z2745 56),Z6951,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u79 Z550 79),Z3881,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1391,Z4985,Z1391,Z1391⟩,⟨Z2182,Z6196,Z2182,Z2182⟩,⟨(R u124 Z2976 124),Z7244,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3235 u64 64),(R Z7464 u80 80),(R u1 Z92 1)⟩,⟨(R Z930 u66 66),Z4352,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5373,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2363 109),Z6588,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z275,Z3493,Z7699,Z275⟩,⟨Z1042,Z4596,Z1042,Z1042⟩,⟨Z1863,(R (R Z5603 u32 32) u96 96),Z1863,Z1863⟩,⟨(R u113 Z2554 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3741,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1286 93),Z4847,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5976,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R Z2784 u120 120),Z7039,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z582,(R (R Z4005 u32 32) u96 96),Z582,Z582⟩,⟨Z1427,Z5028,Z1427,Z1427⟩,⟨(R u108 Z2222 108),(R Z6300 u80 80),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3015,Z7287,Z3015,Z3015⟩⟩⟩,⟨⟨⟨Z141,Z3320,Z7490,Z141⟩,⟨Z970,Z4435,Z970,Z970⟩,⟨(R Z1760 u66 66),(R (R Z5432 u32 32) u96 96),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6668,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩⟩,⟨⟨(R u39 Z307 39),Z3575,Z7737,(R u39 Z307 39)⟩,⟨Z1114,Z4707,Z1114,Z1114⟩,⟨Z1937,(R (R Z5657 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u113 Z2603 113),Z6834,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z483,Z3795,Z483,Z483⟩,⟨Z1335,Z4903,Z1335,Z1335⟩,⟨Z2074,Z6037,Z2074,Z2074⟩,⟨(R (R Z2837 u103 103) u120 120),Z7158,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u108 Z611 108),Z4070,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1460 u96 96),Z5117,(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u108 Z2279 108),(R Z6344 u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3038,Z7362,Z3038,Z3038⟩⟩⟩,⟨⟨⟨Z185,Z3357,Z7541,Z185⟩,⟨(R u24 Z994 24),(R (R Z4513 u32 32) u96 96),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1817 u103 103),Z5476,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2505 49),(R Z6716 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z358,Z3641,Z7783,Z358⟩,⟨(R u24 Z1153 24),Z4755,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1965,(R (R Z5719 u32 32) u96 96),Z1965,Z1965⟩,⟨(R u124 Z2668 124),Z6876,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z511 u66 66),Z3852,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1357,Z4946,Z1357,Z1357⟩,⟨Z2136,(R Z6112 u80 80),Z2136,Z2136⟩,⟨(R u113 Z2927 113),(R Z7197 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4140,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1492 93),Z5164,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),Z6420,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z7409 u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u124 (R u108 Z3097 108) 124),(R Z7415 u80 80),(R u1 Z11 1)⟩,⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R Z4148 u32 32) u96 96),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1500,(R (R Z5316 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u109 Z2315 109),Z6444,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z190 u66 66),Z3373,Z7552,(R Z190 u66 66)⟩,⟨Z999,(R (R Z4519 u32 32) u96 96),Z999,Z999⟩,⟨Z1824,Z5508,Z1824,Z1824⟩,⟨(R u113 Z2510 113),Z6748,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z364,Z3651,(R Z7793 u64 64),Z364⟩,⟨Z1186,Z4784,Z1186,Z1186⟩,⟨Z1972,(R (R Z5733 u32 32) u96 96),Z1972,Z1972⟩,⟨(R u49 Z2682 49),Z6907,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z533 u15 15),Z3861,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1367,Z4957,Z1367,Z1367⟩,⟨Z2156,Z6140,Z2156,Z2156⟩,⟨Z2946,Z7204,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3183,(R Z7448 u80 80),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4319,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),Z5356,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2336 45),Z6548,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z258,Z3439,Z7619,Z258⟩,⟨Z1025,(R (R Z4549 u32 32) u96 96),Z1025,Z1025⟩,⟨Z1851,Z5553,Z1851,Z1851⟩,⟨(R u49 Z2527 49),Z6773,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3715,(R Z7848 u64 64),(R (R Z403 u80 80) u88 88)⟩,⟨(R u24 Z1207 24),(R (R Z4815 u32 32) u96 96),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u39 Z2001 39),Z5809,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2754,Z7004,Z2754,Z2754⟩⟩,⟨⟨Z562,Z3886,Z562,Z562⟩,⟨Z1406,(R (R Z5002 u32 32) u96 96),Z1406,Z1406⟩,⟨Z2206,Z6220,Z2206,Z2206⟩,⟨(R u124 Z2986 124),Z7257,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3260,(R Z7475 u80 80),(R u1 Z104 1)⟩,⟨Z936,Z4384,Z936,Z936⟩,⟨Z1712,Z5381,Z1712,Z1712⟩,⟨(R u45 Z2383 45),(R Z6600 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z283,Z3501,Z7708,Z283⟩,⟨(R u93 Z1070 93),Z4615,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1879 45),Z5616,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2574,Z6800,Z2574,Z2574⟩⟩,⟨⟨Z465,Z3761,Z465,Z465⟩,⟨Z1304,(R (R Z4854 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2043,Z5993,Z2043,Z2043⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7076 u80 80),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R Z590 u44 44),Z4012,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1439 u32 32) u60 60),Z5075,(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨Z2233,(R Z6316 u80 80),Z2233,Z2233⟩,⟨(R Z3021 u60 60),(R Z7298 u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨Z161,Z3327,(R Z7500 u64 64),Z161⟩,⟨Z982,Z4450,Z982,Z982⟩,⟨(R u39 Z1770 39),Z5447,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6683,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨(R u79 Z328 79),Z3589,Z7754,(R u79 Z328 79)⟩,⟨Z1139,Z4738,Z1139,Z1139⟩,⟨Z1948,Z5673,Z1948,Z1948⟩,⟨(R u113 Z2614 113),(R Z6847 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z491,Z3826,Z491,Z491⟩,⟨Z1343,Z4912,Z1343,Z1343⟩,⟨(R Z2082 u120 120),Z6064,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7169 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z682,(R (R Z4080 u32 32) u96 96),Z682,Z682⟩,⟨(R u29 Z1473 29),(R (R Z5139 u32 32) u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6368,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 Z3079 124),(R Z7376 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 (R u29 Z3115 29) 45),(R Z7421 u80 80),(R u65 Z25 65)⟩,⟨Z788,Z4166,Z788,Z788⟩,⟨(R u29 Z1508 29),Z5327,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2320 109),Z6500,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3385,Z7557,(R u1 Z195 1)⟩,⟨Z1003,(R (R Z4527 u32 32) u96 96),Z1003,Z1003⟩,⟨Z1831,Z5526,Z1831,Z1831⟩,⟨(R u113 Z2514 113),Z6753,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u24 Z370 24),Z3674,Z7808,(R u24 Z370 24)⟩,⟨Z1192,(R (R Z4788 u32 32) u96 96),Z1192,Z1192⟩,⟨Z1976,(R (R Z5741 u32 32) u96 96),Z1976,Z1976⟩,⟨(R u113 Z2714 113),(R Z6937 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3874,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1374,Z4965,Z1374,Z1374⟩,⟨(R u108 Z2164 108),Z6164,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2963,Z7211,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3206,(R Z7455 u80 80),(R u1 Z43 1)⟩,⟨Z906,(R (R Z4327 u32 32) u96 96),Z906,Z906⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5363 u32 32) u96 96),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2356 109),Z6564,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z265,Z3455,Z7625,Z265⟩,⟨Z1035,Z4556,Z1035,Z1035⟩,⟨(R u108 Z1855 108),(R (R Z5587 u32 32) u96 96),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2531 49),(R Z6782 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3721,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z4827 u32 32) u96 96),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u39 Z2031 39),(R Z5894 u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2777,(R Z7015 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z568,Z3954,Z568,Z568⟩,⟨Z1410,(R (R Z5007 u32 32) u96 96),Z1410,Z1410⟩,⟨(R Z2211 u44 44),(R Z6232 u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2990,Z7266,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3293,(R Z7481 u80 80),(R u65 Z118 65)⟩,⟨Z958,Z4422,Z958,Z958⟩,⟨Z1735,Z5388,Z1735,Z1735⟩,⟨(R u45 Z2394 45),Z6616,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z293,Z3521,(R Z7722 u64 64),Z293⟩,⟨(R u93 Z1083 93),Z4667,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),Z5632,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2579 49),Z6807,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z471,Z3765,Z471,Z471⟩,⟨Z1321,Z4867,Z1321,Z1321⟩,⟨(R u56 Z2047 56),Z6012,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u39 Z2801 39),Z7087,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u108 Z595 108),Z4031,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1447,Z5081,Z1447,Z1447⟩,⟨(R u108 Z2270 108),(R Z6329 u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 Z3029 124),(R Z7305 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨Z166,Z3335,(R Z7521 u64 64),Z166⟩,⟨Z986,(R (R Z4471 u32 32) u96 96),Z986,Z986⟩,⟨(R u39 Z1784 39),(R (R Z5457 u32 32) u96 96),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u108 Z2466 108),Z6696,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u79 Z334 79),Z3613,(R Z7762 u64 64),(R u79 Z334 79)⟩,⟨(R Z1143 u88 88),Z4742,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1954,(R (R Z5708 u32 32) u96 96),Z1954,Z1954⟩,⟨Z2626,Z6857,Z2626,Z2626⟩⟩,⟨⟨Z498,Z3842,Z498,Z498⟩,⟨Z1348,Z4937,Z1348,Z1348⟩,⟨(R u109 Z2110 109),Z6084,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 Z2852 56),(R Z7188 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z694,Z4094,Z694,Z694⟩,⟨(R u29 Z1483 29),(R (R Z5146 u32 32) u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6388,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z7398 u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u109 (R u93 Z3141 93) 109),(R Z7436 u80 80),(R u65 Z29 65)⟩,⟨(R (R Z798 u15 15) u32 32),(R (R Z4272 u32 32) u96 96),(R (R Z798 u15 15) u32 32),(R (R Z798 u15 15) u32 32)⟩,⟨(R u93 Z1532 93),Z5340,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6520,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3413,(R Z7587 u64 64),(R u65 Z232 65)⟩,⟨(R u24 Z1007 24),(R (R Z4531 u32 32) u96 96),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1843 u44 44),(R (R Z5535 u32 32) u96 96),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2518 113),Z6758,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z375,Z3682,(R Z7817 u64 64),Z375⟩,⟨(R Z1196 u88 88),Z4797,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z1987 39),(R (R Z5752 u32 32) u96 96),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2734,(R Z6944 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u79 Z544 79),Z3878,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1384,Z4981,Z1384,Z1384⟩,⟨(R u108 Z2176 108),Z6180,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2970 u60 60),Z7224,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3211,(R (R Z7460 u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z922,Z4344,Z922,Z922⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5368 u32 32) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2360 109),Z6577,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z269,Z3488,Z7689,Z269⟩,⟨Z1039,Z4584,Z1039,Z1039⟩,⟨(R u108 Z1859 108),(R (R Z5599 u32 32) u96 96),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2551 113),(R Z6787 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3737,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1254,Z4837,Z1254,Z1254⟩,⟨(R u39 Z2035 39),Z5960,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2781 u120 120),Z7029,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z576,Z3991,Z576,Z576⟩,⟨Z1415,Z5022,Z1415,Z1415⟩,⟨(R u108 Z2217 108),Z6280,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2999,Z7278,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3317,(R Z7486 u80 80),(R u65 Z128 65)⟩,⟨Z967,(R (R Z4428 u32 32) u96 96),Z967,Z967⟩,⟨Z1750,(R (R Z5420 u32 32) u96 96),Z1750,Z1750⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6656,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨(R Z298 u66 66),Z3564,(R Z7729 u64 64),(R Z298 u66 66)⟩,⟨(R u24 Z1107 24),Z4702,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1931,(R (R Z5653 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u49 Z2590 49),Z6829,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z478,Z3774,Z478,Z478⟩,⟨Z1328,Z4887,Z1328,Z1328⟩,⟨Z2067,(R Z6028 u64 64),Z2067,Z2067⟩,⟨(R (R Z2834 u103 103) u120 120),Z7140,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z605,Z4052,Z605,Z605⟩,⟨(R u124 Z1454 124),(R (R Z5104 u32 32) u96 96),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u108 Z2275 108),(R Z6336 u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u124 Z3033 124),Z7354,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨Z174,Z3352,Z7531,Z174⟩,⟨Z991,Z4487,Z991,Z991⟩,⟨(R Z1813 u103 103),(R (R Z5463 u32 32) u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u108 Z2478 108),(R Z6708 u64 64),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z353,Z3635,Z7772,Z353⟩,⟨(R Z1147 u88 88),Z4752,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1962,(R (R Z5715 u32 32) u96 96),Z1962,Z1962⟩,⟨(R u124 Z2662 124),Z6871,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z507 u66 66),Z3848,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1354,Z4942,Z1354,Z1354⟩,⟨(R u109 Z2122 109),(R Z6100 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7193 u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z715,Z4126,Z715,Z715⟩,⟨(R u93 Z1488 93),Z5158,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),Z6408,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3089 124),(R Z7403 u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3158,(R (R Z7443 u64 64) u80 80),(R (R u65 Z34 65) u66 66)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4288,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1536 93),Z5345,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2332 45),Z6533,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z249,Z3430,Z7607,Z249⟩,⟨Z1018,(R (R Z4536 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1847,(R (R Z5541 u32 32) u96 96),Z1847,Z1847⟩,⟨(R u49 Z2523 49),Z6768,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z392,Z3707,(R Z7839 u64 64),Z392⟩,⟨Z1200,(R (R Z4802 u32 32) u96 96),Z1200,Z1200⟩,⟨(R u39 Z1995 39),Z5796,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u56 Z2748 56),Z6984,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u79 Z551 79),Z3882,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1394,Z4990,Z1394,Z1394⟩,⟨Z2187,Z6200,Z2187,Z2187⟩,⟨Z2979,Z7246,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3237,(R Z7465 u80 80),(R u1 Z100 1)⟩,⟨Z931,Z4367,Z931,Z931⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5375,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2364 109),Z6592,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z276,Z3495,Z7700,Z276⟩,⟨(R u29 Z1044 29),Z4600,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1864 108),(R (R Z5606 u32 32) u96 96),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2555 113),Z6793,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3756,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1287 93),(R (R Z4849 u32 32) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2039 39),Z5980,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2785,(R Z7071 u80 80),Z2785,Z2785⟩⟩,⟨⟨Z586,(R (R Z4006 u32 32) u96 96),Z586,Z586⟩,⟨(R (R Z1435 u32 32) u60 60),Z5042,(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u108 Z2223 108),(R Z6308 u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3016,(R Z7289 u64 64),Z3016,Z3016⟩⟩⟩,⟨⟨⟨Z156,Z3321,Z7493,Z156⟩,⟨Z971,Z4436,Z971,Z971⟩,⟨(R Z1761 u66 66),Z5433,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2435,(R Z6672 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R u39 Z310 39),Z3581,(R Z7740 u64 64),(R u39 Z310 39)⟩,⟨Z1127,Z4731,Z1127,Z1127⟩,⟨Z1940,(R (R Z5658 u32 32) u96 96),Z1940,Z1940⟩,⟨(R u113 Z2604 113),(R Z6838 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z485,Z3797,Z485,Z485⟩,⟨Z1336,Z4905,Z1336,Z1336⟩,⟨(R (R Z2077 u103 103) u120 120),Z6040,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7162 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4072,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1468 29),Z5118,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z6348 u64 64) u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3043,Z7365,Z3043,Z3043⟩⟩⟩,⟨⟨⟨Z186,Z3359,Z7542,Z186⟩,⟨(R u24 Z995 24),(R (R Z4515 u32 32) u96 96),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1818,Z5492,Z1818,Z1818⟩,⟨(R u113 Z2506 113),Z6720,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3642,(R Z7786 u64 64),(R u24 Z359 24)⟩,⟨(R u24 Z1154 24),(R (R Z4757 u32 32) u96 96),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1966,(R (R Z5720 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u124 Z2669 124),(R Z6877 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z512,Z3854,Z512,Z512⟩,⟨Z1358,Z4947,Z1358,Z1358⟩,⟨Z2144,Z6120,Z2144,Z2144⟩,⟨(R u113 Z2928 113),(R Z7199 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4144,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1493 93),Z5176,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z6428,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3093 124),(R (R Z7410 u64 64) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41163 ok41163)
