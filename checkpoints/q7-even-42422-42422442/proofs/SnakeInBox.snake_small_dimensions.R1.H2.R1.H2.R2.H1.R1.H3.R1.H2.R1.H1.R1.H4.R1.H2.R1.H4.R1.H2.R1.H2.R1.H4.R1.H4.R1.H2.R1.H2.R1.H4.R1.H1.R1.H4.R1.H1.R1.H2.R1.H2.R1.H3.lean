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
private def s25528 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105564055535644) (lf 57349) (lf 57349)) (node (lf 8781505959233624260750) (lf 7527136367765052981292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512451469747699730) (lf 1130534361507938372) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 62129856913489) (lf 828752496758816804) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13490004103) (lf 963865983540813870) (lf 13490004103) (lf 13490004103)) (node (lf 12416639157) (lf 9371864822732938641460) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 1153002877594271752) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 9076689904751377694788) (lf 2072701) (lf 2072701))) (node (node (lf 118208171532423) (lf 1008918479804039244) (lf 118208171532423) (lf 118208171532423)) (node (lf 1581121) (lf 131955757547606) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 738667310071709708) (lf 1990885) (lf 1990885)) (lf 3440927)) (node (node (lf 8412526040113556504708) (lf 12080021532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 1130493676490096662) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175145189) (lf 8560117993903508357140) (lf 16175145189) (lf 16175145189)) (lf 3539287))) (node (node (node (lf 1597587) (lf 774708756708950046) (lf 1597587) (lf 1597587)) (node (lf 16308936883) (lf 9372026947921477763116) (lf 16308936883) (lf 16308936883)) (node (lf 16443482261) (lf 140754334302278) (lf 16443482261) (lf 16443482261)) (node (lf 7986913395) (lf 891802891542118436) (lf 7986913395) (lf 7986913395))) (node (node (lf 5167751181) (lf 963869287243235380) (lf 5167751181) (lf 5167751181)) (node (lf 2056381) (lf 9371846809433940754486) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 8560117987306438590472) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544365527102) (lf 1153051260133146692) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5972860937) (lf 1135024764781297750) (lf 5972860937) (lf 5972860937)) (node (lf 680003) (lf 1130485978969063432) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 1044912086343876620) (lf 7852597349) (lf 7852597349)) (lf 3375405)) (node (node (lf 15637733513) (lf 1135019264605519900) (lf 15637733513) (lf 15637733513)) (node (lf 1044945627757707400) (lf 1130494776941264932) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930605) (lf 8560262109091584475156) (lf 68727060930605) (lf 68727060930605)) (lf 3260771))) (node (node (node (lf 13221568645) (lf 13087522846) (lf 13221568645) (lf 13221568645)) (node (lf 6936804533563976614036) (lf 8265060175009817395246) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748167) (lf 140751984877656) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549861) (lf 8707836070477622345764) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671480967) (lf 1135007172595253302) (lf 10671480967) (lf 10671480967)) (node (lf 4094074909) (lf 9371846814931498893376) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 1153030365385375752) (lf 6376054815) (lf 6376054815)) (node (lf 141304224555201) (lf 1044953867785797712) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10551960965571011592206) (lf 16913031292) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 1107970729612066824) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 7969732108252646506510) (lf 16443547813) (lf 16443547813)) (lf 3408193)) (node (node (lf 15772000427) (lf 7527055295275178770462) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 1130504672680280102) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307497500845) (lf 7305658333195195957270) (lf 130307497500845) (lf 130307497500845)) (lf 3457393))) (node (node (node (lf 4764917767) (lf 1008900885470511148) (lf 4764917767) (lf 4764917767)) (node (lf 100617327796375) (lf 7527091336166825705524) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 140754334695542) (lf 6510288983) (lf 6510288983)) (node (lf 140204310323383) (lf 1153029269094957112) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7748434236364146507923) (lf 1135012667535679552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309039) (lf 9371909869724328706120) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 1153051256106614792) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326223) (lf 9076843038133824847960) (lf 3326223) (lf 3326223))) (node (node (lf 303139) (lf 963864884028997660) (lf 303139) (lf 303139)) (node (lf 48933166964805) (lf 1062934733740933134) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 6051207677487115059220) (lf 15638257831) (lf 15638257831)) (lf 3424585)) (node (node (lf 15906218125) (lf 138549069316126) (lf 15906218125) (lf 15906218125)) (node (lf 14966907023) (lf 1130531062167699512) (lf 14966907023) (lf 14966907023)) (node (lf 140203907735787) (lf 1153049058022850582) (lf 140203907735787) (lf 140203907735787)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 112161125400604) (lf 1138821) (lf 1138821)) (node (lf 1581231) (lf 7896107278036934131756) (lf 1581231) (lf 1581231)) (node (lf 16309215443) (lf 140754334285892) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 8781478931584518651940) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5033271307) (lf 1080971124630487086) (lf 5033271307) (lf 5033271307)) (node (lf 516157) (lf 8855446060660679245876) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 675614716265152520) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 1062957271447371844) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 963857191810515078) (lf 13690830915) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 175926223028284) (lf 131956428636256) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990887) (lf 9076536751577721241612) (lf 1990887) (lf 1990887)) (lf 3178789)) (node (node (lf 10847144912193109418018) (lf 12214255644) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 119310502125765) (lf 1130512368188047382) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449976939) (lf 8560172037099036901396) (lf 7449976939) (lf 7449976939)) (lf 3473755))) (node (node (node (lf 1409359877) (lf 864777994370547742) (lf 1409359877) (lf 1409359877)) (node (lf 31339638464533) (lf 7527082325669036064814) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269854691476) (lf 138004279394384) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16577880275) (lf 8781541981979301953572) (lf 16577880275) (lf 16577880275))) (node (node (lf 94567463469188) (lf 12080144436) (lf 94567463469188) (lf 94567463469188)) (node (lf 2056383) (lf 9371864823832450269238) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 882780299124572168) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099734106334) (lf 1098987168514834502) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1261056277933621256) (lf 15033172035) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1728707) (lf 1130511267736879112) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 8707836057283482812428) (lf 7315693605) (lf 7315693605)) (lf 3359023)) (node (node (lf 1515657) (lf 1144031961552699420) (lf 1515657) (lf 1515657)) (node (lf 12175328511995280900106) (lf 891802896575283236) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104396091627) (lf 9076861015148939018260) (lf 139104396091627) (lf 139104396091627)) (lf 3211625))) (node (node (node (lf 11074183301) (lf 1144003926154002462) (lf 11074183301) (lf 11074183301)) (node (lf 9002857884217955877012) (lf 117659421818926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 1130534363923857512) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513980596) (lf 9076843009546522525732) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1006739465) (lf 900827140743299136) (lf 1006739465) (lf 1006739465)) (node (lf 8389107741) (lf 9371864829330008408128) (lf 8389107741) (lf 8389107741)) (node (lf 17114603743) (lf 1098953083654373384) (lf 17114603743) (lf 17114603743)) (node (lf 1157564759124213952) (lf 140751984590928) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 12819095703) (lf 1144052854756982908) (lf 12819095703) (lf 12819095703)) (node (lf 12027736542807803314182) (lf 1130493675819008012) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986815079) (lf 9076536752677232869390) (lf 7986815079) (lf 7986815079)) (lf 3547567)) (node (node (lf 1417261) (lf 98966650126366) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 1130522264866586662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855504637150434525356) (lf 9076680872263355498518) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 11544059948) (lf 11208302727) (lf 11208302727)) (node (lf 7010591510958326464662) (lf 9297978767246163886132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272279) (lf 8559919828922833928200) (lf 15101272279) (lf 15101272279)) (node (lf 1144050111280365750) (lf 1153030368606601272) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12147925139) (lf 918844288233209928) (lf 12147925139) (lf 12147925139)) (node (lf 8523341871) (lf 9372026963314640552008) (lf 8523341871) (lf 8523341871)) (node (lf 17248821471) (lf 1153056753664835592) (lf 17248821471) (lf 17248821471)) (node (lf 3457297) (lf 9003074085033454960744) (lf 3457297) (lf 3457297))) (node (node (lf 1351843) (lf 810743593928343580) (lf 1351843) (lf 1351843)) (node (lf 57729796874311) (lf 1130494775867523092) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 8559964871516177481748) (lf 16577781959) (lf 16577781959)) (lf 3342667)) (node (node (lf 61026049810471) (lf 7895990184446622285868) (lf 61026049810471) (lf 61026049810471)) (node (lf 130855441318030) (lf 1130537659237564472) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114734831) (lf 1153056754604359702) (lf 17114734831) (lf 17114734831)) (lf 3473791)))) (node (node (node (node (lf 1138823) (lf 131952334995484) (lf 1138823) (lf 1138823)) (node (lf 1974445) (lf 8855355984270085161004) (lf 1974445) (lf 1974445)) (node (lf 14564352149) (lf 1130522267014070342) (lf 14564352149) (lf 14564352149)) (node (lf 16175194345) (lf 882795692287361060) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476787339) (lf 1144009971319988270) (lf 11476787339) (lf 11476787339)) (node (lf 516139) (lf 9372026952319524274228) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 738665111048454152) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345000124) (lf 8560262135479863541828) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7896026205551422750854) (lf 1144026463994478659) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1581245) (lf 139654083887216) (lf 1581245) (lf 1581245)) (node (lf 1925315) (lf 882782498147827724) (lf 1925315) (lf 1925315)) (lf 3309861)) (node (node (lf 15503646887) (lf 918844280247222300) (lf 15503646887) (lf 15503646887)) (node (lf 119310502125705) (lf 1062934734277804054) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726059) (lf 8560181044298291658772) (lf 15906726059) (lf 15906726059)) (lf 3375457))) (node (node (node (lf 2483134469) (lf 918821190502998046) (lf 2483134469) (lf 2483134469)) (node (lf 93091568025198314593337364) (lf 8264961095818015064110) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 17181139024) (lf 1761367) (lf 1761367)) (node (lf 68727329415221) (lf 972867685371740196) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 112161729912964) (lf 918834390481076278) (lf 112161729912964) (lf 112161729912964)) (node (lf 2056347) (lf 9371954895824997842998) (lf 2056347) (lf 2056347)) (node (lf 1810637) (lf 9076680864566774104072) (lf 1810637) (lf 1810637)) (node (lf 141304359002353) (lf 8707836089169320017990) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1269907) (lf 16107044931) (lf 1269907) (lf 1269907)) (node (lf 11953940559313576148996) (lf 972862740790706184) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906709733) (lf 1153052355886694412) (lf 15906709733) (lf 15906709733)) (lf 3424565)) (node (node (lf 1044936279761125512) (lf 16912449564) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1925323) (lf 1130522264732368932) (lf 1925323) (lf 1925323)) (node (lf 130307900154029) (lf 7305649325995941199894) (lf 130307900154029) (lf 130307900154029)) (lf 3178861))) (node (node (node (lf 1006706695) (lf 810742501865848876) (lf 1006706695) (lf 1006706695)) (node (lf 65424767508519) (lf 9298167915131978907694) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571270) (lf 1071986464089030764) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975162455) (lf 828753596270444582) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 149534520999944) (lf 963875879145463872) (lf 149534520999944) (lf 149534520999944)) (node (lf 12685058221) (lf 138551351017536) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 8707836055084459556872) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 140753058463824) (lf 3350935) (lf 3350935))) (node (node (lf 15101075615) (lf 918821190502694940) (lf 15101075615) (lf 15101075615)) (node (lf 15503794375) (lf 1062934733606715404) (lf 15503794375) (lf 15503794375)) (node (lf 7449927751) (lf 8560181040999756775438) (lf 7449927751) (lf 7449927751)) (lf 3293509)) (node (node (lf 11068532865973856059404) (lf 109961766567966) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1062970472097464516) (lf 1130534359494672422) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 9076689879462610255894) (lf 1957999) (lf 1957999)) (lf 3187075))) (node (node (node (lf 13355835527) (lf 1144008871808172067) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651826838) (lf 105565196386356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866687688) (lf 8707502788712033533960) (lf 123159866687688) (lf 123159866687688)) (node (lf 9372058511608756486326) (lf 140749837041720) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 2080563219) (lf 13423108168) (lf 2080563219) (lf 2080563219)) (node (lf 12953575583) (lf 8855401037858544992332) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942040) (lf 8559955859918876213260) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375389) (lf 1153056760375722092) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 963865983540641820) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 1130522263658627092) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 7231862348601457147924) (lf 1908841) (lf 1908841)) (lf 3490125)) (node (node (lf 11142328842320922066958) (lf 9371729710346070769708) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5436448841) (lf 1130512371275055172) (lf 5436448841) (lf 5436448841)) (node (lf 16040943791) (lf 747687703466000420) (lf 16040943791) (lf 16040943791)) (lf 89620801110044)))) (node (node (node (node (lf 1204363) (lf 138549404860444) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 117659287601196) (lf 1466419) (lf 1466419)) (node (lf 14832836757) (lf 1130534361642156102) (lf 14832836757) (lf 14832836757)) (node (lf 17248952557) (lf 8781532974780047196196) (lf 17248952557) (lf 17248952557))) (node (node (lf 1946263563) (lf 900827139937992756) (lf 1946263563) (lf 1946263563)) (node (lf 1564861) (lf 7527136373262611120182) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 8560036922513145774088) (lf 1663131) (lf 1663131)) (node (lf 69826975227967) (lf 1153040265016705092) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3825393673) (lf 1080981571400237142) (lf 3825393673) (lf 3825393673)) (node (lf 2105537) (lf 138004682096667) (lf 2105537) (lf 2105537)) (node (lf 1597603) (lf 7969885229540465754124) (lf 1597603) (lf 1597603)) (lf 3227943)) (node (node (lf 1515687) (lf 1135017065582231580) (lf 1515687) (lf 1515687)) (node (lf 128106595131529) (lf 1130538756467507222) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 1044916484390387732) (lf 1941613) (lf 1941613)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 1080950779504255006) (lf 4630814725) (lf 4630814725)) (node (lf 103916265447573) (lf 109962840309806) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 1130533263338471512) (lf 65426780905495) (lf 65426780905495)) (node (lf 1675407238955302964) (lf 1098968476817162276) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 3154370575) (lf 1080963973643788342) (lf 3154370575) (lf 3154370575)) (node (lf 4362575917) (lf 139650191573046) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 8560181037701221892104) (lf 6510338135) (lf 6510338135)) (node (lf 141304358904001) (lf 1153049061244076102) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10478164998020038606868) (lf 1144046255204073539) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13490495621) (lf 1062934733338279944) (lf 13490495621) (lf 13490495621)) (node (lf 16443613413) (lf 6789140487533087719438) (lf 16443613413) (lf 16443613413)) (lf 3391803)) (node (node (lf 7181017131) (lf 7527046288075924013086) (lf 7181017131) (lf 7181017131)) (node (lf 44535388872717) (lf 1130534359360454692) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091565) (lf 8707601875600417259542) (lf 139104396091565) (lf 139104396091565)) (lf 3285391))) (node (node (node (lf 1543626759) (lf 918828892922937388) (lf 1543626759) (lf 1543626759)) (node (lf 65424633159703) (lf 139649654702126) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 1130537662861443182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421719) (lf 9076861025044543668262) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10134659219) (lf 12886237248) (lf 10134659219) (lf 10134659219)) (node (lf 4362592311) (lf 112163608428616) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 9003056017858387312648) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 140753326932048) (lf 3514795) (lf 3514795))) (node (node (lf 15033958558) (lf 783720896249823260) (lf 15033958558) (lf 15033958558)) (node (lf 15503777927) (lf 738675560569667598) (lf 15503777927) (lf 15503777927)) (node (lf 6912794663) (lf 8560262105793049591822) (lf 6912794663) (lf 6912794663)) (lf 3260743)) (node (node (lf 130303739125901) (lf 8855401012569777553438) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097415308) (lf 1130512370469748792) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69826438291503) (lf 1062931982679932950) (lf 69826438291503) (lf 69826438291503)) (lf 3416479))) (node (node (node (lf 1122313) (lf 864786790463569966) (lf 1122313) (lf 1122313)) (node (lf 3825655861) (lf 7896125296833490157620) (lf 3825655861) (lf 3825655861)) (node (lf 1007709) (lf 7305577260705321746440) (lf 1007709) (lf 1007709)) (node (lf 2072827) (lf 1153055657374416952) (lf 2072827) (lf 2072827))) (node (node (lf 47832447049751) (lf 1135017070347386952) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325175) (lf 9298239989218691383372) (lf 17114325175) (lf 17114325175)) (node (lf 942183) (lf 6125057699778824273932) (lf 942183) (lf 942183)) (lf 3490077)) (node (node (lf 88255274414894044026257412) (lf 1144009971319816220) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333745221) (lf 1130537656821645332) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621353597059760200) (lf 8560027921910960783380) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3408215)) (node (node (lf 16040452263) (lf 9297969755648862617644) (lf 16040452263) (lf 16040452263)) (node (lf 6510223433) (lf 1130522266879852612) (lf 6510223433) (lf 6510223433)) (node (lf 9372026984762366017710) (lf 9002758795676143108132) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 107213926793244))))) (node (node (node (node (node (lf 548871) (lf 105557613084700) (lf 548871) (lf 548871)) (node (lf 1433773) (lf 7896071249239915102252) (lf 1433773) (lf 1433773)) (node (lf 1761491) (lf 1130538759554515012) (lf 1761491) (lf 1761491)) (node (lf 62129722695761) (lf 7969822192339821985828) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13490004101) (lf 1008901984982138926) (lf 13490004101) (lf 13490004101)) (node (lf 12953526455) (lf 8855401024664405458996) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 6124994647185017716744) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675216444) (lf 1153030369411907652) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118209782210711) (lf 1080976068271767619) (lf 118209782210711) (lf 118209782210711)) (node (lf 1441187619047702584) (lf 9372026971011221946454) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 7969732107153134878732) (lf 1876163) (lf 1876163)) (lf 3473695)) (node (node (lf 1368103) (lf 1135006070465789980) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 1130494776001740822) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 1153022669609173012) (lf 15638241481) (lf 15638241481)) (lf 3277145))) (node (node (node (lf 7158066364012550996100) (lf 783715955963707422) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929043885775664726162) (lf 138550008840236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443285653) (lf 118757658394704) (lf 16443285653) (lf 16443285653)) (node (lf 7986896947) (lf 7969885242734605287460) (lf 7986896947) (lf 7986896947))) (node (node (lf 42334217805837) (lf 1008913530995081268) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564851) (lf 8855355989767643299894) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 9076626821371245559816) (lf 6510321693) (lf 6510321693)) (node (lf 115457101795695841518534718) (lf 972886377069412422) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5973155861) (lf 1135024762163740739) (lf 5973155861) (lf 5973155861)) (node (lf 1614019) (lf 1130493675550572552) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1062926485121794060) (lf 7047258181) (lf 7047258181)) (lf 3391789)) (node (node (lf 1515685) (lf 1144026463994478620) (lf 1515685) (lf 1515685)) (node (lf 1044953874296258696) (lf 828752501791981604) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129722466349) (lf 8707908119275567382548) (lf 62129722466349) (lf 62129722466349)) (lf 3309923))) (node (node (node (lf 10000375941) (lf 1134996726899245086) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424759972) (lf 112161863598126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 140754334449752) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664461493) (lf 8707908128071660404772) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745222791) (lf 1135007169977540662) (lf 11745222791) (lf 11745222791)) (node (lf 8389107765) (lf 7896125303430559924288) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 972852292208951304) (lf 8523603999) (lf 8523603999)) (node (lf 141303419248833) (lf 1062968266563715152) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10551960982613777399830) (lf 17046986878) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 56630687899719) (lf 1130538755527983112) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369543845) (lf 8560027918612425900046) (lf 15369543845) (lf 15369543845)) (lf 3473729)) (node (node (lf 11745452171) (lf 7895990176750040891422) (lf 11745452171) (lf 11745452171)) (node (lf 100344827885064449117683724) (lf 1130511269750145062) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127393965) (lf 828744800177422358) (lf 139104127393965) (lf 139104127393965)) (lf 3482023))) (node (node (node (lf 4765048839) (lf 1008913530458210348) (lf 4765048839) (lf 4765048839)) (node (lf 135801968418983) (lf 8264961099116549947444) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401673) (lf 5239505895649074839560) (lf 5973401673) (lf 5973401673)) (node (lf 140204310192311) (lf 891813886658396216) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1220629) (lf 1144019869408149568) (lf 1220629) (lf 1220629)) (node (lf 4228309023) (lf 123158724870216) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457315920) (lf 9076870015751124008968) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375377) (lf 1153049062452035672) (lf 3375377) (lf 3375377))) (node (node (lf 319523) (lf 1080958476085461020) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 140747891392526) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 6789077440436839301140) (lf 16577847527) (lf 16577847527)) (lf 3457353)) (node (node (lf 130304812884133) (lf 139648580960286) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040648847) (lf 1062950677531951160) (lf 16040648847) (lf 16040648847)) (node (lf 16175194347) (lf 9076861016248450646038) (lf 16175194347) (lf 16175194347)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 112163272884252) (lf 1204357) (lf 1204357)) (node (lf 1974447) (lf 109962706092076) (lf 1974447) (lf 1974447)) (node (lf 14430134419) (lf 108862053679174) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363565) (lf 9002839860469435924516) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9597722763) (lf 1135002774548742190) (lf 9597722763) (lf 9597722763)) (node (lf 499755) (lf 9371954894725486215220) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 7969669054559328321544) (lf 1827027) (lf 1827027)) (node (lf 141304224653501) (lf 1098986069003206724) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 963870386419851410) (lf 13691805772) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 175926223028280) (lf 9372026976508780085344) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892547) (lf 1153011673955860492) (lf 1892547) (lf 1892547)) (lf 3195173)) (node (node (lf 10847144907794593103878) (lf 918839882200645660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595147973) (lf 137998776270870) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 9076680871163843870740) (lf 7449960491) (lf 7449960491)) (lf 3490139))) (node (node (node (lf 2483101701) (lf 878307491057238046) (lf 2483101701) (lf 2483101701)) (node (lf 64325255864357) (lf 8264952088618760306734) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098997070428668052) (lf 129752774836304) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16577880243) (lf 9002902910864219226148) (lf 16577880243) (lf 16577880243))) (node (node (lf 112159649513604) (lf 1135006070465912884) (lf 112159649513604) (lf 112159649513604)) (node (lf 1466539) (lf 8855401025763917086774) (lf 1466539) (lf 1466539)) (node (lf 1843421) (lf 7969876220142187741192) (lf 1843421) (lf 1843421)) (node (lf 9445881521099733975230) (lf 1107994367903793222) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 237595) (lf 15033983072) (lf 237595) (lf 237595)) (node (lf 1613893) (lf 1130512367248523272) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 9076861010750892507148) (lf 7852564549) (lf 7852564549)) (lf 3457327)) (node (node (lf 1908921) (lf 15033171996) (lf 1908921) (lf 1908921)) (node (lf 1679563) (lf 1130512369127571492) (lf 1679563) (lf 1679563)) (node (lf 132507057873101) (lf 6125057705276382412822) (lf 132507057873101) (lf 132507057873101)) (lf 3260777))) (node (node (node (lf 13221666949) (lf 1144001175226966046) (lf 13221666949) (lf 13221666949)) (node (lf 9002857885867424645268) (lf 9371909855430677545006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 1130537662458789992) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 8781713118765142343716) (lf 2023543) (lf 2023543))) (node (node (lf 5435940877) (lf 918839888039215168) (lf 5435940877) (lf 5435940877)) (node (lf 12953559221) (lf 117660629778496) (lf 12953559221) (lf 12953559221)) (node (lf 15101321375) (lf 1107960283043332104) (lf 15101321375) (lf 15101321375)) (node (lf 1157564758318907584) (lf 1062977062656868432) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 14966579351) (lf 1144052852273938499) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 1130494775330652172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 1153011674090078222) (lf 7047274567) (lf 7047274567)) (lf 3178821)) (node (node (lf 59926403915789) (lf 7379517371482252951582) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 1130531060959739942) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368015970476) (lf 1153029266813255702) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3277175))) (node (node (node (lf 13355786375) (lf 11543273516) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651925158) (lf 9371765743541136310324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384969) (lf 8707493781512778776584) (lf 14564384969) (lf 14564384969)) (node (lf 1144050111280234678) (lf 972878680488017976) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12147925125) (lf 963880277192015939) (lf 12147925125) (lf 12147925125)) (node (lf 8523341855) (lf 138551887888456) (lf 8523341855) (lf 8523341855)) (node (lf 15101305049) (lf 6051171644292049518604) (lf 15101305049) (lf 15101305049)) (node (lf 3522833) (lf 9076861061328427384936) (lf 3522833) (lf 3522833))) (node (node (lf 1368227) (lf 819750793317302300) (lf 1368227) (lf 1368227)) (node (lf 44535120453641) (lf 1130504671472320532) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 1153003977911222292) (lf 16577781927) (lf 16577781927)) (lf 3375437)) (node (node (lf 61026049777679) (lf 8264925065921484406828) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783528078) (lf 1130538758749208632) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203907735727) (lf 6789149506826970382372) (lf 140203907735727) (lf 140203907735727)) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 131954482479132) (lf 1204359) (lf 1204359)) (node (lf 16174817453) (lf 112161729380396) (lf 16174817453) (lf 16174817453)) (node (lf 16443400389) (lf 1130531063107223622) (lf 16443400389) (lf 16443400389)) (node (lf 17248952559) (lf 7969876235535350530084) (lf 17248952559) (lf 17248952559))) (node (node (lf 13624270987) (lf 819754099167117364) (lf 13624270987) (lf 13624270987)) (node (lf 516123) (lf 138550545711156) (lf 516123) (lf 516123)) (node (lf 1728715) (lf 8560027915313891016712) (lf 1728715) (lf 1728715)) (node (lf 9445872513899808129212) (lf 8707836088069808390212) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1543675913) (lf 1144026468625399884) (lf 1543675913) (lf 1543675913)) (node (lf 1581241) (lf 9372081028500401651824) (lf 1581241) (lf 1581241)) (node (lf 1925283) (lf 7969876222341210996748) (lf 1925283) (lf 1925283)) (lf 3326245)) (node (node (lf 8486322024707295297670) (lf 963880277192015900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147913) (lf 1130533258909286422) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 9076689878363098628116) (lf 16040943819) (lf 16040943819)) (lf 3408225))) (node (node (node (lf 4630618117) (lf 918841536971112478) (lf 4630618117) (lf 4630618117)) (node (lf 101716973740181) (lf 100067235512366) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254343) (lf 17181925456) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329300533) (lf 1044925280483409956) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1171471) (lf 918834384642531382) (lf 1171471) (lf 1171471)) (node (lf 9224227824150015983770) (lf 131953610063926) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2072797) (lf 1153029265873731592) (lf 2072797) (lf 2072797)) (node (lf 141304359002337) (lf 9076770970644182138950) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1269899) (lf 16107724912) (lf 1269899) (lf 1269899)) (node (lf 11953940561512599404548) (lf 1130522262853320712) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443580645) (lf 6051198666989325418510) (lf 16443580645) (lf 16443580645)) (lf 3359031)) (node (node (lf 1400875) (lf 17046683676) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 1044925283906158628) (lf 1663115) (lf 1663115)) (node (lf 139104396091621) (lf 738672807629848598) (lf 139104396091621) (lf 139104396091621)) (lf 3244397))) (node (node (node (lf 1543577607) (lf 819749701120606252) (lf 1543577607) (lf 1543577607)) (node (lf 65424767508503) (lf 9371954891426951331886) (lf 65424767508503) (lf 65424767508503)) (node (lf 8191327264458147414166) (lf 1130534364192292972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975162423) (lf 1153022670817132582) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 149538950201356) (lf 1008911880586788928) (lf 149538950201356) (lf 149538950201356)) (node (lf 16980091061) (lf 139650862661696) (lf 16980091061) (lf 16980091061)) (node (lf 2089183) (lf 9076770936559321677832) (lf 2089183) (lf 2089183)) (node (lf 3416479) (lf 1071986461069115472) (lf 3416479) (lf 3416479))) (node (node (lf 1573022) (lf 963857187447488540) (lf 1573022) (lf 1573022)) (node (lf 13490512007) (lf 1130537656284774412) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 972855590743834638) (lf 7449927719) (lf 7449927719)) (lf 3342661)) (node (node (lf 11068532865973856010252) (lf 7896125284738862252062) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 990904631520952460) (lf 1130537658029604902) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856929839) (lf 1153030366324899862) (lf 62129856929839) (lf 62129856929839)) (lf 3219847))) (node (node (node (lf 11208417415) (lf 1144008874291871788) (lf 11208417415) (lf 11208417415)) (node (lf 9076653868811560468630) (lf 7896107282434980642868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 1152999579059339272) (lf 778333) (lf 778333)) (node (lf 2056315) (lf 1153049060304551992) (lf 2056315) (lf 2056315))) (node (node (lf 3691241495) (lf 13422362691) (lf 3691241495) (lf 3691241495)) (node (lf 17114341567) (lf 117661435084876) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 1153002877862707212) (lf 843877) (lf 843877)) (lf 3391773)) (node (node (lf 10773348927599370608674) (lf 1080959575597105180) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48933703852101) (lf 1130531059751780372) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282160193960349040712) (lf 7305649324896429572116) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3539277)) (node (node (lf 11142328850567594852366) (lf 7527082324569524437036) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192781) (lf 107762542051396) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 7969741127546529169444) (lf 17114718439) (lf 17114718439)) (lf 86865915133980)))) (node (node (node (node (lf 1335435) (lf 138551552344092) (lf 1335435) (lf 1335435)) (node (lf 3691421747) (lf 9371909854331165917228) (lf 3691421747) (lf 3691421747)) (node (lf 16443449541) (lf 1130537660177088582) (lf 16443449541) (lf 16443449541)) (node (lf 17248952553) (lf 9002893903664964468772) (lf 17248952553) (lf 17248952553))) (node (node (lf 3020005387) (lf 918833290969448500) (lf 3020005387) (lf 3020005387)) (node (lf 1548467) (lf 105565330604086) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 1153012773199069192) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902529118) (lf 9003056050843736145988) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5972877321) (lf 14362632278) (lf 5972877321) (lf 5972877321)) (node (lf 565315) (lf 1130480481410842632) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 8560181039900245147660) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260711)) (node (node (lf 1368201) (lf 963882476215304220) (lf 1368201) (lf 1368201)) (node (lf 128107668906121) (lf 140747891458070) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930667) (lf 1062930883168305172) (lf 68727060930667) (lf 68727060930667)) (lf 3539297))) (node (node (node (lf 9463472261) (lf 1080971123556745246) (lf 9463472261) (lf 9463472261)) (node (lf 134702859493557) (lf 9298059828740921819182) (lf 134702859493557) (lf 134702859493557)) (node (lf 103366625961301253300994070) (lf 1130534362850115672) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549875) (lf 1107975676206120996) (lf 16980549875) (lf 16980549875))) (node (node (lf 9961448981879698046982) (lf 12215148598) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362575901) (lf 9372080996614564446262) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 8707754990291166740488) (lf 8523620447) (lf 8523620447)) (node (lf 141304358772929) (lf 9076861042636729712710) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10478164998020038606860) (lf 1144046259834699888) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15369609413) (lf 1130533257969762312) (lf 15369609413) (lf 15369609413)) (node (lf 15906676933) (lf 7231862345302922264590) (lf 15906676933) (lf 15906676933)) (lf 3473723)) (node (node (lf 7181033515) (lf 7895981169550786134046) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162573) (lf 1130537657895387172) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057627309) (lf 8781388851895389683734) (lf 132507057627309) (lf 132507057627309)) (lf 3342703))) (node (node (node (lf 2617368583) (lf 918841537910636588) (lf 2617368583) (lf 2617368583)) (node (lf 93696104730989123407855638) (lf 9372080992216517935150) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1130538762373087342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421687) (lf 882806687403638840) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14161191059) (lf 12885450816) (lf 14161191059) (lf 14161191059)) (node (lf 4362592303) (lf 9298077857433082495048) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 9076842994153359736840) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 140753998102608) (lf 3547567) (lf 3547567))) (node (node (lf 15033958558) (lf 810742494416699420) (lf 15033958558) (lf 15033958558)) (node (lf 8486466154191170060422) (lf 1130504671069667342) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 8707908115977032499214) (lf 16040927463) (lf 16040927463)) (lf 3293511)) (node (node (lf 11611185293) (lf 117658348077086) (lf 11611185293) (lf 11611185293)) (node (lf 16040681671) (lf 101165472284728) (lf 16040681671) (lf 16040681671)) (node (lf 110621361578709332567834670) (lf 1107967979624726550) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3473789))) (node (node (node (lf 73735) (lf 900827139535339566) (lf 73735) (lf 73735)) (node (lf 4362543159) (lf 8265060178308352278580) (lf 4362543159) (lf 4362543159)) (node (lf 761883) (lf 666607517010395144) (lf 761883) (lf 761883)) (node (lf 2089211) (lf 891820483728162884) (lf 2089211) (lf 2089211))) (node (node (lf 100615985488019) (lf 1144024264971190339) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226783) (lf 138552156323916) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 6789140486433576091660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522845)) (node (node (lf 12148121765) (lf 918833285130780700) (lf 12148121765) (lf 12148121765)) (node (lf 48933166948361) (lf 1130538756333289492) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621357445551800392) (lf 8560036929110215540756) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3424599)) (node (node (lf 16040583343) (lf 7527091331768779194412) (lf 16040583343) (lf 16040583343)) (node (lf 7583965257) (lf 1130531062973005892) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 1153012775078117412) (lf 1974385) (lf 1974385)) (lf 95668450738204))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 109955995164700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953444525) (lf 105564659515436) (lf 12953444525) (lf 12953444525)) (node (lf 1990867) (lf 140750642962500) (lf 1990867) (lf 1990867)) (node (lf 1657386792662171728) (lf 8560118002699601379364) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 109960357789828) (lf 1080959579020197934) (lf 109960357789828) (lf 109960357789828)) (node (lf 12953526453) (lf 117659824472116) (lf 12953526453) (lf 12953526453)) (node (lf 1810635) (lf 6789077433839769534472) (lf 1810635) (lf 1810635)) (node (lf 14020088513050138345532) (lf 972885277557784644) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118209782145159) (lf 1080976073842098252) (lf 118209782145159) (lf 118209782145159)) (node (lf 1441187619047702584) (lf 138552827412566) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 8560027917512914272268) (lf 1876131) (lf 1876131)) (lf 3490079)) (node (node (lf 30239724199943) (lf 1144013269854748700) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333745161) (lf 1130504671606538262) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145161) (lf 7305793440084505690132) (lf 16175145161) (lf 16175145161)) (lf 3359067))) (node (node (node (lf 1089541) (lf 819744752982736926) (lf 1089541) (lf 1089541)) (node (lf 1482805) (lf 139649520484396) (lf 1482805) (lf 1482805)) (node (lf 1098999269854691524) (lf 138003205521488) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16577896691) (lf 8560181053094384680996) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552835723) (lf 12080021539) (lf 112711552835723) (lf 112711552835723)) (node (lf 1564843) (lf 112162400469046) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 1153022668803866632) (lf 8389369933) (lf 8389369933)) (node (lf 141304358953199) (lf 1044943972181082182) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 5973155849) (lf 1144031961552699459) (lf 5973155849) (lf 5973155849)) (node (lf 1630403) (lf 1130494775062216712) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 140746884251660) (lf 7047258149) (lf 7047258149)) (lf 3457325)) (node (node (lf 1351817) (lf 1080981565829988380) (lf 1351817) (lf 1351817)) (node (lf 1044953874296242312) (lf 1130504672546062372) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68726792233005) (lf 9003056024455457079316) (lf 68726792233005) (lf 68726792233005)) (lf 3342691))) (node (node (node (lf 11074117765) (lf 1134993975838007326) (lf 11074117765) (lf 11074117765)) (node (lf 9002857885867424759956) (lf 9298077843139431333934) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 1062977065811017832) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549813) (lf 8781695104366632828964) (lf 16980549813) (lf 16980549813))) (node (node (lf 11745353871) (lf 1144014371850010678) (lf 11745353871) (lf 11745353871)) (node (lf 4094009373) (lf 112163071557696) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 1044909887320621064) (lf 15101321431) (lf 15101321431)) (node (lf 1157564759124345056) (lf 1098997064119550032) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 10551960982613777399822) (lf 17046683715) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 47833655336967) (lf 140747891343368) (lf 47833655336967) (lf 47833655336967)) (node (lf 1892455) (lf 8781388847497343172622) (lf 1892455) (lf 1892455)) (lf 3506497)) (node (node (lf 15772016811) (lf 95668115193886) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947084) (lf 1130512369261789222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167116) (lf 7969822184643240591382) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3277173))) (node (node (node (lf 9597689991) (lf 1080958476085649452) (lf 9597689991) (lf 9597689991)) (node (lf 135802505322663) (lf 8855256909476329340980) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288969) (lf 630578719991365640) (lf 6510288969) (lf 6510288969)) (node (lf 135805189939383) (lf 7969885253729721565240) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1946329107) (lf 1144019866924638272) (lf 1946329107) (lf 1946329107)) (node (lf 8523341879) (lf 131954818023496) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401323098192) (lf 1153052355618258952) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408145) (lf 9076861052532334362712) (lf 3408145) (lf 3408145))) (node (node (lf 352291) (lf 11543085084) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 140754333843470) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 675621313334919188) (lf 16040911047) (lf 16040911047)) (lf 3162443)) (node (node (lf 8707709974640019669132) (lf 9372080983420424912926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130856783528134) (lf 1130533261190987832) (lf 130856783528134) (lf 130856783528134)) (node (lf 140203907735783) (lf 1153052356557783062) (lf 140203907735783) (lf 140203907735783)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 117653516083228) (lf 1335429) (lf 1335429)) (node (lf 16174817455) (lf 9371846803936382615596) (lf 16174817455) (lf 16174817455)) (node (lf 14564352197) (lf 138001997496390) (lf 14564352197) (lf 14564352197)) (node (lf 16175194349) (lf 9076626836764408348708) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476770955) (lf 1135002771931029550) (lf 11476770955) (lf 11476770955)) (node (lf 499739) (lf 131953475846196) (lf 499739) (lf 499739)) (node (lf 1827019) (lf 8559964864919107715080) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131228) (lf 1107993268392165444) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 963870385950048390) (lf 1135019267223158860) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 175926223011896) (lf 138553498501216) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892515) (lf 828739302619283468) (lf 1892515) (lf 1892515)) (lf 3227941)) (node (node (lf 10847144912192639614982) (lf 963875879145439260) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 110514274869385) (lf 1130522263792844822) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 1153029266679037972) (lf 16040960235) (lf 16040960235)) (lf 3539291))) (node (node (node (lf 4630585349) (lf 900806791725080606) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864341) (lf 98967723868206) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269451923604) (lf 138004547862608) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9224480056519836713138) (lf 9076689887159191650340) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918828891447050372) (lf 1144013269854871604) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466523) (lf 117659958689846) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 8560172030501967134728) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099197104318) (lf 140750776565830) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 253979) (lf 1135030262339436640) (lf 253979) (lf 253979)) (node (lf 11953940561512800755778) (lf 85221278613512) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852564517) (lf 1153051256375050252) (lf 7852564517) (lf 7852564517)) (lf 3506479)) (node (node (lf 1908873) (lf 16107044892) (lf 1908873) (lf 1908873)) (node (lf 15772262603) (lf 90170356006948) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 6789140491931134230550) (lf 139104127639757) (lf 139104127639757)) (lf 3309929))) (node (node (node (lf 13221798021) (lf 1144021518340046878) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 8855446057362144362542) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 1130538761970434152) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975260759) (lf 9076861023945032040484) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5435940873) (lf 918839882200670272) (lf 5435940873) (lf 5435940873)) (node (lf 12953559213) (lf 123158187999296) (lf 12953559213) (lf 12953559213)) (node (lf 1827031) (lf 140746615816200) (lf 1827031) (lf 1827031)) (node (lf 1157563658807279808) (lf 1099005860212703312) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 12819095695) (lf 1144052856904466556) (lf 12819095695) (lf 12819095695)) (node (lf 12027736550504384708614) (lf 1130504670935449612) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 891790796914212878) (lf 7047274535) (lf 7047274535)) (lf 3195205)) (node (node (lf 11068316684945203691532) (lf 7527091324072197799966) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 121509793800333) (lf 1062940781927301158) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298226494919463764140) (lf 891795194960723990) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342711))) (node (node (node (lf 10134610055) (lf 1135001675037114412) (lf 10134610055) (lf 10134610055)) (node (lf 9076653869361651925142) (lf 7527136372163099492404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509769) (lf 9076428662987640897544) (lf 123709622509769) (lf 123709622509769)) (node (lf 1112522164304265398) (lf 1044936275599687736) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 98966046916740) (lf 1080973869248479299) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953575607) (lf 139651399532616) (lf 12953575607) (lf 12953575607)) (node (lf 17248821469) (lf 1152999579327774732) (lf 17248821469) (lf 17248821469)) (node (lf 3408153) (lf 1153056760107286632) (lf 3408153) (lf 3408153))) (node (node (lf 1400995) (lf 900815587817930780) (lf 1400995) (lf 1400995)) (node (lf 57730333745223) (lf 1130511268542185492) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 6125057704176870785044) (lf 15503777959) (lf 15503777959)) (lf 3391821)) (node (node (lf 11142112669538808283150) (lf 95669054717996) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130856783495310) (lf 140754334187576) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194287) (lf 7231871364596804927524) (lf 16175194287) (lf 16175194287)) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 1335324) (lf 1335431) (lf 1335431)) (node (lf 1974465) (lf 9298077842039919706156) (lf 1974465) (lf 1974465)) (node (lf 14161584277) (lf 1062958374113345606) (lf 14161584277) (lf 14161584277)) (node (lf 141303419347177) (lf 8560172045895129923620) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7453250302387237781643) (lf 864790095440904244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1007679) (lf 139650057355316) (lf 1007679) (lf 1007679)) (node (lf 2056403) (lf 9076536749378697986056) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 9002983993249698086980) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3825393685) (lf 1080981569252753494) (lf 3825393685) (lf 3825393685)) (node (lf 17248559289) (lf 139654889193596) (lf 17248559289) (lf 17248559289)) (node (lf 1990851) (lf 8560172032700990390284) (lf 1990851) (lf 1990851)) (lf 3162407)) (node (node (lf 1368229) (lf 1080973869248479260) (lf 1368229) (lf 1368229)) (node (lf 128107668906181) (lf 1130534358420930582) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 1153030366190682132) (lf 16040943787) (lf 16040943787)) (lf 3473761))) (node (node (node (lf 2483200005) (lf 963857187447791646) (lf 2483200005) (lf 2483200005)) (node (lf 99517816152213) (lf 7527136368864564609070) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 1044953871208480856) (lf 48934106488855) (lf 48934106488855)) (node (lf 1675407238955417652) (lf 1062939679261327396) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 2080497675) (lf 963870381587324982) (lf 2080497675) (lf 2080497675)) (node (lf 1548349) (lf 9372026953419035902006) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 891787498379329544) (lf 16980353229) (lf 16980353229)) (node (lf 141304359002305) (lf 1153040265150922822) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10478020865789331144716) (lf 1135039058432458864) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13758963909) (lf 1044920334828765192) (lf 13758963909) (lf 13758963909)) (node (lf 15638241477) (lf 6051207674188580175886) (lf 15638241477) (lf 15638241477)) (lf 3424567)) (node (node (lf 3154485291) (lf 1144052852273938460) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 1130531060825522212) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 7969732112650693017622) (lf 132507057823949) (lf 132507057823949)) (lf 3162479))) (node (node (node (lf 2617319431) (lf 864785697394393132) (lf 2617319431) (lf 2617319431)) (node (lf 65424633258023) (lf 131953073193006) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 1130537662727225452) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975031351) (lf 1062940778772955174) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 149538950201352) (lf 1080969474624847936) (lf 149538950201352) (lf 149538950201352)) (node (lf 16980091053) (lf 9372081002112122585152) (lf 16980091053) (lf 16980091053)) (node (lf 1826975) (lf 1153040260990173192) (lf 1826975) (lf 1826975)) (node (lf 3449251) (lf 1099008059235991632) (lf 3449251) (lf 3449251))) (node (node (lf 1835166) (lf 1080950779503951900) (lf 1835166) (lf 1835166)) (node (lf 15503909063) (lf 140747891376140) (lf 15503909063) (lf 15503909063)) (node (lf 7986798663) (lf 1044913185855504398) (lf 7986798663) (lf 7986798663)) (lf 3162439)) (node (node (lf 11611234445) (lf 8855355976573503766558) (lf 11611234445) (lf 11611234445)) (node (lf 1062970472097464460) (lf 140754334040102) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826572574767) (lf 972859988790345750) (lf 69826572574767) (lf 69826572574767)) (lf 3375485))) (node (node (node (lf 13355901063) (lf 1144008871808360492) (lf 13355901063) (lf 13355901063)) (node (lf 1515577) (lf 109963242962996) (lf 1515577) (lf 1515577)) (node (lf 761939) (lf 5534689829625983565832) (lf 761939) (lf 761939)) (node (lf 1024123) (lf 9076861034940148318264) (lf 1024123) (lf 1024123))) (node (node (lf 5838725143) (lf 13423370312) (lf 5838725143) (lf 5838725143)) (node (lf 12819292335) (lf 9371954907919625748556) (lf 12819292335) (lf 12819292335)) (node (lf 876645) (lf 6051207673089068548108) (lf 876645) (lf 876645)) (lf 3440925)) (node (node (lf 10773348923200854310916) (lf 11677319196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874309) (lf 1130533258775068692) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621357445551800420) (lf 738671708118220820) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3162451)) (node (node (lf 11142328850567594819598) (lf 7896017206044386557996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510223437) (lf 138001863278660) (lf 6510223437) (lf 6510223437)) (node (lf 16040911023) (lf 8560036937906308562980) (lf 16040911023) (lf 16040911023)) (lf 107212987154460)))) (node (node (node (node (lf 1597579) (lf 139648916504604) (lf 1597579) (lf 1597579)) (node (lf 12282405043) (lf 123156845821996) (lf 12282405043) (lf 12282405043)) (node (lf 14564237461) (lf 1130538759688732742) (lf 14564237461) (lf 14564237461)) (node (lf 1153054011731837160) (lf 9076680879959936892964) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3020136461) (lf 918833285130903604) (lf 3020136461) (lf 3020136461)) (node (lf 1548459) (lf 7896107283534492270646) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 828737103596027912) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529086) (lf 1153049061109858372) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5973155863) (lf 14362001475) (lf 5973155863) (lf 5973155863)) (node (lf 581699) (lf 1130481580922486792) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1153030365653811212) (lf 1876069) (lf 1876069)) (lf 3309863)) (node (node (lf 1908903) (lf 1080976068271767580) (lf 1908903) (lf 1908903)) (node (lf 1044953874296258756) (lf 140754333909014) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68726792478765) (lf 1107966880113098772) (lf 68726792478765) (lf 68726792478765)) (lf 3195235))) (node (node (node (lf 10000343173) (lf 10940039198) (lf 10000343173) (lf 10000343173)) (node (lf 134702859460757) (lf 9371846805035894243374) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215151126) (lf 1130537661385048152) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 140748494864420) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671480971) (lf 12214362166) (lf 10671480971) (lf 10671480971)) (node (lf 8389140541) (lf 7896107289032050409536) (lf 8389140541) (lf 8389140541)) (node (lf 6510338079) (lf 9002902895471056437256) (lf 6510338079) (lf 6510338079)) (node (lf 141304224686305) (lf 1153051260267364422) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1302559) (lf 16912769148) (lf 1302559) (lf 1302559)) (node (lf 13758931077) (lf 1130534357481406472) (lf 13758931077) (lf 13758931077)) (node (lf 15906676901) (lf 7305649321597894688782) (lf 15906676901) (lf 15906676901)) (lf 3350935)) (node (node (lf 11745468587) (lf 8855211861385427648542) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 1130538757407031332) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 9076536757075279380502) (lf 139104127590605) (lf 139104127590605)) (lf 3375473))) (node (node (node (lf 4764852231) (lf 963864889196724268) (lf 4764852231) (lf 4764852231)) (node (lf 101717107859607) (lf 7084369478396991160372) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 140754334629998) (lf 1777753) (lf 1777753)) (node (lf 135805995245751) (lf 7969876246530466807864) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12013723795) (lf 13087801408) (lf 12013723795) (lf 12013723795)) (node (lf 4362592287) (lf 8855401035659521736776) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 1153049057083326472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3383707) (lf 8707908156658962727000) (lf 3383707) (lf 3383707))) (node (node (lf 1835200) (lf 864785690750451740) (lf 1835200) (lf 1835200)) (node (lf 1646665) (lf 1130522263255973902) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 9076861011850404134926) (lf 16577798375) (lf 16577798375)) (lf 3342663)) (node (node (lf 15906218149) (lf 9371909846634584522782) (lf 15906218149) (lf 15906218149)) (node (lf 13624729743) (lf 138001057972280) (lf 13624729743) (lf 13624729743)) (node (lf 13503521126143666995246) (lf 140747555340310) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3506557))) (node (node (node (lf 73733) (lf 918829992434565166) (lf 73733) (lf 73733)) (node (lf 4362543157) (lf 8855355988668131672116) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 7969660047360073564168) (lf 778315) (lf 778315)) (node (lf 2056435) (lf 7969885260326791331908) (lf 2056435) (lf 2056435))) (node (node (lf 118208171532435) (lf 963882476215304259) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325167) (lf 139651667968076) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 7231862344203410636812) (lf 1892581) (lf 1892581)) (lf 3359007)) (node (node (lf 15369347237) (lf 963869282075574300) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 140754333892628) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621357445551784008) (lf 828743700665794580) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3473751)) (node (node (lf 16040452239) (lf 100067101294636) (lf 16040452239) (lf 16040452239)) (node (lf 7584096337) (lf 1062957274601717828) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946281) (lf 7231952429390097743908) (lf 62129856946281) (lf 62129856946281)) (lf 95662008287260))))) (node (node (node (node (node (lf 1106053) (lf 109964249595932) (lf 1106053) (lf 1106053)) (node (lf 16174669997) (lf 7527172396562072010796) (lf 16174669997) (lf 16174669997)) (node (lf 1728659) (lf 140750642700356) (lf 1728659) (lf 1728659)) (node (lf 1657386792527921232) (lf 8707691955289546227748) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1006739467) (lf 1080959575597277230) (lf 1006739467) (lf 1006739467)) (node (lf 105565532897460) (lf 9371909858729212428340) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056413) (lf 7305586267904576503816) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 1044942872669454404) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 819742003734659206) (lf 13691543628) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187619047702584) (lf 139652339056726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 8781388846397831544844) (lf 1925351) (lf 1925351)) (lf 3522847)) (node (node (lf 10846928735012479320070) (lf 918834384642424860) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99135164195684672269221896) (lf 1130511268676403222) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1080992019110461640) (lf 882786896194338836) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391835))) (node (node (node (lf 872488965) (lf 864780749256523806) (lf 872488965) (lf 872488965)) (node (lf 29140480991253) (lf 9372080991117006307372) (lf 29140480991253) (lf 29140480991253)) (node (lf 990910679371776148) (lf 127553751547984) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16443662547) (lf 8707755005684329529380) (lf 16443662547) (lf 16443662547))) (node (node (lf 112711552835717) (lf 12080930868) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564827) (lf 9298077847537477845046) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 7305793433487435923464) (lf 6241755165) (lf 6241755165)) (node (lf 141304358887615) (lf 1062958370958999622) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1261056277933637652) (lf 1144031966183538774) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1663171) (lf 1130504670667014152) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 8560262104693537964044) (lf 7852630117) (lf 7852630117)) (lf 3506477)) (node (node (lf 1908901) (lf 14362001436) (lf 1908901) (lf 1908901)) (node (lf 1663051) (lf 1130511269615927332) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 1153049057888632852) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3178857))) (node (node (node (lf 13221601413) (lf 1135014319085289502) (lf 13221601413) (lf 13221601413)) (node (lf 9002839869819446395028) (lf 8855401021365870575662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 1130533264412213352) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 9003056033251550101540) (lf 16443547829) (lf 16443547829))) (node (node (lf 783713206178758790) (lf 1144014369366499382) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8389107757) (lf 9298077853035035983936) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 1062924286098538504) (lf 1843423) (lf 1843423)) (node (lf 1157564759124345024) (lf 1108004263508508752) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 10671546511) (lf 17047249022) (lf 10671546511) (lf 10671546511)) (node (lf 12027736550504451858498) (lf 140754333794312) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449944167) (lf 9002749776382260445198) (lf 7449944167) (lf 7449944167)) (lf 3522881)) (node (node (lf 8633859947400709554314) (lf 7527082316872943042590) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939107644646129676) (lf 137999850012710) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007368016167084) (lf 1153022669743390742) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342709))) (node (node (node (lf 10134560903) (lf 11543085091) (lf 10134560903) (lf 10134560903)) (node (lf 135801968320663) (lf 100067638165556) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549291054346977352) (lf 7969624018563054534664) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1144050111280365782) (lf 9076689898154307928120) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 3557007381) (lf 1144021520621748288) (lf 3557007381) (lf 3557007381)) (node (lf 4228243487) (lf 9298239987019668127816) (lf 4228243487) (lf 4228243487)) (node (lf 15101321433) (lf 1153055654153191432) (lf 15101321433) (lf 15101321433)) (node (lf 3440913) (lf 8781713156148537688168) (lf 3440913) (lf 3440913))) (node (node (lf 417827) (lf 1144008871808172060) (lf 417827) (lf 417827)) (node (lf 48933703852103) (lf 1130493676355878932) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 7969669061156398088212) (lf 16040911015) (lf 16040911015)) (lf 3244363)) (node (node (lf 1433647) (lf 7527055302971760164908) (lf 1433647) (lf 1433647)) (node (lf 122059348295822) (lf 1130534360702631992) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175194343) (lf 1153055655092715542) (lf 16175194343) (lf 16175194343)) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 123156241842204) (lf 1597573) (lf 1597573)) (node (lf 1581229) (lf 7896125292435443646508) (lf 1581229) (lf 1581229)) (node (lf 16443449555) (lf 972886381565771846) (lf 16443449555) (lf 16443449555)) (node (lf 141303419363561) (lf 7305793448880598712356) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13624254603) (lf 1135014320159031342) (lf 13624254603) (lf 13624254603)) (node (lf 1007677) (lf 9298239976024551850036) (lf 1007677) (lf 1007677)) (node (lf 2056415) (lf 1153003977105915912) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131196) (lf 140750642348100) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 963870386419851398) (lf 1135019264605519939) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1581247) (lf 138554572243056) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 1153022669072302092) (lf 1990891) (lf 1990891)) (lf 3260709)) (node (node (lf 12282355879) (lf 12885426204) (lf 12282355879) (lf 12282355879)) (node (lf 128107668906183) (lf 1130531059885998102) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726091) (lf 891794095449096212) (lf 15906726091) (lf 15906726091)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 918823944785068062) (lf 1409392645) (lf 1409392645)) (node (lf 64324987297813) (lf 7527091332868290822190) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854576788) (lf 138004682096720) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2007157) (lf 1153030367264423972) (lf 2007157) (lf 2007157))) (node (node (lf 112161729912970) (lf 864791194952532022) (lf 112161729912970) (lf 112161729912970)) (node (lf 2056371) (lf 8855446061760190873654) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 8707745983091911983112) (lf 16980386013) (lf 16980386013)) (node (lf 9408965512754617893054) (lf 8560262136579375169606) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302683) (lf 16107462768) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 137997836746760) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 9076870017950147264524) (lf 6778560549) (lf 6778560549)) (lf 3375413)) (node (node (lf 15637880969) (lf 1135039055815114780) (lf 15637880969) (lf 15637880969)) (node (lf 13758980235) (lf 137999715794980) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 7231862349700968775702) (lf 139104127639725) (lf 139104127639725)) (lf 3342697))) (node (node (node (lf 1105927) (lf 783720904101576748) (lf 1105927) (lf 1105927)) (node (lf 31339772698647) (lf 123156980039726) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 140754334580840) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260727) (lf 1153051257985663012) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5435924489) (lf 918841539252813888) (lf 5435924489) (lf 5435924489)) (node (lf 16980123837) (lf 131954281152576) (lf 16980123837) (lf 16980123837)) (node (lf 17114587351) (lf 8560262102494514708488) (lf 17114587351) (lf 17114587351)) (node (lf 3326211) (lf 1108013059601662032) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140077751713934) (lf 783713199668314140) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14430052551) (lf 1130531059214909452) (lf 14430052551) (lf 14430052551)) (node (lf 7986864231) (lf 7969885230639977381902) (lf 7986864231) (lf 7986864231)) (lf 3260741)) (node (node (lf 11068532857727317475340) (lf 7896107270340352737310) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886822541) (lf 1130533259983028262) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 8560181045397803286550) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3449251))) (node (node (node (lf 11208351879) (lf 1135014320024813612) (lf 11208351879) (lf 11208351879)) (node (lf 9076626847213796245654) (lf 8855301945472603127860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 1152998479547695112) (lf 15101272265) (lf 15101272265)) (node (lf 1144050110474928310) (lf 1107986671322398776) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1237015) (lf 1080973874818842696) (lf 1237015) (lf 1237015)) (node (lf 12953575599) (lf 9372081006510169096264) (lf 12953575599) (lf 12953575599)) (node (lf 17248821465) (lf 6051198665889813790732) (lf 17248821465) (lf 17248821465)) (node (lf 3424537) (lf 9076870070726705397868) (lf 3424537) (lf 3424537))) (node (node (lf 1466531) (lf 918829986595848220) (lf 1466531) (lf 1466531)) (node (lf 48933166964745) (lf 1130512368053829652) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 6789140490831622602772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457357)) (node (node (lf 11142328850567594852390) (lf 9297942734051098345516) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1071978770662473870) (lf 891820488761327684) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718443) (lf 7305658340891777351716) (lf 17114718443) (lf 17114718443)) (lf 1335363)))) (node (node (node (node (lf 1597575) (lf 548892) (lf 1597575) (lf 1597575)) (node (lf 131954281660588) (lf 8855401020266358947884) (lf 131954281660588) (lf 131954281660588)) (node (lf 16443482329) (lf 1130533262130511942) (lf 16443482329) (lf 16443482329)) (node (lf 16175177961) (lf 8707745998485074772004) (lf 16175177961) (lf 16175177961))) (node (node (lf 1155085) (lf 864790088998453300) (lf 1155085) (lf 1155085)) (node (lf 94905178124558540946620442) (lf 7379562420672666271798) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 7305658325498614562824) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 9076770969544670511172) (lf 2089087) (lf 2089087))) (node (node (lf 5972877333) (lf 1080981565829988419) (lf 5972877333) (lf 5972877333)) (node (lf 17248559289) (lf 137997836312584) (lf 17248559289) (lf 17248559289)) (node (lf 1990819) (lf 891789697402585100) (lf 1990819) (lf 1990819)) (lf 3211559)) (node (node (lf 11208532105) (lf 13422362652) (lf 11208532105) (lf 11208532105)) (node (lf 119310502109321) (lf 1130537656955863062) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 972858889278717972) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 1080953531370700830) (lf 4630683653) (lf 4630683653)) (node (lf 134702322573461) (lf 105564793733166) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 1130531064315183192) (lf 65426915254295) (lf 65426915254295)) (node (lf 1675403390463279156) (lf 1071946878650286116) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 3154239495) (lf 1080963977066709046) (lf 3154239495) (lf 3154239495)) (node (lf 4362575925) (lf 138550679928886) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 7969885227341442498568) (lf 1826911) (lf 1826911)) (node (lf 141304358904033) (lf 9003056051943247773766) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10478164980977407000588) (lf 1135039060579942512) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907840344261) (lf 1130531058946473992) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 6125057700878335901710) (lf 15638241445) (lf 15638241445)) (lf 3359035)) (node (node (lf 3020251147) (lf 6420241643651337650206) (lf 3020251147) (lf 3020251147)) (node (lf 59928820162629) (lf 1130533259848810532) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091597) (lf 8560027923010472411158) (lf 139104396091597) (lf 139104396091597)) (lf 3244399))) (node (node (node (lf 4764803079) (lf 900827139401121836) (lf 4764803079) (lf 4764803079)) (node (lf 65425170161703) (lf 138550143057966) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076770979996205891734) (lf 140754334613612) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13798700558169410289718) (lf 8707908129171172032550) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 149538950184968) (lf 1080969471201927232) (lf 149538950184968) (lf 149538950184968)) (node (lf 1564735) (lf 8855355999663247949896) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 8707908112678497615880) (lf 17114587295) (lf 17114587295)) (node (lf 3482023) (lf 1108015258624950352) (lf 3482023) (lf 3482023))) (node (node (lf 15033958558) (lf 10603446300) (lf 15033958558) (lf 15033958558)) (node (lf 14430036103) (lf 140754333827084) (lf 14430036103) (lf 14430036103)) (node (lf 7986798631) (lf 1062927584633421838) (lf 7986798631) (lf 7986798631)) (lf 3211591)) (node (node (lf 130303739125925) (lf 112160789856286) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 1130511270958104632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324271) (lf 1044917583902015510) (lf 69826438324271) (lf 69826438324271)) (lf 3391869))) (node (node (node (lf 13356032135) (lf 864786796906020910) (lf 13356032135) (lf 13356032135)) (node (lf 35737953558581) (lf 9371846808334429126708) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 6789068426640514777096) (lf 761931) (lf 761931)) (node (lf 1040507) (lf 1153052358839484472) (lf 1040507) (lf 1040507))) (node (node (lf 5838921751) (lf 1135017065582231619) (lf 5838921751) (lf 5838921751)) (node (lf 12819292319) (lf 131955086458956) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 1153003977374351372) (lf 942181) (lf 942181)) (lf 3473693)) (node (node (lf 10773348927598900822020) (lf 1135002771930857500) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120437257) (lf 1130534358286712852) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 7969732111551181389844) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3277139)) (node (node (lf 11745419407) (lf 98967589650476) (lf 11745419407) (lf 11745419407)) (node (lf 7583965261) (lf 972885282054144068) (lf 7583965261) (lf 7583965261)) (node (lf 17114718383) (lf 8707610890496253411364) (lf 17114718383) (lf 17114718383)) (lf 94568939094044)))) (node (node (node (node (lf 1335443) (lf 139651063988252) (lf 1335443) (lf 1335443)) (node (lf 12148170899) (lf 131952938975276) (lf 12148170899) (lf 12148170899)) (node (lf 16443449493) (lf 140750777180230) (lf 16443449493) (lf 16443449493)) (node (lf 1990771) (lf 1153029267752779812) (lf 1990771) (lf 1990771))) (node (node (lf 5167620109) (lf 918841538447507508) (lf 5167620109) (lf 5167620109)) (node (lf 1548443) (lf 109963377180726) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 7969822176946659196936) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902398014) (lf 9076861041537218084932) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3825377289) (lf 14362894422) (lf 3825377289) (lf 3825377289)) (node (lf 614467) (lf 1130484879457419272) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 972854491232206860) (lf 7315726437) (lf 7315726437)) (lf 3326247)) (node (node (lf 12416508041) (lf 13690830876) (lf 12416508041) (lf 12416508041)) (node (lf 972888033719779464) (lf 747687708499165220) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68727060930637) (lf 140747421122580) (lf 68727060930637) (lf 68727060930637)) (lf 3228003))) (node (node (node (lf 11074084997) (lf 10603749406) (lf 11074084997) (lf 11074084997)) (node (lf 134702322458773) (lf 7896125293534955274286) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038389123694614) (lf 1130538760896692312) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662517) (lf 8560262117887677497380) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745222795) (lf 13087719478) (lf 11745222795) (lf 11745222795)) (node (lf 4094074925) (lf 109964048269376) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 9076689871766028861448) (lf 8523604055) (lf 8523604055)) (node (lf 141304224686273) (lf 1153056757825585222) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10551816850382935736334) (lf 16912449603) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8412634141899923931268) (lf 1130537656016338952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 738668409583337486) (lf 16443547845) (lf 16443547845)) (lf 3375425)) (node (node (lf 11611234443) (lf 94568603549726) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 140754334023716) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590573) (lf 1153011674626949142) (lf 139104127590573) (lf 139104127590573)) (lf 3408241))) (node (node (node (lf 2617434119) (lf 963864884029186092) (lf 2617434119) (lf 2617434119)) (node (lf 135802102669463) (lf 7379517383576880857140) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 140754334679156) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310323415) (lf 9076680890955053170744) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14161207443) (lf 1135012670153392192) (lf 14161207443) (lf 14161207443)) (node (lf 8523358271) (lf 117661166649416) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 9076861008551869251592) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244303) (lf 9003056061838852423768) (lf 3244303) (lf 3244303))) (node (node (lf 1335331) (lf 918828887084204060) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 1130531059349127182) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 1153052356020912142) (lf 15638257863) (lf 15638257863)) (lf 3408201)) (node (node (lf 12684992653) (lf 131951999451166) (lf 12684992653) (lf 12684992653)) (node (lf 16040845511) (lf 1130522266074546232) (lf 16040845511) (lf 16040845511)) (node (lf 13503584176538450182190) (lf 1153040261929697302) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3539325))) (node (node (node (lf 598025) (lf 918841538044854318) (lf 598025) (lf 598025)) (node (lf 106115288719541) (lf 112162266251316) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 8559955857719852957704) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 8560181070686570725444) (lf 2056427) (lf 2056427))) (node (node (lf 100615985488007) (lf 1008918477656555596) (lf 100615985488007) (lf 100615985488007)) (node (lf 17114325151) (lf 123159664394326) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 7305649320498383061004) (lf 1925349) (lf 1925349)) (lf 3408159)) (node (node (lf 15369412773) (lf 1080962874132037660) (lf 15369412773) (lf 15369412773)) (node (lf 57730333810761) (lf 738675561106538518) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175145191) (lf 7969822183543728963604) (lf 16175145191) (lf 16175145191)) (lf 3490135)) (node (node (lf 131403384971407) (lf 9297978762848117375020) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 1130533261996294212) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 7305739405685070168100) (lf 62129856946257) (lf 62129856946257)) (lf 107214061027356))))))
set_option maxRecDepth 524288 in
private def p25528 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf341e5849aa0fb06ac700438b8a6a0e2a83dc4cd093541e6224810ca0ef1c5c3e9874d20cb047c832504ba0961c7a83ac4e708e141ce18d83309f270c942ae838f1f2540ce8198e00a0e31544353506f808602aa132c52b1c71098e1318265056541b639e87cc8f3b1f4c3ce84faa0d71d5c7eb50698c3638f2833c043011a07540545065a0a635d2831c16300aa3f6e2ab8fda87170e2c2c3506188620934086505f863641760168330a0b7113c6d95059838a0aca82bc1630aae09640c6505582c615640c65053883a0cc47085051805a00a46ba841d1c21413e352855902c60c747f4866b0a1e10c42fc834b03ce41363ad90310315412e39e875d1fad41260928e00a08f0c742aa843306954116201845aa08713bc2385013a0261c7a820c41d1ae940fe0ef81d5056540f68178470a07704846ba503981ee0d2a81bcf4b0ead40d603a9032a0331f4c80c5033823236ca818c78f0e3940be2778e3ca05b143c2fc502b83c240aa71ad0290af238d429181e11c2240ae1e780aca053147c2bc5027a04215e2812c57920471a9c810cfc30f4d407e18d852b066140760928e3088b31a9471e445788ae122c22c501b8806115280cc74d0661405e0218fe4a02b096412550138e7a1ebc2ba501186ba0e242bc85231c21403e1898152a01b155421c834aa017052c7fa42718ad201ac1ad426f84de0a8c1384feb80763faa7dbc1611f6d092e0b1824aa01304340058084a00f058c128818d1f9615ea14dc44706b5092e2a6805f0319091e125829b048d4016096867709760bac34f8f0702853d4e266834f08a1043e17e8f528217043c009810a8b9f0eac1f345cb81b203b227fc5cf09fe172a801c675094a02847d585a503a21f6c392c7c30e49024e1f683e50126031a800c54b0af13ffe3aa8fd69ffb06d40f94ffb8a8606027fcc58d0bf13fde04580a89feb03640844ff389fa13fc2fc4ff18a760f3c2e74fef8a763cf20bac1610062072c0ba4fed8116031a7f5c08b015919be33d86790d9119ae33585090cdd064e2b581928fcf096c3f387358f9e1cd27f4c5630d4a19a27f3c6690cce099c2294fe5811602aa7f1c133015518b6202862c9fc308cc0764fdf82da06fc0114fdd8d4a17e27edc25103193f6600a851a9faf1564353c31d069107ee0fd86a70bf13f5618e806306953f4e3878fd18f721f127e7c21d05653f3626383e69f971d1c3d34fc997d208a45bc4fc78bee031c1f34fc58a3619f4314849a872b0e542c347d785b60c12369c7d70da61e4c26f432f86360cba7e1c7d10ea93f060b081749f7f019c0424fb98cfa3ee27dec31b0a460dd41974fbb8826126a7dcc62709353ede1148525006a05da7dac52306f215e2058c6450d2102be26b82ff0d590026057800901613e9e7d384de9f6712c419a83d29f6319ec26786630d553ebe09682e301e6050a7c5c2db1f153eb6320863b0a353eae16385a50d093ea62708fa786121a4e3cb87990e8911de33d82f309921aec3558563059e12bc349858d1f390f262648fa687870f0c23b83c89e2312942cf8f109f4f19ec35d8fa585e61ab27d1c43d0dab1b543804fa1896a1a4a7cfc3b10cfe134c2f786ad054a165a7cec6790d221a4c31285390a353e6e27086a11f333c143c846ef8f9e1bba7cbc2fd0d5d3e5629281749f2711141ad4f918cae13dc2bc4f6d800600047b64f8f89620f527c6c21d04d53e260a38f89018d3e2e15e83089f1300640844f878fa21e9a7c2c30d133e3e0e05089649f03036408646af8cf61aba7bfc32302d201340114f7d8806126a7bdc4b109353de67bb85788f6b1f443da4f778e161ea27bac543009a0cfa7b9c78f0ea13dc60a381070032031a385c7d30e153dbe312866c8e27089414346d18da21c4a04ac13301293db629185791ed73cfc1984f69813e02844b14f67895a3d661d583d28dfb3d6437e46dd8dfa1b743c884e09ecb14f42e44f638bee3d6a7b0c16b03253d7e06e81069ebb03640834f5b87560faa7acc7e30f213d5e25884269eab1dfc2704f538cf6134c2fb86ac9ea305ac2b681929e9f12b41e947b38f921eca7a6c6790d253d2e3e9874c9e931bcc3c947238fb21c8a3bfcf0f0f251dee3cc877e8dab1b543bd4f478ea21e3c3884f45896a0f5a7a1c7310f9e1bd27a0c5791e7f1d343e987a89e7b16342e347e18fc2181279dc55d0b0d3ce629986490a12161a79bc6d90fb93cd62b186688fc31f843f187bc8f8303ac19e842e8daf1b5c3e04f21858a3c82799c2ab04013cc60b6816f05653cbe33c82d50b861a5278cc6751e313cb636b86e901a53cae3a086f38fb21bca794cf1b06093c9e193832909353c96071862f08513c8e2d081d09e4312a42d086849e3f08740de82d105653c7609584a902713c6e78787409e3312a43414f178e121d1e3e887148db71b6c3a3472b8f861caa394c7e30e513c5606c80229e27100c2144f118c0a1a143df8f0f8fb21f5a786c12d05ba0c240a28f0b8e7e3c263f186fc9e0f1fac382c7990e093c163f187e09e070c24780c7e10fc61cfa77fc2db0df30aec0958309013a1d1409d86d98db21be277ec12b013a04ec77dc0d31df31bcc3ec86e4861b027404f8a1286170c34144830a9def04ac25182bb0271139609684bd05ba050a271c4e508e6138a77ac27b05b20c2a779c3b107c9) (q (ReplayFast.packedGroup 6 0x1c543aa818d20c20d2a81dc54b1fc140960148069009e0db42a5831d0696411c2188e3b04ce0432810c54b204940461d583d49ed70104779c065010932462b190a8975f3f2c2bb47cd8b1a3bca3d7c5630b1a146a3d1c0370f463ed23d5cfdb0f073f2c2bc4467a04215da22cc3ab07c900a6648804f00520df470883851c621074648804f00520e1471883711c420d7422c8447207911668508c908053013c5d78df10a9a11643d78431005238c464890111aea3dac70887cd0f561ee43c1831302ba13642334f6b809e0c6c291802d1ed63ed25d7c19908b12eb618d852306611f3602790a50af11ebe0148e311922013c22c87cd175a38ec2a48baf207601d40cc8f811be209340b18055031a1c7c39e87af214d40ee5d7804f175a38ec2a480291c6232447108057208e1d6c3c787ad1fc33ed48408f91a14638425d7cc91005240ec7184bad8f9a11646488baf175a097c8088d7501b23e040858011000e01b40a48d3f1f223f84819d03f015140460148e31024232423e6c7cd1b653fc679583028f9b00a4718811b1921187e18e909688b300a47189049192109760f08ff080fb0c640ae40299922013c03e8029086211142238e3b1b66014c08c8e0104ba1f3471a425d84b238d2014cc91206600a402a8e34805340cc03e8c91009e187c6d984591c76152412e8d750052404280cc16303d6062a808c04f1c76152481e804f0712404470887a38f520c6c291901884bb01d40278f81049a09746f88163031a1c7c39e87af04ca15e222cc61f1b6640cc5d7908504be19ac22c80af062a1d46277815c8c3f013c82e8df10a9a187c71d90150e3e1cf43d784110af1187e82e8df1192201f40898d750ad2013c2a6903d0712384418d8523005a4104027854d02c6414c3a8878f0f461c740c5824b049a19ac33684590c3e38dc2e984faa0bb0664819505b8636148c82e5033809e380403e85712066416c2b681b0a0b701f403a90651c760c94648835b023e0e246ba8e11005a416a832cc9120ca015402980511be236cc69f81f70325419603e85691922013c08f81191aea36cc03a8e3301b20e240868e11049a099c18d8523005a37c40b1854d20ee0632826c16303193ffe0b1854d20f91046290841080fb388403e8df1209a1d6c3c787ad1ffd41368328c909fff4244027407d9c42066403e4e35833237c21a4c16320e207ac826407d9c0201f46f883491b66324402b804f0a96047c6ba90790022001c0368d3f1ffe3e447c38e34a0f3036402790790e3e1cf43d7826520010d266488057009e152c18e908f0e3e1cf41a4407d9922015c027854b063a01f4218834b0eb61e3c3d69091a1024004208ce390a46106c708407d9c0232445d78bad00fa36cc039811f1aea03647fa900b021a0bdc0a382611a7e3e44021903f015210642089090a1531a943334f91819234021a4c75d0691064e039816b04ce064a3e6c54d02c6063438f873d0f5e1f347c844f589ea15da853cfb50af23844852c5212147108c71c509f895613c284bc43506954246047849aa1031484800506d8a96408a834c58f0935416e02785490712384418d835d21221d443c787ad20214106027841d04ca38442bb9035863600b47b54f978bee3e5a027d0a3009d0a6e03a829a9f27104424d43e187c2126a719c32500ea113c1ad438b896210a2027ce012082013c035838b1c62048c84f803d1ae90e2e7199041009e01ac14d9096809f38046489041206a42046f88e01192238cc820855f064a013c1ae835b0862416c8528e3920da38ec7c98e3106f63844834838aa0db01542ab906ca14b4104027835d1c66157c29990690b0d3e6e25d8f9aa10338cc0d08c911c66410403b90811c0142361808152a0834234851804f1c420dbc8208e3087db0eac24d43e987d212341f647598f721d641a650a3835638ca3dbc7c90f6d42866ba81131b65427e027909d86ba021284dc5dd0e3e1cf43dd47c79fb6188438f86370e7a1f1a84cc147021141e60319078a12f3804027835d085e36ca84ac0410109410602783651c22410470047378fc61cdc14b5041823e41021ecc4b107b140ce6d9807d9c020464648404f9c6601f402781ab00d6324403a90328717157c1c5404f9c66013c03e509385a20922027c1ab009d422626384f0a03b1894333404f835a38047108c91009e4072828c4352111013e700804f206601cc6f89051063a047c6ba8fff0fa21d2c848c26520a5422618e85592112423e127905480fb01f4846cc91035a38ca825c06301b2412c086442f885e0212845c03d010941b67ed86210cae41b438f442f807a04546ba442b8856120c217508380c6420a844d031069541e682a8fdb049a41e471d508789261234228506b8e9a1f4c031906aa0ff00ec042407d80fa38ca83ec24f03190f361918047079901f683f907d00fa047c6ba8265883a107c1328e10a10b112412f810a846708e411982b2a107411c8188fda8297054c0ae84ab029613c27edc1631fb5416e128824f20b638ea840c119024a36cc14d8e3080fb01f47109081053641fa840cdb3023241f214dc55f064a0e3c14d506580ae3f5a03ec07d033a41946f8500d863a09648069055206340c43ad506580ae3ffc3e8874b20ca41fe718812520f9419618e906520f9412e126904b20a90f361e7833e8797) (ReplayFast.packedGroup 6 0x40427f3c06b1c213f8626b814e9faf0ebc04a4ba997522eac24d4fb19b6e0da46d84fa5849e09446de4f959f2a06847df8067001604341268fb11c2200ec0148fa51e3e3eac69b4fa59f4a34f27d8c0671f2a38447df8041005238dc82180291c5e0d7c70f4f979a7a0d7c69d4f959f7e00ec02080250016019c014810d049a3e5c7ca8d431a7a33ac69d8f190e961d1c700819b1a6d3e567cb802900ce3efc020803b001604341268f951f4a3c7c7d5c0cb033633e27d2c0cb19fd3e5e01480671f7e010401d800b021a3e54012835b1c423d442a28f971a8633ac6a28d3b0c023c647d0cf3f1ee13e5e1268f950196341467c8d0719fa016c82686011f963dc27cacf211f23032c7c84f119e2238941ba8e0e9f2334141ba8cfc9f130dfc1b98e149f0f3d2c8394f81849a3e027bac54d03153dc629185769ea315941ad4f2f9c0a0da46ff4f239a860da469e4f219a860dd469d4f1f9b6640c47004f1987723ef2788c36906be385277ec53b067d38f6245849307cd38ee1dc80330a463d047de4e319c62388c1b48e3e9c6f38dc711835f1c2538de1b983671c1d1f8e24087e29c6b131c2e74e339af20da46b94e3186fe0d9c7124e218ada0d6a708c55f06b51f8e24283e68fb3158c82747d18ad63f9a3e7c06d20111f2e2a690068f9319d478847c5858a3bf23e1c0430f891eae2a687aa869315441a447c180c641423dcc2c720051e960368f708f4301b47c4479f858e3c8a3ccc36d21011e5e031900c8f1f018c84741fb8c2607ea0b0c1611f291e3633a8faa816319e4058447788ee0f221cac53507291e2e25887c0827304ac09c413f825a04fa0a2c12d02891a1e33a868682e705840b9417982c205e20bbc16102ed04ee095813a826b04ac09a4137825604da196c31b06590cce18d8332828704b40a14141825a05020c3c163030d0d2e18e834a8317058c0c5418982c6062234ec6770d391a8e33b86a28d3f19dc34f469b8cee1a6a3a4c6751e411a0e33a8682869b0c741a646858cea1a12350c6770d411c1e3a487068df71d2437d46eb8e921baa3b4c7990ed11dc63cc87968e7b1e643b840058e7a0012370c73d0dc11d6e3c7875a8edf1f0c3b747638f861d8a374c7c30dd11d863e787608e631f3c39847678fb21d9a367c7d90d9d1db63ec876c8eeb1f8c3ba47338fc61cca3b2c7b90ec91e263dc87ca8e771f2439d44018fa2100239cc7d10e7113ee3d284fa8f0f1e8427d47858f3e13ea23fc78d08fd1dde3c4847e8eeb1e1423f47698f1611fa3b3c78708fd10063ba84008ecb1ddc20043a98ed20ea239dc76707511ce63b283a8852f1cec14b46cf8e720a5a002c6cf0009143e28785c69c03018c82a4271864a09c26f8c1691ff518b633e862c82eb14a40ba4db380c63f5a6bac6791f4134fe33d8fa481c304c407041c782da071a354c67b0d511aae33d86aa8d5b19ec356418182d206022cbc67f0b2d1a4633c86908d1f19e4347468d8cf21a321adc32506b5088e0b78222829f04bc0a746958cf21a52680c2c91e310cfe191833e8f47134c7cb47158ad238ca217c2f91f6102be33d80ae882301dc7a8434786463dd2132c4b51e5d063602e80631a6d013e2a5831d204e0d1a014c029009e38841328063033637c2043c40308a1013e014819b009e00a4043838d1c220e44718835d1be2153420887a31f6a35d43d380d90fa21c54027854d02c600a42088067069e10bc084818d028e016c69f4087810e38d470040879be20c94014841100ce3404138835b1c76159471b80871a7e021400590989a0310442238e31009e37c42a6802900ce0214020803d1c2235d436fc3790f45021e014841100ce016c0f58fdb0e321f2436f8085001600ec0848d01027a021a3c1c54d02c61e0c0c6442f80520e3470883911c620d741a7804f0a9a0934014841100ce043406c87a31ae910460148db3085e01a471e8e01022a35d48458e3d1c0236cc08e8e3100520d741c8841100c2388271ec029033e10be71a842e9c7317f42b94e35835200a2217cdb31be2017c71a835d1c0200a46f8805f085e099271ac4111c6236cc08e8e00975b00dc5d647c581da006405444119b661f1401482650eb238ec208804f1c6a1f4e2a4878320291f161328db31c0200a41c8842f80d610ba3acc391064a111413847558b1a1712198c13d02b5099601483311c6209946ba8123035238023a6c54b207a3e1c8004087810e02ea132c02904ca013c3a68db300ce38842a583311c620db406c903d0fa21e9c7f0474d809e38841988e3106da099408b874d1aea14842918f90866300a40d48330879b14ec1e6474d82c6152c18e90010f4e1f4438a875520720632238c2f51e3d0cc67108029009e3804198835d06c63844020841d1aea04547df8db28663013c208874c84cb09941ae80291be2013c71083631c22067c700854b06da38c420e8d75022a36cc20d8e39045a104418e8e3d09de11c421884491c76188431b87590f8909960148df10662067c6ba8e211c020994718811d1b660364812875b0f1e1eb481d804e84cb35d4132804f0e9b40847104331805237c40cf8e01024638c4208902f06611046208804e8663013c710854b063a00a480087a90f4e1f4c3e8874d0eaa0d2c2188471072e384401b83308e3f1cf438f50418d4a19aa81ec163063a))) (q (ReplayFast.packedGroup 6 0x37fc70187971b660d2478f8e0d1f86382412685630f4e1e647b78e0a81bf01647ff871d0eb636cc711408f835203a4040808306ba00a40478b591a6a34dc6a18d390a9a037c69e818d084233ac11e8d3b0a461eac78f824d021a042c00c80dd20461d3c279442181be34f41ae823d1a7641ac019423d835234e406f8d3d06ba0e5c6a085dd047a09763d3824b9f8636ca11ed0831a9213cc2fd86011a8a1f646a540df8a9a02041ae8391071a350469d86df1a660364086824d1eda36e2047c1a901d20d74014808f1b6e36ac6d6854d01be092c1ae8db11b663f0c3d38f1f1f4a093402d8db709e617ec3ec8dbe81bf36dc6d5854d00b606a45bf8b8101060d741c8838d1b6a36f46d785691b721b7c7da824d1ac21ea47a5824b00660f6c1ef8cf501b7036c11e849b01be18ac336423d8c5219b206fc0ed084212c412181df0011036e00c80db093612c4055408f835203a4040808306ba3244047823d09f22ed45d98e251bea381402e8db3069238cc78f875d1c8a0934128871f021a042c724818b0032037406f856304b913e627c8def1bda01743a5c54b0d4e148c81344f9805238cc27c8dff1bfa36cc2918f1f0eae3f0c1268f4b0f4e04347b8801901b2180c6b78e07006e07845cf44f980b613e4086824d209a1c743a3875b0f4e36cc70785230af113e602d80190262037406c84f9209a062c7ed824d03d61d2c0854b9f865e0ed4056474b8e9636cc7e187a70e9e3dc470e8e192082387a3a7c0290c061d3c335867b05fe40ca3a7ce4d03c202a23a5ce2d1c52410471744f98e2e1c747a5875b1b66383c5d68d72847b023c64881a901d20204041835d072e08f45da8bb31c4a37d47028e3f00ba420c6d983491c663c7c724875d1c8a09342b1871f021a042c0c5801901ba037c12ec1e70fc613542e7849b015a164c108903f05fe17e211ec1a90102020c1ae8029047a37fc6f5854b1b663c7c7e1824d0f4e043400c902b065a381a11ec39706ba08f46f78df300ba152c3538fc30f4e1e6427990291bf217ec6fb825d0d1237ea11ece3304790cb628f86030aed08f6040835d047a0934196810c847b016c3c1904d047a148438e87470eb61e9c6d984f31c5617ec12e86891c5d0cb602d808306ba006409880dd205608f4126825102160cb46d983491f861e9c27990290bf6393472587d91c9d0cb65d58cf8847b016c3c1904d0a3e1c74713875b1b65023e64881a901d20204041835d07220e340478deb1c0a37f402d8523029603640868187849a1e0a0a5ce050a9a4032047c325005213e45da8bb31bea38fc70a805b024635e406c8ff501da402c833810d02920874159824d1a0640fc188823d011e00240a58e4707d60ed4309852b065a085c3a581e7030d13e66778b9f174237cc6f681230a4635b406c8ff501da419c0868149044a0874159903f047a00246fc83b5065a1d3c7a58fd10f5218dc27c8fb499df016c2a68cef1c26148c6dc824d021a15e400c80d90f5233fc6bb8f4b006e3ef2677c05b024633bc67e8db899df33bc7c08d709a07008c0b7903299ff0ed41db80ad03c2390267ec24d021a042c00c813101ba03645b38cf9829240ca677c78319de148470d4cef8a9a1e0c826851d0a3e1d1c70b87a703c213cc2fd86011c32387c2c686890b8d32460d480e906ba00a46488d051b7633bc0658cff19f233f402e854b1b660d242918f1f1f86341c3d5824d0f4e34247b885fb0fb2342a677c35d01020e5c6818123019633fc67c904b19dd36ee0658cfa9a0b032c6824c91835203a4040835d00520e441c68c911c620364086824d019636ec7d54e319a0638c46f58e051ade153436f4d038196340a718c1231ada33bc6bc854d1c7536ee02d8d051b73148c3c14c91819633f20d0c3ab1f6503a60cd81a081c303a40704a9d8a4215e2019c0331e31273e3128c909397054455f41a1835a068238cc719139e03cc54e471981ee03d44e5457da09a40c41a543cd81ee0d2a0d0c3cd1a863e540d080291a6a34dc2be8d3d0352409469c457d80be01ac1388f511a92351430087cb035234e21e6c57d03423e541e681a9034200a438c803b010a00443db84d50b9e02aa3dbc153041e02a238cc0cb1f5633fc8128cfa8bbb093478f43cd805236c46db8dab1b66152c7e187a7019633d480090290a4636e41e68dae8afb06847ca8029035201ac7a8835b0a8a092c02c827120fe021402080cb1f56341467e8d091c6e33ea27ac4d505ee053a125cdb71b5636ec02d81eb0c02062c38c87470f6e1e9c27a85dc834300a4718824b1a6e01a471081a11e45092e7ca8e311a6a00a42be824b1fce3e5c20e8d33035e045469c424b9e46350c790806b04e23d442a6841b1a9235146a382590c021484809824a9e5f0104788c535067d38c60d681a91c6138ce2a685591c4938c60148e310afa3e547d88f11083a3cbc08a8e329f2308741214e31805201ac708907f010a01047c8457d805215f40d68e309c47047471141878e8e061a2bec57d20730104817c06b010940961278f1ea0430fac1d5901d811e02aa806cdfd1ade381436f8e02a013183c2c350078aba4072801c4271f13124c1e94dbd9b6e36b46d78dbd1b56148c02d87aa9c6f148c3d5457d9c6e01ac7088f891c260dd471f457b867e14fc21444f38afa13cc2bd4ffb8a76) (q (ReplayFast.packedGroup 6 0x37ae7438cc506ca3a921a4c34907cd378e15c8d38830315040c04dc18b6e0f426dec18f04dd36ee35b85eb05fa1ab26dccf010d3d36be2578dae9b6f06d43dc4db5859e3d326d9c2eb09861a826d8c5a315b502561d980949a8b038c6a24daf8d823d32284c509205936b625286849b5719dc33a8aee8e5b1c143964da98e5207ca69cc1b503a11e36252878c8fc31744350477b85be1a7a21ec77b08791efe3f0860508fa34e43df4d3b85aa34ea6bbc17b048135ce2ea86a09ae308741224d6f9e361a126b6c4290e7b124c1ea43bf8e7a0efa69dc4af1a75358678286a09a771af469d4d5d859212a42cc86849a9705ec1214d498806114a6a3c3550a35351631782449a87038c1234d418baa1f823e4c3f70f9134ee2dc8f4c8fc31f843504d398eda0f12695cf07028933f6073813899bf16944d7440f881e126a64bc6550d3d320e1e0876f0ded1dee3bd87ea8e7b1cf43ee47db8fb61dbc1e247b7885210943a8c04b1df90186374870280a7014c3a8806300c2320a3a8c053192e017c643405380a6015402b8dc08d4f0e4c7f34441807233fc7a3901e80f701b478a403380f606ac73a84410066337c76b80cf0f6e34aa03dc44100f634ec0198cdf1dd60dc43538e4d088200cc66f81a3032a39d472c8119023e378c6d4806d1a711a9e220803302e21a9c03781b1088201b46f1803319be046c77283130ea23bc2353c03319be3bac6a08ebb06e2152c02b85250056110403d86a71dae1d5c067870b1a5605840bb808b03fa072411280c70f8633f46d44d4188820f8c03d42978a9a01547ba904d04360b840f9872b052d34f626486aa9a770f8c75d4d3981b215640198cdf00aa11040a390991eba15f6218824d0af934de2a68fb49a671cdc39081d08e271c4c0bb44418066337c2208d5c9a1314bc5d64d07838e0aca682c595038d11060668ed680f700cc66f807b1a56033c76b43498886110424d407b86923bac0198cdf00f60e0c76b407b9a0a00cc03d8cde9a0b0d247758d091c9a14946998d051d763bbc2a3803319be3b5c30080cd0aee35743d487a700e21c2c3a3816102ee072411287c31b52047c67e8e751a0e3fb2648c0430b960894648907299fb00cc66f811319f934260228d089a6b07ac7ba4d338066337c012802b1c9a342676b803319be03346ae81db1fed341e0cc81e71eea3962682cd0506820fa2682ced70066337c02b8eef06923bac0a585251c9a068c3db8e748297151c0a543e187ba0f8267fc22b19fd0d261a48ed69a0714bc19743498066337c1a480cf1a5533fe296817699f70d94353426d843a09b21a4ceef0066337c0d5819d1cea396402a8119024a1edc6f18ee51aba0a6c75d8cfb06911ede045803319be046408f8de31b52051c02187b699fb051c6f14cfb8066337c1b58ed68ae715cc1974037806e08a40bb4cf980be093c8264ceb99d61ea267ac40320f533be258901099231d4c3688176872f019483f424b8ab64022019c03319dd01762a68f78806701740198da9035a06a40d28eeb1cea39342a68fb71eee324202eced706ba06b4775836906ea3aec81c8e9e806700cc75d806b04963b941c8908a806700cc6ae805d04963b940cd8e59072e422c0d48067035a069473a8de31dd639342928bb306c6107474f4bb3849e1e0a1cbc24b1dca0e5c74f839b1dd600cc6ae805d06ba1d2a125c03d006635741258de300ce03645d98ebb00ba02141ae81ad033606947758e591c9a14943a64ceb8e1605da5d9c0670336021472c81ad06ba0e345d98eea849706a408e8e74806706b4775824b1d3e00cc1ba8ed68067092c0198e9e849706b4775824b033639647b5835d071a3aec12e8c90849715346774033835a066c7758e59049615346958c910f523d2c0198ed6849700ec76b8ceb0336069472c8e4d0a9a092c74f837519e9092e032909d0a4a153403285770f4e092c75d838d010933d601c85250aee1ea47a5870b065e3f041da81c91fd533be0cd8e5899d71804777819b1cb20f8c75d83691b661d6c3d6854d1923069472685250af12ece74f85230a9a15e43d48f4b034a39345d6c03920e52e8e01180fb018d187e7d08032883310647c941d980c2187a046c1d90b2202325cfc4df0ece1e4a5bfc48b09260faa198c301066101660cd805896b3124424c83e68fb3141c2e247d389aa053a3ccc595011b02340e345739e7e15ca3aec46116011d3e1db8fbc8bbb12c427cc3ab07a1119e17c82b2884313640aa43df8fc6422211ecf010d41063602f8ffe81d31dd437840df8a461f4a02cc1ad00b1036e2558426811f0974279405981d20d740d4808f00b237d470290251c4a06a47028391023a38fa02cc08f035203a41ae80591a6e34e402f854d1ffe093c38e875b0f060d7429085231a8e34ec20d838d1a82187c69e4059811e06a4074802901b637ac02c854b01be37ba0a5c6a70c02119a02cc1a91bd6052c6f6852300b20d742bc87a71f8606343538dee831b06a46f580df8722037a0a5c39701bf04746f940db81be06340d48dfd0a462e945d1854d00b2020c1ae85790f061f4c3d487a7049a38347a587471f8600cc0c58db319f607ac6ff8e090722052c2b483db07be036a0c6c05906ba3ffc127871d0eb636cc08e818d072236e4707418d9b72384a06fc05903520d741c6839701be) (ReplayFast.packedGroup 6 0x3521d3c3a7078942be36c8ebaa14f17443564acda14e083c56650ad80ce0432351c26b0c961a8a855c00b0219324601c8c909e0f17548078f071b6542a632585d10d39429e180815c9f7b3ef43ef50a5897e35ca12dc0f304b5428e25283bb0d09428616c827b060d427678e8d01205f038c8174d6d896235b27e9cfd30c6d426615e8682a12f198c35750619fe204d26f1cde305721c8c8304bfd97fa114a715ce2b1bc542461a7839ea11f07442cc85a31aea2bd2842d03d1c8d42067938f9c83cb025c0f2507d813e3bea829c5e920a507b60c180b303d941e62db8d74a0ef0aec7234fab89623eaa7f3cfe70fd941c61a783e8a0d73c1c0a1505d89aa17b482e50678906124c1eb506582e2091a830c741061141760628f5a8bd717ac05750558cfe0704159500f8986403a829c4d30d593cb67968702817b030405e505184321cda827c2e70289412e7878684a09312a416490430271411e0bd81b09fc302e41738fe0a0873cdc68050418e4a1bda6d4c1b51b523e9281fc7290de140f67958308a01312c4804503b866a0f6281acf0b028902f605e8022a0670aac14e824290c72184431851aa06312c419a8fb1084936a66d486f09c9f0b1c2548e4f1f4940be31782488cb7198432d502d89620f425fec49307c91226244849917fa0f52815c0470749409e795830aa0470884159500f81720512806c50109fa19b27d0cfa104911c363d9870c9c4b0c9c712500b80320432314c6290a35402619a83d0a00b135c17f86ae9fff18dc7e887868cb7196c28d4ffb880a10927cdc5a51f353fd604b8f589fcf1b6c1834fe39a02038c317842a9fc313040a24fd98de6391a3dcc2bd0f1a1ee43ef82911f7b1b6c1844fbb85ee0aca7d8c49307a136b62cf8dac9f57025c8084fa5895237b27d1c74909523cdc6f64fa18556079211ac23503c93e6e05081d09f33178c2f3851a9f2f13341f54f95869e115a7c9c6771f3538fe1b18e3e82970da40a54b918c322e42719c54d1c651d2e1b1874a9ae70ba46b94f2387563c8a1f6c54707d93e1e2908e1e981f14b46074cfb80ae33ea67ec2c119f9352e1688d4a9f0301b484c4d3580aa34d2200c32108011d9619087648e770c7c39d43a9863e0ea239cc31f0e713de61628e0a9ed7130c7b54c9785ca325a7bac4c71eb53d762638f149d770b2475d4f2f895a4042681c0391a051a962b186a49c4313547ae4daf859e36ba1ccc3991e5d37c603b8e20809b01346f847af85e634fc3d786aa9edf127c1f984e09c17129c7054f6d894e3fc47054f6b85d61a7a6a2c2c909521bcc78781391a8a340264bc4bf192d391e2538e469ebb0bec062814e9eab15a4225835a9e8f12ec26f4f239ff60f4a790c6b91a7d1b36366810e9e3f12e425184de9e33040c27a4f15895a13c2780cfa302853bc626080f502853bbe26f8eeb9f321a7a772c4d705fe1aaa76bc5e9015d3aee254813a9d3f0fdc0694e7581e604fa72cc13b1c9f1bec3ef86849c9b11a42784e459c8a0faa725c5c31ae9392636e81449c8f027c09d4e459fda01c41f24e4185fe3f8271fc523206a40023bbc28f051a1dda71cc0551ee934267a58d0887db147c71c43938d4e13341c98f2f0962100c1f64e3789620eac67a4c0f845e05da0a5c0630295302e0d1824497ef00e47c34baf975e062a088c06d02212fbe5fb8c0f18160dcc5f74bf79c6e2fdc1b38bf29c6f0d841af8c22826314bc0984c51807214bc7e04c45802e3f6201bc52f006d30ae0738134982b408c54e4be38a460cba352c58d0d4a182c2fc4bcd9eaa1a125c8c68916c30c543634b5184b210dc5564b398cc609ca0fbc7fb013a213a037c06f185504c601c8d030ea61b447e0406f8932124403783e7167204c45a8804703ee0e3481741f780de07da59cc48909320f440378b6102622d447f1803b019a2ce2037cc4518a201bc5e68c1518a2019459c836b00da2e440979025201e2f8a628c499092204cc09780c703fa0f92622c13116a22ff4099812f00e2080c0634bfd8932122409980090152187e02383d083ef2ce40668b60826304c40678b388263032c5b084990912025c1ea84911c6e07f40fb8c51179a0f940988bfd188a154c30083750c3d31160d68c44826301ac0208131071a141419f4e3b8986051271bc133025e01940634e338a3e15da718c4a905921a12716cf0b060d38ae39287429c5304bc0a94e27825e0552712c32507c904c60988133064601040114181825e055a024c0490301388e38587a90ae9387e2a485789c3b141c2e6434d8e3a1d6c1a64e1b8bfa15d270ac1791c2a1c4270cc041007a109a70bc3bd06fa0cba37ec4bd0df938567b983329c2704cc09780c69c1f0b741834e0d836a19dc0e88d330e423c1439486a304aa07ba058c4b305a602c2705c0a3027516ae2d585b50a353826194832508a5381e29d85390849381633f85938b26126a701c4a319f9040607e8101004537fe25d86770256128c3b3423f880611ac2134181847e06026fec323064e0f4231ec63d0c86146a6fdc4a31bd937e67dd83d09bef128c6f68f4909bd37d62518ded1e921382375c6eb0f3537ce249848d08a91bf60a281d38dfa137a0e7c1d30516073a1f7cf051e120bac6d981450ba202cc1f74def880613341a7846b1ea6114c32580ef200937b6162809d0275)))) (q (q (ReplayFast.packedGroup 6 0x119e33d821d08cd4446155829d0491112e22583e08d731ae4886c4d902b9257604f895ca1fb0ae415e886c9e373c6c18550e9890a0f927dec2bd1f7a426237ec2e70df943362f484d300ca3894011500b8ee2138a7cfc011201507fe0ff8d38844f12cc2698f9f0d1a3d347d682990be61ab2051c0a30b46089a864c4b31f5a1a420ffc1ff0e413cf62538cfc846318bc118470185c61c02622c5311e7930ae15e8f0c8223150432440c79856311428d40198222006400980c68c533c9c314849a988b311400e80c68c5718ac1114f5f80e63d7a807c2e9201d06de268901a813706dc04d81d0a17311cc3f0509782063882847c1e1042d421615b8308a0970af434244098812126a820d10d20fd3f162b48fc48e6b0fc406b47018e021cd412d4f45836a0afc367425b843609e412d423181c608c27a1c2790461392e23d8684943b3cf42c68a1c9c1b0b547254e0b84fa409c67e4d7585aa0aca615c01b002a031a586c2ff0cf604bc7988f4d0b5e4322585c12f1c6d2ac67a18cfc8d5f134c28d865b0be61aba545c2c922212a2602180ec94f70b7c87e4a538032002c0554a4f859a16e435f8a4d89663d32520c2bb210928c613e8ff119f907be0f7815c945704bc33c84d5096a0eac24d8f2704ca170c20384131e8a029c05290dd2171287627e85f88fcf03dc3f341ef841e07ba398cf091e0a38ec6d980b30e6105c603c8171219926ae37981348e63174410041ef82ba08240f746f585f2425a351c55f0a3507be0f7815485071ac476b41ff9e0a35ca0f7c15d03fe0b3c0f7812f0cf20bc479886b5015e3b942b184d70bde12cc84042279a72410470541ef943a08544d581ff03de089c5588a3105ca294a113c227059e0a145448a8b1456298c2ea8283063229ea141c1b5013a0b1409581d11c1a1c9c23986d91bd9089e04e82c5044e28c410d82cf063209e407381350dea1cc4118862f1619089e18c822683df07fc04e828503de0a0c54582e914550a0e18c8291058a0b3c14182e9149a039c09a86f70e4a07442cc85a31aea2902141c2c518562c2a0f7c31905060274162812b059e0bc41428a4f15122a2c51585d50cee06d453d81d11a661c8439382191e0a1ca436c81ef1bda060c23986a294f716642d18d7514f530ae07381350dee1c948474a4f844e293a586c4b30d21089e04e82c5036a30ac37b872503a216642598db4839b089c0e649eb9f163c343a084732095049e09386f48f3f025c87441ff8f3e0572048c1ff01211e7e58689ab143a082410a89eb036a1e7a3f3c2e50caa1f9c64b469b8ba2192c34d45eb8d723b5a0fac6b90bd507c60fa829103e144667ab84931f65445e2548cfca22b0b641835113807a03b2888d0c31e6e36b2887c6f3027142ae29986488d0f12a416486871d7518e600d800d015518d631c84f70c69302e6058248815b443485580aca21b004400380aca217007400780a8a213130c1758142a20f0b4c322910589661a5271dc2eb1c75440e25883d7092610b2681c35d1a0544062f68f5a9efb168462b4285850a05727b1c4d7018a3d8a6a1c62f1a850a16104828480c3018409f479f93562c247be8fa520821e7a87fc46b08063d5e19a8f56a1fb3f9c35040958386025287dc3b119e943e626786ae9a5736cc17584c31a5543de29e85c6a0b319fc82c50f58be217d428d50f3880611ac2588335084943c628385c6a1bb03fc07d8022a04719f48114045808601141234f7d943a02744d54d0589623df2557cd090f5102460488d04850b2abc142815ca1ab0ae418446ef8e02049e37781269a8f0fac1f483b11a8d240647f89010045116e325845aa0cb0bdc13545e387560fac2f190d4a0a316648084fbb843a3eea57ac5d11a7d2abe55789aa959b12d45664aaf955e0572566c5b70d292abe0958aaf05a643748788a4f21e61ad456682c5013a06d483290510432087455887370cee11e45858ded0dee1c9469c85990b461a5425a8af4a1e702c455750f1955e43be35f80b0a1db41040e850eb8a7a3cf2557caaf135543a62cc8ceea1b30b7c1844aaf82ba2c34527821505964374566809d036a2abc10e9050a0cb0b143788721026a41940e65051858a090c122817101c64362557c1b5013a0b1409586751f4a1bc437b8725039a1e7c0b88aaf04860b8482850d9a1b204d2832c0e320c929460238ff693d729444f58fa31499439e7f680071fed439678d8d00a1bb191486e50e3876e340a870c3fb01ad437686e89aaa1bf13547ad50dd959a18bc8218b0ca1b715a43344acd959a2872558c2e105d22ac2853c2e71e121ca40a281f3096e429a821d0431f49436682081cc8d0f1bec34350d7813a41aa869c2f321a543561f585e70a3616ac29f83d0a1a71ae482950d18de20ba4784900ea19f135c7934f0189823c023dfc3f705d217543df50cd8ae206c2865cef901ad3f967f680071fc9432633c8ee5015e135c2b19080a18f1ad405845678ace17e2862c4d30d5a1aac2f7865a826f027c09b50c38592391a78ec2c91e3943062fb8200a17f0d8c65a50bd843a09a284ec2c9213942be04b90ae9cb30b242548e588d0f1f7c34350bb9e0a325a85cc0bd0fa542de30783e8a16b0d3c26683e497fb13345fe50b38aba19a2835cebb1df2034207cc4c105d6325c07c906a9e0f0b9c78350b187f6) (q (ReplayFast.packedGroup 6 0x2fac2ab82af055209ac192837d022215945f383cd1ee215be2fd85fd0e362f921e6c05506971e9c3a3818b1a6a079c3e74111834a2c9c016867f0cfa05a428d853d02fe2f9408887a91e961d3c5ee432d8cfa19ec22780538ad2199a013c1a50cfa0aa433d82af04d2069c0298b2717822f845c2854d004e2fac196856f17ae0d2c1e68bd90ad2046c338844517bd0d2e33e867b1ee217ec38d8f3506962f921e6c54d00aa1e9c3a38fc3079a38022b7d1930ac62f9c24781690646121c33f84970562150c7e28bd9034a2c9c0d38be10cae15bc5f446578a42052c5ee456f8236106c5ef432d86fa0dc45eb8bd90ad2464a013c1a500a62c9c5e08b85034e2f8415082af202a1d1c3d38027065a0e141be8bdf17ae10748af804c865b3e1c5f4804902262daa013c1a700a62f845e08b85202a1d1c3d3854d034a2c9c0ee802717ca0e0c19641118cfa19e41be8f8702222fa2013c1a700a62f845e08b85202a1d1c3d387171e9615340d28b2703ba076c5f28b4d004e15bc1b88bd90cae386c5f3456f8a3e2f045c290150e8e1e9c325854d232e15dc32b834b8bfa2f9a013c0270a3e385a029c1a700a60d2c3d6805306961c742b787890e3615241a590630e8e1e9c70d87968f130d2c2fd8789171213ca3c4c7a70e8e418c2b7471d80a60d2c3c4871d17a2184c5ea471d8e3a01543e58b89870604645c547898e3a1c6c3c4851f0f2f04645c947898a9215d43d387470f2e0e0c831878917a11e5e2b780550f551c7638e856e8f130df41b8865717891c762fd871b0a9201547ed87470f4e04645ca8b932052180c1be83710cae2e2238dc67f0cf21c7232bc56523262fd227bcc1117f230ec2b291928697069c0d28b37164a2c841a584f717062cf42b28b2b0f2e46741b68b3289ef40543a387a70e361e24128854d034a15d427b85230a42195c5948b3f086e106c5994b838cfe19e42fd85fd16761c760ee90f6869706948c98b2901be0dd45974053834e0abc1548269034a19f433d80530696436c5a1434b8ade1c742b4834a8e3b0154192867f0cfa19ec0b491930a36147438e87ad173219c42228b8297332ecc5cc4b838cfa123c33d84950cd211523d6c119171d1c7633e867b0e3a31345fd867106f6111461b471d8cfa19ec1c2837d18062fe4222867080a70abc1548269034a014c38e475b86e20df45f8471d8cfa19ec38e866916851c7608c867d0cf619a45cc4053834a014c592856f82322e0a029c1a500a6158c5a1834b82322e62029c1a500a6069c15782a904d219ec2b7871d049e2c845c7866b17120dc42a2848f092a10c4229834b0eae1d6c7a587ad153a2e5c20d905b170d1c762a281a7034a123c24a904d0e3a1d6c8cd843108a6467c5c481191655467e0d2834b233a0dc45c79191022a10745b9519d834a2cdc5908363022a2ca420e8b1ea33719ec3354e1b8a3e386a8cccc0906ca2d1a8cbcbc1170a2f643cb8beaa16719f433d90b2a32b46545fc8375184946561bc837f17e92d6e2b4844f0ce11f3e3d28b5a87230e4422387cea32719fc33e81690646150c28d519198262fec1b28b36a2e70b3c8b9518f8a7e3c4a8c6c54d0af1462e2ff85890396169a7c4c4b11f1210b25d7c54d175d0a2e184828b03e546262ea8f929c930ff405c8e489f530b7425e8fa8a30f0b1c2d08bcc9c9312f42508e488ddf03cc7d782790ddd3dee1d58f7a9c2b14bc70a5185807a3efa00cc1470031460e8c18ead1d060dcc75a5183a3063a641af8ec8a3070d041b3918282f300c411581789fab15647ea51839d1e0d847564db985be12fc6dc9138a3031bcc78e4fe79fce1dea8bfc4ab084945f62498485084945ee076842aa2f313146a44ad787f20fd456b4eeb89763baa8bbc2cf0d1d45d607982e303a545ce36086909e2712ac2348f129f430b440bd8fa0a0d3381c2e2867f20d11f9e10d87e6a2e30af42d08d6f21a916b630286d70f29089e1d584d7025e19e411380af1dca16f42d685f30c5145be16786bf20f145b62f984d307c945ae2de86410d29452e8a583e89c070ba47774137894e04da607c035181d02fe1608e02812b02fc04a474d80c61d321a4c4cd06910fbe26183ee974701b45d14f6d858a3db25e6c4a117993fc615d8ff0a28f12ec8a384dea2d3111c8a9516799560dd4667516588c228628b1c2c70d054586162813a9fe33fc409d515f8836091279bcf370f19457616e8ef0a09f02e4827515b944e430c4b35159891e455e24b83eaa2ab1334229515380ea0d6a8a8c011000e02a28a7c56d0a3545362328aeca2973e5c1ad512da25a10b28a4c493090a10a2775ceeb09c1451e6b08790a28b138c349830aa283123c24b83e48c5b136435c861906324502070c40701c10886110862ca2870df47424fbb825e3eea8a0d1070d9144fe19485150a1619a4228513d857604ea89dccc31baa044c6cb5139857a436289bc1191ba944d632a8acaa2670aec15c8964a2630b7c7de4eff944a296477f89b2a1d312048744eef89763bba897c4b507a144b61a38246843f087417c826881c3087c0704e1d89fa3872895c2dd061144a63238242a24f1284251849f134118b631f862ca24b11842328ade881f105c2075123958a28147bc898ea2431bcc7bc511f9d463b041b88cc2a23b0a8c88dc2990491074e25e81d30285) (ReplayFast.packedGroup 6 0x1a6e27484ed1e4d146619185190e361a6a28cc323064a0e7c25b84bd09761a8c3a5874d0a320c94010800f064e007486683e68e9b3824192913f020621323a5c3f507fa159c48246a3897612e425b8325064e249c1f285e907fa246234dc69b0952137c230891e8d371a6c351471f85921bcc78790a31d751a8e2b3890b07e60c9c85a89470bd224ca34dc3230d461f9434d471d87ea20ca34dc32706523d4c34d90b48e371e4c351c6f31e1e3f8c78e466f8cde1092343c5e907c919c619183290956180c337c4270caf18bc07190488c070c8c194917e8afb16642b7c0971cb1159e1938323065212c4212902d07a618bc2cc80970d0d150e192832307020dbc73d4541807640aa291c04122a20cd404244fb8a4a15da27bc2c70b42128434243cf895e45ca1e6c2c91e5238c2013c4ef004d0d2e1fa8af6865b407c79f8fb485630c6436342678c9e1e7212ec67f0cf607e42b341dd8eb62cac1b18b2883b7076c0ee8c1106be30920eec37306c230320edcbf117ea0d9c5fc41a38f5a2f820cac67f0cfa0c948a7417d883a061a00cc1950031044633e867b0ad6099c338404d8cfa19ec02640578cfa19ec86d4053965e0dfc599404d8ad211143334027862e19ba00cc1a3034e014c00c8111004e19fc33e867b02d2076c8c98bfb06360134192851b0a3a14f42a0817d188e312c02b844f0ccd015e5e58163055219e4157826b189a155c12890630c421c7c55b89fd0b3a13ea026c1a70032076c8c98bcb034a304c8c8804d00ad076e02b85690ac645020c3c125186d015e00c81a71796014c0888027092e123c15482af04d6313412880570416313c3098c29189228cc0f580cf16be2d3c0a38e4480af1c6c02b8c46811f047c5b940578cf219ec5598ab70b4227f4627820f0d8d014e00c81a5034e2cda026c55900c619f433d86670afa19a2024c67f0cfa0c9435140198222009c0d282a9055e01240268b251652153429180571656014c000805b163a0cb41358b4304a200642ba8b8307c62cf200cc1a50a4615343d487a71e961d1c0c481e70032111c599837920e5014e0d280571656153433e867b00a61e9c3a38fdb209a2d0c1268b5a80a7069402b8b2b00ea148c2a68d371666111c0298b430f5615d41ae8b831ea22cf2029c67d0cf6014a02bc5230a9a069403183630f562d0c02b8d371ee22a745998b83167e2d1c22489cf1679015e1b1806320d90136024804d00ae1d2c1b8854b00da023c279406d86e2015c836404d80920444013816900da2f0c02a804d20c61d1c3d3818707062fd20c3c54d0f96023e81485fb0e362ffa026cbf10cfa19ec601804d089e15a438a851d0ce20d740c3406d8a460df40368f4b0f5213cc8c685fb0e362f3c3018bc680db148c1be905e809b19fc24b82b1091e121c6018bf1064a3f12024c11100920134047825d004e077406c871d03b601b42908125187901b61b881250e9a03240368b5c84bb108c0ee41db84ba464c33c851f0a422d4c62a81db079e387212ec11100920134047871d06e209748c64277979204845b441dd824a047c5b8408f809201341b88057011e077420d8bd283bb464c2a28c14811f013402481110836464c2a2841d06e2023c08f8b78811f097454e404d809206940888027164a023c20d80632326069415082af167e148420e8b1f181608b40268211041e07743e38b4283bb19e433d864b0ac6112459e8b83151e29bc5488db91505023e0d2919316660db48418b430ac62cf45c1808e8093464c2a2854306460694088867f092e0ac424782a9090e19ec157816903ba2c9459581631f8a15941358b43167a09445c1827716660d2c024871b156a22e459d851f0b12386c3d4879d0c9a0d545554049834a08440248123163d0d2e5a1867b167e14843108ab3117a2ae42ba820b0f5228cc2eb879c84ef069415082af083a2c7c20d8b3f181608b4026821114c9077613b81dd182e1c6c30c8c2083bb09dc08883cd0a860c8c33f84970562123c24381691f8a07741a5871b0c322f54630805500fe1f2a1a5cbcf006630e402a83850f95077615082af083a106c605804d03ba0d2a13bc111079a150c191867f092e0ac4150848f0552121c15781690ade3f1413584f7083a106c605804d0422083c5468acf04ee2aca27bd193091e150c0b48323090e19fc24b82b11f8a147c2a2865709ee1c760928bc88caf049461f456f8a3e04441e691930a8a009c5e2805509ee30742b787a70e8e41341268657024a304232bc67b089219aa2b7d1930a8a147c27b8c1d0ac6386c60c44f7a026418a1e6d193065617ec38d83cd178a305c02a851f0bfa30642b18c1d0f560e1427b841d023e2dba1e6d1930a860c8c33f84970562123c24381691f8a15941e68c5b0bfa00ca1e6d1930aca0cac1e68c5317a2147c02a87ab070a13dc20e811f16ed0f362fe8125187210741a5c11f16e9044601381a505520abc5938bc102222f5c8c983cd17b20cb42af856504d62f845f3856f232615945f3855f17c2151402a834b2326157c5f0865707062f721e6c3cd034e2f821e6c11117ae464c0d28b27178201541b883cd20da195e7198be50e3618645f643cd8a8a17ec38d8be520da40a2088c11117b2069c5f081a51c7e2c9a088c67f0cfa05a4192811117c214dc35141119782009c0d28b27065a))) (q (q (ReplayFast.packedGroup 6 0x7843e54515902620ec49d82eb09463e4a0adc15b0a072ddc00b415b8a1614442fc8021002e07f44098325064e0c8c3f183e707a2131c2e1892b126e1a8c5a640218a1614442fc8325064e00842638b928043005c28585110bf22e242a1845d0ba224ac0ad802087e716b4271415b87fa0c9c1918b7709c61e447828db316f2211a010c32706462ddc5bc81f0802f150c00b802108de0fcc3cb815a87e723bc47483f70acd056e54e83f107f62412010c5030a1611bc2c3401792562d4c00b85110a0617143628ed91202250200bc5110a162e64263892b099a12dc24085f91712150c2e883f302b60c5c28585150cce24ac22e8021002e2d4c08484e30f223c246de88bf1f5e21021f9c45d07e614442818db5040a17221f9c50b0a2a199c499832509be1e447848f05105624ec489884d07e63ab2415d1471b6620aa426c93b11ce244c426892709ca0fcc21c8eda9733142c28885f9064e0c945c9c1fd07cd10b6193832306521064207842c83bb07748c8482b85be20aa5c5c6791715028e16280a2971712cc79341f183e225323e7c4e70f9d150e19283230a860e7c0d6839c8a87150c47a4b89864a0c9c26a80c507cd2e0e796814496f3170c8974b778a22140c193832322160f4c1ec84b50b8d20ce49984bb1f26138414482eb0f261fd47ec883296a70ff45a94b75823e359a5b4c2bd1f4d2d768ae8f0b1c1d2d6e25182bb1f512d4e1fa8904803b134c1928017064e00747e383e4969b0ff41fc88ee963f0ff44094ad787fa2b5a54ec32506462a746f58363156b0dc46544a9d864a0c8c73d874d1d492a4623080f503a52a3e3498306950744843c9487b825e21ea46ec8dd14df0c048864a6589ce2502423c8470fe9237626985e91e4223724e7cf49017d211e27388469267128c24f880a91933c248274899841e172243dc67b219d036e25a80da8b731afc2dc8db4900f0b2c403424585a60912216c4b30859215e7958138900f087413f82448d370af4850460f843a09fc17682688c073d2427141db83b611bc499451987ea1382007c4ab001d036e19383231b81003e06d800f098e1d4c30784f081b7131c06d909e83e3139c40f40db8ea6131c192832707ce144428580db0bf203140f883038d82054a0f8c753098e0c9419383e70a16144406d85f9018a174405985431282146440f8d2b0fe9060e25784c90d6613c206dc67b0d7638a434d400f864a0c8c1ce8543001e232440384c7095613c436089ce801f150c1928327098e0f9c40382bb01661d4c2e88301002e003c191808502a6051c710887b0306391c06d88e9095240b43018f5d0d1223e20c1c2db0de21bcc394874103e607c418181b5030609d413e8857208e226206dc13901c6036a4e7c51911f124ce47c84e7100d247e41d80b911112406499859f121522e6262845281b70c8c19480da8a87003c1ae8017010a150a44fd00b0fb9150e2a1889e914700e470a489f864a0c8c44f8cab196e0d7c661489f864a0c8c44f836b06ee39f244fc32506463a141b28ea28f9f0ff449b47cb895a37f23a9c4c71c49139e28c86d103b71d4c19283270652076c2b384ef09ce13ac1af8c1f1842126a0edc3250646076c5f787ca83b70c9419181da8f970c94191869b23051d4e192832706460ca43a9918309da13a40ed8bef09351d4e19184ef09ce13ac6048c051e4d1b4636887530a321f2c1fc892a8f97150c19283231cf60de40d68ea48ea714642a1832306ce0d841b681ad1d0d150e2a1832506461f3a368c51906ba142c281832511721b441bb835f06ea1f2c66088a319711b4645c86d112551d361be90be8da30c8c27187930de63c3c3a68f1d1d763404718802f012e14ac2cc83d906661d4c36881750052445c44f817b1f4a216a45cc51906ba142c2818325064622e473d8e8f0f2e32a41b888a31d0d22e628c835d064a0c8c48088b91cfe0e0c3cb8ca6923312c41e948b9864a0c8c48088b91d05240628c835d06460dac48087971965240628c836906d60d7419188b90f2e32b245cc51906ba142c28188a38c36161a3e7c7cf194e0d9c65447cf86e60d8465a454386f6150a3e5c35d0f2d1f1e79b8f788f5b1eac8614797802e003c042471b8f26138a367c16502ce1b3a338c2e71c910efe25483bf1c61159e27784e709d630c46198f268a3323d428c846f0ce1146628c88f50e361c7c2b3471b8a321c6c1128021002e003c191801d09621e5c48090c30df61f7c680862f22f51e5e28c871f11e91a1e165866f843a09fc6a2456786460ca433745198a321a1c485879709c611742b347978d0e242c19187930de63c3c75d8e31012e16641ec46878f2e1a1c3c9874d8de63c3c75d83bd1c611a1e28c84a909c6138422e84b7097a12e425d874d0f5a0c9419386868e9b1d3449347ad951624ca3d5c09f19051e5e28c879709520c9c191892b0f563aec37b86f30df61dbc3c987df09c238c423e8599078240b448547ab91ea0c9c04b809f1f66242a3cbc3231d1e2fd45f9869a8f13038c78e475b89de3a3a28cc8f50a321a8c38fc46f12551a8e28c845d09521d6c38f87930d451d6e28c84a90f121e4c3ad478986461bcc7878ebb1c62025c2cc83d912151d6e22e86a388d61a8c26f474b85be0c1a28cc51906461a042818021001e145433882850c9245ea38dc2851145) (ReplayFast.packedGroup 6 0x4002026c05d031a310c06f804d189e0a6c20e8b9d16fa06bc0898b46809b01740268c33070606a45a3413180d641fa026c18d1886037c0268c6100322efc20d841d18be2df47c38f77181d037e61981f1168e07e45ab81f1168e067c00c8bbf181214bc01c804d18c201740cc81ab17aa313c2ab80df076a03342b98b650c020f8c62e40df809a318402e819917aa155c0d58c4f033e30240c68c430cf204c41db8c5703c238748b480df173904c600c8bbf0a5e00e433c813115b615cc0e485fb0b4213fc62b41f9819e30ca0f8c1a900b9067e604819f189e0dd4619419f9812067c5a383771865067e0d7805c831b0634604804d18c201740cf8c4f03e20dec0d78b4683e3003c0268c61031a067c627855f0cfe19f40f888f10a3507c622e8487092a14cc212419f80322efc604854906f22abc7da418d809a06342b6855f189e067c0f88385168e01047df41f1809a06342b6855f03e2067e6308bd508ba123c15482af092a2e7422a827316a1063622e804d18c200645df848f092a06346278525033e387c3d3874703f22e7422a90151be22f520fcc04d031a067c0f8c1f1168e00645df8c61189e149470f87a90e1600ac0bb822502422df402585ca83e301d484a419f8d460636007805d0cfe19f429a851b11e206bc6198381168d01360268715173a06346278c4300ba06bc08d8b46831b0134621818d0e2a2e7402e81f1168e067c5ea805f00322efc2928783049a015a0f8c715173a013408d8c4280bb2fb402e8b4703e2313c0fc825118421c5438f425180322efc292802b06e21d2a0fccc6103e2313c368805d168e2fb400c8bbf04a21c14610871d02d6094c0ca8411188614e40fc820b070a315c62e85fd15c91c7600c81b08e0b1494015837120022a7c13c8cea84a705ac12881f1189e1b4402e8b4717da15b40ca91690a7e2e74604825306fa2a7a128c1f1189e1b445f68019177e01745a382a1055e317c121822b14ea299c1b8838504a606c46108c430e0a2e720f8cbed00ba2d1c0f88125188507c636881f1216631820f8c00f17da1c74368805d003219fc33e82a1055e07c41218a7514ce229c128825317aa2e742b091690a36308429a91988da31b443a98c210ada01745a38bed023204945ce916918851d4e3688753033a313a3a9c019177e149402e8b4706e22fb4015874ba002049408f87a918862df43858cff083e317a368c24d17da00645df805d168e00ac154867b055e2f5413582690e2a308470087170e1633fc0928c5f18861b442248177200e1494627471f82322e720f8c0190cfa0a8433c82af03e11c7600c8bbf0cfa19e4112822b2156317a0f8c1f121551b4600c8bbf045608a43688c5e8e0b15b48b446d1883e2df2351cc4f031b0dfc619405d80ba06b462786a3031a310c1bc90951811063635181ad189e066c5ea805d17da00645df82a9055e422c5be8fb70e121d1c0c68b9d1f7e002c0208c0906c630843ac844704d60432351c1ad189e066c5ea805d17da00645df806b00ce30845ce836306da1e3c6048c430e2e1c2c7db841d16f90176351805d035a313a02ec019177e14945f686d116fa01747db46fd8f524632369c4fd0ccd1b465f6803d21163efc0358b9d204a3082351c19b17a91a4e16e82bb094640f409d460384fa2d722d6c40308d210922b3c2f321f1150e27f853b07a5146628c85431a3e0edc689454387760ef474245199d8634a41dc8e928a2b0ff48a2451185be12ec2508b688a17128c7a386930a070aec3a544e785f21ab2216c4d704d9105e1748d4083b70bb40ed43e584fe3e32193c4bb1ae50c961fe832385d24622145c4bb0a3109b635a8d3e83b709fc13640db9f76043200bc2eb1de1003e192800f064e0f9426a801702a900863698684803b0da41c18ca6802f1d4c007c0170042007449580db03b6003a010c021003a242c1f888f512561c7c0074021803a24ac2b3800e803b00841458323003a174449988331f26105c174888f09ce1ffa20bc12f09aa2e2a145c3230976007400b85d1064a0c9c1fa85ed10fe0ba435087e90fd61fb439587050db6403c38e84d507ce02cc20b828b119d105e2e8832309760fd400e80170bda21fc17486a10fca1bcc4058dfb0426216a191c01711ba251a0f8c41f0481056e30180be804317b400b401d802e036c00e801711ba1744193832303e212ec01084a31f26138414487930de604ec04b89188043005c46e81f1097600742e883270646206c2508f9309c20a243c98f0f0d0a1664816401d864e0c8c816801701b616642dd801d002e23742e8881f10361fe425d84a1058e17b434287ff0faa0ba46b0401d802e18242dd80db09b21b4400b88dd129a21bc25d832506460fe447c839d08ba37da00bc017082e008425a887b00390086010892b02b61f3c010892b163e056a20bc02112562d4c0ad43f385ba43520adc5430ace056a194c2db0611056e00b85d10a8610b42fb832909a619ec532815b02a90ca649584d30cf6117419487ff02ba105c40d867107e61fd42cf812f1ef6202a20bc6b5125611741f9859922ee105c6da442d8042005c2fb84d31026139c49b867b0a86056c444892b1026128c22e883b123e1bf20adc12f0859008600b8543003a13ac43d40178ba2144428583230bf22e2400b802102b6140c28a892b1ece)) (q (ReplayFast.packedGroup 6 0x108c61e8cff0056061202ec019176200040138053011e05ac15082af032a14fc121814b14e9009e029808f02d6000c000802717be2fe402e819501be1ea40b18715171a04640c2c19b1665058e00c8bb10a4a387c61f40df80322ec401c85251e961c2c0bb80df0295017600c8bb10a4a017460840df8a7230e43a78c24804f014c04780030002037c013852502c62f5c5f8854b20021ea43d3870b1f863edc0ec812516da2e1c594803d02fb01cc04241638a4a19f4247867b092a058c68487a91c3e1f4460e41638a4a017602e9000804f006424b848f090e12545d38ba90a96006471f86df1646009c5b340df811e000406f8019174a066c0928b2281bf023c0b5819500a6000c000804d0336037c0b185fb04ba05f4600860117e905f628e8039088205f4628870b0f523ed470f8547167a316c08c8715172905f62fd851d0cf207240be853909fe31641da85471e822f8a0bec497090e19e41e8817d18a61804616417d8b4236c20b1c16b032a037c27987a91e96066c0b581950a3a2eb40928b2881bf14745eb803901be058c30c861317ca2f745f383b70a8e15ca0b1c03901be147433c8ae704ba2f9c2a3832d1ee215cc5f487a90a721c2c5f285a518a1037e2fd825d17ce151c2fe832d17ca14e45f440538006023c0cd8052811f000c2b88001003206c4001804d0032125c243867900f2023c30c8211030a05f4059839707aa037c5a48029176e0eec56d8a0721ae264206fc04d011e1864108817d0002000c0c2806521160e5c30981870a9a17ec29284fb0f521c2c24384970c320f5400c82af0542090406f802502ee058c02b40df890e125406f8426830f00645d08bcf17a22f1c1f687a91e961c2c871817517862d2c2918fea82fb01340be808e830b46540208ef302fb123c309915682c719f42438679092a192429f842682c304745c0408f811e01320a5cbdf045630f2067cc1b04562f62001c003009a186c047c6790cf60ac202bc01900ae2e945dd822d16cd015e7e4822b045e2daa02ac019177a08a45bd402780d2422a001c0190002000c0d88b3703462cdc0138df1088e061c5f0402797c22cdc0138be102fa023c5f04027966e00645da8bfb03ba14bc08f8b73004e32445a74027819e30a2001c0010006066c00c8bb517c22f2c7df800b007a01045b98bfb006e1c243a38fc3004e42b402a8c4d1fb6018c02d812318262d7c1c88c3680ab10c438a8449182630dc1b08fd4804f2f2c15482af049a09ac70087151825000e00c8bb500022f8415082a9055e2e3c0018225048609042118bfb033614bc01c82691796017c0bb87090e8e3f6c3c78c4d00ae304a001cb8f00322ed40008be1000608ac1148c4b16e6108c01e8bfb03362f2c042806b1826107c61b83610f81000e000804d03362e3c5f082a90cf219ec15782691796093c5358a69023a30dc18c84ef14ba14445314001809a006433d819f0002149428f81e117222eda000c001009a06640f8818d033e009c0a5824d0032015400187a90f4e1c2c7e1831702c605845de4163803219ec02b866b08623f545d5816180561c4a001c54d0cf219ec001857680ab067c026819903e20634000814b0dfa061402a819f009a06640f8818d0002052c2a681630e1605843ce4185831a23ca02ac18d00aa009a0b0c04d033207c40c6819f0002009c0a5825504ae09d433986790cf60584577831515820af4182873f0e823c3c0c28a0d0406084451e8ae90376174c58c8736830b06e42ce8e4b0e6d05862a680190ce615e43d387471c72175c0dd8c2f17722c64015817702c2033415f829682972f1c0c28bd080ab19ec3278aec804f00040cf818d009a06640f880190cf219ec0138bb917a20c542a68055209a1d1c36387a70bf613ea013c001033e063402680190cf219ec2a3802700aa41340a5874700521e9c18a86011c661b1c30c8bb6804f067c2a38001031a066402680190cfe125c243867917422f1c292802b0c0213ec3d4870b02ee058411281c9004e2d2c0ba8251179d009e0cc804d004e00020c2c019174200ac2a3860109f61ea43858161039214940bb8225019e2d2c013c0270f8609da0a5c547209a1d1c3d386790cf613ec001c5fb16c1000600781a9033e0634026819903e209d400c8673165e2c9459e8b23162e0c540b1854d0c02149427d814b0f521e9c5958f4b0e161d1c3da81f9163a01c41298097011609cc001800100be05dc0b08b21057e072438a8b43030a06240f4826703ce3fb410b81030c320d6c59d850d21c62e8c0238b2884cf19cc33d8aa1152e1a642eb83050f3a1cfc3118736830b0afc0018163030a095c10d841104ce176a208c58b0b1234ca139c0191646153427d87a90e16094c03887a70e8e14945d7904d03ce093402b8fed168640540a38b2084a70064591867f092e121c33c8b1b006205d40b08b3b0392094630c85430b8d07e60f5805b175d067e0d5819f009a0c5433c867b0d8e06ac614804d019a2d7c30c821103f2033c5a741f9892e121c7fb861f0011063602681ab004e06320f8c6790cf60c5430986c683c300642928521177506360c68c29186e0e040cfc1a9166d06360d4805380a60e0c1c28c2481bf121c24a857a80bb2fdc3d4404d809a313c0d5805c80db10cc027404d809a30840f88b4706e200645df852500da) (ReplayFast.packedGroup 6 0x230200ac275098a0aec18387410de6100c22a80ef002a040c42183a708e6111c09c81078c5e15aa00ac4c504ea100c22a84ab05760c1c39f8f0502da005400f8107025e0e4448681870af219ec2a182ff093608cc11d91488af312ac18086c70aed061e2928949028e061c34e41e58b320792124c93d02122054282800d003e145c2888275057605bc0b485ff0cc608e42a18579060e162c3a0862f0de61e2412445ff84ea250c2e9c5d3047308e42f1c23b1e2516ae0848505001a007c28b85118c9203b478944478576162c49e426989520aec184824f1f79087e43e80b9105d057e168861e821320540af893d0212087c2a184a90bc621a41688e0b114d087e2a1827d114e0b4443485ab1f4624ba084c015003e042410f86b70b3a111c13a827b04d222ea223c21f057605bc0b485110bfe208c16d858b088e0c1a2ffc2bb02de05a416e8e0f0b16111e3a0862f0de63c74071911b20a5087e00f801502120c0410f851104ea09a4223451189520aec41e82dd16ba28c4450421f8a223c7407185ff0c5e34043ef86db0616007c00a810902d609d410f869b1175144600f801502120c040b586fb0fbe38c48138275043e187c16885108bff05a4123863d04ea17fc16e88371042193e78d87488bff12a415d83070e823c3c2ff8b5d106e45c4410463d82de05a484946398a86054a211c2810845188e25491312272093e3178741049e091a30fc16f02d2090c32b82408bff21743a489148bfb178c439450385be0aec25485028ba70b7c15d816f02d212a42c5902f04a1140e2c58d4304a1057e40a82bb0a1a057c28b86670ba6250c16f87ef127a246c25f85fd044e140c1e6858b0e7e149c78286a10ef61624328864d1ffd17f60b5827509e609ba2f1c4a903b9174e40a89430bb6140c39f8f050ba5176e13d88ba8ba7246c64b88ba8a4b132429245ab8d6e3b5a2cec4c91b75149635b8f148a23149413d85108b2f12f47d7458ba1ca0c1a2a1c12f0a8515ee17b816b02de040c59c457985ba0b644124577898a39322b9cf1d0ad7038c789455793561bb22a6c09d026915160008e368a8719ec17f8f308a470ae404e81d8888f111c291452590aa09ec4294523912609f4457451f88de422228dc6a10bfe1382288c8c10b4222da27dc2f1059e3cc2279c16b002a007c0b7810920ca043224ac74103231bcc7878190891b04f40a9448780023dea240c2dd05be212223bc00d003602a4706863888cf210c17d888a88930b04518444784f209ec44a42698a1a05ac28b816f04d209bc17c86668883214407387f6854b205404e8868853b16a415286ad090212347a6829d0b2d0a9614c82a51e9a12142cb44278cbe08b2211c18f1f19107e050809f12cd104625089ae87db004400380aa876f13341a785ce874f38b40a1439789560cd47a7846f0926109a1c8c4a7013e3fc2196c3f909c50c5624f83f51f510c162d2827285631bac06a42af88c2137a154c04d0d550a8632f865900550a5e2308f1e84ef12f48274273857a35bc1844267896a45ac33c812f09aa3dec20283ab07d6173c13381bb08261a52133c3ab07d6173c0dd902c84bb0d3c8aa425785be421212ac4c90d760bcc35542538b320e9a128c2bb10ae140a127c0e3230108b626786a8844f0b7c0fcc2b7095228c20f8c6f31e1e3c74792868283d31acc169869083c7132425786ab009a1ab20f0c5f30bde00aa0ebc1d703c60aca045ce3d1ea5003e0458043001d07768138dec809b158c7a6858d00990766073827d204e04d20ddc58d0aca00aa0d1c0d11df204ea0cfc4c30311065637887d503233aec7188097031b1664797418985d63c247828e3b0d4202cc0c3c5d11ee9021e2628086830b134c1d885ef07d501ee33684670ccd003e007807a82fb003c1134163801e43220b0c00f21b9052e00786ae8223003c87a4101801e178a06fc00f1a8d033e0078f98817b003c862408f801e02f203ec00f0cb501de00787ae80db003c080405d801e16aa02bc00f0c7901560078fde80a7003c7d6404f801e11da026c00f1f3900ae007851a8047003c0114021894212ec010402780863fda000c001009a000e277807c8003009c000808f02d6000c0ca853f00a6006415782a1048600ac53a8057009612546f8848f0b961152015c001004e023c0b58003032a14fc00c82af0542090c015805314ea1c540b581950a7e01dc02b804b009e01545cb822b1709015608e811b010a2c9a027c01902c22e92001c08f0056015424a84970032123c2438ba900ba014c001864b08a22b7a001c00f011e00ac02a8495092e0064247848717520174001805302d619fc33e8bbd0ad6146c28e804e80bb00642188433086a2ef40888b8080ab003c0008003011e009c029816b003219fc33e82a1091e19ec15784950a4a017429f84230a3609042a2856b0af211443d4870b00aa29dc5398177032200d452f865516f5015600780030a4a000404780530cfa19fc0b5802700ba14fc28d84230ad600ac02a806d17b208a45b7405580aa2faa02ec019055e0a84000824300061494047802b004e014c02e80cf00ae152c800804b0f4e3f0c0ec80df0b962e1206fc22b024a2e5c0be8b3e80bb006415782a10002090c0298a748057009c029808f0006000400c8bb117be149402e8c1120021ea43858fb716e2))))) (q (q (q (ReplayFast.packedGroup 6 0x3406f40cf801a033a05ec00d0179023e006808e80fb003403e4159801a0aa203bc00d00ed01b6006806c80bb003402e4057801a015a029c00d00a5013e006804e805700340154023801a008a02fc05f20ad031e35c8ed681570a9c24886ac802b1294139400d802a082c0064015801a02ac00a84d902b224d406381810406237c0f390fd03f6210c233816b129203140fb416b82d605b425d82df06121cfc0628f050fc208020fdc86d21fa0ff425e8f0d062a0fcc059890d0e7e1d147848f050ee2139427181f7129207ec7b58437124107de0b5816d05fa43020acc01502b207dc2478159001a082446a448f801a080c104885511c608e625d852283ef005426c800d015607dc2a183110d9907de0ac81f7002a0034101820910aa209c10fc4bd0a4507de00688d502df0c64087415994de00560f7800d040602ac06380151002215446a8fa311bd031e104800d801a083c0ae80ab002a236200fcfab1d75006e255846f09e100360ac8311061e0c64055800d0036007c0638f31015207dc5aa40c7909e222c2898505042a171c7be8884803f007c28b85050a261434063815906320c3c1888239015602e442188211b6e087c294816f1e62123c7ad82150bf114a6410800d003602a43f8809d16a908e65b18b651e61056610b801f0156145c28285130a1a031c006801b02b202a400a882711be215443b880101723e9404e8ced0de21adc784900f11c5007e006801b0a8a14a400f823910aa21dc4698db71196200405484ad20a2393a11cc12f001a006c18c830f0622054479880a9101e08e4430401f8a8a007c294c12f0156003400d88df10da0c6418783111e6202a440c8239813a2d5a00fc01f025e08e4188816f103a1fdc25d8523042a204211cc01f0a8a200200fc4d9001a006c054852909b204bc006801b0152007c0ae8313061e0c4430f8f3101da2d5c11c8b7c8a8b02ac180801502b914a60558319042e1864677852901560c6410b86b90d9114a6289850d0a0a145c496888310c636dc47f452387fa461a22dc0ef08b5057e17e815e8a3f12841394455880611a422a41dd85f60772288c4fd067d140e2028f7a89f7132c0a944f3877614a40ba870d2315042608480be893335fc0898c9e83af00640eb4481856e180a23bc3750e99111e13c87e682f314b40bc4441895615da1f2c4ab0a3d0a76358829c87a71824622408788d2021a176c2ed07c90e9e25585ac8723010c2e542f7896a45aa154c67921010a9617b8a2a815b3e7c05640df899a037a150c2db1bc5052e17c814a84db0b1c7cd425b85c6096a135c2d5161902f617c80bc84d3133c15086aa849f133c124c2cf05e608a211dc403046711ac12e42298d6a0aa413641fb9bde15120f2ca8f09bd078e35981e282df05b40b7867b05e60aca0eec6791ae906de15d82dd097a2d6c18480cb206905a625d8416815702ac0ae80ab036e0552064c46d1f29022e1a7808a8157032446c80ab02da19e4167816f08ee0c3c159849909220f3c0b484af09e2077420d83d282d3085446c80c9819202ac23b84af03ca05a42db83d908361a320b4c0c9015634ec0b4830b0e821bcc05881fb10122164291889a83f741dc40a41e58602054c26580ab095e13c20b4c5db019234ec055830108ee19e40b6815302d20b4c7dd415f89921ab20a6c3f720fa41da064c30102a602ac23b84af0cf204bc26581e504ea0c2c3a086f301920ad40a688151c8e241a0a6cf5d07563d9c206849a8193144c286854302da19e4097816f05660bec2fc814d03ca02ac23b8301095e06a40af8d311abe032467241e5825e02ac18084af0cf2144c286816d02de07942a182b305f60bdc2fc85db02be39da0f2c12f08ee0c0433c850d001a007c28b82d505a603b40b48d831a1e110410b809d0142202471b8f631c42199c2794169803e00340768169054a342c6798229114d05262e18f2e81571b040a9812f09de13a435986bd0cf202ac11d81491e620b4c119414982a6144c286851705ae0bec17b814d029217e433483eb1be6205404f8a4111c6079445791351a5d02ae09786790a261434006816d02de006c05480ab05aa0acc0fd814d1ee908ee3608153120e04bc35986bd0cf2144c286816d02de3cbc34582b305f605342fc8f74847302742204233902a2364453809f057607620f2c8d510ee175447141dd8a26141444c8dae836f04bc33c84fa82bf0a6416b82fb1e9a085c0af85c305760c243a086f320ee241a0c3c0b91e59057e3fd88110baa2072084c6f30f260a5a00ac10908d2042440a8015127a057c2d5816b02de05a40c385030c3e06dc14c826b0cc617f20dbc1690a0606dc42988c50f8e193c4588525116d06de15d82d9222a093c2c541878bb605ac0b781690c3e0a6485e826b0cc608ec134415f82121414006801f0a2e144449e801502be205200ac1090a0a003400f85170a22423440a810904ea0054097864b02da06dc0c3867b05fe150c11985e2836f09d42e9893c830f05b40b489490952077443982d1036e08ec1e681e51fe100560848505001a007c28b8511102a042400a818704921314180840308aa08ec11c863884770b6416f8481020623120c3c27505760c1c2c587410c5e1bcc2b940158492042440a8505001a007c28b8187002a14420c3c2dd05be0b6442189490af6) (q (ReplayFast.packedGroup 6 0xb9c087888c80c31aec1e48145004e057c475880d095201fc86985f7122e22041fd80b900c2114c3e2906b116a23f442f8097017a1704797415f84aa192c35d84c10cea04b4190831d063e03d421f87790f021d9c38384a902bd0f060948145004e23cc48e84fb0a26054441f43bf8d8238320a2c46902890d5e1ab8084847f02e474f406185c203cc05c8060828b0514094c12911b505160a283c7088105160a283bf102e08fc253831b06420c7c04f83c10ee61dbc37d8e470eee054441f84c3127e013c4a24145877e131401383f708aa129c1f888ed0d86434c2788151095e0fc441688f711f636ac26182eb0592051222ac3f11009114e18d831f0f590c4e18981b0877f0efc7ae890881d33c7425480e8878f1b0c49843bf8d76251448486770d761b04190831f02a2205c49f83bf025615e21dfc529107d041e78786f31e3a041c680439d8d7a02c2181c4c508a909460cf81948313248c23188f68253139448483bf0312117401388f304a224fc69d86bd20f221ac15a82d3102e0274454827d01ce01fc2ab812884a30c0c48e8251077e114c40b839d078d114e2778188860711a40c44251831211a40c4845d123a0c0c41f4189877e13940c484cb1212149478a8817128a1af449f839d0952094448e4189907e0efc27289090a4a25142618f5d0d7a062428f893e877f0c040a984e5121224c42bb8453077e0fec28b4579832a12a43ba4517804e01fc27d831b063a145a229c027075612b409784c70002126c22e8027081a23cc7b383fb012e114a2bbc02700022c2a2b7c3ab095a04bc2638e21018a3dd42e785f522a611342b5c0010935150e7a885ce80c3018406a451799863a8c81c8e848a0b0cfc1d344fb88c62472224c2db08910e1e18d831d00fe0e1a229c07f08a5139601388f307e215ac40b445386360c7406b83870ec21b9a1dfc02711e50c0e26085050daa457211fc31b063e0efa013c027102d060e19c823e804f060c180846f060612ac229893f004e1af4484893107ee15aa229c4fb09e1009e23784ab03060c0419a8153099613c47ac802709f10c0e2378302872f1d047c54303860620fc1cb8816878f3b5c4a243978306132c1cb84ab09e20c5448484530f7241dc37987411f160f1c35b8891040e21d21e3c8870406219218ac335062a18bc818917d0b3215bc7d9439d895204ac33a8321063e12fc3ba851e872f0e5c0c18817097e19d4190831f025612a43ba86f120ee3c7475d890901c6025c88c4397923a0e5c2548816872f060c40b825185be1be4113825104ea21ac454817b0c45094616f82bd04a2041c2c54183873a13241e3880308de060c47084a9059212ac27886b711ae114c4668397066a1bec18a87df0c5e1a142cc9030878f0c0c2b983c90d761324181831b063e1394254815108de13c42568831013e430c37b876f078e167c2f4883889cb013c1818516873b13941ce451782a22112272c151060620fa1cbc2c909523aec09c809701c60e5a1cec8e50a8623841ce86c707c9114e18d831f07ee0efa1cec39d11a212fc401867506420c7c0958516873b0c0c41484cb08da0d3c22984e5028e0f9c85b83b3073a0e8c020806c88a7132c27884830fc6051c22945438aee23942bc83e51006235c1818829025e19e42a186f10dee3c143b7857b08e6129c6b988cd10f20eac06290090d16078a2bdc12b0cee0c6c190831f0eea12fc4688e37119a0fdc04f83c08a870c0c414846f0a8623341d5833520123ecc013c6890d16170c215802703c5150e09586770a8604dc79e84bf01c6225c46886451e2515e6181882909961af400d45778d820f922b9c1510fe515ae18d831f20ee129c3d54545866a402402985bd1ff606ea18bc64522910c0e18b84af08de04f418190888a870c6c190831f094e027c3ba86f10ed641dc1e083f711ad050e0968321063e11fc3838142862f0c5c1f2448da10e42d218bc93f091a0c5c294c4c312890c5e24683168a3f1cfc89c4317862e205a1cbc39711990c5e33a846f025a0c8418f84a905921dd43b386f10e7e1f5437f8f1d19fa1a0c7d780e30c5e0c5c28f80f5022a383c78988d08a3f44240a182dd11c90c5e0718317221222b440388c6862f045c0898115062e0c6c18e8e651cba0e3464f448d8d76123228dc5992011057e82787fd0bee057a0a2c12d06420c7c23f87070df60514065813a8a2f12a423f87750df6065486188cc877f167c1df4513898214143c08707002d143617c81808a0b0c8418e80f5087513962688d488923157c1f44187813e061c8274245843a0912247c2691e923cf2145c4a50515122e18f83210ecd119e15b80e720c10fce245808f07d638f472085f322a50c5625890491a02038c3ee90af20050bf613c827b14e10aa60388e10854f12bc34a42a5896607da151c1111eb509a624f828a801b0bcc16784b50019099e250912509bd093e1518f3284931d143b8873f1e0a0b7c25d84a10a36147a00ac59f002908a6263845884030ff46fa4177845e3f4c0bb400d801a08a20fdc00d049107de006824e83cf0034134400f801a003a0f1c00d04cd06ee00681ba83c300340f0404d801a01320c0c00d03c505f6006817c80930034024416d801a18a20b1c00d02c505860068160829700340a5416b801a0a92088c00d02210406006810081bf) (ReplayFast.packedGroup 6 0x7ec50c428d803e2c140aa905d040e08b44d342499f4a430c507422d94321f1c579401f960a007c869822d134e0a3c5808a8b150a2bcc124815a845b434c4d3828f045a2c045458af30492138c3c9828d1e1e3572147c3fd07ea0fe4578815915b90a363c986f31e1e3aec78e8d01012e038c133c62f1f4108b650c8fa3160101ee811807a803f2c1400f8b07094212ec11683fd07ea1d744d28af109be065c3c9422d89422c041918a48803f007c583415989620cd47ac80998afa13e200fc4bb01320fd41fc822d134e2bcc25085bb003e1bcc3c984df02b2099a124c45d062a4492116c9a715e612ec11690431c9e37dc317859908ba40c4892422d8592459450483ab0a36008204cc22d1492072425084bb09c21e4c78786f30f223c142fd867505d23e4c34f85d7134e04ac8618ebb1e3a3404718809901ca149c31085a70f621ce42008774845b128425d84e10f263c3c37989a71bea430c75d8e310f3e283a0fdc1fb097626a47d18b0283f7148c58041f785aa06020f3c7011f5d043632282d30f16023c0f140dd85be3c0c6b9407384c20374039810c832f1bcc7878ebb0f3e38c20acc45d0629050e7a891511e4504a635d810e81d3092489c40ab95063dba026c2bb2141009e14681970252205c055893f004e1174026846108ca249447d840301d2244487986571ead03a60558159127d0136026883f025e009c22e8817015624fc16486750252128c0958321063e05640f3847f0ed2122c07486fb0fba1e4c0718ebb1a021a1427080970c5e16646b6814283cf009c22e80ab127e04a440b84b908ca079c47e831511d5009e094881709460c8418f80ab127e19d40958b9f009a065c013884b0a5204bc0ac89111c6e00040e9c46b0629009e055893f03a6009c0aa41d38252205c2518321063e19d40958b9f09720b240ac85eb03ee23f448b84b103a6138c3c986f31e1e3aec342809720a107de0ac812f03cf19ec18e41d387fa04a20acc8170252128c1fa84528157205c09484a302560c8418f80ab08aa05640af84b7173d050e09485eb07fa240a055c197128a12cc026812902be07dc26b843a809b205c09484a3097a013405581430526137c33a82950f221e4c0e98f090de603bc19888e101ea33f47d789231156230c33181da828701340a18675127d050e026881702560c7c1908129094612f43b487dd03ce050c3178d01127d079e09484bd009a038c074893e8287205c09484a3097a0c7c190812b08fe1c1c026814305760b0416488e11156201c7d788c282871174215881702560c7c1908129094612f43b487dd009a050c2cc8e3103ce243c19a838b11ee100c22f892283cf205c095831f064204a425184bd08fe1bec7234143902e04a425184bd063e0c84095847f0df604ec04b845d22921da43ee804d1f1e050c7188e47121d050e40b8129094612f418f8321025611fc37d813b09161e4c270804d0776243c0f388cd02860b8c4598807017e22720a1c8170252128c25e831f064204ac23f86fb0272045c0a141e7902e04ac18f83210252128c25e847f0db60f1a055c04d025212f40cb8817094604ac190831f129619d416480e908fe1da4245829301c61bec3ee879308ba04ec680868509c2025c851862f0b3235b4488404d825212f40cb88170946013414984df052a0a3c3c8879303a63c24379813901c602ac67e8faf022a22b446381fb0c8a201c47240ab827a0c6c25981f709f5013618d8403096611741e08455099e147c70381e70d2218ec026822d084e02aa026c04d037611420f3c4cf05320a7c3568e0503cd147e2678403096619e43468f4d0c820a6414f81e70b261ab222ac19712890f06198819711b61ad44a2431b86360f04094431b923a205c09484a305260a54548415989660c6c35a8159180e106c620424188ba11520cbc1290976205c2518321063e37fc3c9867702562e7c22e87e5052e119448e88f3087e155c094881709460c8418f8677025612ec5cf851f0df633f445482cb1bfe1e4c14b891d05120bac1728139107e22f40718121022e048c081827f043a183c64281970481155e46d81290976205c2518321063e37fc33b812b173e147c37d874105760b7c18381231ded14a609484b9097624920b1c2cf02c5149625980530d19147e40b8129094604ac190831f0cee12ec23f40e9902e04ac190831f01d1056616786b50d2102ae33d86ad01560a640ac849b0b1e3d3214ec5e10539145e19d833d03c206247ad451385b6290227dc02702ad1396782843e8983051c1f4448d897e29ea198c0270661003e20183b707563d5c0078fb288ab37cc7cb443f869e1a8434f85d10c96123221dc46110690f1e15e912a8783118448e4387880611ac7a9431d9c6e2422149c321063e04b425e8b9e851b009c0ae41fb86420c7c26f81fb0f220a3c1468774831306247bd41fb86420c7c0f28293052a2e7a0c4c407011d057e25981fa828b134c006414189a607ea094c929004f009c09440618d66043a013c3c1028a009c190831d00c2249447d81511096130407a846308761df43c087630e0e0e1c0a08fe107e20fec0598891122224e4263910080c3013c0a2802702a2018441a882d0ae6211423184a921a620e41fd8453070e20c40c8875e80c3095432586bb009e0514013832100c2248c0c480f51e02))) (q (q (ReplayFast.packedGroup 6 0x1f5a2bec545042d06ee7f981ba88a3157c22845178cfe43ea245c34f16b20d3c26690710a2e38f4245457b88ca28e22bccd9f1bba044c66641e7897a079a2bbc679096633d2267c4cf0de915ce4f1809914b1155e2018e19010a019c0358d488a8b083c88645438cba00aa28bc34f0fc50f9e26683e907ce421c1d885631fb90ac615890088287050c6e3450389fa1f6224bc58f1f2d122e70285f888f304646ee4357892e42d4000425d84ba0d5c8aa44558436039c7a14449870a0de465443d989063ec21a5c34f17f905a61fe8168814f0cf405383d883bb06f40ee4337958a027c4c7431d81ce29b2047c0411df901560478055014a008a17ececf1d9a3664743852b0c4205da155c2ab05fa2a6a15bc3fd06950aae17e827d14cd08d61558234856317042d8802a80ab0154011428d8562138a141cd9f1bba045473842739bd611dc55a8e7a83b3046c735405580aa3f5a0a1c1131b05042e18c8101804e057425781431a761af408585b70d1a122426390110202073652884f8821705740a18027039a34ec14182b70416042c0ec8337051a09cc7b689a683b3122c53c81d913350ade0ae8143073a009a141c4c70d7a34ec0858ac3140626347bc86f70dd20c7400d8abc84e7283c4b089f513d2129c22441cd804e050c141815282872c040a98143075605742638027095e145c565802702ba050c29481cd05be115415b87410de6269c50c8a4905760a646f641cd88aa04bc1d584c70cf226a450d8503039a09cc2b781110b7a40220e6c09d057604ac1468a4b0df2435415084790e8216643799107026a073454344558756131c2578679025e1152294c4af0d6605f228fc0970635146e1a8916c8a2f09cc062856f0bea17c42e7846f0a89143e1d5867908ab09942e18df882872c04579802702ba2b2c22a814305be29044d34249801234920a1c143021e2c1a0a1c6790d6626a415d907714821bdc379829104921c943a0847f025e0c2c50d827d0285115622a8aca8997163c1f5410187563ee408042b7a1aa28620e6c723056e0b6c0da81cd1e89122e15d82b712f911fe05085a303a1117e2df85af005511565248af30a26269a145d0c31e920a2a229c2c1027506de0db86928803140428743f38b32419a146c2df05190e2e33d84d70a06145a1a9c3f50b3e05a20fdc4a109c21dfc3c6418da1a2430a085c10b0142027c4b0410b941e02744cd4099897a1b7413b4027960a007c04c8027031a0d4c1c581fb07e6092486a810b0e7d0fce50d913908021cfa0fdc2bd099216741f981fb0e821bcc7d28953134a0b748b885f708e63d6c0598c2a87e70af44dd82dd06121d040c889608717007c1a9818d004e02647b18a1907161cfc3a08f050de63e9482e89a905be26948b890b904e50e2e89c8b0686a702640c6822d08bd07ee0fd8308866f09f4542431f866e13e2149c5270c6e3f4425b4273818a3dd2136c67d0a05092616f82dd13b907ee16e89da831b080c013414388aa11c454240278132007c0138249031a292484683ab05b63e2c136873f0e861ca4374896102863ecc80480970b320a820a1c961036a132c09784ad0002264c281807f03f602cc7ba85cf0286033a0fdc4cb025e07cc06885d1012e3dd40fd8f66831b09240138099003e0a4c524826d031a254c4b085a108a506367c5873f0e523c241d584c70716285c4ec81b50172413c0f984730ba209cc722818c852709241498a4713d23e8c4b8429384920264013801f052609b416d82bd12c226944d49171053311cc06e429384da25844d285a112c20a8404b8298851f169c3d984fa8493007c0138099057a0a4c124838b06121d040c88970849325c40c8874104920a3a149c099004e007c4d3826d892a3e2a124c12f0756131c256867b0532126c05380a5080e06241f982930045009e04c801f06a6084423f82490dee1bcc3928741004e1adc180831e804f009c7c58a3e804f122c136913914350016013800489f7009c3c244b7804e1e1a23fc09908fe0d4a245c7b913d111fe108845f93361ee44b0445584f62ab21a9c3530131114e15e80b913d50d4e1a9845287170b7416d89c286a70d4c1c54453934a114c15e83090e823c3c6d6899a88a70b6c4b8438b95e2144c523429f812e3cba04ccacb0716007c04c89a721a60a7a21dc4f9084f10347bd429f82a20a7a1e0c3c11c89026600f838b134e02640a88129053d10064dd819f14350a7e0ca810b93b6067c5834099803e269c1c58151053e02640c881950dca0f942004099803e0e2c4d38151053e0f9400f83c90bde17cc12a838b134e054414f84c7095a276c33d83ab021602f4791833b0131042e806810b02da30c45cd80f30e320fec555429f8d7606440ca86e5053e10064ed819f14962c0c57080b9078f01fc85843c1a1ce45442a1438b8716007c4d3820d15e6430c3788f0902a2434c3e389db042627a48078a1a8717269c5798a8b16010d4e5458af2866300041f04321863234b218fced702a509b60da826c863b01fc39a431b80fe438214fc46f06290a66265812f0cf63dec20383ab1ece3ecc19e83f2852b1adc829429386a6173a147cf8b2272292a146c2db1495007e00f815c83f70cf40c441f580fa401200fcaff02aa2c1400f81fb040607d47b189a716023e8c5458a0e83f7007c582828d040a) (ReplayFast.packedGroup 6 0x4bc57b832709ee03a44c582af146a280410e847105a2006417a43ef89ca05540e7802703821e447828c970f263c3c1f78987154e2a8c3a4832713f6081451743ef82aa073c272802703821e4c37987911e0a0fbc4d08af907ea0c9c1028a4487df05540e087931e1e1e4478283ef064e13dc0e0879304460b2c13f821d142608146a2896e87df1bcc4ce846b19fa0b343378a7c8673449c0aa833903f503e607c8aa4845b325c07b822c84af2bcc0e0879b0db6095c53f4339854a275a122c15515f9073e0aa826902aa267c27281550672073c15d8af308c207043c9879b0de61b6c77b8cfd2142038c1f78a8115521914140824487df1e4c3798ef701c60aec3cd86db2142142c13a83ef06a70d4c55241cf95e62bf42d681ce86730554134833887eb37b450a433982aa07ec111833921de2b1219cc223158a267c0e087930f223c1457e8c9705962bec3378aa4855f124c4c5422383821e4c37983ee83f713940aa8af2838f268c1528950824f039c09341c189720aba0b1c2d51499055688681fb0842135c0af81fb02de07ec869842109ae15140e084b9093e11841fa84dd0f26002427f815507ea37d411141559e1e1bcc0b1833902a9024603d8091038e3e7c72041c189ca057c013414b859a19ec7dd843d0382191c31f814a887f0b342d5443d859a05ec13f8f908847134c0af42f59e1e1bcc84e41c383860bd2191c42313d907ee53781fa839f118416f84bb1f4d05c605085a30c0e073c0b880d683f744340fd8322878b192c2114323841e08544d983f5078a2892144c3bb18cd08b632a843c83f707ec1fa85a9051208b410a849f135a0c8c145c20912e908b624f84bb08c2137c3c88f05192e37d44fe8461093e12ec26f8df50f261bcc09b80e3091e0b3c4fb827f0af507ee1fa85a9051213941168289136212ec0fd896482ab05544b2422d893e12ec23084df0f223c1464b828b1bea08b44ff428987ea08142d482150976118424f84db0f223c1464b828915660c8c51942898b520854144849f087e26b41918974887f12ec230849f09b61e4c3798137091e038c21f8a8d064628b21a9c64504890a261fa82050b52085425d8461093e136c1448975064a2c3c1a989ac85131e4c37987911e0a12ec723828b05121a8458785d514ad16ae13f821d1aed16a6272854507ea12ec4d38df51431117e2fa845e8b4b42ec3c8457b8c8a35c22b9d13515350a961758a90845b127c11682970f261bcc7bc82a522461a1c511422d845a2c12284c2e715211396055910c892733f4536447d894645d2235cded1421116e4dc82c50272038c21fc645100d107e4a88cfd138d0fbe4cf8cfd14fd0f16050849f1bea3de423e86f70ede0f142d18b108447028411183208673430c51140ab841202aa17ac2f51f9d0ade7bc8a1e854b33f47bc89f68447168c66f40ab8156290c055822304d3128c4cf423787fa227c27b4223844613342a280ab221a08dc57e8a1304d2057c57d426995ee094e7d1899e846f2bdc15b832284474434055854521a62bf41748a13133e12ec6fb8ded08ba142427286f0830728a467e896e81570fd405540fda16a2742055c0ab01fa060c0508a57093e16920c1c0fd0a8a27b207ec0ab01fa060c6db8b0f014626c20c1c545144625945458a1e81fb03f4886818321a629620c1c0fd0a8a02ac24f84bb09c21e4c787816394ae1e344f640fd8a8a02ac88690d3044603f40c1849f09760ba413487910f263c14379843f02c6119450540fda21a434c05580fc8447443486980ab08ba03f627187930de6151424f80fd22b637b46db89b481fb138c3c986f3093e03f40b1cded02ab36dc4d840fd92ca0a2c51140ab87ea02ac0aa857b054a4534174910d046e1afc16784b31e9a16a40b186910c76293c8778679093e136407e8eea82ab0fd488682370d7e0a942a2800902aa107c692415589b2443411b86bf059e12cc348863b1e9a16cc2d4802b21de094c2a28679093e380c07ec64b099a0d548228155025e0bc407e810319ea088c1d98d0684a7138c3c9876d221a08dc35f82cf093e15142d7800916aa12cc2bb82531e9908de11b80ab15ae1514152910d0307107c0048182846f02ac56b8545221a08dc0048f69030508de0558ad70a8a127c8868323001216bc0c1c3191a4902ae1fa80ab221a1afc618818308ba12cc201823b0a2e16ac0b141838156443435f85b081570adc1a78237093e12ec2708791067215140c180aa86733c1478484cd07de44247b5849308b5060e2a2910d08d6060a11bc3f50a8a0a9424f910d0b6e11742b9818388063d4c11d84b3059e19e409782f101fa040c2bb85170766071c03682b30672060c3158237084916de2a282a5083e00242358d1e8157127c25d84e10f261bcc2db8323136e02ac4a745b7937a3de44aa45b188d63b222d7c09f014225620c1c4b303050a96152910c8a13119456c42b187560ac2007c46b001d119e13e8466837714240dd4455858211521c5c12f071508d6168823484c309847af438d871a40e2211c2f50845162e15d858a82fb12cc0be448ba0e2122c2b1808a8b5b0af415d89a083cb128c15d81e4848312f43f286ff0f263dac6d991091c76137c32585d101de02cc12045ab9ea6179c33287a520e116960fd878d0b4a11f43ed45a785a6190c34745938572)) (q (ReplayFast.packedGroup 6 0x1514002409187564022002c0f9000a03ac26b812f09b2443400680bd04ae007c25c8461012203a205ec0eb21a64432048c4b9094207043c986f31e1e02f4317810d1e3a3aec71880e3012e0242086c95b0a4625fa075c545000a03ac54a8a8d064a128c4c040eb800a29bc075801922de29c2075c019152a03ac22e8465152629d418a898081d712ec07484a109be1e4c379826681d3260c6fb89f8817b458c680895a816f050c08f81191ad502ae6478ca5022a3202002c5450009029e75d8f1d1a0238c404b80e30c5e02462cc829c800b443404880050d6a031c26c80a7003e1184074846101f2031c26b867b025e12840e087930de63c3c7bd838b016e3aec718809707e50246002910d059619ec09780af1dca17bc055827f012102ae00280af0bde3b9488682cb0cf604bc05e8091812238dc05540bd8596087405e817f225103a61228b0f0de60ff438d40b792ca08dc4d640918ac60bfc0978090814f19ec1214005800a26cc05380b701f245bc883859902d226b2072c59902d102de05384d904d203e2053d10d1366029c05b80f9004e084c23082e901d225944d88989036a12840e091471c061e442e8864b0e52437c0f682ec816f134416880f8814f26cc09780f909b2029c12b801e814f12ec23080890fd61dc427183fd0822137a044c327135900160028018805f12dc27d87650e762e7a002c0a7055e043415782f5000a02c40858f1f0f261bcc6fd864504ca2892002c4a3055e0bd40138f1f0f261bcc78782e501d61e5437484b909aa0ed4095812f162a19d41648ebb1e3a1a0c3428097005e038c072862f0b32166c0d080011ef60ffc5cf808907523e844388a0d000a02dc1e340eb94422c4c1648ebb1e3a1a0c075868485eb0bd405884610215043608682e909460be432280b104ca042c23091470baa287a17cc2e9097619dc251812b004e0bd48a38e0309be175c2ec85d50c9a1e4c7878b0f0592008434186cf0525043625d82f91bee135409786791ef6101c22e810c85f312ec6fb82f588c2009a157c12f04af38dc000800f801e08ea053c257094629bc16c82f5004e029c15782c908c23c7c3c986f31e1e3aec3cf8684855f289c1098ad4814f0ba433b85fb076a128c0958027014e0b242308f1f228e380c01087930bae176432682ae814f0eac26a812f054a3d6c51185bb2012029c17c42f584ae0bd217cc00103110bd601382e588c212e46fb42d989aa0b460978e37054a0d5a157cf0f0d9e1a0c147c527051d09a61698268854b179c1d5826d019e017419d902c81c303ec07041bf837e3f5a14ec38b220509a632280b1159a1b2a133c9f715263e944c0425785a618b483c4245944637ec4d84243961603e2116c4650659088e1d584b11f1e3fbc7ac41e583ca07ee0fd8449029507ee1b9837f070232b20f8ccc5223e0db465a41e5a2ce330a0edc04b067d03b600380ec82c30cf40b0408ba152022a0b3c72d1ff905960b281670e6d05de1fb817683030b4c0c041d785520faa0e7c4ab085106de16481f0830712a437c4141894a05020bbc41708e61efa0afc6911e9a14e42e4858d0995055e236909082973a1c760837b1989050616d8304824f09e40938cfc81f3443402bc0f90296015a07cc15515f605544cf805709b2139400f912703821e4c7878d010c5e38c42cc86f31e3a038c75d80971f420c32075c09701c61664133405780ae0554272814101f2006407584d702ad05061558af308c212e45528ac505b207944cf40eb80ae13940aa8af3097211844eb814101d61bbc552414194c211f44bd40eb81ce267a03ec52d02ed015e00c815509ca03ac0a0815f133e2bcc14b87930de6015c77b80e3049a0a041a94057958a19ec1698fbb0d6a10b413f8ee50b2a198403e80570b4e14f4819415f81d600640a084d702aa13940ab815f133625ec4c5846104fa060c28a899c83071ac414e80af1dca01f42f285b30a49057e251822315e5055e0af8018828303ac26c814102ae052e8638018828303ac00c815509ca052c4cd895112f612044c58183093a05020c1c97b0902262c35a8509021e25ba0a5c15509ca128c0c181b703821e443c98f090de633f40a541b7958606dc4e94183894603ac00c815509ca1ad457981c10f261bcc20f8509021e060a0e3d0d3003103ae075910c829729b48ae841e81d7449c00c82f90cf60554272802703821e4c7878421025e03e4165821d1f76071c0a589a109ee257c21e843f20aa06fc075864702c201f40ed414b8596087413f86f31a8a052c1fa41c7843a09fc89381c721a626720e3c2cb0de6351457c821307e903e689384e502aa088c013401980320912074c46109760b9432a822d08ea3bba00cc1fb01d200640e7815509ca136436580b104d2070412b8f49055d03a6272815501d22bcc23084bb01f211d4251822d130d03e60aa81c10f223c1464b8aa481d307ec0748019039e0554134815505e204bc1678679044609fc10e8fbb220e19142c8824303ae3d92074c15509ca03a4579815508c212ec0e3847501f208b44e641c7854a07042d289cc81d300640e7815503f603a413481c7054a07043c887931e0a1bcc193841f1382081422d40e993aa267425182a48033449c2728155039e0ce401381c10f223c1464b879307de2bec00c8a9901d22a8a00ccf0f0de6) (ReplayFast.packedGroup 6 0x439c8a88e5907a643ac7fc8e35129e19ec69e84450eb2009c18980f51ec2098c0c98b9a82130c6408185a10d02083c10a82090956054409584c707ca3d741d5800108d204b408483c11ecd052e8a88f511c6904262638fef0212109a096c06f087504ae2d0868109fe002469685af1f4625ba093c4fd21e104261148f7500e2384a081c209042a295207ec4ad09f103e61d583d10912109a078c5a10b3e279a077c977013a27ba074c2e70172059c7f040e59b4e378408a8e72818f031c0958125024631d2063cc851b8a04846b140bf827204d424e8ff4817b02e41738ded207e3ff2002c005161102d60028ae2814f0b142a640a588de10aa04cc0c502a5023633e867f0055015e035835a805f07940df802f02960ddc748402f8706450a010ce2b0b25007e00281ee8033131c24d400f850a00160aa800500ae003c00c905d0841003e01084bb003e003c2a28a8d040227da010c00f0119007e4c0800f803e008422e8005001e128c01784bb01f2118401384b1080608740e981b70f2613841fc83fd15ca0eac120905d0bda03f2017c00f00ae453423080f9004e074c58a400f88c2009c07c8465001e265a00fd10d059e00140108099041a007c01784bb0a8a031c05a402f800a015c017401f88c2151407c89a712ca0afc23289971312086c13c80e50e5e007a04cd10d017a443416786790042117404c84bb0a8a029407c84b5016a0bdc05340b58eba08048b240a5814a443416786790042117425980f905ee269c053c403084204bc08184d10936406c1d686650a8502962308020813344341678021000a015c053802fa29a151423080f9005e12f405a89e2805f003c02b8a1b04021d72010c02f09760294010402f817e00bc05380e90946001402b8abb024e45d40778e2113c900be05f8021094600bc04c80e980ae042401384e503a6056c1fc8aec805f128c002802f013312ec04c402f8582128c02b810901ce009c0f6909713c9008607484a1221a029c25d84df0f263c3c161802101e2259411b89ad00ae006400286830c6618c482e84bb09be1e44784805703f600bc4ab40f1840a0012074c0bf1361039602b80191e12165c4d68965134e0abc13340bfa21a03e421082cf05ee001409780c509aa09b415140b5818a078a053c057136502962518099939e137a046c057152902261d5907a805f12ec26f87911e0a3c2433b80e9025a0bac71d91091b663dac0b280b501e2153c2c4802e803f43fc11890f2801b080c5124005884204bc02b800d0032001488680bd03cd001600680570032108426a8089000a04bc0848461003e443405e897709620a9416180211eb616640a2400d884202240978057013212ec00c8257001a15145238971040227a2006c42109aa026425d8057003215f41788089000a04bc084846104fe25cc1fe84e30f2a1ba4046800d12ee0b0c5e68599012200044b68f7b06360f1c04b80b320ce1f4c0528160811b11840448421000a04244b983fd09c61e4c379805704fe00640b580a68113015c00c80990842001409784d5221a022405e826d0962095c15280271eb611640848461016605142cc805d06a202341618020811b26641fc807f05190226886805700320264210812f0962095c04484610216009c6da80e50eb9022605f822d00ae0064210812f221a0bc404c82e9097619dc00284df09c611ec25184a107fa26bc4ca8679059e02440d080890b8602343f2896304320aca05fc421013200143c887931e0a1bcc05f8088828b13e4048833d000201f204cc42100ae0064002812f04ae2c1c02b81091365007e00f8057021225e202bd10d0412015c0a280f880af015c04c812f03ce026400282250586128402b90d3021207043c987951e1e1ba43428599135a12c41d5838b01220f5c28f8996844b015c04c812f044a079a10ec00f0439089604c8005021226c210fc3ab04da146c15841e784ae009a04cc01f0a8a079c04c82251f46087c4ab4225937e19c44f6409987fa2784112809914ad079e8698b0f04d2009c13b85d10ace133c32589df03ce2aca13bca1f14aa09dc4ef42698942042413442cb92ba280214ed15120fd09de13b80b905ce059a14bcefb08a5086610c8f4483bb077456941c3838626ca13fc979088e25aa134c9570a1225d20fdc957002e26ca0eec4310ae501f626a807c830f0fdc0c341bf88ba07ea0c4c12f03b9029605281be80fb04bc0c44035806a01f2133c9e3097608044ab41ed897a07b426f42658a721922122c2570201090e5bf81bb1c7908e66ed8ec7086a3aaa0e1c655131102560048094826704cc0e142258942128c4d8421d88ca2baa109c2c521da45820f6d10f0f25071e7648ddd086a3ab20b4c36b1d5d02de241873c815702dc055415d9baa10e47514155844a007c26c820902b9050e323863f022104ae5ba8c8a821b0c6405840eb8bd20fa2074c3b502a9031e27284d91c4e095a05ed16f038d007e0028420801b25e44b98959047225da002c005018e02f40068019055e03a42a2801e81d31184524401f855e007c3c986f3014f25d46fd89ec803f138c1fe8973052e291a006c05709ae136400682af003e03a425081c10f261bcc78780a712e903a626b800d14ad031e0638005017a006426c916f055e007c1098461097225d46fb89ec817b00145378a36800b)))) (q (q (ReplayFast.packedGroup 6 0x32fa133c26704d235540f48d5084d306440f88d4c84cf354c6a781ed1ab1098e6888d21044a347a12dc4c704b63d44810425b898e173c80e8fcc822f080408b423f9eea08fc7ae41eb8b12016c2a981eb2135018e2ac806284ab131468241a399b23b340f78eb681a302e406881a30dc611cc4644253850240ca125c56522a5090616482c712c908fe29a824a831b2bdc52a8b1113be26b40c68b0e846f3a6c08d8ede84630d74197407786f601da116c37d00ed08961bc8076843f0fc403b421d87f601da10dc37700ed08661ba8076841b0e0403b420188c601da0fdc37100ed07ce1b7807683e30db403b41ef86d601da0f6c36900ed07a61b3807683cf0d9403b41e586c601da0f1c36100ed076e1af807683b30d1403b41d3868601da0dbc38500ed06ce1c1807683230dfc03b414589620512096c4d3043d003e0ec800e809f013c09641818966060202dc05b036d061e1ce800e81eb03d4007417180960cfc20a848682db0fdc0b84155811a05b2076c53503b5004e00980ec827f0404027802682370dcc03b4119827e055208bc10b020236d4013407f80fe01da063c1170232031a031c063069904260208108822f031c24c8117023631da0c0c63b1ff504fe09f8125226d05f689d817d022e0484644417d9b2e359408d8c7a805f00bc1d280768297090c0888b7e8233045408e811918f9052612584910b0d04fe661811d1911042677e8109067d01762da805d011a1022081c3a3020601da01ac621006900761d0801d00ed04b6359817d02a504a620683d8821f294c54440c38756131c2fb87a304520fac0618f5481e7100c83440b5824e40440a58f74815f09ec16f82bd03f20f342c580f9025a29ea03dc5a307ee181203bc07b15da01dc55f82df016a265c15d80af15ca29041848ad90e7e1d040cf86f303222744575856f147203742398ded227a282c04b8148815f265c03d8aed00ee2afc16f80b5015e282c37c809d09522bac35e80b108ce29d2057c0af00ee2afc4cb82bb016a34ec57582071472125419440af932e01ec5768077157e0b7c5208ad880ef265c0578aeb00ee2b9403d8aed016a03cc505815113a2081451c900f031a1bfc0e98ad881e702740578aeb059212a403b8ae500f62bb405a84c701e62b640a889d102761bc47848e3b201e02cc8808a3881e702d4087807715ca02bc575807b15da06341068a38815f265c03d8aed016a05444e884af00ee2b942dc8a0b22de2b640948f7880ef01ec57680b5015e2bac360815113a2265c03b8e0d14160b1404e80f302531bc4784900f041228e2079c13501ce03ca03bc0b5132e01ec576815113a2130c56c818700ed02be05a80af021f05444e840af80f62bb47838a39040a282c7d1899680f702d403d89cb00f602d405786b70d662b9457581e715b22a2c4cb40af80f6079c03d82ff016a2b640578aeb095e09ac0c08a0b2266265c53a90770dee1bcc3928741210a0a4416d847f1472167457240af95b201ec05785d1057a043c3e48ae4821f3b5c03dc99700f6274405a81e3157e1aec08790d315c9043e03d8ad913a202d40f1809f157e013c57590c30dee1ba411f810e81e702c453a407b816a12b44e8815304aa0f2435d82f3009e04a432585d10ac63d745758997147212a417380b9017a07945058a75059a03cc37f87030de61cac78e8ebb03e6038c04b81b308823d6403d841b055a302a079c0b905ce3f8409f802701e610bc54f41e7816a3d8c51c899702a22afc16d82bb06121d040c8852915d5079688b86f11e121ccc12d8a9f085e2b7c7f0810f821e28e20f1cad905ba29044cb41d9895e19e423484030c8a441c71b87b683a71bcc2dd829f1d7504f68c7833e825b18842c48653052504ae55884548207040c096812b027a32da0e6c5010da507065888f6b13bd006625683ab003106fe029816a837705ac28241b78aa640620c9c161059602744c5416b874e012c7894169895633d20b2c4c1003e059422041679426094c57d416589de2ff20b0c09f1f05057e15d88570651056e6f08cdd0226369a0aacdc303b2327209ec12d06d2333a096c10302560dfc1b38cb882570e0c1c08168820707c488f838506de3a9200ec10304e611dc00e41098a7e0a9a081c27302060ddc1af8cb8820732b41b58e7e81f30b7c7f340f5895e07a2077c01f00ef082403b8151138901de07a80770206083c10a8209021203e4095813d098e0eac0778f2f024e12248a88e451c6a3fcc2b2808d012234141ad40ef94b60bac07783ab098e130c09e8a1d01e239140598b8307f63ecc51d40f9841201dc084813d01ea040c10782150cf60f2435d82f31a7a13242b1812b095a17bc7ae80f90b8e3c8c87391511c6a11141f2835a81f312b410780f91eb904ae0778a4509fe00241fb85a31a4504266d7804f079e1b0409e820f042a08240848f5d01e2439c20d8f6681e30eac26380f08213083c6d783cf0a7208542e484c7095e1b0416786790412057c1d884c70f9a13c40388e13081d03d6107820913d903c671a81bb07d501de081820f042a0824340810912b2131c0a889b7025627c433d86bb05e603c42568f5d062203e42cc840100ee03d479140f18d0203c427f800913ce0fdc2d78d228257094454589e6824f12b40e68f2e81eb1a0409383ab1eba131c04b8e450f32) (q (ReplayFast.packedGroup 6 0x9601c808f00d6072c1788001004a09c401e84ff006a112c1018e12807b09c4001844f00d63d5412e803f21160ba417880010182054c097844b1e32053c88e82ab050e0d9201ac5c50eaa125a012c1cb000601ac11285c50b920b540848085046e009401f803d0069089603585070b1e16341ad8f971de6422c1c68025007e08dc01ac029044a3b1c01a8d96844b0bf41128e8d006a361a0e5c55f0c2a0a4a0bcc00300aa023c14d40118006004428c8347050a0a6c1448041067e147429f817906de07b41b4417985123a8c68f8ec30052152c0e58ec5035239ac0bc822b0e1e1c2c7e887a90c6a167c2ba401186d606b4133836b000601541a38041067e14fc0018ec51d86347c01481cb035239ac509822b002229fa133c36b00060db402a804106de032c779826686df34640f68d2686d7000c081836b06db186c01c436b800601fc66142858732000c03f828486d30eec75843678c2a3cea165c3250626155a0d8d0e9067501560d88054848f3bcc1a641f18596091c16581f11956076c65b41f1859607bc10d8e7c836307c40c881b083e307c40f4811b1cfd07c60f88e8686cb0d9472d4095840602521b2ce6d044a39aa0f8c1e31d4906c602a81f1044a39ea0bfc17f000a06c21b1c1070e81096e89990d881e70c940794235864a0a4c11a8450846f096c11b819104323a521b0c615068903ce18980f280ab01547428e7d03da3a4202ac0551d460794760405583b60864757401f80aa007a09ec13d003d05460a8801e857f0afc00f423f847e007a12ac255003d0d7e1ef801e86bb0efc00f40c38186007a027c04f003d0426084801e816b02d400f41cf839e007a09fc13f003d06fe0df801e82d705ac00f41bb8376007a0b4c169003d006600c801e824f049c00f40f181e2007a052c0a5003d055e0ab801e83ef07dc00f425184a2007a030c061003d0a5614a801e86af1d6c00f43538a1a007a1a8c56f003d041e083801e86070c0c00f42298452007a1a6ce35003d006e00d801e8193032400f43458882007a1a1c3e5003d021e043801e8677422400f4195832a007a0cfc19f003d0ce61d3801e86670f3c00f432f9eea007a196cf5d003d0c9e6d7801e864b131400f431f88de007a18dc4c7003d0c4e255801e86231af400f43058d6e007a17cc4c9003d0bde361801e85eb1aec00f42f389e2007a178c4ed003d0bb6275801e85d313a400f42e5895e007a171c4ad003d0b461068edc8077007c779803b071a3d9a166cb150caa2ada163c01f095a16f418f42c388d2007a159d179003d0abe7b3801e8537007c2778102852700142c3405d8756133402e427b9c22001c788423999c23b640f78ebc81fb01fc10e80d681831b0400f405588da0d3c1db80c1018a051c11c827b01fa3cbc093804700a909ee20588b884b73b3474582251d89091e10681e90236329a11ac0051e75079e0f38235184e06dc5964235841a064459a41e7855e2cc20cec29304f500de73480371982049408f8eb51b2a10741498eac806f39a40ce8d95022a374c0338fbf20fe00fc0208d1d1c5e3a0c29780370e223dcc75683b905990676734819d1d6a107474181e7035a3ae20f3c2191d590676091811d1b2a46146e9417585c639d20a8c46d2111043e087820b14ad043e02289b11446027456882db08ce2a4a022c151003d010e37b87251a7203ba01cc21d0585004612382351a95001600280110a623b6400f85310a6a03f426380110a6e001401481ab0b0614740218bdd17b6396c0f38039035a06741688c9d1ca20a6c6e181131afa0114384874700be39bc22281cd201a0b1c273404582ea3f0468681c90011010e0d680050a6a00442c18ccd04fe09ec14d84788023007c2778045003e14cc29881ab000a14dc29a858301fa00a408781c9056639ac7428ec504560e9c21588a30a32010c80b906f0022096a159c3a7040204fa087c0fd00520e9c09f807f04023b0c7428cc305ca410468f40458b02011427785330a620ba2022c2ed056606ac00285370a6a14c429985830a3a00a407e82f11d0a3b1401c8cff0e223dcc1d3842b059a14641f6810f008a405c12d42f184020e9c08542ed8a6214cc2c082e8856714c4299858105660ba636286cb059e4412159c1ab000a14d429985831cb639ac16881e30566398a172c3bd05bb072c50942d19cb639ac03b8c9c83cf396c73181ad03cd09ee13d8e8e83cf079c64e42cd80720cca165c2cb1d0a32a40f98e7a85970b2c03b81e71d450b2e65a81e319850b262219074858f0f6c20c42b3874e1a9a002c5830b020acc00282c3843e2bda002c5310a6a160415980fd00090afe08d821b19c213bc66842b38b060872158c42f156503d632280f4855f308c0d98c34855b31fc0f68c78854f33440f78eb0854702c44fb429f959e28142d18ac485270a4c0ed81ef19650a4e660821b1d050a4610d820d1d250a3e7378ca303de399a09ec389083a04f41ad428d9d863a9c8b48dd88513349c76e83bb1d810a16661828919a10a0677181b31d9109fe13f8e991d92086c66a427f84fe3a3c1068cb284ff046c03b8ccc8343068410e427b999a079c75642799a0238c47d2828e84730eac85a846d01921a947ae415d8472057421b84331b9909de633819118d109ce68f8c65036e3482135cd1703e23482134cccb03d2) (ReplayFast.packedGroup 6 0x74c01e806f03f614845978b2d00320d1c0148e23181d01be01e83410206000c768403d8682040c00e841d00ea106c0668313081a03cc0f681ef166a00641a38c93045e00f4896821f14fd00f61a08103003a107403a841b019a07b40f780f3042a04042068b3500320d1c6498c0f0e121d1c0e981d9042209d40cc8c991c02062c12680f705c20a1c03b8187223a02b414a8c69022601bc01e406380c6380208ec11d1c010346001802e816f04bc0688152803f0c0400f81bb151a06bc08082df057a00544bd836321b1007e00f8183130228b40cb8396803f04bc34b82bd06022a340d7810121b2007c3a1821d00fe0d4400086e901aa035c00c80b3012e090c05b41bb830629fc4c085131459060e16f820720ba06ec4f9818312f506ee3dc89f6835f0af425f82df01ba005486c873f0e823c1435085d1035e03141978a7e835f28a40cb896881a301140d780d1008a083c0fe90e681d30e7c0f840d1808a0c6c1d582091c8902f604e82c501a203a405e807f004e12740a841af801208147f2413787ee027c8658136834b07b477140bb8dc202ea0d1c2c30595067615b8af683370c6c24d417d860a0be400d417984fa2b120b9c27d130105c625484a5134505ae15d82bd1361057617190110452182c196415b82b609ac0f481911a3500d613180350322046c68a40cd834603340fd81ed1991033665e81b31d51032e06580cd04ed04a675f8edb03de33a208cc4050c4a073a02fc5490aea3f2c02f40f381e607bc0d98c1281e72cdc0f68b2a80ef03cc08c403b80d63d4401d832e80b701dc02d4123a0fe0aba090cddd0432378202dc00300b5046608c8c8681e703cc6e781b31b99023e0478dd2823332340f68c8880eb01d408c8d9103de366208cc07502f206cc6c74077800601dc0ed82191d71016e1ab805b1da1045e001819c8227323466d8ca104be19aa079c1ef03f6375a063c0f302ba031c0f78cdc81e73b4475681fb1999031e0f6815c80ef0d5c74181ed1d3901be1dd82dc80b70794756404980ee016c0f781f31d86012403740778092016c753820d054e01be0018238808f011c78881290795016e0248cbb198e07a408982a68093012402d800319c2012402d821b00063b6202dc32b057e03cc03b8cc6809301bc06381170092016c17183ab0bba037c08c8cf5055208fa06fc0890bb9016e063805b0093311c5ff85350091016e08b805b1d120a440018ea080b70c6c08b80c700de016c0b4806f04f60c4c765849b041a103476e405b868e045c06383dd07b6037c6f8827b1d96083476e841b083a390c6ad8ee71cae3ba46d1805b023b3c5c60740df87620f6c1ee8485022e031c1aa82c301be04661688eca81bf0c6c17985351e22037c0df816b0c4a088430d8f38822f031c0378caf19ae2cec29a8117067e0c4c00380471c2231ac20183e118e2032c6634117967601bc17183ab0032103412a811719a1031e063811319a20644663411380063382063c1b3018e04741618df102320d1c20e8313083610346cd8113036606dc1a0806f185a39540148ed5051a0f8460785651aae1c2476987471a6904660378118823b06cc0db8ec2823330b404440c783663a2201fc06b008200fa044c40d003100c61a081ad033606940d48d791b3235ec6c081e9011215646d0841b00823efc6d28ef31ad214b41158cf90e2e1c2c67f817300620724678834d2081022604481ed04323612044cd9103b6362203ac2ad18f500ce03a803301123acc01981ed1d8d022603a8003011207b476d408980063afa03ac0331dc2000c7764033806601d422e82ca80eb1174100810b004e0b9419d4033806601d476781b7199501d60c8820d19b500ce063808908ba00cc10080750606042c1964089800a06ac04440c7823a01fc134408981120474147812504d1022622e80331c220cb4044812f0632054a044c45d00660c94024811d05c602242268119018e046c10681711961047622e8033023a41fc0428041055d047622e82e30402019c035845702160cea019c11d00660e640d7806b0376422c08d8e6f02463672019c07f19a600cc6698cb10236332a019c11d1e2203b41a38007008e38440198121041a3672019c403062614d40248b41192a31b467a83db046a332c671836109e600ca08ec17d023a070c0f981e91995070e65f812100ee364c0768e80823b0e640d781bb03c6399c08e81231ba246146c941bb9cbe04740918dc9230a362a0beceb302fa334c1cc8e9703b63b1a0beceb303de3b1a0bcc1fb03da31ea0aeceb9036633020adc36f1a3d053e0a7815b198207a4666415b841a07cc756414f9d9233540f78eb482930b7c1e6413d8626100c198405d80ba1772084c31b06260bca079ce93057e3b0a047cdcb03b63772043c0790af206cc0ad403f8a2204f201ec1c303ba0f34166400b801605e42988367010e002c0bc853106ce185417480030f9a17140608039021605240ae814702a5002e0058689007a00fc035835b0c32140a01fc00b0d12072c17482f10006079c01784130c3241a201ec00b0d12072c001803d05d20bc40018556807b079c30c80f28017072c001800b09fa14ec017806b06720d6a01acd130432349a012ce1d0b9a163c8a5400b8c32072c1748003004a00bc3a88efd0376452400580071ea20fac01c8f8102f9))) (q (q (ReplayFast.packedGroup 6 0x84254802b057a006c009810b097e0034001801110ce02bc4fe801f02760c54186401f80560b7c00d8013021612fc01086f10de63c143a0869f1f16192c191400d80560084006801f0052089c017c0210056082c4ba8211004a25940a0899e805300ac01082bd05be006c18387411e1e1bcc009810b097e03e43268651091a17ec4c088a502921624023401f80360bdc0a9802b0042003413e801e801b0c6c00d82f71c52000c1788311002216140068335005e1774136826500510036010802b002205f401a803315fa1ee40064035804200440be802b05b600d40fc89b2806b00ac008817d1502144c4c24033802205f452c4021806600ac00d801302160c44549848100422782019c035004a00ca01ac01b062226c2019c02b00360c44008817d057600cc37886f31e0a1d048508329162a00ac00d801302160c4425f82df0d3e295c1e28ab6806700ac00d831120ee2bea015c21100360bdc502802b06222b446db8ac50022000c18a898e8057082c00d82f7146d004e00d8613000600441a5801b0c260044009814720e1009600d86190422000c0088585201240ec1d785410151004e00d86130416000c009801080370c6c00d8011842a054c00882d90636004410882e3041602d430686191eb61e8400240218422043a008c2111f0a0c6c01282110012008400882151c520c4c1618403068a15ac30d83dd04e601fc0658c62804b08440048021042a0404100802500fe319c0018c6e804b08447c24021802208440d68131071a0abc0d18057004200940018f85006900860088131071a0abc188802104223e146924021862202c40088131071a0abc10a8021043e00aa010c311006e06b430e8599002204c41c682af043e082c10a8211142600cc7c28021148500de008806b03463d42008c051000600dc0d481a3002100de0248051000618440d581650023004401b405180a2040c30d86110361014610881ad053a056c0ae8f8480930a6c0634047a18609e2020c3e706bd00f609e803c807f0c4c28b403d85860aca012c03d09fa15fc2b283590422009430e403d80e20aa41f1835b0c3a084470e403b85a619e41298fba8067262c51a8a01036a064c16281d10e4e1b641098ebb014e11cc563803315ee039c53680f503fe2b22019c187063900c61fb83b5049100b62d180a105420fdc15c830121aa1cfc3a087431e121c8c3b686e90dae11fc04d83c301fa034c06b860700f606e4195807900a2151c0ab85df02021eec77880ba805705e453f4029884a029420391128047022c838401d94860c5452b401386360d3c1a59071012604143d240078106020401140058686000600081ad0002001400e806b2116001c0d48282800f00140158001003a01ac8458007022a004c10c81a91cc1004e0028001003a01ac84581a901c9001e6c682191b4d001600081a9068a00140008041010a01a4779838d000e00ac02c8013083600a414180f7005a36540f68030805b04547348e79023a394a009c00100823bcc1c6835e800b00040208085071a00140d18f11083a00dc0098201034a071a002c0050001001e0008347000b01041c68246800300b400080050ae2031c01d82c9006633345a28219196600f41768345081a0d6c24d800707b63bf430e8038807b333410c8cb3168a15c401e80c6806715c4019403d80020b24213403b800a15c4016802b007600ce11681b300663a3a01dc571018e15a42b68565199a339464d8ce904321804659841b19ce148402f4005805601fc66e80050ac2157c2ae8c9b198204a421c825900c5001603f8b4519ba00b400082930bf600f466082c9068a0aa46f88c73193600141ed8ce503d6185c0244005800a0c4c0eb803b093500f61a28010807710140674033883a021a016c14f04fe00b4019803b1da2083466e403b836e06446664033829e09fc016828119a900b61a2832d04f500ae6ee80330056372c5cd8b9d005a00ec6e981e90112377a01dc03b005a00ac6e58b9b173a157c1c98c8f041a377c1ca803d0c12037a01ec03b0abe00ac6e5802d173a2e6c1c98c8f041a377c16483951bca185c0d38049008e36fc2798cf6807700b40158dcb1bc206cc0f68c8f2072374a016c31f065900ae015803305c600fc1958b9b0436023c647855f00760174149402b80660b8c1da803f06562e6c5ce8055191e00b401e838f1ba6016c6f2855b063617741d580190a621f3401581550c4e37a46f385550a5633ec81b823080b700cc1da803f0aa233ec3ab8f4b034e340c6df4055806600fc1cd832c807f0d0c090403d9bbe0d0c08d403382120d0c0198c8f0366086c0f78de11b96374c1a2827a80670d0c019803f1b9606b409040339ba6023c0f683991bc1004e08580270162004a00ec05b00a90046008821502010046189803d00ca004400e81ad068200cc02d4065803a00f4108904080670d0400e803d0732010477980eb067e073401984390a7e021403380691c7a0c4c1f68011083a000c18981a9042a44b413782ab1b8d00f600e83410636173c0328ef30082048a00ec341003a00f4171831b08b20eac2e7860907aa02dc152403d807a0d0408b80e880230d04100833b0016004201ec01d01da0d04105861b0c2206ac1f487a1015500a60808333004d00761a08103003a107403a841b019a10342fd82150202) (ReplayFast.packedGroup 6 0xabc2cc8097054203f40968964801b0014000800712ea002c0158045025e1754006801b04890036005800105c604bc0b580572265001e0008045018a005a002c00b05760004022812f000e00340a38099000a00e400880271486003c06e84bf020208ec01e4011828a01f419e8043055d003e0008045001a0264003801915f90036003800b05760004022812f001a003c12b834d065e04042e8801b00261d0402683291466296427a8011009e00741254013865e0d34000812f008e095c00582bb0de6065c009838b1c82078405f85dd049614e407180a480270cbc1a68565000204bc0288049162a0234009401b85be436425f823c801f0034003800b05760004022812f004e290c16d83290e7e1d04782801915fa009485280e7020229fc1618023020e003c57d401980160aec0038a4306521d0478786f305b6000417f801903ee2bec2548f1d209642640fc8ebb01c616643178a7f012e3e8200cc001008a00a2006c00700020114006801700322bf4030820302cd00660008045002e0064003800b05760b7c86c801b14fe2dfc00f401b8016006c233401f800204bc1898045002e00648ac819b0e861ba43a086f3000e003400582bb003e3aec09a80fd15f6038c18f8316803f000402280170037080c7c24019800e002c15d8001008a17442fb8afd05be436439f87411e0a1bcc3508473097e04e4705810101c629fc20182c30286073a00bc12f008e3d8c1a8832f02220d0c1638016801b00040978027008e0d44197811102b20b1c0194007801a002c83b86f30e82013437b86e90a26129c04f82bb061643641848e0b05ae001a006c00b0a26000402280b30132053401a400784ea0ed418980010fa6001c06b801900fe05448388f19070e2ae432c8fe8800f0ed400083f7001a00ec0178035006e061407085f7012a063c0fa800702fd006606b807f023e049418f8c251b2e347c06c83ed00120e440ef81d501b5002e00080450062263c00c8ac5066e0fdc2538a8b15a2002c51b80a3140a006c16a8ad302ee1664882862f220e29c479e812b052e1bc454d80b31e0a3c648528100801700040228031131e00645628a8b15a2007c02a80e70015015600080450062006400f898f158a01fc09b401f80020114018898f00322b145458ad100c2015484b801e80ab000417d8e21018a0114018898f00322b145458ad1025e040402a91231e7a0b540de818914e2408c039824f08be441a02ac001008a00c44c78019158a2a2c568806115a6388433c86f10dee3c1437487250ede1b5c64b8a9b01fe03ec02a80e301ce29c416986451f7604cc0528f7f2221015600080450062006456283f7066e263c101818f140a0164004816d026e0f0c69281ab00f20cac0684019800201144c78031025e095c080801915a2065c0ac87e50dca0d4451b80fd214a025c569838b055d00660008045025e095c0808047131e00c433c804f0026006456985990b8616f402a84bf140a026404e82c503fe28da01cc67b0cf2005a006c00d00710166006829e80af0c6c2874055801a052a028c00d01e1012e006848a808300340204049801a3fca023c31b04d9010e006908e807700345884037801a2aca01ac00d14a900ce0068b0e80630034567402f801a2a32015c00d135900a60068216804f003457b4017801a1b1a000c31b001a00a40a989ad13be000400b8b1108460bd469f816f161e174452a80b905ce36a41078a1e802f00344d68251033e2c3c378835d143e029c0738016800300340148af702a6277c4d68027162200ac0008a55201e1bfc3798f3d002f04345464001801a054c01489ad13be2bdc013802b06660c9c29c82cf01822c4404f82ef040a067400485c90de22d540e290591e123c143988017038209840008b0080570034014815315ee26b4587818d0f8e081450f4027801a108c17a816f161e295486180b905ce1bc47848ef102ea0ac4013402982a6083c0a98029005600c401981671516288c2d1802e806700cc17a80351f4609445124035962a3c1c1048a5680670cb41d582e301de3c1c17380351f4606540198a251e12166433d8ef1024e12241a4813e806b0c6c5118b1515ea02f2019c31b001a3e8c72c8a25012e088c69f4031863626c44b282410b4200bc18c830f01de3c1c05c81b51366429c69f87210f7a174469c8605012e0682017c00d1f0a002427f8320805700a4211802b13663c1c145402b818200ac018802f05820a8a018c00d084628941758327066614e406086f11e12067c7788f850012172450c8b55076215da017c3330182391c1518a1301ce0cb420d80be80570304172809d006200ac05380e7005e043453f402f86360ccc0608679065a0eac1a1840f043a30c2015c6f70dd203f418f833a8053255c4df8fa3058a02744f083270b32010c05380e7021a2722012c2bb0532057a010c30b06523bd40b99133131205ec322803a801729c4883800b0161000632580c90001007e18d867905ca100c097849b05860ecc1c38233003e0464036804b0301007e1c3834f1e6a059200dc2ff03ed004e18d83ab01220b8c0b4850f0169004618d800d063e0eac33d8419084e00642078f89205a030c847400d801a0084008817d0422082c0128171005600440be8efe801b00bc00982110019004e010802f095200ac16f86f8801b)) (q (ReplayFast.packedGroup 3 0x544d88009040625d40108005000200344d9802b0016001c4cf8009040625d42ea82df002a26c416a83f7008a04bc39f87431e0a1ba436b90a50d3a1814080864b0b32058c8828003001e01fc06a80b300820d5401f8052801f03240a3804a80130fdc4b2800902c2096c2d187410e861db437486d70786035c303832b00f215c40688d24801b0014003899f001600ac00689b10f7200544b282db040625d2006c00105fe1a5c0028007133e00ac005806103ee25d44b282db0059001e0058005000e25d400689b3001e0ca477a82b502d60d4c4c4400f800a000400689b3000e25d4005802b025e1d0c374838b0bba) (ReplayFast.packedGroup 0 0x2002c002802b000e267c00689b305be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25528 : (runProg 6 (evenMask 217) (s25528,get4 s25528 0) p25528).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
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
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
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
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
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
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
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
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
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
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25528 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4146 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1200,Z5455,Z1200,Z1200⟩,⟨(R Z2107 u42 42),Z6556,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2846,(R Z7514 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u84 Z177 84),Z4399,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1441 84),Z5624,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2313 109),(R Z6763 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,Z7739,Z3158,Z3158⟩⟩,⟨⟨Z556,Z4604,Z556,Z556⟩,⟨Z1606,(R (R Z5857 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2508 113),(R Z6951 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3463⟩,⟨⟨Z934,(R (R (R Z5124 u60 60) u78 78) u124 124),Z934,Z934⟩,⟨Z1836,Z6240,Z1836,Z1836⟩,⟨(R u84 Z2667 84),Z7242,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4194,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1287 93),Z5505,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2181 106),(R Z6600 u64 64),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u49 Z2895 49),(R Z7531 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u8 Z263 8),Z4446,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1488 93),Z5671,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),Z6833,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3235 u64 64),(R Z7762 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4686,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5968,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z7010 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3527⟩,⟨⟨(R u84 Z1025 84),(R Z5163 u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1867 u104 104),Z6352,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2749,Z7272,Z2749,Z2749⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4244 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1354,Z5554,Z1354,Z1354⟩,⟨Z2217,(R Z6651 u64 64),Z2217,Z2217⟩,⟨(R u106 Z2989 106),Z7547,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u103 Z344 103),Z4506,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1506 29),Z5716,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2395 45),(R Z6855 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3306,(R Z7797 u104 104),Z3306,Z3306⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4724 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1765,Z6022,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z7088,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3615⟩,⟨⟨(R u93 Z1077 93),Z5226,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1946,Z6408,Z1946,Z1946⟩,⟨Z2779,Z7323,Z2779,Z2779⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4350,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1400,Z5589,Z1400,Z1400⟩,⟨(R u12 Z2249 12),(R Z6712 u64 64),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3043,(R Z7696 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z455,Z4547,Z455,Z455⟩,⟨(R u29 Z1564 29),Z5778,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6877 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3390,Z7821,Z3390,Z3390⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5096 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1820,Z6150,Z1820,Z1820⟩,⟨(R u113 Z2605 113),Z7174,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3654⟩,⟨⟨(R u88 Z1137 88),(R (R Z5310 u60 60) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u103 Z2021 103),Z6512,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2815,(R Z7387 u64 64),Z2815,Z2815⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4154 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z5467,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u109 Z2121 109),(R Z6568 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,Z7518,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z201 1),Z4408,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1468 29),Z5643,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),(R Z6771 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,(R Z7743 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4611 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5863 u60 60) u124 124),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2512 113),Z6957,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3488⟩,⟨⟨(R Z958 u20 20),(R (R (R Z5135 u60 60) u78 78) u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1846,Z6260,Z1846,Z1846⟩,⟨(R u49 Z2682 49),Z7251,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4211,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1321,Z5512,Z1321,Z1321⟩,⟨(R u106 Z2185 106),(R Z6608 u104 104),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2933 113),Z7535,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4459 u60 60) u124 124),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1492 93),Z5679,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),(R Z6840 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3258,(R Z7773 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4699 u60 60) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5992,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),Z7017,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3536⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R Z5182 u78 78),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R Z1894 u39 39),Z6366,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2762,Z7285,Z2762,Z2762⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4250,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1358,(R (R Z5574 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2225,Z6660,Z2225,Z2225⟩,⟨(R Z2994 u124 124),Z7555,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u8 Z354 8),Z4516,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 Z1510 29),Z5724,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2411 109),(R Z6860 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3313 u124 124),(R (R Z7802 u64 64) u104 104),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4730,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1788 u39 39),Z6048,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2577 49),Z7093,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3620⟩,⟨⟨Z1095,(R (R Z5244 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1950,Z6424,Z1950,Z1950⟩,⟨Z2783,Z7360,Z2783,Z2783⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4358 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1407,Z5596,Z1407,Z1407⟩,⟨(R u106 Z2269 106),Z6725,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3047 u124 124),(R Z7704 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u106 Z495 106),Z4556,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1568 29),Z5785,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2471 80),(R Z6883 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3395,Z7834,Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5102 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1824,Z6184,Z1824,Z1824⟩,⟨(R u113 Z2615 113),Z7182,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3670⟩,⟨⟨Z1161,Z5425,Z1161,Z1161⟩,⟨(R (R u103 Z2026 103) u104 104),Z6524,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2821 103),(R Z7397 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4174 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z5477,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R u106 Z2166 106),Z6576,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u88 Z2873 88),(R Z7523 u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u65 Z232 65),Z4419,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1474 29),Z5649,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),(R Z6798 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3207,Z7748,Z3207,Z3207⟩⟩,⟨⟨Z564,Z4619,Z564,Z564⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z5870 u60 60) u124 124),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2516 113),(R Z6993 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3495⟩,⟨⟨(R u84 Z971 84),(R Z5148 u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1853,Z6274,Z1853,Z1853⟩,⟨(R u113 Z2714 113),Z7259,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4219,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1330,Z5527,Z1330,Z1330⟩,⟨Z2189,(R (R Z6626 u64 64) u104 104),Z2189,Z2189⟩,⟨Z2953,(R Z7539 u104 104),Z2953,Z2953⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4478,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1498 93),Z5701,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6846,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3292,Z7777,Z3292,Z3292⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4711 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1736 u42 42),Z6002,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2549 113),(R Z7033 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3566⟩,⟨⟨(R u84 Z1039 84),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6376,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2770,Z7311,Z2770,Z2770⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4318,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1369,Z5579,Z1369,Z1369⟩,⟨Z2236,Z6674,Z2236,Z2236⟩,⟨Z3016,(R Z7580 u104 104),Z3016,Z3016⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4531,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u93 Z1531 93),(R (R Z5750 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),Z6864,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3328,(R (R Z7807 u64 64) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u80 Z813 80),(R Z5064 u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u103 Z1797 103),Z6082,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2587 49),Z7139,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3639⟩,⟨⟨(R Z1119 u24 24),(R (R Z5274 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1971 u104 104),Z6436,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2787,Z7368,Z2787,Z2787⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4365,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1411,(R (R Z5605 u60 60) u124 124),Z1411,Z1411⟩,⟨(R (R Z2293 u76 76) u124 124),Z6743,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3051,(R (R Z7711 u64 64) u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4578 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1582 93),Z5803,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2482 u104 104),Z6911,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3451,(R Z7848 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z883,(R Z5109 u78 78),Z883,Z883⟩,⟨Z1828,Z6208,Z1828,Z1828⟩,⟨Z2628,Z7205,Z2628,Z2628⟩,Z3677⟩,⟨⟨(R Z1171 u24 24),Z5430,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u8 Z2043 8),Z6536,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u103 Z2829 103),(R Z7493 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R Z4122 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4182 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1254,(R (R Z5496 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u106 Z2175 106),Z6588,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u88 Z2881 88),Z7527,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u8 Z249 8),Z4432,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u93 Z1484 93),Z5654,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6812,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3229,(R Z7753 u64 64),Z3229,Z3229⟩⟩,⟨⟨(R u12 Z573 12),Z4680,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5938,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2520 113),Z7002,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3501⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R Z5155 u78 78),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1860,Z6288,Z1860,Z1860⟩,⟨Z2734,(R Z7266 u104 104),Z2734,Z2734⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4239,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1345,(R (R Z5548 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2209,Z6636,Z2209,Z2209⟩,⟨(R (R Z2972 u42 42) u60 60),(R Z7543 u104 104),(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨(R u8 Z308 8),Z4499,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u29 Z1502 29),(R (R Z5706 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z6850,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3299,(R Z7786 u64 64),Z3299,Z3299⟩⟩,⟨⟨(R Z694 u16 16),Z4719,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u106 Z1753 106),Z6010,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2553 113),Z7084,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3591⟩,⟨⟨(R u29 Z1051 29),Z5213,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1937,Z6388,Z1937,Z1937⟩,⟨Z2775,Z7315,Z2775,Z2775⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4334,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1380,(R (R Z5585 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2240,Z6692,Z2240,Z2240⟩,⟨Z3037,Z7625,Z3037,Z3037⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4542 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1554 29),(R (R Z5758 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6871,Z2435,Z2435⟩,⟨Z3337,(R (R Z7811 u64 64) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z5088 u78 78),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u103 Z1810 103),Z6114,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2591 49),Z7152,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3647⟩,⟨⟨Z1131,Z5299,Z1131,Z1131⟩,⟨(R Z1976 u104 104),Z6500,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2805,(R Z7372 u104 104),Z2805,Z2805⟩,Z3875⟩⟩,⟨⟨⟨Z141,Z4379,Z141,Z141⟩,⟨(R u12 Z1416 12),Z5619,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2300 45),Z6755,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7731 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z531,Z4584,Z531,Z531⟩,⟨(R u93 Z1592 93),Z5812,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2496 49),Z6946,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3456⟩,⟨⟨Z908,(R Z5114 u78 78),Z908,Z908⟩,⟨Z1832,Z6224,Z1832,Z1832⟩,⟨(R (R Z2652 u20 20) u60 60),Z7209,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3718⟩,⟨⟨(R u88 Z1181 88),Z5441,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u8 Z2048 8),Z6544,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2835,Z7498,Z2835,Z2835⟩,(R Z4132 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4147 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z5458,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6564,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2852,Z7515,Z2852,Z2852⟩⟩,⟨⟨(R u84 Z183 84),Z4402,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1444 84),Z5639,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2314 109),Z6766,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3181 u64 64),(R Z7740 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z557,Z4607,Z557,Z557⟩,⟨(R (R Z1627 u16 16) u24 24),Z5859,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2509 113),Z6952,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3464⟩,⟨⟨Z936,(R Z5125 u78 78),Z936,Z936⟩,⟨Z1837,Z6244,Z1837,Z1837⟩,⟨(R u84 Z2670 84),(R Z7247 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4198,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1304,(R (R Z5506 u60 60) u124 124),Z1304,Z1304⟩,⟨(R u106 Z2182 106),(R Z6602 u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u49 Z2908 49),Z7532,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z267,Z4452,Z267,Z267⟩,⟨(R u93 Z1489 93),Z5676,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z6837,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3237,(R Z7769 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u12 Z581 12),Z4687,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5976,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7011 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3528⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R Z5164 u78 78),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R Z1869 u104 104),Z6358,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2750,Z7278,Z2750,Z2750⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4246,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1355,(R (R Z5556 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2220,(R Z6652 u64 64),Z2220,Z2220⟩,⟨Z2990,Z7552,Z2990,Z2990⟩⟩,⟨⟨(R u103 Z345 103),Z4507,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1507 29),Z5719,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),(R Z6856 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3310,(R Z7798 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4726 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1773,Z6024,Z1773,Z1773⟩,⟨(R u113 Z2558 113),Z7089,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3617⟩,⟨⟨(R u93 Z1082 93),Z5229,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1947,Z6412,Z1947,Z1947⟩,⟨Z2780,(R Z7345 u104 104),Z2780,Z2780⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4352,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1401,Z5593,Z1401,Z1401⟩,⟨(R u12 Z2251 12),Z6713,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3044,(R Z7697 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z459,Z4550,Z459,Z459⟩,⟨(R u29 Z1565 29),(R (R Z5780 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6879,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3392,(R Z7822 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5098 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1821,(R Z6166 u64 64),Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z7177,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3656⟩,⟨⟨Z1139,(R (R Z5311 u60 60) u124 124),Z1139,Z1139⟩,⟨(R u103 Z2022 103),Z6514,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2816 103),Z7390,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4156 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (R Z5470 u60 60) u124 124),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R u109 Z2122 109),(R Z6570 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2868,Z7519,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z221 65),Z4414,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1470 29),Z5646,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),Z6772,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3199,(R Z7745 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4612 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5865,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6958 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3489⟩,⟨⟨(R Z959 u20 20),(R Z5139 u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1847,(R Z6264 u104 104),Z1847,Z1847⟩,⟨(R u49 Z2694 49),Z7255,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4212,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1322,Z5516,Z1322,Z1322⟩,⟨(R u106 Z2186 106),(R Z6610 u104 104),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u113 Z2934 113),Z7536,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4463,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1493 93),Z5694,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6841,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3260,(R Z7774 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4700 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1712,Z5996,Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z7029,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3540⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6368,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2763,Z7307,Z2763,Z2763⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4251,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1359,Z5576,Z1359,Z1359⟩,⟨Z2229,Z6664,Z2229,Z2229⟩,⟨Z2999,Z7557,Z2999,Z2999⟩⟩,⟨⟨(R u8 Z357 8),Z4518,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1527 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2412 109),(R Z6861 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3315 u124 124),(R Z7803 u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4731,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1789,Z6052,Z1789,Z1789⟩,⟨(R u49 Z2578 49),(R Z7094 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3632⟩,⟨⟨Z1114,Z5248,Z1114,Z1114⟩,⟨Z1957,Z6428,Z1957,Z1957⟩,⟨Z2784,(R Z7361 u64 64),Z2784,Z2784⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4359 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1408,Z5597,Z1408,Z1408⟩,⟨(R u106 Z2270 106),Z6726,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3048 u124 124),(R Z7705 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u106 Z505 106),Z4567,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1569 29),(R (R Z5786 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2474 80),Z6887,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3399,Z7835,Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5103 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1825,Z6192,Z1825,Z1825⟩,⟨(R u113 Z2616 113),(R Z7187 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3671⟩,⟨⟨Z1167,Z5426,Z1167,Z1167⟩,⟨(R (R u103 Z2027 103) u104 104),Z6528,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2822,Z7490,Z2822,Z2822⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4176 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1242 88),(R (R Z5478 u60 60) u124 124),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u106 Z2170 106),Z6580,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u88 Z2875 88),Z7524,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u65 Z233 65),Z4422,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1475 29),(R (R Z5650 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2322 109),Z6800,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3208,Z7749,Z3208,Z3208⟩⟩,⟨⟨(R u12 Z567 12),Z4620,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5871,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2517 113),Z6994,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3496⟩,⟨⟨Z988,(R Z5151 u78 78),Z988,Z988⟩,⟨Z1854,Z6276,Z1854,Z1854⟩,⟨(R u113 Z2719 113),Z7263,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4220,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1336,(R (R Z5529 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2197,(R (R Z6628 u64 64) u104 104),Z2197,Z2197⟩,⟨Z2964,(R Z7540 u104 104),Z2964,Z2964⟩⟩,⟨⟨Z300,Z4479,Z300,Z300⟩,⟨(R u93 Z1499 93),(R (R Z5702 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6847 u64 64),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3293,Z7780,Z3293,Z3293⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4712 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1737 u42 42),Z6004,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2550 113),Z7039,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3572⟩,⟨⟨Z1042,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1042,Z1042⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6378,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2771,(R Z7312 u104 104),Z2771,Z2771⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4322,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1370,Z5580,Z1370,Z1370⟩,⟨Z2237,Z6676,Z2237,Z2237⟩,⟨Z3017,(R Z7587 u64 64),Z3017,Z3017⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4534,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u93 Z1533 93),(R (R Z5751 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6867,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3331,(R Z7808 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R Z5067 u78 78),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u103 Z1798 103),Z6092,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2588 49),(R Z7145 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3641⟩,⟨⟨(R Z1121 u24 24),Z5279,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1972 u104 104),Z6440,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2791,(R Z7369 u64 64),Z2791,Z2791⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4366,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1412,Z5611,Z1412,Z1412⟩,⟨(R u45 Z2297 45),(R Z6747 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3105,(R Z7722 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4579 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1583 93),(R (R Z5804 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),(R Z6916 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3452⟩,⟨⟨(R Z905 u20 20),(R Z5111 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1829,Z6212,Z1829,Z1829⟩,⟨(R Z2649 u60 60),Z7206,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3679⟩,⟨⟨(R Z1172 u24 24),Z5434,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2044,(R Z6538 u104 104),Z2044,Z2044⟩,⟨(R u103 Z2830 103),Z7494,(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R Z4123 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4184 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1255 29),Z5498,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2176 106),Z6592,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u88 Z2884 88),Z7528,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u8 Z250 8),Z4434,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u93 Z1485 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),(R Z6817 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3232 u64 64),Z7756,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4682 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5956,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z7003,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3503⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R Z5159 u78 78),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1864,(R Z6290 u64 64),Z1864,Z1864⟩,⟨Z2736,(R Z7267 u104 104),Z2736,Z2736⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4240,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1346,Z5549,Z1346,Z1346⟩,⟨Z2211,Z6640,Z2211,Z2211⟩,⟨(R u106 Z2978 106),(R Z7544 u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4502 u60 60) u124 124),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u29 Z1503 29),Z5707,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z6851,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3300,Z7789,Z3300,Z3300⟩⟩,⟨⟨(R Z695 u16 16),Z4720,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u106 Z1755 106),Z6012,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2554 113),Z7085,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3594⟩,⟨⟨(R u29 Z1057 29),Z5216,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1940,Z6392,Z1940,Z1940⟩,⟨Z2776,Z7316,Z2776,Z2776⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4336,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1383,Z5586,Z1383,Z1383⟩,⟨Z2241,Z6696,Z2241,Z2241⟩,⟨Z3038,(R Z7689 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4543 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1555 29),Z5759,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2456 u64 64),Z6872,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3339,(R (R Z7817 u64 64) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z5089 u78 78),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1815,Z6128,Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z7158,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3649⟩,⟨⟨(R u88 Z1133 88),(R (R Z5300 u60 60) u124 124),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u103 Z2015 103),(R Z6502 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2809,(R Z7375 u104 104),Z2809,Z2809⟩,Z3877⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z4384,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u12 Z1419 12),Z5620,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2301 45),(R Z6756 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7733 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z550,Z4587,Z550,Z550⟩,⟨(R u93 Z1593 93),(R (R Z5814 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z6948,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3458⟩,⟨⟨(R u84 Z920 84),(R Z5118 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1833,Z6228,Z1833,Z1833⟩,⟨(R (R Z2653 u20 20) u60 60),Z7221,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3719⟩,⟨⟨(R u88 Z1183 88),Z5445,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u8 Z2049 8),Z6548,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2840,(R Z7500 u64 64),Z2840,Z2840⟩,(R Z4134 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4151 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1229 88),(R (R Z5461 u60 60) u124 124),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6566 u64 64),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7516,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4406,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u84 Z1450 84),(R (R Z5640 u60 60) u124 124),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2315 109),Z6768,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3182 u64 64),(R Z7741 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z558,Z4608,Z558,Z558⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5860 u60 60) u124 124),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2510 113),Z6953,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3465⟩,⟨⟨Z953,(R Z5126 u78 78),Z953,Z953⟩,⟨Z1838,Z6252,Z1838,Z1838⟩,⟨(R u84 Z2673 84),Z7248,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3733⟩⟩,⟨⟨⟨Z35,Z4206,Z35,Z35⟩,⟨Z1307,(R (R Z5507 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u106 Z2183 106),(R Z6604 u104 104),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u113 Z2921 113),Z7533,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z283,(R (R Z4457 u60 60) u124 124),Z283,Z283⟩,⟨(R u93 Z1490 93),(R (R Z5677 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),(R Z6838 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3242,(R Z7770 u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u12 Z585 12),Z4691,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5980,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z7015 u64 64) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3531⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R Z5179 u78 78),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R Z1870 u104 104),Z6360,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2754,Z7280,Z2754,Z2754⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4247,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1356,Z5557,Z1356,Z1356⟩,⟨Z2223,Z6654,Z2223,Z2223⟩,⟨(R u106 Z2991 106),Z7553,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u103 Z346 103),Z4510,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1508 29),(R (R Z5722 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),(R Z6857 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3311 u124 124),(R Z7800 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4727 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1774,(R Z6026 u64 64),Z1774,Z1774⟩,⟨Z2575,Z7091,Z2575,Z2575⟩,Z3618⟩,⟨⟨(R u93 Z1083 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1948,Z6416,Z1948,Z1948⟩,⟨Z2781,Z7346,Z2781,Z2781⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4355,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1404,Z5594,Z1404,Z1404⟩,⟨(R u12 Z2260 12),(R Z6723 u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3045,Z7698,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z460 12),Z4551,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1566 29),(R (R Z5783 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6880 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3393,Z7825,Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5099 u60 60) u78 78) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1822,(R Z6168 u64 64),Z1822,Z1822⟩,⟨(R u113 Z2613 113),(R Z7180 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3661⟩,⟨⟨Z1146,Z5312,Z1146,Z1146⟩,⟨(R (R u103 Z2024 103) u104 104),Z6516,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2818,(R Z7394 u64 64),Z2818,Z2818⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4167 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1236 88),Z5472,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u106 Z2164 106),(R Z6572 u104 104),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u88 Z2870 88),Z7520,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u65 Z226 65),Z4415,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1471 29),(R (R Z5647 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2319 109),Z6773,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3205,(R Z7746 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R Z562 u76 76),Z4614,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5866 u60 60) u124 124),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6984 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3491⟩,⟨⟨(R Z960 u20 20),(R Z5142 u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1848,Z6268,Z1848,Z1848⟩,⟨(R u113 Z2708 113),(R Z7256 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4215,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1323,(R (R Z5518 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u106 Z2187 106),(R Z6612 u104 104),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2942,Z7537,Z2942,Z2942⟩⟩,⟨⟨(R Z296 u72 72),Z4467,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1494 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z6842,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3261,(R (R Z7775 u64 64) u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4702,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1733 u42 42),(R Z5998 u104 104),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2531 49),(R Z7030 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3542⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u109 Z1905 109),(R Z6370 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,Z7309,Z2768,Z2768⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4252,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1360,Z5577,Z1360,Z1360⟩,⟨Z2230,Z6668,Z2230,Z2230⟩,⟨Z3011,Z7559,Z3011,Z3011⟩⟩,⟨⟨(R u8 Z360 8),Z4519,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1528 93),(R (R Z5744 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6862 u64 64) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3316 u124 124),(R Z7805 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u80 Z758 80),Z4732,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1791 u39 39),Z6060,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2579 49),(R Z7137 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3633⟩,⟨⟨(R Z1116 u24 24),Z5249,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1968,Z6430,Z1968,Z1968⟩,⟨Z2785,(R Z7362 u104 104),Z2785,Z2785⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4362,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1409,Z5599,Z1409,Z1409⟩,⟨Z2273,Z6729,Z2273,Z2273⟩,⟨(R Z3049 u124 124),(R Z7706 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4575,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1580 93),(R (R Z5787 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2477 80),(R Z6900 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3433,(R Z7842 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5105 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1826,Z6196,Z1826,Z1826⟩,⟨(R u113 Z2617 113),Z7202,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3672⟩,⟨⟨(R Z1169 u24 24),(R (R Z5428 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6532 u64 64),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2823 103),Z7491,(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z5479,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R u106 Z2171 106),Z6582,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2877,Z7525,Z2877,Z2877⟩⟩,⟨⟨Z244,Z4426,Z244,Z244⟩,⟨(R u29 Z1476 29),(R (R Z5651 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2323 109),Z6804,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,Z7751,Z3209,Z3209⟩⟩,⟨⟨(R u12 Z568 12),Z4678,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u88 Z1650 88),(R (R Z5872 u60 60) u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2518 113),Z6995,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3498⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z5153 u78 78),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1858,Z6280,Z1858,Z1858⟩,⟨(R u113 Z2720 113),(R Z7264 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4231,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1341,Z5533,Z1341,Z1341⟩,⟨Z2198,Z6630,Z2198,Z2198⟩,⟨(R (R Z2969 u42 42) u60 60),(R Z7541 u104 104),(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨(R u8 Z302 8),Z4491,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1500,Z5704,Z1500,Z1500⟩,⟨(R u109 Z2363 109),(R Z6848 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3294,(R Z7781 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R Z692 u16 16),Z4714,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u106 Z1749 106),Z6006,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2551 113),Z7054,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3575⟩,⟨⟨(R u29 Z1044 29),(R Z5192 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,Z6380,Z1924,Z1924⟩,⟨Z2772,Z7313,Z2772,Z2772⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4326,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1375,(R (R Z5581 u60 60) u124 124),Z1375,Z1375⟩,⟨Z2238,Z6680,Z2238,Z2238⟩,⟨Z3018,(R Z7607 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4538,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u93 Z1535 93),Z5752,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6868 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3333,(R Z7809 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R Z5069 u78 78),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u103 Z1808 103),(R Z6098 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2589 49),(R Z7146 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3642⟩,⟨⟨(R u88 Z1124 88),Z5281,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1974 u104 104),(R Z6448 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2796,(R Z7370 u104 104),Z2796,Z2796⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4367,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1413,(R (R Z5614 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u45 Z2298 45),Z6748,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7725,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4580 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1590 93),Z5810,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2491 49),Z6918,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3454⟩,⟨⟨(R Z906 u20 20),(R (R (R Z5112 u60 60) u78 78) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1830,Z6216,Z1830,Z1830⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7207 u104 104),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3697⟩,⟨⟨(R Z1173 u24 24),Z5437,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u8 Z2045 8),(R Z6540 u104 104),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u103 Z2832 103),Z7495,(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R Z4124 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4186 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1281 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2177 106),Z6596,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2887 u104 104),Z7529,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u8 Z261 8),Z4435,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1486 93),Z5666,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R Z6831 u104 104),Z2329,Z2329⟩,⟨(R Z3233 u64 64),(R Z7758 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4683 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5960,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,(R Z7008 u64 64),Z2522,Z2522⟩,Z3505⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R Z5161 u78 78),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R Z1865 u104 104),(R Z6292 u64 64),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2743,(R Z7270 u104 104),Z2743,Z2743⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4242 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1352,Z5550,Z1352,Z1352⟩,⟨Z2212,Z6644,Z2212,Z2212⟩,⟨Z2979,(R (R Z7545 u64 64) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4503 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1504 29),Z5711,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2386 45),Z6853,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3304,(R Z7790 u64 64),Z3304,Z3304⟩⟩,⟨⟨Z724,(R (R Z4722 u60 60) u124 124),Z724,Z724⟩,⟨(R u106 Z1756 106),Z6016,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2555 113),Z7086,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3613⟩,⟨⟨(R u93 Z1070 93),Z5218,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,Z6396,Z1943,Z1943⟩,⟨Z2777,Z7318,Z2777,Z2777⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4346,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1394,Z5587,Z1394,Z1394⟩,⟨Z2242,(R Z6700 u64 64),Z2242,Z2242⟩,⟨Z3041,Z7690,Z3041,Z3041⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4544 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1556 29),Z5775,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2457 u16 16),(R Z6873 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3341,Z7818,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z5091 u78 78),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨Z1818,Z6144,Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z7165,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3651⟩,⟨⟨(R u88 Z1134 88),Z5302,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u103 Z2016 103),(R Z6504 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2810 u39 39),(R (R Z7376 u64 64) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3878⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4386,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u12 Z1425 12),Z5621,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2303 45),Z6757,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7734,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z551,Z4599,Z551,Z551⟩,⟨(R u93 Z1594 93),(R (R Z5815 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z6949,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3460⟩,⟨⟨(R u84 Z922 84),(R Z5121 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1834,(R Z6232 u64 64),Z1834,Z1834⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z7240 u104 104),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3721⟩,⟨⟨(R u88 Z1184 88),(R (R Z5451 u60 60) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u8 Z2050 8),Z6550,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2841,Z7512,Z2841,Z2841⟩,(R Z4135 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4152 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1231 88),Z5464,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6567 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7517,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z4407,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5642,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2316 109),Z6770,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,(R Z7742 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4610 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5861 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6955,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3467⟩,⟨⟨(R Z957 u20 20),(R Z5129 u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1840,Z6256,Z1840,Z1840⟩,⟨(R Z2675 u124 124),(R Z7249 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4210,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1315,Z5508,Z1315,Z1315⟩,⟨(R u106 Z2184 106),(R Z6606 u104 104),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2927 113),Z7534,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z292,(R (R Z4458 u60 60) u124 124),Z292,Z292⟩,⟨(R u93 Z1491 93),Z5678,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z6839,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3246,(R Z7771 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4692,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5988,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),Z7016,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3533⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1871,Z6364,Z1871,Z1871⟩,⟨Z2757,(R Z7282 u64 64),Z2757,Z2757⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4248,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1357,Z5573,Z1357,Z1357⟩,⟨Z2224,Z6656,Z2224,Z2224⟩,⟨(R u106 Z2992 106),Z7554,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z347 u72 72),Z4511,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1509 29),Z5723,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6858 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3312 u124 124),(R Z7801 u104 104),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4728 u60 60) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1786 u39 39),(R Z6028 u64 64),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2576 49),Z7092,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3619⟩,⟨⟨Z1091,Z5238,Z1091,Z1091⟩,⟨Z1949,(R Z6420 u104 104),Z1949,Z1949⟩,⟨Z2782,(R Z7352 u64 64),Z2782,Z2782⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4357 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1406,(R (R Z5595 u60 60) u124 124),Z1406,Z1406⟩,⟨(R (R Z2263 u42 42) u60 60),Z6724,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R Z3046 u124 124),Z7703,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u12 Z471 12),Z4552,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1567 29),Z5784,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2468 80),(R Z6882 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3394,Z7833,Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5101 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1823,Z6180,Z1823,Z1823⟩,⟨(R u113 Z2614 113),Z7181,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3665⟩,⟨⟨Z1148,Z5422,Z1148,Z1148⟩,⟨(R (R u103 Z2025 103) u104 104),Z6520,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2819 103),(R Z7396 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4170 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5475,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u106 Z2165 106),Z6574,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2871,Z7522,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z227 65),Z4416,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1472 29),Z5648,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2320 109),(R Z6778 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3206,(R (R Z7747 u64 64) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R Z563 u76 76),Z4615,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z5869 u60 60) u124 124),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2515 113),(R Z6991 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3493⟩,⟨⟨(R u84 Z967 84),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1852,Z6272,Z1852,Z1852⟩,⟨(R u113 Z2713 113),(R Z7257 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4218,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1327,Z5523,Z1327,Z1327⟩,⟨(R u106 Z2188 106),(R Z6616 u104 104),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2946,(R Z7538 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4470,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1495 93),Z5698,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),Z6843,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3263,Z7776,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4710 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1735,(R Z6000 u104 104),Z1735,Z1735⟩,⟨(R u49 Z2532 49),Z7032,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3563⟩,⟨⟨(R u84 Z1035 84),(R Z5188 u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 Z1906 109),(R Z6372 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,Z7310,Z2769,Z2769⟩,Z3800⟩⟩,⟨⟨⟨Z88,Z4314,Z88,Z88⟩,⟨Z1368,(R (R Z5578 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2235,(R Z6672 u64 64),Z2235,Z2235⟩,⟨Z3012,(R Z7560 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u8 Z366 8),Z4520,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1530 93),(R (R Z5747 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2420 109),Z6863,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3327,(R Z7806 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z776,(R Z5059 u78 78),Z776,Z776⟩,⟨(R u103 Z1796 103),Z6080,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2586 49),Z7138,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3637⟩,⟨⟨(R Z1118 u24 24),Z5271,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1969,Z6432,Z1969,Z1969⟩,⟨Z2786,Z7364,Z2786,Z2786⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4364,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1410,Z5604,Z1410,Z1410⟩,⟨(R u106 Z2279 106),(R Z6730 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3050 u124 124),(R Z7710 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z512,Z4576,Z512,Z512⟩,⟨(R u93 Z1581 93),Z5788,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2480 80),Z6903,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3434,Z7844,Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5106 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1827,Z6200,Z1827,Z1827⟩,⟨Z2626,Z7204,Z2626,Z2626⟩,Z3675⟩,⟨⟨(R Z1170 u24 24),Z5429,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2029 103),Z6534,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2827 103),Z7492,(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R (R Z3963 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4179 u60 60) u78 78) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5495,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u106 Z2174 106),Z6584,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u88 Z2879 88),Z7526,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z247,Z4427,Z247,Z247⟩,⟨(R u29 Z1483 29),Z5653,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),Z6809,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,Z7752,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z569 12),Z4679,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u80 Z1651 80),Z5874,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2519 113),(R Z7001 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3500⟩,⟨⟨(R u84 Z1018 84),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1859,Z6284,Z1859,Z1859⟩,⟨Z2731,(R Z7265 u104 104),Z2731,Z2731⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4238,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1343,(R (R Z5539 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2199,Z6632,Z2199,Z2199⟩,⟨(R (R Z2970 u42 42) u60 60),(R Z7542 u104 104),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u8 Z306 8),Z4498,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u29 Z1501 29),(R (R Z5705 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,Z6849,Z2382,Z2382⟩,⟨Z3298,Z7784,Z3298,Z3298⟩⟩,⟨⟨(R Z693 u16 16),Z4716,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1750,Z6008,Z1750,Z1750⟩,⟨(R u113 Z2552 113),Z7082,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3589⟩,⟨⟨(R u29 Z1050 29),Z5208,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1936,Z6384,Z1936,Z1936⟩,⟨Z2774,Z7314,Z2774,Z2774⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4332,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1378,(R (R Z5584 u60 60) u124 124),Z1378,Z1378⟩,⟨Z2239,(R Z6688 u64 64),Z2239,Z2239⟩,⟨(R Z3023 u60 60),Z7618,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4539,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1553,Z5757,Z1553,Z1553⟩,⟨(R u109 Z2424 109),Z6869,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3335,(R Z7810 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u103 Z1809 103),(R Z6100 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2590 49),(R Z7147 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3644⟩,⟨⟨Z1128,(R (R Z5282 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1975,Z6496,Z1975,Z1975⟩,⟨Z2802,(R Z7371 u104 104),Z2802,Z2802⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4378,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1414,Z5616,Z1414,Z1414⟩,⟨(R u45 Z2299 45),Z6753,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7729 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z522 12),Z4583,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1591 93),(R (R Z5811 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2492 49),(R Z6931 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3455⟩,⟨⟨(R Z907 u20 20),(R Z5113 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1831,Z6220,Z1831,Z1831⟩,⟨(R Z2651 u20 20),Z7208,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3703⟩,⟨⟨(R u88 Z1180 88),(R (R Z5440 u60 60) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u8 Z2046 8),Z6542,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u103 Z2833 103),Z7496,(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R Z4130 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4188 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1286 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2178 106),(R Z6598 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2893,(R Z7530 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u8 Z262 8),Z4436,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1487 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z6832,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3234 u64 64),Z7761,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4684 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5964,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),(R Z7009 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3506⟩,⟨⟨(R u84 Z1023 84),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1866 u104 104),Z6350,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2748,(R (R Z7271 u64 64) u104 104),Z2748,Z2748⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4243 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1353,Z5553,Z1353,Z1353⟩,⟨Z2215,Z6648,Z2215,Z2215⟩,⟨(R u106 Z2982 106),Z7546,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4504 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1505 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),Z6854,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3305,(R Z7796 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4723 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1761,Z6020,Z1761,Z1761⟩,⟨(R u113 Z2556 113),(R Z7087 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3614⟩,⟨⟨(R u93 Z1076 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1945,(R Z6400 u64 64),Z1945,Z1945⟩,⟨Z2778,(R Z7319 u64 64),Z2778,Z2778⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4347,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1396,Z5588,Z1396,Z1396⟩,⟨Z2247,(R Z6708 u64 64),Z2247,Z2247⟩,⟨Z3042,Z7695,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z447 65),Z4546,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1557 29),(R (R Z5776 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6876,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3385,Z7820,Z3385,Z3385⟩⟩,⟨⟨Z830,(R Z5093 u78 78),Z830,Z830⟩,⟨Z1819,Z6148,Z1819,Z1819⟩,⟨(R u113 Z2604 113),(R Z7169 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3653⟩,⟨⟨(R u88 Z1135 88),(R (R Z5307 u60 60) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u103 Z2020 103),Z6508,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2813 u39 39),(R Z7382 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩,Z3879⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4388,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1440,(R (R Z5622 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u45 Z2312 45),Z6758,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7735,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z555,Z4602,Z555,Z555⟩,⟨(R u93 Z1595 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),Z6950,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3462⟩,⟨⟨(R u84 Z924 84),(R Z5123 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1835,Z6238,Z1835,Z1835⟩,⟨(R u84 Z2661 84),Z7241,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3722⟩,⟨⟨Z1190,Z5452,Z1190,Z1190⟩,⟨Z2083,Z6552,Z2083,Z2083⟩,⟨Z2843,Z7513,Z2843,Z2843⟩,(R Z4136 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25528 ok25528)
