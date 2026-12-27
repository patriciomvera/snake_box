import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s34628 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3383707) (lf 1153035865627951152) (lf 155653)) (node (lf 1026919682631049378) (lf 900827140743299136) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1548461) (lf 7379562416274619760686) (lf 1548461) (lf 1548461)) (node (lf 15101305045) (lf 6789140484234552836104) (lf 15101305045) (lf 15101305045))) (node (node (lf 110511187370119) (lf 3260743) (lf 8707908152260916215888) (lf 110511187370119)) (node (lf 103915728511141) (lf 8264825971336519286800) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486466154191170060422) (lf 8265060179407863906358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 7674521152677973508110) (lf 7986798663) (lf 7986798663))) (node (node (lf 5435957263) (lf 3473789) (lf 5435957263) (lf 5435957263)) (node (lf 106114751783085) (lf 9371954874934276915216) (lf 106114751783085) (lf 106114751783085)) (node (lf 121509793800333) (lf 1130531058946473992) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976881) (lf 7305649325995941199894) (lf 7449976881) (lf 7449976881))) (node (node (lf 819738705199775878) (lf 1008889885857439768) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 100617327796375) (lf 6641611587432091074604) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443416787) (lf 1130531061630828592) (lf 16443416787) (lf 16443416787)) (node (lf 17248985321) (lf 8707691955289546227748) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1335443) (lf 3440927) (lf 7674737348549831868472) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1135014321366990912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114341567) (lf 9371864819434403758126) (lf 17114341567) (lf 17114341567)) (node (lf 15101321425) (lf 8707655911099364409352) (lf 15101321425) (lf 15101321425))) (node (node (lf 13624270987) (lf 3375445) (lf 1153056760375722092) (lf 13624270987)) (node (lf 61026184060971) (lf 7379481334988652527632) (lf 61026184060971) (lf 61026184060971)) (node (lf 13490512069) (lf 8265060184905422045248) (lf 13490512069) (lf 13490512069)) (node (lf 128108541542600) (lf 8781442890692871716878) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114908697043081) (lf 878297594512916496) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282388627) (lf 7379481339386699038744) (lf 12282388627) (lf 12282388627)) (node (lf 1504246260973486094) (lf 1130494775464869902) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16577896691) (lf 7305739397988488773654) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825410057) (lf 864785690951942188) (lf 3825410057) (lf 3825410057)) (node (lf 4362543157) (lf 8264952087519248678956) (lf 4362543157) (lf 4362543157)) (node (lf 14430134471) (lf 1130531062973005892) (lf 14430134471) (lf 14430134471)) (node (lf 2056435) (lf 1153049058962374692) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074117765) (lf 3440943) (lf 8560181070686570725444) (lf 11074117765)) (node (lf 7046733833) (lf 1144026463994478659) (lf 7046733833) (lf 7046733833)) (node (lf 1153027620231151800) (lf 7527136372163099492404) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 7674737322161552801800) (lf 1892547) (lf 1892547))) (node (node (lf 112709673787525) (lf 3318163) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403519221927) (lf 7379517363785671557136) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035209) (lf 8265096218100487585864) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792233005) (lf 7674521155976508391444) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 945853788350218387) (lf 963849490866397200) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93091568025198314593222676) (lf 7379517368183718068248) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223437) (lf 1130531059751780372) (lf 6510223437) (lf 6510223437)) (node (lf 16980549813) (lf 1153030366324899862) (lf 16980549813) (lf 16980549813))) (node (node (lf 14765490324) (lf 1008901984982138926) (lf 14765490324) (lf 14765490324)) (node (lf 499763) (lf 8265042159511796252716) (lf 499763) (lf 499763)) (node (lf 15101239449) (lf 1130533264412213352) (lf 15101239449) (lf 15101239449)) (node (lf 1720444884832075838) (lf 8707745999584586399782) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 10134560903) (lf 3473723) (lf 1153052359644790852) (lf 10134560903)) (node (lf 15771984011) (lf 1135030264486920288) (lf 15771984011) (lf 15771984011)) (node (lf 97926681079912863791333380) (lf 8265105214304626065460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 9003074032256896827400) (lf 15638241477) (lf 15638241477))) (node (node (lf 385039) (lf 3482023) (lf 385039) (lf 385039)) (node (lf 4362477615) (lf 8265042144118633463824) (lf 4362477615) (lf 4362477615)) (node (lf 59928820162573) (lf 9298167936022699835476) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927727) (lf 7305793440084505690132) (lf 7449927727) (lf 7449927727))) (node (node (lf 12147925125) (lf 819744752580083736) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 8265042148516679974936) (lf 1499191) (lf 1499191)) (node (lf 5839151123) (lf 1130534359360454692) (lf 5839151123) (lf 5839151123)) (node (lf 17114783927) (lf 8560036937906308562980) (lf 17114783927) (lf 17114783927))) (node (node (lf 1297089473536000016) (lf 1135006073083625524) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 2056363) (lf 9371954890327439704108) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 7305577260705321746440) (lf 1810635) (lf 1810635)) (node (lf 17249050817) (lf 8781478938181588418608) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 1153049059767681072) (lf 1106053)) (node (lf 1368103) (lf 954868685058244672) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 8265006131814288850990) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 8781388844198808289288) (lf 14832804045) (lf 14832804045))) (node (node (lf 684626317392527492) (lf 3375437) (lf 8781713142954398154832) (lf 684626317392527492)) (node (lf 130304007577741) (lf 6641602564839673528336) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259987013) (lf 8265105215404137693238) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 6789140487533087719438) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435957261) (lf 3383707) (lf 5435957261) (lf 5435957261)) (node (lf 105564995961004) (lf 6715389545532692463640) (lf 105564995961004) (lf 105564995961004)) (node (lf 8117504253868195217548) (lf 1130538755527983112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315726417) (lf 6494001593950499291158) (lf 7315726417) (lf 7315726417))) (node (node (lf 963870386017198214) (lf 1134990677302861848) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653869361651925158) (lf 7527055302971760164908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295802005) (lf 140754334122032) (lf 14295802005) (lf 14295802005)) (node (lf 16443580601) (lf 7674728330355460833316) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 872488965) (lf 3211553) (lf 8560226100085774745656) (lf 872488965)) (node (lf 7046750245) (lf 1008916278633300040) (lf 7046750245) (lf 7046750245)) (node (lf 1144019871287656622) (lf 8265105211006091182126) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 17248821457) (lf 7305739390291907379208) (lf 17248821457) (lf 17248821457))) (node (node (lf 42334217707533) (lf 3359063) (lf 42334217707533) (lf 42334217707533)) (node (lf 25841409253391) (lf 8264925050528321617936) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035271) (lf 8265096213702441074752) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 7674737325460087685134) (lf 15906726091) (lf 15906726091))) (node (node (lf 936828446616682632) (lf 819734301515366416) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339638579237) (lf 8264925054926368129048) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448841) (lf 1130511268139532302) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 8781478923887937257494) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462601) (lf 918841537910636588) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 7379517379178834346028) (lf 106115288719541) (lf 106115288719541)) (node (lf 16577650887) (lf 1130517868967493702) (lf 16577650887) (lf 16577650887)) (node (lf 14020088513050675347516) (lf 1153052357497307172) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13221798021) (lf 3375413) (lf 8560226106682844512324) (lf 13221798021)) (node (lf 7046897673) (lf 1008922875703066708) (lf 7046897673) (lf 7046897673)) (node (lf 565315) (lf 9298023803242437673012) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1153030365385375752) (lf 1925283) (lf 1925283))) (node (node (lf 11610988677) (lf 3473761) (lf 11610988677) (lf 11610988677)) (node (lf 131403384938639) (lf 8264961079325340647440) (lf 131403384938639) (lf 131403384938639)) (node (lf 630859) (lf 9372081006510169096264) (lf 630859) (lf 630859)) (node (lf 139104127590573) (lf 7305649324896429572116) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10182981044251920580612) (lf 1008913528579162128) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916265447589) (lf 9297978751853001097240) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223377) (lf 1130500273559961622) (lf 6510223377) (lf 6510223377)) (node (lf 9298262528114529304756) (lf 9076734915458884042774) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 516119) (lf 819754099167117364) (lf 516119) (lf 516119)) (node (lf 417835) (lf 7896125292435443646508) (lf 417835) (lf 417835)) (node (lf 1843401) (lf 140754334580840) (lf 1843401) (lf 1843401)) (node (lf 9445881521099734106334) (lf 1153035864956862502) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 8781587036667273412678) (lf 11208351879)) (node (lf 26941055082509) (lf 1144037463741677664) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412634141899923931268) (lf 7379562420672666271798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 6051171644292049518604) (lf 15906676901) (lf 15906676901))) (node (node (lf 79174434898054) (lf 3309941) (lf 79174434898054) (lf 79174434898054)) (node (lf 4362477615) (lf 7896125277042280857616) (lf 4362477615) (lf 4362477615)) (node (lf 100344827885064449117683724) (lf 9371954913417183887446) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735147) (lf 7674737328758622568468) (lf 8523735147) (lf 8523735147))) (node (node (lf 1237015) (lf 878307490654584856) (lf 1237015) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 7896125281440327368728) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 1130511269750145062) (lf 1744981) (lf 1744981)) (node (lf 135805995245751) (lf 7231916400593078714404) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351843) (lf 918834390481076278) (lf 1351843) (lf 1351843)) (node (lf 4362575917) (lf 7527082325669036064814) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 1153002877594271752) (lf 2056415) (lf 2056415)) (node (lf 3162371) (lf 8560172052492199690288) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 9003083061446384140336) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 963875879145463872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309039) (lf 7822320302841473335342) (lf 4228309039) (lf 4228309039)) (node (lf 1810637) (lf 8560036922513145774088) (lf 1810637) (lf 1810637))) (node (node (lf 900803498022609030) (lf 3490125) (lf 8781713156148537688168) (lf 900803498022609030)) (node (lf 6936768500368374268044) (lf 7822194185559232315408) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259986953) (lf 7527172407557188288576) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 8560027918612425900046) (lf 16040911015) (lf 16040911015))) (node (node (lf 82209907429028706310520840) (lf 3506559) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 105564995944592) (lf 7822194189957278826520) (lf 105564995944592) (lf 105564995944592)) (node (lf 8707854109071898083468) (lf 1130500272888872972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657385143260479536) (lf 6789194535126662774806) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 13745439023113) (lf 1144003925751349272) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 9297942734051098345516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 1130531062167699512) (lf 1761367) (lf 1761367)) (node (lf 2105529) (lf 1153030367264423972) (lf 2105529) (lf 2105529)))) (node (node (node (lf 2483134469) (lf 3375405) (lf 8707908139066776682552) (lf 2483134469)) (node (lf 3825524745) (lf 954875276826345539) (lf 3825524745) (lf 3825524745)) (node (lf 106115691389105) (lf 9371954891426951331886) (lf 106115691389105) (lf 106115691389105)) (node (lf 106994141370981130044981282) (lf 8781478916191355863048) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887797121270329483268) (lf 3490135) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91277957943850287122169894) (lf 7379508356586416799760) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027399365) (lf 9298122889031309770816) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023324234301610) (lf 1153035863346249742) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 900799095143686160) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 7084360455804573614104) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223433) (lf 1130531059349127182) (lf 6510223433) (lf 6510223433)) (node (lf 68727329300565) (lf 7674728322658879438870) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10268876937) (lf 1008913530458210348) (lf 10268876937) (lf 10268876937)) (node (lf 12953526455) (lf 7379562415175108132908) (lf 12953526455) (lf 12953526455)) (node (lf 1761493) (lf 1130538759688732742) (lf 1761493) (lf 1761493)) (node (lf 9445872513900345131228) (lf 8707655927592038826022) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 1153035866970128452) (lf 2617319431)) (node (lf 7181017131) (lf 1144030864524427348) (lf 7181017131) (lf 7181017131)) (node (lf 1614019) (lf 8265042163909842763828) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 9076734907762302648328) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3195235) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 7527136352371890192400) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980235) (lf 9371900864724097204300) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 8560081965106489327636) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268876947) (lf 1143993478645309456) (lf 10268876947) (lf 10268876947)) (node (lf 103915996881045) (lf 7822284261949826400280) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 1130534358420930582) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826975031351) (lf 9076861016248450646038) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 794649) (lf 900827139937992756) (lf 794649) (lf 794649)) (node (lf 1548467) (lf 7896161321232462676012) (lf 1548467) (lf 1548467)) (node (lf 1008923978503880856) (lf 140754334613612) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 9408965512754617893054) (lf 9003074048749571244070) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 8781695123058330501190) (lf 13356032135)) (node (lf 90673421184014633310388236) (lf 6420151563962208682000) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5839069255) (lf 8265006136212335362102) (lf 5839069255) (lf 5839069255)) (node (lf 9003074085041038983332) (lf 8707691942095406694412) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95667109314694) (lf 3342711) (lf 95667109314694) (lf 95667109314694)) (node (lf 401453) (lf 7896161305839299887120) (lf 401453) (lf 401453)) (node (lf 114912724082885) (lf 1130485978969063432) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654017663206) (lf 8707800032884510294036) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 5838921751) (lf 918823944382414872) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730988573316399126) (lf 8265096191712208519192) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327135043605) (lf 1130533259983028262) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023669) (lf 8707655926492527198244) (lf 2023669) (lf 2023669))) (node (node (lf 1351717) (lf 1008906383028650038) (lf 1351717) (lf 1351717)) (node (lf 8389107757) (lf 9371756733043346669614) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967398977738) (lf 7674521149379438624776) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3260675) (lf 7674737344151785357360) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 8560172056890246201400) (lf 1597575)) (node (lf 819750800901554310) (lf 1008911876090257472) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8523341871) (lf 7822338317239982850094) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 7231916385199915925512) (lf 17114587351) (lf 17114587351))) (node (node (lf 9597722763) (lf 3440975) (lf 9076870070726705397868) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 9371720687753653223440) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 9298059838636526469184) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 1153011674090078222) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97316511015049) (lf 878285499884830736) (lf 97316511015049) (lf 97316511015049)) (node (lf 7717969971) (lf 9371720692151699734552) (lf 7717969971) (lf 7717969971)) (node (lf 7449747471) (lf 1130534357749841932) (lf 7449747471) (lf 7449747471)) (node (lf 1657384043480219696) (lf 8707655918795945803798) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 31337759301641) (lf 819749701120606252) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813337) (lf 7379508371979579588652) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426780905495) (lf 140754334187576) (lf 65426780905495) (lf 65426780905495)) (node (lf 1040507) (lf 9002947946860493013028) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10000343173) (lf 3506477) (lf 9076861034940148318264) (lf 10000343173)) (node (lf 3288637449) (lf 1008918479804039244) (lf 3288637449) (lf 3288637449)) (node (lf 141300197728433) (lf 7896026217641687826484) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876163) (lf 8560172030501967134728) (lf 1876163) (lf 1876163))) (node (node (lf 13758472331) (lf 3440987) (lf 13758472331) (lf 13758472331)) (node (lf 97318524510375) (lf 8264952072126085890064) (lf 97318524510375) (lf 97318524510375)) (node (lf 13490495625) (lf 9372081002112122585152) (lf 13490495625) (lf 13490495625)) (node (lf 8389501005) (lf 9076861011850404134926) (lf 8389501005) (lf 8389501005))) (node (node (lf 10134659219) (lf 918841536031588368) (lf 10134659219) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 8264952076524132401176) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223377) (lf 1130538755930636302) (lf 6510223377) (lf 6510223377)) (node (lf 16443662517) (lf 1153029266813255702) (lf 16443662517) (lf 16443662517))) (node (node (lf 12684796045) (lf 1144008871808360492) (lf 12684796045) (lf 12684796045)) (node (lf 12416622745) (lf 8265006130714777223212) (lf 12416622745) (lf 12416622745)) (node (lf 1761481) (lf 1130534362313244752) (lf 1761481) (lf 1761481)) (node (lf 9335178535360133824700) (lf 8560118003799113007142) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617434119) (lf 3506487) (lf 1153049061109858372) (lf 2617434119)) (node (lf 11611234443) (lf 1135024762163740739) (lf 11611234443) (lf 11611234443)) (node (lf 1613893) (lf 9298077846437966217268) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 9003056017858387312648) (lf 7315693637) (lf 7315693637))) (node (node (lf 3154239499) (lf 3285391) (lf 3154239499) (lf 3154239499)) (node (lf 3288719405) (lf 9298023783451228373008) (lf 3288719405) (lf 3288719405)) (node (lf 59928551710789) (lf 9298167931624653324364) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 7674674278363839266836) (lf 1957999) (lf 1957999))) (node (node (lf 10268876933) (lf 774708756306296856) (lf 10268876933) (lf 10268876933)) (node (lf 9002857885867424759956) (lf 9371810764144247308312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008921229187940496) (lf 1130504672546062372) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114783987) (lf 6494001601647080685604) (lf 17114783987) (lf 17114783987))) (node (node (lf 4362280977) (lf 963869287243235380) (lf 4362280977) (lf 4362280977)) (node (lf 1564843) (lf 8265105209906579554348) (lf 1564843) (lf 1564843)) (node (lf 1007691) (lf 8559928836122088685576) (lf 1007691) (lf 1007691)) (node (lf 17249067233) (lf 7305739412282139934768) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4899151881) (lf 3293509) (lf 8781713137456840015942) (lf 4899151881)) (node (lf 130304007577771) (lf 7379382255796850196496) (lf 130304007577771) (lf 130304007577771)) (node (lf 127008023044231) (lf 7896107283534492270646) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274535) (lf 1153051256375050252) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175854093) (lf 3375485) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477585) (lf 8265105194513416765456) (lf 4362477585) (lf 4362477585)) (node (lf 121510062301381) (lf 1130504670667014152) (lf 121510062301381) (lf 121510062301381)) (node (lf 139654017630382) (lf 1153051256911921172) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 100615582834823) (lf 954846689523949592) (lf 100615582834823) (lf 100615582834823)) (node (lf 105015777091735) (lf 9371909843336049639448) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544308434414017740820) (lf 1130504673351368752) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249001657) (lf 1153018272636338212) (lf 17249001657) (lf 17249001657))) (node (node (lf 99517413499013) (lf 1135007169977540662) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980123837) (lf 7896026214343152943150) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 9076473698983914684424) (lf 8389402717) (lf 8389402717)) (node (lf 3416479) (lf 1153030368069730352) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548875) (lf 3178761) (lf 8707908134668730171440) (lf 548875)) (node (lf 1026915284114751620) (lf 918839888039215168) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16980091053) (lf 7527136368864564609070) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 7674584199774221926408) (lf 15101305037) (lf 15101305037))) (node (node (lf 84122371432581) (lf 3342663) (lf 8781695128555888640080) (lf 84122371432581)) (node (lf 97318390243469) (lf 9297843639466133225488) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575395639430) (lf 9298077847537477845046) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 8781325797102559870990) (lf 7986798631) (lf 7986798631))) (node (node (lf 1140957193) (lf 3506557) (lf 1140957193) (lf 1140957193)) (node (lf 97318524526737) (lf 9372080975723843518480) (lf 97318524526737) (lf 97318524526737)) (node (lf 130305886822541) (lf 1130533257969762312) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944145) (lf 7674584207470803320854) (lf 7449944145) (lf 7449944145))) (node (node (lf 963853893275631750) (lf 1008895936929988632) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135801968418983) (lf 6715398563727063498796) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295916693) (lf 1130533260654116912) (lf 14295916693) (lf 14295916693)) (node (lf 2105589) (lf 8781478931584518651940) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1597587) (lf 3473695) (lf 8560181064089500958776) (lf 1597587)) (node (lf 3288653861) (lf 1144019869408149568) (lf 3288653861) (lf 3288653861)) (node (lf 12819292335) (lf 8265096203806836424750) (lf 12819292335) (lf 12819292335)) (node (lf 17248821471) (lf 8781442887394336833544) (lf 17248821471) (lf 17248821471))) (node (node (lf 909820592747806859) (lf 3391829) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 26941189316623) (lf 7527055287578597376016) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147973) (lf 9298077853035035983936) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 1153018271159943182) (lf 7449976939) (lf 7449976939))) (node (node (lf 114910844559501) (lf 810737552788455440) (lf 114910844559501) (lf 114910844559501)) (node (lf 16308953267) (lf 7527055291976643887128) (lf 16308953267) (lf 16308953267)) (node (lf 1504262754050588686) (lf 1130500273023090702) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16443662547) (lf 7674674279463350894614) (lf 16443662547) (lf 16443662547))) (node (node (lf 84122774184073) (lf 878307491996762156) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542169) (lf 9297969755648862617644) (lf 35737953542169) (lf 35737953542169)) (node (lf 14430134423) (lf 1130533261996294212) (lf 14430134423) (lf 14430134423)) (node (lf 2056427) (lf 9003074047650059616292) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221601413) (lf 3457327) (lf 8707755023276515573828) (lf 13221601413)) (node (lf 3825606665) (lf 1144026468625399884) (lf 3825606665) (lf 3825606665)) (node (lf 1153027620231151792) (lf 7822284277342989189172) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892515) (lf 8560181037701221892104) (lf 1892515) (lf 1892515))) (node (node (lf 11611021453) (lf 3375457) (lf 11611021453) (lf 11611021453)) (node (lf 105015240155279) (lf 7527091316375616405520) (lf 105015240155279) (lf 105015240155279)) (node (lf 15638012041) (lf 9371900862525073948744) (lf 15638012041) (lf 15638012041)) (node (lf 139104127639757) (lf 8707538824106122330132) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1220629) (lf 963877532305375248) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 7527091320773662916632) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395921) (lf 1130533258775068692) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443547829) (lf 8560226081394077073430) (lf 16443547829) (lf 16443547829))) (node (node (lf 14765490316) (lf 1008913530592428078) (lf 14765490316) (lf 14765490316)) (node (lf 499755) (lf 9298059827641410191404) (lf 499755) (lf 499755)) (node (lf 1745097) (lf 1130534363923857512) (lf 1745097) (lf 1745097)) (node (lf 14093884496544902529086) (lf 8707755006783841157158) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 9076897070334237114436) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 1144037459110920227) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115941660810297348) (lf 9298122882434240004148) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 9076861008551869251592) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387275) (lf 3506545) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288719377) (lf 9298059812248247402512) (lf 3288719377) (lf 3288719377)) (node (lf 59928551661581) (lf 9371954912317672259668) (lf 59928551661581) (lf 59928551661581)) (node (lf 1040495) (lf 7674728321559367811092) (lf 1040495) (lf 1040495))) (node (node (lf 14295408773) (lf 819738699561877528) (lf 14295408773) (lf 14295408773)) (node (lf 65424767508519) (lf 9298059816646293913624) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309215443) (lf 140754334023716) (lf 16309215443) (lf 16309215443)) (node (lf 16577781943) (lf 8707610890496253411364) (lf 16577781943) (lf 16577781943))) (node (node (lf 303139) (lf 1144013272338382900) (lf 303139) (lf 303139)) (node (lf 1126004373065187498) (lf 9372080991117006307372) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056413) (lf 7674512142180183867400) (lf 2056413) (lf 2056413)) (node (lf 141304224555201) (lf 1153022671488221232) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 8781713125362212110384) (lf 1138821)) (node (lf 3691372583) (lf 954868679756505152) (lf 3691372583) (lf 3691372583)) (node (lf 4362592303) (lf 9298023799943902789678) (lf 4362592303) (lf 4362592303)) (node (lf 16980353237) (lf 1153011673687425032) (lf 16980353237) (lf 16980353237))) (node (node (lf 7379382255801213173892) (lf 3391821) (lf 9076861048134287851600) (lf 7379382255801213173892)) (node (lf 103915460010125) (lf 7084324422609508073488) (lf 103915460010125) (lf 103915460010125)) (node (lf 40136939708425) (lf 9298167919530025418806) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 7231862345302922264590) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398541) (lf 3408255) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318457409680) (lf 7084324427007554584600) (lf 97318457409680) (lf 97318457409680)) (node (lf 8707800064226900869260) (lf 140754333794312) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315726385) (lf 6789149499130388987926) (lf 7315726385) (lf 7315726385))) (node (node (lf 963870385950048390) (lf 1134996726496591896) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 7822203208151649861676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443416725) (lf 1130511270958104632) (lf 16443416725) (lf 16443416725)) (node (lf 2007225) (lf 7674737337554715590692) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 8707800052675719594040) (lf 1409359877)) (node (lf 3825606695) (lf 1008916280780783688) (lf 3825606695) (lf 3825606695)) (node (lf 1581121) (lf 9298122879135705120814) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 7674674271766769500168) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42334217674757) (lf 3408215) (lf 42334217674757) (lf 42334217674757)) (node (lf 61026049810447) (lf 9297942718657935556624) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455614601) (lf 9298113881832055013440) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726059) (lf 8707754993589701623822) (lf 15906726059) (lf 15906726059))) (node (node (lf 936845489248256140) (lf 864780748316999696) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 31339638579221) (lf 9297942723055982067736) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223437) (lf 1130512367651176462) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056519836713138) (lf 9076626829067826954262) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893321) (lf 1008900880973791267) (lf 10268893321) (lf 10268893321)) (node (lf 101717107974297) (lf 7822239236948668891180) (lf 101717107974297) (lf 101717107974297)) (node (lf 14430036119) (lf 1130531063107223622) (lf 14430036119) (lf 14430036119)) (node (lf 14020088513050675216444) (lf 6789194543922755797030) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1105927) (lf 3391797) (lf 8707800059272789360708) (lf 1105927)) (node (lf 10920940896786848202788) (lf 1008922871206674499) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 581699) (lf 9371810779537410097204) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 8560226073697495678984) (lf 1990851) (lf 1990851))) (node (node (lf 13758472325) (lf 3490145) (lf 13758472325) (lf 13758472325)) (node (lf 7010555477762724118670) (lf 9297978747454954586128) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7181279307) (lf 7896161338824648720460) (lf 7181279307) (lf 7181279307)) (node (lf 139104127393965) (lf 7674584206371291693076) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10182981059645284720658) (lf 1134996725959720976) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 101716973625493) (lf 9371765728147973521432) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912724066449) (lf 1130511268676403222) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 1153035863883120662) (lf 2023543) (lf 2023543))) (node (node (lf 157234323701774) (lf 864790095440904244) (lf 157234323701774) (lf 157234323701774)) (node (lf 1007659) (lf 8265060173910305767468) (lf 1007659) (lf 1007659)) (node (lf 15101141145) (lf 1130534364192292972) (lf 15101141145) (lf 15101141145)) (node (lf 9445881521099734106302) (lf 8707908129171172032550) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 9076734941847163109446) (lf 13355835527)) (node (lf 59926403915789) (lf 1144052854756982908) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670170696942895236) (lf 7527136373262611120182) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 6789077436038792790028) (lf 16443547845) (lf 16443547845))) (node (node (lf 783705509597364358) (lf 3342709) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3288719377) (lf 8265060158517142978576) (lf 3288719377) (lf 3288719377)) (node (lf 100344827939109294114947084) (lf 9372081014206750490710) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 8560181044298291658772) (lf 8523735087) (lf 8523735087))) (node (node (lf 3691192343) (lf 900809545872900120) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855654) (lf 8265060162915189489688) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135158341) (lf 1130512369261789222) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310323415) (lf 7305703376888051138596) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1368227) (lf 918834384642531382) (lf 1368227) (lf 1368227)) (node (lf 8389140541) (lf 7896017207143898185774) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 6789077433839769534472) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 8707746005082144538672) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3391763) (lf 1153052358302613552) (lf 1138823)) (node (lf 100617059360903) (lf 963877535526600768) (lf 100617059360903) (lf 100617059360903)) (node (lf 516151) (lf 8265042160611307880494) (lf 516151) (lf 516151)) (node (lf 2072797) (lf 8707610875103090622472) (lf 2072797) (lf 2072797))) (node (node (lf 900803498022609028) (lf 3539277) (lf 9076861061328427384936) (lf 900803498022609028)) (node (lf 8707709976289488486564) (lf 7895981161854204739600) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874309) (lf 7822320312737077985344) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 8781388847497343172622) (lf 16577781959) (lf 16577781959))) (node (node (lf 79724190736521) (lf 3539327) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 7895981166252251250712) (lf 1466419) (lf 1466419)) (node (lf 5436432455) (lf 1130512367516958732) (lf 5436432455) (lf 5436432455)) (node (lf 13577299093589848621104) (lf 7305703369191469744150) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 31337759301653) (lf 1143997876692082712) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515577) (lf 9371729710346070769708) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 1130533261190987832) (lf 65426781003847) (lf 65426781003847)) (node (lf 1908921) (lf 8560226089090658467876) (lf 1908921) (lf 1908921)))) (node (node (node (lf 4630618117) (lf 3391789) (lf 8781695115361749106744) (lf 4630618117)) (node (lf 7046897703) (lf 963882476215304259) (lf 7046897703) (lf 7046897703)) (node (lf 141300197744825) (lf 9372080992216517935150) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892581) (lf 9002839845076273135624) (lf 1892581) (lf 1892581))) (node (node (lf 9731940491) (lf 3539287) (lf 9731940491) (lf 9731940491)) (node (lf 91277957880799342247591950) (lf 7527082309176361648144) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128107132035269) (lf 9371909865326282195008) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 8707908115977032499214) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 900827137522073616) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 7379508360984463310872) (lf 64325255864357) (lf 64325255864357)) (node (lf 663625) (lf 1130533258372415502) (lf 663625) (lf 663625)) (node (lf 68727329169461) (lf 8560172038198548529174) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12416393365) (lf 1135001675037114412) (lf 12416393365) (lf 12416393365)) (node (lf 12416639129) (lf 7527136367765052981292) (lf 12416639129) (lf 12416639129)) (node (lf 15101255881) (lf 140754334302278) (lf 15101255881) (lf 15101255881)) (node (lf 9445872513900345131196) (lf 9002803832771928522790) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764803079) (lf 3408183) (lf 8707908145663846449220) (lf 4764803079)) (node (lf 3154468875) (lf 1144030862041055299) (lf 3154468875) (lf 3154468875)) (node (lf 1630403) (lf 9371846808334429126708) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1153035862943596552) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154255887) (lf 3309923) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959783715618958) (lf 7822284257551779889168) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15772246155) (lf 8265105227498765598796) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930401964) (lf 8707655917696434176020) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516071190675) (lf 1144003925214478352) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 7896071238244798824472) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912656949392) (lf 140754333909014) (lf 114912656949392) (lf 114912656949392)) (node (lf 65427854778423) (lf 1153051257046138902) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 532497) (lf 918833285130903604) (lf 532497) (lf 532497)) (node (lf 1548459) (lf 8265096202707324796972) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 140754334629998) (lf 761939) (lf 761939)) (node (lf 17249067261) (lf 9076861025044543668262) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1122313) (lf 3195205) (lf 9003056051943247773766) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 6641512492847125954576) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6912925767) (lf 9298023804341949300790) (lf 6912925767) (lf 6912925767)) (node (lf 1892455) (lf 8560226075896518934540) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 8265096187314162008080) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724082829) (lf 1130493675550572552) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712696983726) (lf 8707908119275567382548) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84023517546404981246148614) (lf 918817891968114712) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 9371900836136794882072) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262509879364) (lf 1130534359494672422) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577896633) (lf 8781442902787499622436) (lf 16577896633) (lf 16577896633))) (node (node (lf 3557138469) (lf 1008906378532118582) (lf 3557138469) (lf 3557138469)) (node (lf 12953559221) (lf 7084369475098456277038) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 8559964864919107715080) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 8560181059691454447664) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3326231) (lf 8707746009480191049784) (lf 1204363)) (node (lf 1035927981531652258) (lf 1008913531800387648) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1040447) (lf 7896125293534955274286) (lf 1040447) (lf 1040447)) (node (lf 139653010940118) (lf 7305703361494888349704) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 11476770955) (lf 3457359) (lf 1153052362329145452) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 6641611572038928285712) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12101424440460528091144) (lf 9371846814931498893376) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1908841) (lf 7674593210272011567118) (lf 1908841) (lf 1908841))) (node (node (lf 114908697059465) (lf 774708755769425936) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282405043) (lf 6641611576436974796824) (lf 12282405043) (lf 12282405043)) (node (lf 5033746447) (lf 140754333827084) (lf 5033746447) (lf 5033746447)) (node (lf 7986913395) (lf 8781442895090918227990) (lf 7986913395) (lf 7986913395))) (node (node (lf 1677893641) (lf 819749694678155308) (lf 1677893641) (lf 1677893641)) (node (lf 4362543159) (lf 7527082324569524437036) (lf 4362543159) (lf 4362543159)) (node (lf 1540295949585891398) (lf 891820486613844036) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 1007723) (lf 9076734923155465437220) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11074084997) (lf 3522861) (lf 1153051259327840312) (lf 11074084997)) (node (lf 7046832165) (lf 1135019267223158860) (lf 7046832165) (lf 7046832165)) (node (lf 141300197695665) (lf 8264961099116549947444) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876131) (lf 8707745983091911983112) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835723) (lf 3473755) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510351) (lf 9297969740255699828752) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595131529) (lf 8265060189303468556360) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389500973) (lf 1153051256509267982) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013707411) (lf 954852740864573456) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 9297969744653746339864) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 663569) (lf 140754333843470) (lf 663569) (lf 663569)) (node (lf 139104664576181) (lf 7674737329858134196246) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14832279693) (lf 810743601377476654) (lf 14832279693) (lf 14832279693)) (node (lf 12953526425) (lf 9298023798844391161900) (lf 12953526425) (lf 12953526425)) (node (lf 14430052505) (lf 1130537660848177232) (lf 14430052505) (lf 14430052505)) (node (lf 2089087) (lf 8707691956389057855526) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 8781713136357328388164) (lf 4764917767)) (node (lf 15772000427) (lf 1144031961552699459) (lf 15772000427) (lf 15772000427)) (node (lf 46734412161093) (lf 9371864822732938641460) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 9076842994153359736840) (lf 7852564549) (lf 7852564549))) (node (node (lf 122891) (lf 3375473) (lf 122891) (lf 122891)) (node (lf 35737416622125) (lf 9371810759746200797200) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551710733) (lf 9371954907919625748556) (lf 59928551710733) (lf 59928551710733)) (node (lf 909419) (lf 8560117993903508357140) (lf 909419) (lf 909419))) (node (node (lf 12147957909) (lf 878296495538143256) (lf 12147957909) (lf 12147957909)) (node (lf 9002839869819446395028) (lf 7527172385566955733016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 1130512369127571492) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 6789149506826970382372) (lf 16577880247) (lf 16577880247))) (node (node (lf 6509764625) (lf 1008905283517022260) (lf 6509764625) (lf 6509764625)) (node (lf 2056383) (lf 9298122878036193493036) (lf 2056383) (lf 2056383)) (node (lf 1558312547454173258) (lf 5534689829625983565832) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 17249067201) (lf 7674674293757002055728) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 79791760533807327459983364) (lf 3342661) (lf 9076861042636729712710) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 7526956208386795044880) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035945575462789314) (lf 8265042165009354391606) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986864231) (lf 6051198666989325418510) (lf 7986864231) (lf 7986864231))) (node (node (lf 44531361898509) (lf 3391869) (lf 44531361898509) (lf 44531361898509)) (node (lf 532529) (lf 9298122862643030704144) (lf 532529) (lf 532529)) (node (lf 130306155323589) (lf 1130511267736879112) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696983726) (lf 6493992586751244533782) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118209782161559) (lf 954870333587488792) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505339063) (lf 9298167903037351002136) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726246480931749908) (lf 1130511270421233712) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023657) (lf 7305739405685070168100) (lf 2023657) (lf 2023657))) (node (node (lf 125906229502117) (lf 1144014371850010678) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 8264961095818015064110) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 1153003977105915912) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 8560226095687728234544) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548883) (lf 3211529) (lf 8781695110963702595632) (lf 548883)) (node (lf 1026919682161262724) (lf 918839882200670272) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 2072765) (lf 7822284274044454305838) (lf 2072765) (lf 2072765)) (node (lf 16980386013) (lf 8560027915313891016712) (lf 16980386013) (lf 16980386013))) (node (node (lf 110510650499205) (lf 3408201) (lf 9076843033735778336848) (lf 110510650499205)) (node (lf 130304007577765) (lf 9371630615761105649680) (lf 130304007577765) (lf 130304007577765)) (node (lf 1646665) (lf 9371864823832450269238) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 6125057700878335901710) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175837705) (lf 3539325) (lf 26939175837705) (lf 26939175837705)) (node (lf 106114751783057) (lf 6420241640352802766872) (lf 106114751783057) (lf 106114751783057)) (node (lf 130306960629901) (lf 1130534357481406472) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449944113) (lf 8781388851895389683734) (lf 7449944113) (lf 7449944113))) (node (node (lf 963870386017198226) (lf 1008889885857701912) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 105015642742935) (lf 7084333445201925619756) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803989) (lf 1130534360165761072) (lf 14832803989) (lf 14832803989)) (node (lf 17248985273) (lf 1153022670682914852) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 9002902921859335503928) (lf 7158066364012550996100)) (node (lf 3825524773) (lf 1144019866924638272) (lf 3825524773) (lf 3825524773)) (node (lf 17114325175) (lf 9298113871936450363438) (lf 17114325175) (lf 17114325175)) (node (lf 15101305041) (lf 1153018270757289992) (lf 15101305041) (lf 15101305041))) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 7822203192758487072784) (lf 61026184060967) (lf 61026184060967)) (node (lf 110514274869385) (lf 9371864829330008408128) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176133265261412394) (lf 1153022669206519822) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 114910844559497) (lf 810727102260609040) (lf 114910844559497) (lf 114910844559497)) (node (lf 8929043885775664726162) (lf 7822203197156533583896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1504262754050555918) (lf 1130504671069667342) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 16443662515) (lf 8560117995003019984918) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462613) (lf 918828892922937388) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825639449) (lf 9371756731943835041836) (lf 3825639449) (lf 3825639449)) (node (lf 14967038151) (lf 1130534361507938372) (lf 14967038151) (lf 14967038151)) (node (lf 2072701) (lf 9076861023945032040484) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074183301) (lf 3506479) (lf 9002902928456405270596) (lf 11074183301)) (node (lf 7046897713) (lf 963886879429279828) (lf 7046897713) (lf 7046897713)) (node (lf 1153027620231119024) (lf 7896071253637961613364) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990891) (lf 8707754990291166740488) (lf 1990891) (lf 1990891))) (node (node (lf 13758505101) (lf 3408225) (lf 13758505101) (lf 13758505101)) (node (lf 131403519221903) (lf 7822239221555506102288) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560226109437932765320) (lf 9298167929425630068808) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127639725) (lf 1153003977911222292) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801155093) (lf 1008895936393117712) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 7896026202248525037592) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448785) (lf 1130534358286712852) (lf 5436448785) (lf 5436448785)) (node (lf 16443416757) (lf 8707800033984021921814) (lf 16443416757) (lf 16443416757))) (node (node (lf 120958896734348) (lf 1135002774548742190) (lf 120958896734348) (lf 120958896734348)) (node (lf 516147) (lf 9371846803936382615596) (lf 516147) (lf 516147)) (node (lf 14295834777) (lf 1130537662458789992) (lf 14295834777) (lf 14295834777)) (node (lf 141304358887615) (lf 8560226090190170095654) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 8560226107782356140102) (lf 13355786375)) (node (lf 1417261) (lf 1144037461594194016) (lf 1417261) (lf 1417261)) (node (lf 8412670172896167502018) (lf 9298167918430513791028) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 1153051256106614792) (lf 16443613413) (lf 16443613413))) (node (node (lf 96216999387271) (lf 3178869) (lf 96216999387271) (lf 96216999387271)) (node (lf 401455) (lf 9371846788543219826704) (lf 401455) (lf 401455)) (node (lf 100344827939109294114947140) (lf 9372081013107238862932) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735087) (lf 8560172037099036901396) (lf 8523735087) (lf 8523735087))) (node (node (lf 14295670933) (lf 864780748853870616) (lf 14295670933) (lf 14295670933)) (node (lf 65424767508503) (lf 9371846792941266337816) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134419) (lf 1130500274633703462) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 1153012775078117412) (lf 16577650871) (lf 16577650871))) (node (node (lf 319523) (lf 1144013269854871604) (lf 319523) (lf 319523)) (node (lf 1548349) (lf 7084360467899201519662) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 8559955857719852957704) (lf 1827027) (lf 1827027)) (node (lf 17248821441) (lf 7305793455477668479024) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 9076861030542101807152) (lf 1204357)) (node (lf 3154436103) (lf 954870336271843392) (lf 3154436103) (lf 3154436103)) (node (lf 532543) (lf 9371810776238875213870) (lf 532543) (lf 532543)) (node (lf 1810645) (lf 6494001586253917896712) (lf 1810645) (lf 1810645))) (node (node (lf 900799099506311300) (lf 3440973) (lf 1153051260938453072) (lf 900799099506311300)) (node (lf 130304812884133) (lf 7379472327789397770256) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874311) (lf 9371954895824997842998) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 7305649321597894688782) (lf 16577847527) (lf 16577847527))) (node (node (lf 3288473609) (lf 3441023) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 7379472332187444281368) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854109071898132620) (lf 1130484879725854732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315529777) (lf 8707610882799672016918) (lf 7315529777) (lf 7315529777))) (node (node (lf 1253401) (lf 1134990677303123992) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 7895990184446622285868) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 1130512370469748792) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105577) (lf 8560181053094384680996) (lf 2105577) (lf 2105577)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 8781587028970692018232) (lf 4630585349)) (node (lf 3288653833) (lf 1135017065582231619) (lf 3288653833) (lf 3288653833)) (node (lf 4362543153) (lf 9371909855430677545006) (lf 4362543153) (lf 4362543153)) (node (lf 827427) (lf 8560117987306438590472) (lf 827427) (lf 827427))) (node (node (lf 9887797105876965343236) (lf 3424599) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 61026049777679) (lf 9371729694952907980816) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490512009) (lf 9371900858127027437632) (lf 13490512009) (lf 13490512009)) (node (lf 16040943819) (lf 8560226076996030562318) (lf 16040943819) (lf 16040943819))) (node (node (lf 936845489248256136) (lf 864770297789153296) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64325255864371) (lf 9371729699350954491928) (lf 64325255864371) (lf 64325255864371)) (node (lf 663629) (lf 936826796073680910) (lf 663629) (lf 663629)) (node (lf 2007157) (lf 1153022669743390742) (lf 2007157) (lf 2007157))) (node (node (lf 12416393367) (lf 1008900885470511148) (lf 12416393367) (lf 12416393367)) (node (lf 12416639157) (lf 7896026213243641315372) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 1130533262130511942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050138345532) (lf 7674638259462424887334) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 8781587035567761784900) (lf 1006706695)) (node (lf 1400875) (lf 1008922877850550356) (lf 1400875) (lf 1400875)) (node (lf 614467) (lf 7527172400960118521908) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 8707800026287440527368) (lf 1990819) (lf 1990819))) (node (node (lf 13758734477) (lf 3514795) (lf 13758734477) (lf 13758734477)) (node (lf 8781505959783715651750) (lf 9371765723749927010320) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5167996939) (lf 8265096220299510841420) (lf 5167996939) (lf 5167996939)) (node (lf 1135037413930598604) (lf 6494001592850987663380) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 83418980840614172431630340) (lf 1134986279256612880) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 7379562404179991855128) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556881) (lf 1130512368188047382) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826975260759) (lf 8707908120375079010326) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 204817) (lf 864790088998453300) (lf 204817) (lf 204817)) (node (lf 11585104751533025017898) (lf 9298077842039919706156) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1843353) (lf 1130537662727225452) (lf 1843353) (lf 1843353)) (node (lf 9445881521099733975230) (lf 1153049059096592422) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 1153035867104346182) (lf 11208417415)) (node (lf 90671650296583557193433100) (lf 1144052852273938499) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8412670172895966150788) (lf 7822284278442500816950) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 7305649320498383061004) (lf 16443547813) (lf 16443547813))) (node (node (lf 95667176464522) (lf 3211639) (lf 95667176464522) (lf 95667176464522)) (node (lf 4362477613) (lf 9298077826646756917264) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939107644646129676) (lf 9372081019704308629600) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203773485231) (lf 8707754996888236507156) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838675991) (lf 900803493190197272) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 9298077831044803428376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 46734814781461) (lf 1130517866820010022) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204310192311) (lf 7674638258362913259556) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1400995) (lf 954863187500105782) (lf 1400995) (lf 1400995)) (node (lf 4094074925) (lf 8264952088618760306734) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 7231799291609604079624) (lf 2056403) (lf 2056403)) (node (lf 3195139) (lf 8781532981377116962864) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 7305793459875714990136) (lf 1204359)) (node (lf 127005875364007) (lf 1008911876090232867) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523341879) (lf 9298059828740921819182) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 1153012773199069192) (lf 15101321431) (lf 15101321431))) (node (node (lf 1006739467) (lf 3359055) (lf 1153051262549065832) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 8264916043329066860560) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120437257) (lf 7896107289032050409536) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 9002749776382260445198) (lf 16577781927) (lf 16577781927))) (node (node (lf 97316511015053) (lf 734170311808974864) (lf 97316511015053) (lf 97316511015053)) (node (lf 3691421747) (lf 8264916047727113371672) (lf 3691421747) (lf 3691421747)) (node (lf 7449747527) (lf 1130517865075179532) (lf 7449747527) (lf 7449747527)) (node (lf 1657385143260282928) (lf 7674638250666331865110) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1677910025) (lf 783720904101576748) (lf 1677910025) (lf 1677910025)) (node (lf 35737953558581) (lf 6715425585324827770924) (lf 35737953558581) (lf 35737953558581)) (node (lf 47834326425623) (lf 1130534360702631992) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153056760913526968) (lf 8707800041680603316260) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 4630683653) (lf 3440941) (lf 1153049060304551992) (lf 4630683653)) (node (lf 7046750217) (lf 1008918477656555596) (lf 7046750217) (lf 7046750217)) (node (lf 141300197744817) (lf 7084369478396991160372) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925349) (lf 1153022668803866632) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 3359067) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943850287122169870) (lf 7822230214356251344912) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455598217) (lf 9298167925027583557696) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742797) (lf 1153049057485979662) (lf 7315742797) (lf 7315742797))) (node (node (lf 5570224147) (lf 918823943845543952) (lf 5570224147) (lf 5570224147)) (node (lf 64325255864341) (lf 7527082313574408159256) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436416017) (lf 1071934784895041550) (lf 5436416017) (lf 5436416017)) (node (lf 13724904574675183108148) (lf 8707745990788493377558) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12416393353) (lf 1135014320024813612) (lf 12416393353) (lf 12416393353)) (node (lf 106115288703129) (lf 7822284272944942678060) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843415) (lf 1130531063778312272) (lf 1843415) (lf 1843415)) (node (lf 9445872513900345000124) (lf 1153018272770555942) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1543626759) (lf 3424567) (lf 8781695121958818873412) (lf 1543626759)) (node (lf 7181033515) (lf 1008923970718318659) (lf 7181033515) (lf 7181033515)) (node (lf 1663171) (lf 7896125296833490157620) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 8707908112678497615880) (lf 7047258181) (lf 7047258181))) (node (node (lf 139279) (lf 3342691) (lf 139279) (lf 139279)) (node (lf 8781505959233624260750) (lf 7896071233846752313360) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1053954476615417994) (lf 9298122895628379537484) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298226494919463764140) (lf 7231952420594004721684) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12147925139) (lf 1143993478645571600) (lf 12147925139) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 8265006119719660945432) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734800) (lf 1130494776941264932) (lf 123159329734800) (lf 123159329734800)) (node (lf 13798732086116386390070) (lf 1153052356557783062) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 794641) (lf 954862082686738484) (lf 794641) (lf 794641)) (node (lf 2056381) (lf 9298113870836938735660) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 140754334679156) (lf 761931) (lf 761931)) (node (lf 141304359002337) (lf 1153051258119880742) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4899020805) (lf 3227973) (lf 9076843028238220197958) (lf 4899020805)) (node (lf 90673421238059478307602444) (lf 6715299469142098378768) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5839052807) (lf 9371810780636921724982) (lf 5839052807) (lf 5839052807)) (node (lf 7449944167) (lf 8707908114877520871436) (lf 7449944167) (lf 7449944167))) (node (node (lf 9346855575561) (lf 3187075) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477613) (lf 9298113855443775946768) (lf 4362477613) (lf 4362477613)) (node (lf 112713566560397) (lf 1130494775062216712) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 9003074038853966594068) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615582834835) (lf 918841536568459288) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669491) (lf 8265105198911463276568) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544200348022960848916) (lf 1130538757541249062) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17249001705) (lf 9002803831672416895012) (lf 17249001705) (lf 17249001705))) (node (node (lf 6778363941) (lf 1008913531129298998) (lf 6778363941) (lf 6778363941)) (node (lf 12953559213) (lf 7379517380278345973806) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 8707538817509052563464) (lf 6510321749) (lf 6510321749)) (node (lf 3318163) (lf 8707755012281399296048) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335435) (lf 3359007) (lf 9002893914660080746552) (lf 1335435)) (node (lf 1035923583015338118) (lf 1135012670153392192) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575607) (lf 8265060175009817395246) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 7674638242969750470664) (lf 1843297) (lf 1843297))) (node (node (lf 13624254603) (lf 3490127) (lf 9076897092324469669996) (lf 13624254603)) (node (lf 1433647) (lf 6715398548333900709904) (lf 1433647) (lf 1433647)) (node (lf 12101532530700077006856) (lf 7822338327135587500096) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 860233) (lf 1153012773601722382) (lf 860233) (lf 860233))) (node (node (lf 114910844559503) (lf 774698305241579536) (lf 114910844559503) (lf 114910844559503)) (node (lf 12148170899) (lf 6715398552731947221016) (lf 12148170899) (lf 12148170899)) (node (lf 7449665551) (lf 1130485979371716622) (lf 7449665551) (lf 7449665551)) (node (lf 7852679251) (lf 1153018271696814102) (lf 7852679251) (lf 7852679251))) (node (node (lf 3825410069) (lf 864785690750451747) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558553) (lf 7822230229749414133804) (lf 35737953558553) (lf 35737953558553)) (node (lf 1540278906820018198) (lf 1130512371275055172) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 2072827) (lf 1153035864822644772) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221568645) (lf 3359023) (lf 1153052358839484472) (lf 13221568645)) (node (lf 3825508361) (lf 1135019264605519939) (lf 3825508361) (lf 3825508361)) (node (lf 869299194305118384) (lf 9371765743541136310324) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 9076680864566774104072) (lf 1925351) (lf 1925351))) (node (node (lf 9731940485) (lf 3490139) (lf 9731940485) (lf 9731940485)) (node (lf 105015240155303) (lf 9371756716550672252944) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638077641) (lf 9298077857433082495048) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 1153052356020912142) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161191059) (lf 954842291477438480) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 9371756720948718764056) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 1130500273425743892) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549861) (lf 8560181045397803286550) (lf 16980549861) (lf 16980549861))) (node (node (lf 12617678988) (lf 819750800632234030) (lf 12617678988) (lf 12617678988)) (node (lf 864792845495992472) (lf 9371810775139363586092) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1761433) (lf 1130538760359821392) (lf 1761433) (lf 1761433)) (node (lf 1720444884832141422) (lf 1153022670817132582) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 9076861041537218084932) (lf 4765048839)) (node (lf 11745452171) (lf 1135030262339436640) (lf 11745452171) (lf 11745452171)) (node (lf 55531042086981) (lf 7896161325630509187124) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 1153049057083326472) (lf 15906709733) (lf 15906709733))) (node (node (lf 3154239495) (lf 3408241) (lf 3154239495) (lf 3154239495)) (node (lf 26941189365777) (lf 7527172381168909221904) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928820162629) (lf 9372081008709192351820) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960495) (lf 8707691946493453205524) (lf 7449960495) (lf 7449960495))) (node (node (lf 14295441557) (lf 783715955561054232) (lf 14295441557) (lf 14295441557)) (node (lf 9002857884217955877012) (lf 7822320290746845429784) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 1130531060825522212) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 7305658340891777351716) (lf 17114783975) (lf 17114783975))) (node (node (lf 6510092313) (lf 1008905279020490804) (lf 6510092313) (lf 6510092313)) (node (lf 1466539) (lf 9371909854331165917228) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 6789068426640514777096) (lf 1827037) (lf 1827037)) (node (lf 141304358772929) (lf 8560118009296671146032) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 84122371432583) (lf 3162439) (lf 1153051260267364422) (lf 84122371432583)) (node (lf 130303739125925) (lf 7822104113566684741648) (lf 130303739125925) (lf 130303739125925)) (node (lf 963880284776317062) (lf 9371846809433940754486) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927751) (lf 6051207674188580175886) (lf 7449927751) (lf 7449927751))) (node (node (lf 1140973577) (lf 3416479) (lf 1140973577) (lf 1140973577)) (node (lf 401425) (lf 9371909838938003128336) (lf 401425) (lf 401425)) (node (lf 114912724033677) (lf 1130512367248523272) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976937) (lf 6789140491931134230550) (lf 7449976937) (lf 7449976937))) (node (node (lf 118209782145171) (lf 963853888912908312) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 9371954879332323426328) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509764628) (lf 1130512369932877872) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577798329) (lf 7674674287159932289060) (lf 16577798329) (lf 16577798329))) (node (node (lf 125905692565637) (lf 1144014369366499382) (lf 125905692565637) (lf 125905692565637)) (node (lf 1548469) (lf 9297978763947629002798) (lf 1548469) (lf 1548469)) (node (lf 8389369941) (lf 6125057697579801018376) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 8707800048277673082928) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 9003056039848619868208) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 918841539252813888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 7896071250339426730030) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 8707601867903835865096) (lf 1843421) (lf 1843421))) (node (node (lf 110511187435657) (lf 3457353) (lf 1153049061915164752) (lf 110511187435657)) (node (lf 130304812916909) (lf 6420241635954756255760) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120453701) (lf 8265096208204882935862) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 6493992582353198022670) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361882121) (lf 3359103) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751766673) (lf 6641602569237720039448) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132676) (lf 1130537656016338952) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449747505) (lf 1153011674626949142) (lf 7449747505) (lf 7449747505))) (node (node (lf 7896026202252887867526) (lf 1008913529116033048) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 7379481350381815316524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443416773) (lf 1130537658700693552) (lf 16443416773) (lf 16443416773)) (node (lf 2007273) (lf 7305793448880598712356) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1089541) (lf 3522847) (lf 1153030368606601272) (lf 1089541)) (node (lf 2617548809) (lf 963880277192015939) (lf 2617548809) (lf 2617548809)) (node (lf 17114325167) (lf 9371900848231422787630) (lf 17114325167) (lf 17114325167)) (node (lf 17248821469) (lf 7231952413996934955016) (lf 17248821469) (lf 17248821469))) (node (node (lf 42334217674763) (lf 3473749) (lf 42334217674763) (lf 42334217674763)) (node (lf 61026184060943) (lf 7895990169053459496976) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399367) (lf 7896161332227578953792) (lf 14027399367) (lf 14027399367)) (node (lf 16040960235) (lf 8707745986390446866446) (lf 16040960235) (lf 16040960235))) (node (node (lf 792713258540826760) (lf 819744752043212816) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1482805) (lf 7895990173451506008088) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 882783600545136654) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 8707691947592964833302) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268893333) (lf 918828887084392492) (lf 10268893333) (lf 10268893333)) (node (lf 4362543129) (lf 7084369473998944649260) (lf 4362543129) (lf 4362543129)) (node (lf 14967038103) (lf 140754334285892) (lf 14967038103) (lf 14967038103)) (node (lf 14020088513050675347548) (lf 1153051257985663012) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221666949) (lf 3522863) (lf 1153030369411907652) (lf 13221666949)) (node (lf 7046832137) (lf 963886874261880899) (lf 7046832137) (lf 7046832137)) (node (lf 1153027620096901296) (lf 8265006135112823734324) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925315) (lf 9076689871766028861448) (lf 1925315) (lf 1925315))) (node (node (lf 112711552868493) (lf 3440993) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384971431) (lf 7896026197850478526480) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663051) (lf 9371954905720602493000) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 6493992585651732906004) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10182836929063844724740) (lf 1008885487811190800) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322573461) (lf 8264961083723387158552) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223433) (lf 140754333892628) (lf 6510223433) (lf 6510223433)) (node (lf 139104664461493) (lf 8781587010278994346006) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 188431) (lf 1144009973803499566) (lf 188431) (lf 188431)) (node (lf 516139) (lf 7822338316140471222316) (lf 516139) (lf 516139)) (node (lf 1745049) (lf 1130538761970434152) (lf 1745049) (lf 1745049)) (node (lf 140204310388927) (lf 8781587019075087368230) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 10134610055) (lf 3375425) (lf 8707800060372300988486) (lf 10134610055)) (node (lf 24741897609229) (lf 1144037459110920259) (lf 24741897609229) (lf 24741897609229)) (node (lf 7822338331541218279556) (lf 9371954894725486215220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 1153052355618258952) (lf 15906676933) (lf 15906676933))) (node (node (lf 783705509597364358) (lf 3228021) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416622097) (lf 7822338300747308433424) (lf 35737416622097) (lf 35737416622097)) (node (lf 100344237589254090412032012) (lf 9298167937122211463254) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909359) (lf 8707745989688981749780) (lf 909359) (lf 909359))) (node (node (lf 7822230218758660702340) (lf 864774695835664408) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424633159703) (lf 7822338305145354944536) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 1130504672680280102) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310421687) (lf 6789194542823244169252) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 352291) (lf 864791194952532022) (lf 352291) (lf 352291)) (node (lf 4362575925) (lf 7379508373079091216430) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 8707529810309797806088) (lf 1827019) (lf 1827019)) (node (lf 1157564759124213952) (lf 7674728336952530599984) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1335429) (lf 3260685) (lf 1153051258790969392) (lf 1335429)) (node (lf 6912598055) (lf 963875884313002048) (lf 6912598055) (lf 6912598055)) (node (lf 8523358271) (lf 7527172397661583638574) (lf 8523358271) (lf 8523358271)) (node (lf 16980353229) (lf 6789149491433807593480) (lf 16980353229) (lf 16980353229))) (node (node (lf 900803497552822404) (lf 3457357) (lf 1153052360450097232) (lf 900803497552822404)) (node (lf 130303739076749) (lf 7527046280379342618640) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453641) (lf 9372080996614564446262) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 7674584203072756809742) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435957257) (lf 3473791) (lf 5435957257) (lf 5435957257)) (node (lf 105564995960976) (lf 7527046284777389129752) (lf 105564995960976) (lf 105564995960976)) (node (lf 8707854107422429315212) (lf 1130494775330652172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7047094321) (lf 8781397859094644441110) (lf 7047094321) (lf 7047094321))) (node (node (lf 1677910037) (lf 1135014318682636312) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651826838) (lf 8264925065921484406828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 1130517868027969592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248886969) (lf 8781541981979301953572) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1409392645) (lf 3457321) (lf 1153035866164822072) (lf 1409392645)) (node (lf 7046832167) (lf 1144024264971190339) (lf 7046832167) (lf 7046832167)) (node (lf 11806208975238779568176) (lf 9298167915131978907694) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843811) (lf 8707691939896383438856) (lf 843811) (lf 843811))) (node (node (lf 81000834017446539126980612) (lf 3473751) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91276186993368266130636814) (lf 7084360451406527102992) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595147913) (lf 8265105220901695832128) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 8781587005880947834894) (lf 16040943787) (lf 16040943787))) (node (node (lf 936845489248239752) (lf 878307490117713936) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64324987412517) (lf 6715425574329711493144) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448785) (lf 1130517865209397262) (lf 5436448785) (lf 5436448785)) (node (lf 68727329415253) (lf 7305793441184017317910) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 101715094446217) (lf 1008900880973979692) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 8264961094718503436332) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101255893) (lf 1130534361642156102) (lf 15101255893) (lf 15101255893)) (node (lf 114852565098911132447113276) (lf 8560081975002093977638) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1543577607) (lf 3506485) (lf 9076734940747651481668) (lf 1543577607)) (node (lf 3154485291) (lf 1135023662652096579) (lf 3154485291) (lf 3154485291)) (node (lf 680003) (lf 7822320306140008218676) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 8781587002582412951560) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7527046280383705464964) (lf 3162467) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781442908838841073806) (lf 7379562399781945344016) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772262603) (lf 9298113888429124780108) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930598572) (lf 6789194534027151147028) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10182981059645284720644) (lf 1135014318145765392) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 134702591025301) (lf 7527136356769936703512) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085524113) (lf 1130531059885998102) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826975260727) (lf 1153049058022850582) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 532505) (lf 878307492533633076) (lf 532505) (lf 532505)) (node (lf 1564861) (lf 9371864818334892130348) (lf 1564861) (lf 1564861)) (node (lf 1646745) (lf 1130538762238869612) (lf 1646745) (lf 1646745)) (node (lf 9445881521099197104318) (lf 8781713119864653971494) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 8707908146763358076998) (lf 13355901063)) (node (lf 90673421238059478307651620) (lf 6346364587667236257808) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1630279) (lf 7896071254737473241142) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 7674584201973245181964) (lf 15369543845) (lf 15369543845))) (node (node (lf 95667176464518) (lf 3252619) (lf 95667176464518) (lf 95667176464518)) (node (lf 3288702993) (lf 9371864802941729341456) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114897932) (lf 1130481580922486792) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773452463) (lf 8560226080294565445652) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447000599) (lf 900827138058944536) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104703966975552176150) (lf 9371864807339775852568) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 51132995510293) (lf 1130531060959739942) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372058511608756486326) (lf 8560081973902582349860) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1466531) (lf 954863182198366262) (lf 1466531) (lf 1466531)) (node (lf 8389107765) (lf 9297969756748374245422) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 7305586267904576503816) (lf 2056395) (lf 2056395)) (node (lf 3219847) (lf 1153029268558086192) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 3326229) (lf 7674728341350577111096) (lf 1335431)) (node (lf 127005875298439) (lf 1008911880586788928) (lf 127005875298439) (lf 127005875298439)) (node (lf 516143) (lf 9371846805035894243374) (lf 516143) (lf 516143)) (node (lf 17114603743) (lf 6789194527430081380360) (lf 17114603743) (lf 17114603743))) (node (node (lf 2885787659) (lf 3408207) (lf 1153052362060709992) (lf 2885787659)) (node (lf 8707709976289488486540) (lf 9297933711458680799248) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259970569) (lf 8265042170506912530496) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 9076536752677232869390) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059469) (lf 684626312694005776) (lf 114908697059469) (lf 114908697059469)) (node (lf 3691405331) (lf 9297933715856727310360) (lf 3691405331) (lf 3691405331)) (node (lf 5436399631) (lf 1130531059214909452) (lf 5436399631) (lf 5436399631)) (node (lf 1657385142991847472) (lf 8560081966206000955414) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 3825410071) (lf 810742501865848876) (lf 3825410071) (lf 3825410071)) (node (lf 3825655861) (lf 7084360466799689891884) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003799) (lf 1130538758749208632) (lf 65426781003799) (lf 65426781003799)) (node (lf 1024123) (lf 8781587017975575740452) (lf 1024123) (lf 1024123)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 8781713129760258621496) (lf 9463472261)) (node (lf 3825606693) (lf 1008918473160097859) (lf 3825606693) (lf 3825606693)) (node (lf 106115557171377) (lf 7822239241346715402292) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990885) (lf 7674728314962298044424) (lf 1990885) (lf 1990885))) (node (node (lf 11610988683) (lf 3391835) (lf 11610988683) (lf 11610988683)) (node (lf 91277957943850287122137102) (lf 7896017190651223769104) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15638012101) (lf 9371954901322555981888) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 8781713106670514438158) (lf 7315693613) (lf 7315693613))) (node (node (lf 10109185075051545919507) (lf 918813493921603600) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 64324987297813) (lf 7896017195049270280216) (lf 64324987297813) (lf 64324987297813)) (node (lf 794705) (lf 1130534357884059662) (lf 794705) (lf 794705)) (node (lf 16980549875) (lf 9002893895968383074326) (lf 16980549875) (lf 16980549875))) (node (node (lf 828746454143238280) (lf 1144008874291871788) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 7896071249239915102252) (lf 12953526453) (lf 12953526453)) (node (lf 15101255833) (lf 1130533262801600592) (lf 15101255833) (lf 15101255833)) (node (lf 9445872513899808129212) (lf 7674674288259443916838) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764852231) (lf 3473719) (lf 9076843027138708570180) (lf 4764852231)) (node (lf 11745468587) (lf 1008923977362178134) (lf 11745468587) (lf 11745468587)) (node (lf 1728707) (lf 8265060178308352278580) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 8781695088973470040072) (lf 7852630117) (lf 7852630117))) (node (node (lf 3154255887) (lf 3359083) (lf 3154255887) (lf 3154255887)) (node (lf 1450033) (lf 8265006115321614434320) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 9371909871923351961676) (lf 1679437) (lf 1679437)) (node (lf 1135037413527748780) (lf 7305739396888977145876) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14295408787) (lf 1144021517400522768) (lf 14295408787) (lf 14295408787)) (node (lf 9002857885867424759972) (lf 9298023787849274884120) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329702032) (lf 1130500274499485732) (lf 123159329702032) (lf 123159329702032)) (node (lf 13798700558169410289718) (lf 1153056754604359702) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 794689) (lf 954870335466537012) (lf 794689) (lf 794689)) (node (lf 1564851) (lf 9371900847131911159852) (lf 1564851) (lf 1564851)) (node (lf 680011) (lf 140754334695542) (lf 680011) (lf 680011)) (node (lf 141304359002305) (lf 1153052357631524902) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 40133852274697) (lf 3260741) (lf 1153049061244076102) (lf 40133852274697)) (node (lf 97318390292645) (lf 7084234350616960499728) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821732469624815622) (lf 7527172402059630149686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 9076861010750892507148) (lf 7047274567) (lf 7047274567))) (node (node (lf 1140973581) (lf 3219847) (lf 1140973581) (lf 1140973581)) (node (lf 3288702993) (lf 9371900831738748370960) (lf 3288702993) (lf 3288702993)) (node (lf 130305886871693) (lf 1130500272620437512) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654017663150) (lf 9076861015148939018260) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 118207768879251) (lf 954852741401444376) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091751) (lf 9298122867041077215256) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509879316) (lf 140754334040102) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2105591) (lf 9076590807967389319204) (lf 2105591) (lf 2105591))) (node (node (lf 55528894341157) (lf 1135007172595253302) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581245) (lf 7527091332868290822190) (lf 1581245) (lf 1581245)) (node (lf 6510321741) (lf 8781325793804024987656) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 8781541988576371720240) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597579) (lf 3408159) (lf 1153029269094957112) (lf 1597579)) (node (lf 1035927981061849222) (lf 1135012667535679552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575599) (lf 9298077843139431333934) (lf 12953575599) (lf 12953575599)) (node (lf 193520556802128) (lf 8560081958509419560968) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 11476787339) (lf 3539279) (lf 1153055660864077932) (lf 11476787339)) (node (lf 26941189349391) (lf 7084333429808762830864) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912455614661) (lf 7896125303430559924288) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 6789194530728616263694) (lf 15638257865) (lf 15638257865))) (node (node (lf 97316510998665) (lf 783715955024183312) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308936883) (lf 7084333434206809341976) (lf 16308936883) (lf 16308936883)) (node (lf 1504262754050588742) (lf 738668412469018638) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 7986896979) (lf 7231952421693516349462) (lf 7986896979) (lf 7986896979))) (node (node (lf 31337759285257) (lf 864785697394393132) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655833) (lf 7896017206044386557996) (lf 3825655833) (lf 3825655833)) (node (lf 1540295949585891350) (lf 1130517868833275972) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2089211) (lf 8707908128071660404772) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10000375941) (lf 3408175) (lf 7674737355146901635140) (lf 10000375941)) (node (lf 7046897701) (lf 1135019269370642508) (lf 7046897701) (lf 7046897701)) (node (lf 9445602264933595545776) (lf 7379562419573154644020) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990887) (lf 1153029265873731592) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743109) (lf 3539291) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318524477583) (lf 7084369458605781860368) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399305) (lf 9371864833728054919240) (lf 14027399305) (lf 14027399305)) (node (lf 68726792429613) (lf 6789077440436839301140) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161207443) (lf 963849490866135056) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 7084369463003828371480) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436448841) (lf 1130517865612050452) (lf 5436448841) (lf 5436448841)) (node (lf 16980549845) (lf 8707754997987748134934) (lf 16980549845) (lf 16980549845))) (node (node (lf 14765162636) (lf 864786796906020910) (lf 14765162636) (lf 14765162636)) (node (lf 516157) (lf 7527172396562072010796) (lf 516157) (lf 516157)) (node (lf 1843413) (lf 140754334384208) (lf 1843413) (lf 1843413)) (node (lf 1720444884832141374) (lf 7305793449980110340134) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 9597689991) (lf 3440955) (lf 1153051260133146692) (lf 9597689991)) (node (lf 15772016811) (lf 1135030259721961539) (lf 15772016811) (lf 15772016811)) (node (lf 46734412128261) (lf 8265096207105371308084) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 8781713103371979554824) (lf 16443580645) (lf 16443580645))) (node (node (lf 122887) (lf 3457393) (lf 122887) (lf 122887)) (node (lf 3288719405) (lf 7896107262643771342864) (lf 3288719405) (lf 3288719405)) (node (lf 44535388872717) (lf 9371909876321398472788) (lf 44535388872717) (lf 44535388872717)) (node (lf 909415) (lf 1153022669609173012) (lf 909415) (lf 909415))) (node (node (lf 117110136316053) (lf 810737553325326360) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424645268) (lf 7896107267041817853976) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7718232147) (lf 1130533259848810532) (lf 7718232147) (lf 7718232147)) (node (lf 17114783959) (lf 7674593222366639472676) (lf 17114783959) (lf 17114783959))) (node (node (lf 6510092305) (lf 1008913530995081268) (lf 6510092305) (lf 6510092305)) (node (lf 2056371) (lf 9298167914032467279916) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 7231790284410349322248) (lf 1810643) (lf 1810643)) (node (lf 17249050849) (lf 8707691961886615994416) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 110510650499207) (lf 3211591) (lf 1153052359779008582) (lf 110510650499207)) (node (lf 130303739125901) (lf 7895891089861657165840) (lf 130303739125901) (lf 130303739125901)) (node (lf 1035937878814244998) (lf 7896125297933001785398) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927719) (lf 6789077437138304417806) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898505) (lf 3441021) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477585) (lf 9298167898639304491024) (lf 4362477585) (lf 4362477585)) (node (lf 130306155323533) (lf 1130517864806744072) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976913) (lf 7231862349700968775702) (lf 7449976913) (lf 7449976913))) (node (node (lf 118209782145159) (lf 963877532842246168) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669479) (lf 9372080980121890029592) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916741) (lf 1130517867491098672) (lf 14295916741) (lf 14295916741)) (node (lf 2023609) (lf 8560118002699601379364) (lf 2023609) (lf 2023609))) (node (node (lf 810742502000967812) (lf 900825483422752832) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16980091061) (lf 9371765740242601426990) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 6493992579054663139336) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 8781587024572645507120) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p34628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22a23fc4530d1212bc23f51f583d644023b2c765071947ce0d1808ea3e33db408c91d488d7114423551ef8c1a06fa8f6c6350de9479e228804323cd42b635190aca3d70afc89a51e981fa3a3a8f3c50308d1140628084f50be1027e15d8279013e098a3acc7590c9d23c643288f091a323dc468863090f307ac10f47f58fea21e28bdd17b00f5479635386d0a3c70dfc10f51e18d4e1bd28ecc45123b1476e12f83e2a2f745ec4394f93a3b63e4a8efcf970a3a3a3a8ecc04723b147763459138a3b71e347ce51d9896e11aa8ebc2c1226904360868e0300c2017c78191d5838e3a3a7cac1b5012104367ca80f301fa04347478f6d0dfa3e5c8e9c2c501d94746881887ea39f179c28344618512033c26b85031f1200b423046538012004c3298f950caa0a247c48503019d169e2d385a30be145be3c88f9c894b114c252916ea39b01c488b51c9a38e47240b951cb8cd6161c8b846f788a21bda8e4d1bf1101471e340859908ed47160d5838f80c2023a1c6c38d07ae0e3a8e1c00d001206028e0c009030511ee229847aa37f236440c51bd80d611fa1afc75f0ec206121adc35f07a20d6a880c071220146ee8dd8c4907e22e5a8ddc3eb07ce0fa45d141898bc6177421287cc830b062400a8184a26f1d8489b51b983d201040ff51b7874a0e5c1d08b3e8daf006c05c86f88da71b5c31a86d2a36b0f541e787d50f9d46ce480883791c220da8d8c1bf02721be241dc86f107546be12782b4a35b19bc10351ab8dc623ee29d82f710010dee47d88fd107d0dd61bd837507c546a60e681d312c9469e2118386a34b04e40c151978c6618d437950c7856a1e648634833a32e20ca8d1c13902cd468604c80cea33f1b8c809519da1ba0f8c39483249fff073458a4ffb9ffa3ffc37e8ffaa2d70f348b588f8a32f23f4485415782ae465a277c41f09dd466e4898863879a21bc4315199921a21564798854a32f18340e0519583aa07340e98b54a3271f148c8c41f0de5463e04c80e8a31b07b412c8024a317107c21e5189802e193a8c3c6910de9461616086f4a3070c6c1f14dd9820237628c0c1eb0d22193a8bfc13f0b46159a8bec08f0122017c095517b91ee20128bcc87d11ea200a8bbc499091a33f28bac257059545ce47f88a591e6229285fc797217d45c622884b922df00f4235516d8c9e1e8439385f0a2d7242442d5169881610ba8b3c3eb0f5145962fc87a6a2c71124230516191ea21f23d4c7970f513afe0cd819503423afa3d3c7970f4d457e53f817114e945763cb83ef0f5145663d09158a2b7112432a849308c1456639185f0a2af13242fb84e6a2ab1e7c30c876d0f9945361f886c10f591ede3cf84210c2e1f743e6868d07f218143db86a7088d175630b914c89df095c18082d089d313a42ea84eea2a717d430f51518f3a182c39f87b8a29f17fc35c90bea29b1e7c3ee914b88421f3a8a4c7fb10411c8630787b6888f1e743da87b70e421994327444583d200ec336834d0409024e22383cf0889024604980090121451e0308090a28b011c23351438036005407447ef800e1fbc3f651418d5a135289fd0b71185438e18090e2a27b109c3e8513b8cc61a8289cc1eb06fa087a89bc4250f9544d60f5868b043944ce19183e2a2630c6c1c45129808e059a3e8c79f0fa123a622991288feb1fd4474512f9a6e17c2896c66f009211a2895c8c110f144a62d584a708f9449e25491258d12447a40bc13b07c51fde3fb8816857b0af415c83e2a2470284074512188a611f288fc45308fd445e2299116a23b1b64168511b8a4243163fe88229137431444d51198d4e1bc288bc69708fd08860f58220a22b04e40c050a78c0e429a889c4012149225644a89091185058e0b181570049429630690a48907114c241511188a61a5c241510f87ee110a477c7d90fb61f4c65a480d91de2032886c3f90885442e32a86590e3144264848894902b236440a51078c061422882c79d0f6d440e47b8872a2031a5c10f48a9921222a23fec7fd113543fe46290fd91fa20ca458c8cd11611fee3fd88aca1f7184487cc3f7038542a630890a8a15b18c48568870a1ef184c87b47cb8f3e1f2a87bc405038543d60f98f6ea1e71a9c3674907920e1c52878c84d11e623fa877c257059943b631f86450de143ae31986350de11fe647d86bb0ff2237438c50e98e2e241e483890911b5439e38a88df8ffa237a872d0b711f11ef63cc86e30f79438e1fa843ca1c30ed485750df8196070a86ec1ed03de0f8a86dc257052d43663ce84030d961ee286bd0b1085d212e47e884aa1ab115422b85f0a1a715742bb50d18aba167a85ed0bd0e31433e35d8272a19b0c6c865c25707f60f8a858d0bb10d120063cb83f10d761c5446d88dd10021fe444a88fb216143261fe88cf82b6070237cc1c3037e0ff40b346f78cd611aa077c6f70c7a1be2076c0ed002603ba436c913085e1ffe3ff886c908f1ffc42347c18f321f023f5c7eb119e18c2863d0c30f814316470890ea187243c421c8e11085430615a88db107b242441e50bf8e2a1eb485ec8dd217723f447d481d9212207285cc911104b233441250b79212241a85ac3d1071142ce483890f10021ff447c889b21631eb42ea8522a15f0fcc21e50ad91ea233a855c9071212219a854c0cd214f10040e150a582ba0702851c4cf0a0d) (ReplayFast.packedGroup 6 0x175245dc52b22ad21be30890de8f5f1e5c3d7421183ca084223bc44b08ed1f0e3cc87c28f7f1e643df47ab8f2e1eaa3d6c7970f59209e437882690bf233442f489d919a232a448c8cd113921964668890900f219440347f391821fca447c8e1111d221e4708886905f2384417481191c22042426c8f31099217647e885c8fe323f43f8413791fa04da445c8fd11151a9648486a490c32424430485192122142405c8f710151fa647a87e88d4b235c352463191aa18c245cc8d30c61176e45f85da916f22e42ed48b59176176a430c8b50bb5217e45e85da90bb22dc2ed43cd90be0f32409c86107991fc642e83cc826f204c09b40078fe2001a3f4c7e9000d1fce3f98006a22f191436750e38d1e11ea86cc453237943360f491ac9f3b115c8bf4f978c2e46d27c9c45522811c863ce87209f1711448a24f7d883e438a7b6c79f229523a603788e89ebf1a2c89d472b8f421caa131c1ed04c51f263cf87c88f9b1e7c3e647cf8f3e1f3a10ec1eb0439086e0f5821a89ab115426a420783d2081a102c1e9040908060f48200840707a4101421983d60862233c45108cd11b6228846c8d631e8c35847b58f3a1ed23d9c79d0f651ec63ce87b08903114c240432583de0c922b3c4570acd07fe0f481fe8f731e743dc446988a211a2232c45108c93b2e03691dc813f07b404f4e8f80d247aa23ec42522a91186228912c8537183c86c421f89fa11a206dc3dd07b20e2202ec47d1f16118402b8e8f01b63b2c14d805d1ebe3e4c08c8f6d048a3df41be806103d6087c34892049d973e5c06d829b1d9616e48a34f979d9611f47c5846100ba3d7c02b8e8f01b60a6c7c98f97023206147b6837d048a3df27cbc0db053601847658089001a060a781c0250c820872765c0db03560a6a329c11f011111f6329845301b60a6c03085ab08f9194e25680da8537036c32980631e063b2c02d8f8b0d2e447c06d8f031d96016c2568f8a852b0a541e9829a8ca73c0c7af8f970ca53e6e08c80889f2f036c02c8461095a3e4c0e38e8f1f2e08bc7b64f9782323e52329c6531ebd3b2e7818ecb1f2d3e66032868f223d3b2e06d81b508c212b47c98ecb045e47c40484ecb81b6118425680651d953e5e7c980db08c212b40328f7d04663b2e88b8f5e9cdf1a9c366487d8cce479a230d16f08c1206e21190cc88c31184329c87d1ef911867af8e6f22de3df406d8ecb0072018c329818d1f16206c2304f898d221bc2737d16f0ca606747be482d80c6478a36bc8651059194e32986d71f15380e0d88039110123c6268850c91b30dcc1f146d791b23d7c43e86d691b345bc06d8063036200e446c84619eda022408c846091b33df440dc2451f25206601e84b92389194e8b786528eaf186489e46539efa3b2c7c98f8b0cee036c32984891f12472c7cc881903563c0c0998f9d0e360d942cc81730eae23c440d48199efa3e4c40c80db090a3e4c7c584891f1200f4440c063011d194e7be8f930ca620661198f5e8ca7036c3298f03035601847c58819110211862308e8e9103036c0308119057e21ce044800b01d511860f584610a3a08743488f968ca73df47658f8b01b604cc4398f9b10fa3d7c0318653103121f61198f928ca73e2c34a865290e7112c8e4465383d6194a40ccf7d1f2609147b648038f06024a06dcf931c0609247be80db00a6480c7c540db9f26380c11a8f5f03d609247be92011eda036c88080710d2e3c0c907821c81b73e4c7c58e03046a3d7c0f582491efa48047b680db240e3c0a06dce03032a3e4c70182351ebe21cc7c98f8b0cee112c701849101b6164423b888111b2206411a8f5f03d648047b688030002477a401ce031f263e2c33b844b0922036c2c8847710fa23d440182351ebe48047b6807b01e647a44bfc2bf01d9036e7c98e031f1608d47af81eb04923df49008f6d240e3e4c70182351ebe3c0c06d887380d2475236bd16f1ef904c60f5837f0d2a086a06dcf031c06065406d410d83d6087c10e83730579036e7018f9304923df406d8ecb03663e2c2258491046a3d7c8f18f9b238e220446c88190b3207ac34d897f16be13142c48047021a087410c863306c211b40b98131004a184436b410d9f163e4c70182351ebe48042308f6c81b73e2c90880db24263e6a06dcf931c0608d47af80691d1e00240c884910896471c2cc887f01b623dc07a8873021a39ba909cf931c0608d47af81eb04923df49008f6d06fe1a54230821aa423380c0c881331f263e2c248844b046a3d7c0f582491efa48047b691e31f36471c2cc888111b220648efc17306c2477a8f1c1eb23c5228e47e88a2a41f0afc8ea520da2b217c409f8566a41701c488852098ae2118e2248462813f1aac04f520786fa01b48efc4610431194e10e8461857e0b048ef410d81e648047b68e031f26004c3298461021944060f591009f3b3e6c3bb8f9ca40b1c147cb520380a2480c0f58f5e915b176c45688f31171480e028804f1ebe3c0c880c37d2201480670182471f2547fe462861ea3c71a548f14883835e220a8fec82d0c62219446a45838b0617c28fdc6850d4147e632d85710e6947660d888838072023a3f6c6610fd9216e30b862a8fdb16248ec462f9212216c1e640db805604cc03d880710ca220c40288f70fda112c23b862f01b6001a8e4c59906ca47228fbc1b10072)) (q (ReplayFast.packedGroup 6 0x44c75c84bf1d15042e02a80371d2240e40da8007201a023c031810b1fa501568948f511d2240e40da8055211612fc7c88090821708bc3c9909280ab001c2938e91207206d402a803d097245f202ac007201a39dc08591291ea24174224803309be45048a58eb9012a01543f480651d091fa68948f511cee3a4481c81b5000e4034441808f1dee00ec0998fa503c609a43f48809015d452e7489039036a44a47a8800700be220c0478ef70076063c8a58fa4a283001c80684ad098641ec849822f1fa6145428b80632132161475c5129800e40348a084bf098644a28a0c007201a471401d91411f493a46003900d1d2209148495157914a22da8aac31b08460e2a8a7c633223d05de0bb8140a29b198c1014f9182363e428a5c52720ba07c48068e77052a142c13484df161d449e893908aa28308ec111823721263f4c765903885170a2c0ff5129a1261c3c84551118d16198c43c821d040a206c1014f878cde08127bdcadf02da29e2746c3f5087a25fe1ec829690e7466c3e140079f0e3f4c8ef909910e63ae40038f7a82f700f425a808c82e719bc10140079f0e3f4c8ef909900c6001c73b8037023e023425784ab21261c0c84540079f0e3f4c8fa836100c63a3477b88731d720254017897f024a12ac470808d0122164401e803b031a05ec82e8fa51ea211240f180550266001c0b9497f90e63ae48458f8712fd3e6e14182029f23071c75c4f8f80c206a40444f8790e63ae47c384ad097e3a2c83d4f879d1a3e1c08f8e91212608a40de8fa508020ff47c6c03b03fd3e1e4398eb9012206ac3164f7b8a3a41ea7aed0931d231e348504e8d807206c4746907b00ca12b40474e8d90e63ae474681b1012212fc84588730a2e3ae2746c1251d17145c845447f80ca11fa742c51720f525fe7e991df0a324262439c11900be25fc81c8873036a0222439c8731fa63a1408c805f001600ec7d28229212612bc260907b2116145407582c5213121ce4bf90390232017c15f81b510e525fe08c8e8b212608cc4bf8fd29d17130c742c05f0232023401d8fa501223a2c8498e8f1fa608947424e8b847e3a160da903891ef130c046485382b60ff430881c08c5b071c7a8451190a60db2285c50b0bc214422c2c2c911ed160e2c28582812f1cdc32740599d0a18b402c805d09863a4404b91df22a9025e742805d012e3e6c74646ab875e10f213fc27f0d563a2a780c85d118904e609c91289dff1c3c3818f729d930c6c1aa4e998d2a087274bc25f0c9d3a560a080249d0b3a54742458d8b1a11b2744c63d0d993a1602c8e851d113a2e04d82629d0b01743878e849d1312b42618f8c9d0b18b40318e8500ba18b403188fd012e3e3a742d1111ed539f634291e0989f1844195462d80b2130c3168c4e9cdb10941f1462d812e017431685171f1a08cc7c88f7a9cd343b43b74d1f8c0a1ec246bc6670d99194e01b86528cef107c220456f8c06141a04bc4ad00b3025c02c80630122023c01b812b2392017404b914100b2018c8ab8e7d11c23a34047803d1d1600dc734856f1d22475c7cd456f80b619dc2cc8e9723c63a247cd88fd048a3a1a02ccd1f1cda01643c9856e80b3455c7368e7d1d0a016468f88d71d1a450404b805d0122047c7348f9b23f619443308e8b0066137c8b188711d3245843ba88bf1d2d3a5628b805c9cf7196c2314e6da38e347a63cc16d02d631e268fd1c9189f3a147488233229e3a22484c58908d521de01e866108d118b628b8f5c828f179c315409780ba025c8a081b1036a472473d8e89028e01f408f8e87085a15bc8aa8e910d161e1c10e887906b63a542118335187e16561fb843c8adf3a24743822b1d09051e8e491bd2282025c01b81491d0a017474681b11cf606d474482331d223e6c8fd87870cc20d6c74a81471d15144e0eb8acf06570fdc0e041c98f1a024a0a4c063011904064848f7f1eb608bc7b34097831a455c02e91d5036206d40808eff237a18b468f8e691d1639f473d8e891d1a025c74887871d2a0d6c0a3c3350ae2171c62740ad8c2206fa04bc05b0266137c01986772296165443a8877101a205405680b10292051c289809707da15bc19585db0392218a316c05d237a18b428b8e6c8c5b01748ab91d503623bfc08091bd1e0211248ee8055012a00cc26f85171d9204cc0568809101a1fa443a862d22c53c0628b8f869dff3bfc8a688d722b53bfe8de81c71e02121c77f4677806619dc8a591d108ed477e03188fca3bb145c78051d5807a06c48f781bf0c22119a8e3c05d11ae455c8e351c9a37a455c02e91c78a2e071c7804f8f8a32145c7c751bf8b1a1bda8dec0652241235e03288d6a36b1a2c35051ad89a2028a003d1bf000d45fe32e86a0a2df01840c1515b9d1a121c7455157a38a003403081ab030545563878e86a29f1e4474c4f918f223e428a6ce9109263a2a85ad0b5087d452e26f915aa28f1a1435087d921d545160598024a28314cc02e512d8fca024a86fc60707fa070a867c0610356022a859c607037d040608081091cd13e6e28b85151d2524264848f6f04563d82484c233048a3d6247ec2c111ef1a4410e48f58f1a3de2479c7810125238634b848091af1a2424048d58f2e42ca469d0d5241923363cb914e91970fc4867421f88a2087a460c05f1f3522fe22591c6917b1e5c8a647b78f6e) (ReplayFast.packedGroup 6 0x235646a87c086df0fd484e80c30fca29e49008b650886024c20f841d16422d0437280d305d60e4c20d83b70b6a2ccc5af8315041605c43a8836f056e210c42b521b920639a644e861e95bf06340e781d108022b7c734921a90b348a442c4e69a15248847348cbaa4434884912922b8c0e449a912d127018617cc3068613037a330466281430d72489420d8307087a3df420e8c1318f61b940b587c1122248a6412922781c2072a912c39307620edc63d8c51062a0fbc911c733240a1eb290dd21b0c0e325a910c3071cd2331c90ec4211e931f6c2214e698186427256fc18d080207440e781cd15c22b3c85490a715be2b7473482d705120c045508f4915ca10843ee87cd1ef71dfc2204f49882e181c37287e50c5644142938ae31e8f1ae4483c9070f8139a60e681d115c2429c0c684010c0e029485481cf159e2b7c9008ae508362b742a984c90dc614b431587e30f822b8c48585ff0d72222c2754adf8c2e18547bd921d243e061456f8ae515821d4456e85530dc614b47a48f470d1a39a290fc41d076210f290ecae515ba0c0407785530dc603b4550852d01c23aba90dc401224e48645a681cd159d48660e981cf14f1485e8d9826ea42b0c54105881310860ac2439c7990ea20c544395213883a0ec4220521187f24752907c69308f5165e07087990dd6148c44b889f0ffa2174413890f0396165c3e1520d9136147a904c4c92405481e88286b309d5446e0b884712236072a862d0c50a454816878833ca4071f0444d8522a40310843ee8442a3d71f948f551f182ca07028f5c3b7012547a687287aaa3cf219448851e38e821ed28eec8a50ae5475e39f87b4a3ab0c148e8c41f08854726303832aa38f1d443df51bfa1d647ea862d0c5039545f6345821aa2f3211c44f515b8076023a458c8b11221452e4328902a28319b4100513989aa17c2894c901111e13aa893c0c30385444612d86cca15f10741d490aea20301140ff50a18cc6080284ec60721f1426610081ff0c66002410e50938c0e070a845c06f224141ee20e83af0881417621188d905a940e60d191a4a01b198c7e9c03b04053e9609d83249f230fb418a8411049e1fc441f82df05693d4630b87cc9cf715c473d4e638ffa22d22c2c0690b090136317883104e5001e0268fd3000e398c7a8823120713d7602082029ea33e447a89092901319bc4044f51809a3f4c00382351cc50af602282bc809b01347ae47258e4a0c9277bc06d22713b2e022866d06a6081275cc8ab0b353a46021846692131284484404d800e398c026824720193a16337804908d9373e04e8f92809b0134160869123da01341608691043a002410d80071cc6373c74890930492090481c8fa506ee0dcc7424e91800e398c0268dcf1f2240e411e8fa504060814140827706360f8c21280ee901701c44054e778be204f42b3480b890616e488f4809809211aa2d2c5a50b4217c2402c5891f151fa633784b1043d12ce33084b3043d18b602391be843f010c10f44a98aba128e275888f11690af6331828b86960812086c6890515015618d838a809b426402a804d2126001c731810d201a090c850410d809a424c00480071cc60434894428b89524362086ce8f1d721474893907a809b009c004800b000e398c11a824704823f4c8068fa500920114020905d1dee39dc026907b0a2a14748458eb9057e0474075404d8caa001c731849704823e94123900d049240e411a8fd31b9e3a4488086971d723d44086804d01ea0644140834900f60804402866d2206482484e4055a132001c7318dcf00aa39dc14582bd1f4a128c84982350492091c2488fd3207240348a5907a89470af47d28485000e398c3c9903904623d7c7e942bd800e18b4731428b800e398c251828b21260af47d28227047a3f4c81c8ecb032a3d4215ec0071cc6373c3318205057a3d44894806d22210af60038e630332064481c834b1ded0a2e0038e631b9e08d4124824704823f4c81c900d1f4a0a2c8a0810d0c660814101834304ee0af41f183770431128e0038e630052373c404907b0fd23ae402680f500f6201440584a3212608d4124824704823f4c81c900d1f4a452e0388697021a4506140834903fd128e0038e6301ea02542518fa5044e3f4c03891278a32449a251c689000e398c01486630406099405784d70946417426f908b09521a82251c4a308d11fa60038e631d22424c3f4900d1d1e44a67e98231214340e47c8c78f21413a4603580071cc608d41238fd3201a0afc745c697043920260038e631b9e1454845851d1d72202484982350492091c1208fd3207240347d28069057e086410e837306ee18cc742c20504060d2413b83e29013001c7318dcf0fd2403408e8e8f1fa6089c1188fa52072198c1028203050209dc1a183e3058610c418747e9800e398c6e7822d04723f4c7d28069222101560038e6300aa3e94316c2271fa608e4806824121263a3c75c823d20723b2c3164055800e398c404903900aa3f4c11a822d0fd120260038e63048609243f4d00d21260a0c8a64055a132001c7318dcf00aa4034123909322220a2e038806920f6147475c405580aa0a0c10191b90c6618d41a1810d057a004c10d826306ee0f8a085d17900f501561a4828a800f042c256907b00aa00dc7489039036a001c80684c3212608bc7e980630112))) (q (q (ReplayFast.packedGroup 6 0x4ade05292b6a59318bc418826ea18b2c345b18b6116ca2d061f885f910831aec288c41b24f90f361b78511039a074442082f1079921061fb921317522f04546841302d642748ea80c5170e2d045df43cd8a2207440e683f724260dbc1e681c310822b0463d91d5018a16d45fa8c7718f23d5620b8b4181c21b9c264852d218921061fb81c3164207040a180a524260e7c0b587b710822d048ea80c518262f9c60785b5076e0614049852d02463c8a5a0caa11562107c53cc3b708812106209824f0416210453c4b218d661aec35e910515c6031465e4a7981c20aba420c83f108243f442a92a107820da21e6c1d1039a0fdc90986110c26181c65d86d315c231ec66286bd23aa0e7c0b5879707e2304c127820b079a0c5462883b71e4e3eec4b5c06d043114461fb921306de2c345a084130a222d840ea8a7912d618443098b5b0da61af44b7c5410aa242324b5c3f723aa2c8416f92131682070c0e092c9014a03140a18b5b0a821edc59983b7088210849148b648f6f0fb43db451187ee484c5a084130c0e42742da81c1014a06145af814302e22c3496485b516be484c5a082f10a222d8c1f887b716660edc220841f08422c845b286e501de3d523dbc315072e07cc19c929504e914464b7896b0f6e1ed45b2872d0e821d445998315072e0fb49428510a5931acc35d910516c54b1e7bc900f258b19a410052c38ec21f32960c6e70569492e10583cc90271e643cb8cc8879b104c1e6881310aa210c92552bf904a211295ec20b055d43c61fb9212867743c419d52bb85e207cc13783c906754ae61fb92b7828606f295ac8f9216e4ace20a9244a5630fdc22052af849e23e4480883d106e1c4646f82b104de08a438852ad878e4912955c66d0cd21ee2954c0c521f54a9e13a929506814a961fc87e123a94a8e18290e0a543093c16f8272a53f1b042ff87aea53b1014882529b8bfe22f294cc40521494a5e1f4928510d210bc1e383c504e60cf494ac84d10694a1687e884b25094a4e1f483a103e61ccc21783c506754a4644e928f8a6e187a946c1430ae94a2e26484eaa51314b438c52878c2a18aa942c27307920cf2941c7df23c54a0633291e4a4ff103c932527d8f5a49b693688f8a4b722942bb51a78426469a92cc3a122d11aae20e86aaa25b0eec89652579222227492148b187de1ccc3d5459f9162167a91ec3f5246e488256fc6e5119928a61fa923c86df2b7c1b78a29169a42a48898c91192617ec2e6925724b6326461f87970e6649642de8c950aba49ca93dc401018606f40a88159224e178403e8025231a330c93cc119014549de47c9275a16e49c2939c57711421324430526b817e49aa938c41b248949be1d08c10a4db42dc922526b816a0092934c5e70a194936333846aa46b217c4814a2995be0dbc514922b0b9a4862608c2fb085d28a620081d303ae1034608923516c22b840e190f7037a444c2f98cc50286056c0ac81511982314439983a107d61eac48287ff11fe21345149205068210bc18a81f105ae31ec92682e11825499e35c90b1885e42c43d652658dc6241a931c6b90f5149863d6914b09c90db63a8836d24bf46643df525d8992139292dc3fb192e056c0ea81bd01862b3a92bc403192e184c8939256a4b3050c20081c1037a181c0618c9724af0754567520587de48143d552558d22086a929c607038148ae200922aa4a342dc3e0524f844e3eba926c25708460a4405a80250426039416552458dc61f02608ca0103ae28aa1b7c3f506de49141838c1108420eec21e4cc38186330a925c369038e0aba661c1bd052e0a440ac924898234914608836f1986331c1dd83072259330e91c8cc9060e0fd42fc90a50186330c0de814302b6314c1f787330f5623fc426924b087a0f6420e829118fa07c418a833ea4970e4c1d7833d062a31f2924c66904091dce210861708821dcc3e6524586de30442e690e7247710843ed923aa48342f43d3523b87ea0eec220522588420fd43eb92370885439e66381d515c930461b783f5244a48ec7be8c1105ae0c1c873923d8fc248de87b861305124412873d0e7247a2b82873c41b03aa2a8457186e521521f0456e890f0a821ae48734c119efa0fd4049843d0fc20f6420e923d24822fd46098aa1182a17e485290a90186304460781bd05221ae40a1815b03e22f9c18a83ef0e6648dc3d652419efa024c3f0923d08361b943e0890b122242ec44e90a924821acc74680c315c61ae456e524181261f849209245197a491e2a085f70c3d49161fa843d07ae17e48b287ad0e5a0fbc91f8c4d2487150430f524187ea10f41eb8cc5248242a465d52418bfe1ae43d687a707de1cb4628923f82b60d6291ec41b03aa304c66290a90dca0bac65d8f478a8a3d1a91dc3bb06dd47461fa830123a148e606190f6a46f23fc426833e86d7082c1b5523581862b82918c315246148ce2648522a463106c37282e504161f04486890f10aa210c917c369038e0ada916c069004948a63728906a44b17341b752218776024a1b7c3f515be0dbc1838a7903aa2d84854909d0c0e0a243f28a7916b615148828b630d72154c846436f95be0fd41b78b6103aa29e489390a90c1a184c5ad8b5d16c6150435c9221243a2d92910c41b0dc61f04485890f2176237c8b287150e662ccc1db8f7d05ca2c821b7cadf06dd) (ReplayFast.packedGroup 6 0xe647934c018d7a13243cf84d7014a13ac444889310c220ec2ad92a10be230046e792e8a4e710143da5247a4ea222291ac3cd15c248d41fe8bc116c2181c8f88c93169a07345679093018a32442fd81c102861cb41b78bb10e8232641f8929f11fe22948699272a46b1cb41e68ae1169a0734567836f17622f045b08c3f248e16fc649923524e716d464a52358a9a3244264852707da05142ae85fb0aee48d44538c99111e481a923c72d079a2b845a681cd159e2f045b085b5192a491c64c90f718a21cfc96880c50286324c64d8c910aba1e642fd9272a48f0f345708bc116c216d464a836f176230fc3968b4d0d76457447f88a50b7e324c0a285fd21a5331e16f86e5201533162ff9129253d330620d8812978307440eb8b4c96c3325c0e78b6095c30f341b785cd248e10340eb81d315c22f049724c7b8c264a72628c61325812f063968bc107d20bd466080a5018a32ec35e8cc718a20ff40ad81c10c26331494f8901120a20dc3ff8275085e07c41c9835506360e6c63d4cc7978232ec35e82f50e5a331c66286132582050c1d09296998f1af417a83e9253e240441b8cc699832f0417a872d07d243dc9818cc519821aec3d488ff120a21343ff923125263142972d24703ae074c5708bc1081a4b9498690f7198a0fa417a86bb260633042fe87ad120a1ffc47f884d25254b965e082f507d202940628cbb0d7a4c5c662861325ca31441d0842f10d243f466353179782031465d86bd014a0bd41f485ff0f5a240448288370ffe09d421781f107264c540f98c50a62b056c1ad53139c0e3e7c11a8f62a61b48c462852479762491c6488c9703aa2b3c06290f7193217e498686bb0f5a4a4448153118cca1b3c3228748a48f2ec435e9246a61f19b4103530d87e20fb464c8c3f260b184c9725247a60a491c64c530b87920cfa923d0f7014a132464b85410bee491c2755309884e4c1e3af86190f99491e44588c5248d4c1664b8bb105a7150498042cf85a60f64167530382ba47ba918c3fd24614c062fb921b11794bfe26488610ada13b291ac7970a9a324494f84c924694bf62ae8860a5f748d445e52f98bf613aa97bd2350f594bd60b480d10395481e303840521ee1f7c0529206a5e71aec17a927ea5e30bd4977c6bd25db14b493f52eb8c2e1f64974c4270f9d4b9e30390c8a5cb056c96052d7818a43da968c6050c2e1f5431552c1880a0702571c40515c643da863c90d0f7d2b8e27f872095bb03140df496f8c0a4b4234ac6950435144e05281bc879b0f341b7896f25ae0fdc56e851303aa2b8c6624b218dca431a571c3bb0fc22ac40498ac1883e0c2a558c3bb151b1f84220451395ba0fdc5468ae30c2643dc28987e11641144e57086130a26056c558814321ee02941fb82f10f6e2b043f0907aa1cf0fb41788cc783e609d256ec3f70f2e1e941dd8cc715c22a342fc86bb07e21eb447c8901106e439c550841705be093c950862f04de02940de90fb02b615643698add15621504194902aa1cf331c57085f9151a0fc435d87ad11f242dc1dd83f7083e11043ed927121cd331e1dd83f703aa2f0435d83f125ca4b04609841f08821f6c96f8cc6a5830bdc1f886bb082e093c06992a1106220f496052e5814a02a487d8cba8ee71f741fc86050ee61ed2971c41d25b94b861f886bb25bf106c06a853b11a94b761dd87e508814b6e20f92d987764ac287ac3f92209332620d90c690b7106c3a8885a997f0fcc1da844098fb01a410c4c53849e305e10582b0856b093c07082b4982b3d340e38eb297eb496c47f4be78dca2f1620d87c0978710843eb8440970f0cc47d14ae585e243d24b7c3cd06de4b5c4b787e10fb62b945c348d58dc623525c3c3bb07ee4aa45d48c13182e305460785f9170e49dc45e4ba9883e0c1421e4ae592de1f6c3f080f307ee42949548bc305be093c5d48cc719922b9465f85f907e222f4480883704e609bc05281f3037a056c6294ba985be105c5d48c7d0bf217f46604bc397822f145e185f905ca2ea24b7c3bb12de2e6621092b092df0eec0498305173225bc5c38c1307ee4aa4309907b181e1b4c5fa86bd0a8240ec846839702462f9c918c15b037925be5cc85f30776024c16b80f32552184c3698ba915ca331c4b78cbe9753105c3728ba917822f0c5df911d8d7232f62a0890697531b9463e86bb07e22ea263eccc5197a31de35e911c989b19a41014b998776024c18282d701e62e6496c4ba9a55e1eb25ccc41701e60fdc95481c3038241ec0ad8b9918f631f45d48c77164244725ccc1c10286070c6268bc517320e5c9184c4d814a2c843db841718a2314c626911d8a82447296ccb8707ee070c0e0907b014a2c840a1815b17ea1edc5f352d78b9a0f3296ac417049e1b9c26480e122f30ad48bc8522a547107c95152d381c23a82968c7e322094b3e2ff87aca59b093c0264ae595ca2f1495486bd197d1c9e09e87270acd4b2e8d987aca23b0b7c91447298e523e92862c3f3088142e68cc87c290b705c43e18813a172072a388c7dd10b50f361b783cd0fc21f943ed8813218a07340e88ae11782331466382f107e21aec20d911d1826093c37287c11216243c87e88430e21447620d83f7083e0c1421e839307620edc63d8c5102d60c540f992c9049a4b2c40e90b703961f04068911ca59720c442482750672)) (q (ReplayFast.packedGroup 6 0x1d841c453bb8d7232829dcc06d11f94ede92a86950f954ed616882cb0d224ece0318878a71b02dc9c65371884e4dc29d8c3a7130d4d76306935ca75f382c1148e5ca74b0c6c9cb881b0f424e929d6c3a707362d1a0a7c14f19154eae1f587aaa7531db43e853a78e961ef29d2c31b1036108c3d1934ca7471d140af835aa66f4e4c99b835aa7431bbc89e53718dde1bb49b8539f8fa61d840c487b49d4b3a9463e8fbca73b3eac8be8fdc829f082c617414b88b613a2000c14f0002052a9cdc1ef26e949a62ee9268a7331e8c12d83e2a72f0fec0fd874306ad4e5602f808ca6df03349b7539383f61d0c1ad5391a1761eb29c7c31d21954d5694d914b26a94e360648024a7171c6c3fa538980da08729c3c15502c200929aac5ff0d824d529c2c01f01d147b631991eca707082c1cd8faaa7030f741e98e96a6ff05c45ba537d87ba0f4c1ab4c89968e05b464447f58fea00d29bdc35706b201141015379935a26c432753778d762f2a3abc75f0ead4dd618e8024a6e70e6c4fa537187f6432c86e831f0c9d4dbe30881c4a6db0b340a682d09d2f437474b83e2a6d701048a6414d80d221e2075d1890c9e007c0754005800a05329b4c04308d94d9e27f8554a6cb38847d8936380c608629b0c5550a7640021a1c34307c54d7e2fe86bb0f594d760b281c4a6b70d2c14a535987d64b3a9abc6ef0c9d4d5605493538a5e4a2a997c6c1265d4d4636c87149f3701047cd490987fa242285ec6b90a8a42f4967534f87f6059406681c4a59f1ae4967534d8c9e1d8c10a8388a6970a5414c8257061d1d8e3ad87630c9d4cbe0548272a53f13ac4328838a4f70ff40e0511b8826446a91fd34524f546d626091b4a2e71d148b942758cd609d2634c3ef18d12ac61fc8ab08e8f14ac3a3523787fa48fa3cdc403246d1a963cd86a4a38f10548e3522d87fe48b273dc065265d22c62fe88b097870fe45e14035806a39ea81cc061207147c61f8929ea24f100489349098c1a47c245fc0471211016e02d88bea693435c8ae533587ee4292998c66926690d1e1a393308b1b19ac2c64173809205ca4b7c3f912dd49ce309927290ef12ec43b48e180e22382866c0492199499629b9264a2e70c6c0b29172a68f185c21287cc84eb11943088274a68b030c9185343818a4c0a9a0c76107154cfe1fe90a4a67b103c37282e9120d48b63a087b281330b34168809924594cee30881c2a6731b2c39053378e72193a3acc75d0eb14cd6020828f040d4cce3328c9a969b15745a6859ca66304ec392532f89564bda2c6c0470b194cb634786f0a65713ec366518980324622994c65522c5127e24f84fb08c14c960209324a633012498c531f81e204a28fcc78b263d1fd63fa91f8a64f1a741b741a383460222992c669051e080a991c1d1039e286a990c03b26314c7e3c887b4a63b12341b7531b8d1a1bd298cc28518994c5e3c98358a61b125c1b752fb89160dba97bc121006e0232972c5c31d093a2e03480f0987f01c474544b58cce00f425a8c3ea58300e494ec1b1097e023a949c7e10885496e345917e98d30514634523589120dba90cc7370f69481e39b872aa2f70b7c5455173875a0d621a9c04506a511de2c884769e071a1437844a7894e0dba23bc05308ed326e35391808217042c45f4c958c7a1b420fcc1f90521324e25f836e98f3199c2588c3f89f611a25e0d17b22c503e604a80f9015d2d8e2d4838a96c307ac7814b5f8f461ab42f84b5da1ee00fc628435386a64c3a3a3c5f725151cee39d87470c9d2c8612780d716412d362908b338ffa22ba590c2dd161b106459042758cd618b423580cb038909c613a83c304e12b868248e4b09164192567c4950926397245ed0511c7e126482c43cd8c1a22f21b7c3cd15c22f045b085bf06dd22f63ef873f24e50dbe5708acf039e0f345a68c5116c648645e08b61216603145ad836f161a0fa45ae860703820ff45998733253e240444788f90d8217fc3cb80a516be4bfc45e4b5f95c22b3c0e783cd169a31445b1921917822d8485980c516b60dbc58683e916ba181c0e083fd16661ccc61f929e969b2b3c0e78ae116ba48641e68bc116c22d345af8b5b018a43dc8498b6307fa17f459988b1187f23e485b8acf039e10341e68ae117822d843ec924516c92d7e5a68b5f15c20dbc56781cf0d7a2c325afc3cd15c22f045b08acf039e0dbc58682f50a5a49fc3ec8b64969b050c56781cf15c22d7490c83cd17822d845a688bd959e073c57083cd17822d843038b5b099217ec1b78b0d07d216d45af855d117a149c35e8c0116c649cc903872d24b62232600c79725ed22f62fd86070c56185c5b2879910be218448188a10aee1cb493988bd16c52d36303854d018a18ac2f3850d0a12011c9264acf879a2b845a68bc116c207345678c0119220dbc5d885b5192a031484983fd187e42cc0a183e521ee326435d8c9318d317f439987af22e6434a600c3cd06de2b845e08b610c0e48d46008c9b18d249cc63c8c938b7e324a63ccbb1193217fc26487990b6a32542ae92fa98d30f346008ae106de2ec45e08b610fbe326c20d8c990bfe49b445e4c01879a2b845e08b610fb20f345708bc116c2185c26b923506de2ec4303862b0a4e1af49398c990da61e5c1f885ff1802424c1e783fd0f9a30fc5a687610ebe0d7c3bf8c6918f2) (q (ReplayFast.packedGroup 6 0x1e6c27fc2ff26c10d3e0848c7b0d660d4c207834f284a50621a9c353069e31c495386e301aa16f4a33436b882a1d449a6919906d50d4e1a9810921ee02dc1a78a1714362d7462892a702a2009463d86c524e61994309821782f20ecc90c87630c9e085c1c64353821243dc9398c5106a60d3c5ae92a7260a311c63d8bb9284a03cc18881f301aa3a1c29d91a109fe0172953d195069f04241a7923d254d522610c936300da06da953c109069e50d41a783bb01e60c2c049434f82120fe40799489254e47449398c7b0f3643dc1a7828f0886525420e82eb0c161e24a3c801504324f3c92752a7a54e0bdc7ff52a7821252241c9927318f6314487b834f0e5a1acc0a180a51ffe52640f992a6a9130fe43cc809308820b5c203841d083e5254a17927318f61e6c87b86b31ffe0294a44874129315226127804d87da0c5402652a787da4a9a15bc1f317d9042608482b703a632d215bc1d3056e04248548ca108362b7e2a280d515bd4f9e2e7836e856f04240e982b6a40b18440ac9488856f509420d82b69e8f21b48e34adf8dc6482215bcbb90d765062084c2b702120eeca4b4109856e04248e890a90776525486181cd16d50ade08491d107ea110420e82b7292e529464542b787ea110420e840707ae024c16b91d11e8e0adc854920515be2fb49efc15b27ce48c2902cbfb1902430e35c93de95bf1b9410580d3178a430c15942b7a3a2024c16b83f50882101c20e8f4707de42a499a8adf062a0e5c15b8c23183a17f439986b9240a40ec0a1828903792b7e5fd8adf19010ade10582b69e8f5254a1786e5041642a415b839f1e8e2daa15bc2b724aa3ef2084c10907765282a52cc2f0dca034c42d94a38b7a339aa50c09301e60c2ca4fc41f256152761fb907aa89b242c5f341099ffe525c08483b1285e3ffca269496a93705c41b65499839a2ce2084c3f107ee1104049841f05ae0424a4a5497839a2deaa4ac1cd165150be0e68b46a4a350bc46e41098dca1aec928883111b64a840848714a6df10049b75493a152315a9b0c0f326c117ae8a092c52372433488085ea95832b04220544b87da099c1998329289552468a092c50f65523e05290f6887f107421f52158dca093c90a548d87f2182aa45c3e70679522606581bea90f0a24186548597da0e545fd548390ce520685b9432a8ff0fac3d6516d8d2645b2a3ec413083632323f8c24f07da1fc2a3dc61b0be151e66288b5d02cd1ea685d87a9065f43f43f8832f04dd51de9bb8cd90d7a2f7a9bbc6b926ed4ce62019338a433100c90c547588060f8aa39c2910d4e51c633486cc81cf007400b80e6a8170f24189940b055d51be3b087d0a8db1f6c909546b82860ce2a34c3230711519e42d8caea173105485c8370a8cb190c32486f0a8c71ccc2fe814524095186372885aa3af0fbc967443f876210fa305c60b23ad513e1e48313289d517e37186e7186105be0b7836ca7530c841c547218a76147a363c60f0d8e1cf43d846c3884a4ea204bc60f0e421ed436186c7012d5176344864ea8b71b9c291545987a20e2aa2bc55d0ae9515685b8be6a16b10743ed87612169514e10480d1059551462e38ca890e710443728872a89f0e24158c2090561513620a86bb05ee50621b6c41506d9512e43189050f51512619083e2a88f0a4ca22c0412887198c10254418572036aa1fc03b04090ade372903c85670adc1e382b2a87b198c14a414d8d1605327c3c0491f0d50eea1d8c3b074231c2a1dc3970736311a56fc54515bd478e1ff91e2807f010401f8354a8730ffc1a78440a86f0ffc1db8a8ca86b107c5585433881e4912a18c3e904dd4d5e3769356a85f43f4139542d802600240674609a7f21eca0a4c037029117ae304850f0bd6163aa14c3fd285150aea0e803b06a950a60ad8f5d24614eb69d68c71073e2d5293ec5fd24f9509e1198e1484bb097405c91aca84b0bfc17b8bb8a84707b40f582cca84346cc3d4541f8c321f42a0ec3552802080aa0dc6690d9d4d363a887c28e870c6c3a187392699476e3d191daa8331b8c29d8906a82f18f43675415a16e2f12a09c03f00820d6aa08c2d105961a4443c434f869e49caa07c7410fa649caa06c5650be1502e1048386a81328d451c8024a80f43543088a389ebb50047ae8354a80b210c4878be6a8074a6c8d993f4a5871094961540186aa19b41ac53ff87e209cc3d7d1b30f5d4cbe676932f19b54ff60a18c50a7f70d5c1f181f1049a09ba9fcc3570cd24dea9fbc0a521f54fd605486c104e14fce91b83d7197d4fc633490f2a4a31064928532f87e247c48d9932ea7df104420c8c8ca7db08fc7d74dfd9c1e37f411f8e10a7d706dc2de818a869f0d3c62853df8a8a0bac20c9228a49f4f7c7b7924f1c3d4f7e9ef823504823d629f4c5cf192d4f9e1418354a7cb017c03182caa7c716f465751a782f2469a9f0ce251f6a089c7bc53df9bfe08a470653dd8c82191c37853db8d221bca9ecd0a919414f5e1218247045a3ee26fcc75102de37e2720c4891c814f561fd8161019206f29e7c089279e00e40de53d391f24f4685b91c6a79f00dc04453cda79633e41228d00a79733dc6bc82491b014f260308180a78f00dc04553afa75e38529a7c60d269d4f166cc8dc9047e358a9e1cd991b92092468553c1868a0f8a9dfcfbd1c2a08f47b253bd8636) (ReplayFast.packedGroup 6 0xd9c2cc9500aa07369c2458d0aaa030a945fc48bf8cde22faa7fcd7f0e0a36e2a7ed4fd091a124c6ce54fd9b5212246cf54fb9b0235bc1f083db059a370c1528d811b220f541ed843d085a2fcaa7cc7011b8153de256836ea9eb16ac84554f389560dba37dc68f0df553c66e387771b9153be3d187a103d21144337864ea9db1c146d754eb9b5636842458d00a9930fe4a644e0580c63812a74c6bd0d762bb2a73c3f703790d161a28fa4a9cb0cd43fa53718f3e4dc2941c3ff0c0a4a0a8f9c061007247ca9dfd3bf0462089470554e3818a142aa70c2251f69537e1418172a9bb0a0c9b554db883e43128e9c11923a553661cb8c72a9af138c1358b9aa9ab0fdc9a654d3a9a6381c71782251c25534ea69823d04623d8aa69cf81044e3eeaa68c243047a3dc25cccb9915d5533e81d8fa7044a3f52a66c3f3293211023d9c3f90f654d261f382f50d764d22a65c7df24e553263f187b482df0c540b754c787f21f8c22154c58fc243d2a50c7412941530e17a842ea91b1f84a4654c1884e1f2aa5fc1f300b91a26344847aa3371e64127919b17cd2fd6458873317e952f60349134a977106c0e54fe99fd2125c2488fe4a97307fc10080090c6621e29dec3ad27790d4e2018352a66f104c99b4149823e05228b9c3fd22e54bfe2fd92fea55f0b949574099a8460262600c3eb18014a161f692848b2f106c2cb52bb87da4aea661c401198552de2d594aca96b0d5c3168354a9670fc43d553f383ae4fcaa58c3cf07154e8e2e785bd090105de1dc93a282a7054c0bb54af8b0e0d62a56c06f09013d6e34b864e8a07140c7ad54aba34a0e2a7f9ce27091238a27f4cfe909163fcaa54d0190916408aa53c7ad2176103c434842ea94b387c70c84891c3552861ff87b885e70b745de42e785ce0bcc5c94fad9fb638741188faca9330f5c1e78356a92f006c00680cea92b07a4a4a53cd8c261ee29e5d24f0686360467b82351ac9383e70793caa3170fcc8c5535d87fa4d72707d3cd0486091c6c84e0d9c1e3832a4ac1ed052551a62fb85f51939504e2fb85f518311596a0991a082ef15940bb4bb19762116c5da54678bee17d4573542f88c211947c5866b06b5509632f866306ad38467088466a7af1984235525f8bf217d46554371882a497c1b8536983a22a12708c3fd02c2010c0de4e0fa7ae384411782451c1d38469eb8e11045638b27e9c3fd27360d641ab81e9270d3ebe31d86490da90c763348fd282ef0c740bb4f7f8bf217dc5764f618cce11927adc66726d11d9e212876728d139b60328e05807602321a4c03b27290d0e1a483429c031e7c18d8e6c9bfb38147ad8e01045209046fe4f5b9c0a09241198dfc9c03380411a8f5a9c0b38147b08225047a37f27b0cfb9044e38b2702cf7f1ec208c47024e0da84a3eac7d782491c195096a128e1f0466385aa12c23504623f729ffc63f0acd0be61f483eb13650b8e17c82e2a7ef17e42fb8ca2a6eb0ff4543d0dd26ea0f8a171c2e3170a0bbc54f42f985f22a1a99dc0c526754fce0e88964a7bf42ec94d538d8bf217dc2fa8ccea2f718748ca81d103ae29da543c2e105da2a1a662c6c107e23312171c2e322f54d863069126a66f05c40e54833a54220cc5f35281a4e64a0463d53118cca1b4290ac41505e20fb43cc9214a58f0c1c8875249852e01149244c5385e21b9462948cf97ce439496742bba1ca1eb2084cb99057646541dc82bb1732465442982fd26c203cc15d8b99232a0ff446785dd02b648c49978109061e0c449ef828325d207bc37686ef266d0aee08482bb084e03cc5cc82fd061e4c427ffc6e71d413c1e18a87f085770bf478390a926c20aec9c68b99265e4654084879f1e0e100486e876103123ffc0e08151258d4e360798f0708022e648ca932f02121e7c86e830f04ae0f8c19092c788021d841d981891d364e340e142bb9e0e100408480f3057642a407985550a7603547584fff85fa4c42783cb9927e610148ca8f071ffe07cc5cc80f306220bf47bc92c703fe4814a3b53f397320bf48ce80f306223c1c7ff81f31ef13ffe0e98bb89e0f074c6234e9b82f2084c1c6434f87420d3a5ccc10907ee108453c810908420fdc2218b9927e6042421083f701e60aec7838301215203549db853b0aaa3a6c1dd942f04165252783c10907ee10849f98b99233a0eec9838185191252647ff81f31e0d46768dc910103790aee3cf80ed23a60aec8a1919d0f954fce1d88b98a52b4a5419c53bb8cba19943ca52a782ba0712644d2a719114dfe32e90f2a69b18340e14b9997320422075c0e701d54c4607980ed01aa3a8a754c4711d5117162e29310a65f074c50d52dba77632d2953c16b26fd4666064815903793a96005800901d11d8e01d808889ff0c941f143538d921cf43d9434f83e63d9a084c109069e0d4c99c879b0ec613fc65b4763869e04241a981cd247a2df21a9c10906a604245f0834f05ee07345be930518ce43dc0528c51028631ec359840520f61edc646434f82120d3c1a9c1d3196d0d3e084835323a230c41a780d323a230c41fb907b191a082c1dd92d924420f5c9ef8c67072e3a921a9c10919da2f8417b86bb069e4cd467185fd06a61d8c12792db18610d4e1dd83528ec733b499793f727fd0d4e99a8ce30e5a1ccc9f98c66869f04240e68b7c821304241a9834f2672))))) (q (q (q (ReplayFast.packedGroup 6 0x1d342438d2f0a3a36e23a6cd290a3a369239ac00508c10a3ea7e828e893f0a9c001849f0cc619bca7e8daa893f000c18793211b5a0a9c6d4803b090a17bc2f182030506143423094fd1b5647ec37f8dae861f000c0a982a707b60f8402f806305961e7c077830f1b5234ac28c8dae861f0f6c1f082cb0f3e03bc1878d2f0a2a34da187c79f01de147428b8db8854f054c02f8061000612141f083d5061e02440908125093e0a9c24487350e9a05cc25a82968e9b071c69447359a96545c0b942a78006054c02f806300c20c3c2428091024a127c1ed83e1059600643d187a10bd217b40f487351a9e3524331864f0d0e1a142d68793054d1cd624f87a30f4207a439a8d6f1a42198c32786850a3a35ca39ac49f07b60f8416587a30f4217a41ef85ed03d2071c6988d230cc6193c3438685072216b469c95011a6d127e69581c71a990c3e1ed815300be0184031801900061e8c1f087a107be07a403e849f1a5635ac6a687351b56198c187864f059635f434382a3072236c41b380d515391cd60a980030dd3018c6b58233036a363224fc15300c6127c2448735072608cc1ea83df1ad206c4374473587aa0f7c0da81b11b161ba68e58358893f054c02f8061093e1a0c187c15300fa018c02f848507c20f541ed866323f60b542ab92dd061d127e0a983db00be17a4030806300060f842f682cb093e1a0c34386850b5a0ee41538d850a3a348a153c3db07be0e441538d510a3a3472153c2a71a4208ac69242a78dd2359c6ba8d730b320d941538bf88dd314741158d948d0734c40e38d4e8caf35bc1158d90893f0f6c1f0815300be018c165807d00321e8c3d081e90c9e198c0fd8d8121c20b8a0a9c03b0006054c31c8205090a023c0468451093e049408d83d507be47140da86310f061e1c6e48657091236341228d7c8caf11442d4cd29038e352a24fc48507aa0f7ca7e86310f0e11e66d5828f9b42121c6da4153890a00ec04783d507be054c24f8f8682a7121401d808d02a6006c04783d507be07a48ec81b5051e49ac7ae81fe851f00ec242808f0bde0f840468153051e06d48ec87a307aa178c3ce83df0146142408c8587285650043668296851f4bdc08d80a282a700ec24283df0bda07a41474003890a0f842f783df0bda07a422980030b5200ec736806502a6047c08c80a3051f11e40124153890a000c2d4803b00ca023c736845307c217bc0f4828f1cf6046c05180250b0e054c8de458787c20f540ff82050cd20a5a23cd1c523b20502147c48508f2000c2d4828f0076019404783db07be161c8e281b516c6362c1198d688b0f121423c80030b520a3ca77868f2a3253fa24fd1cb0c610a3e73688e907c20f546d0817329de118434780c71b860a3c6c08297096a5452147c1250009000e23c88e9090a1a746d08461101200a498c80051b82000c32b85871b8900a6474828f02e500162f785e32632537c28640038d3a23a423c8da10cde121410f8d17005253bc3478dc3093e3704351817303d23d6c6b781e50bd2114c2f187a30bde45b46e388090ad2118426b86731f0e0c9c13288bf0b0e35046e2871b0e6a239447580030fd61fdc03b80048007239447387eb101a000c05745a988f233eca77868f1a0a12144748d010e0633fca77868f1a0a05cc33788e91a020f841ea849f043e542414b447988a61e8c1f085ef0f4217a41ed85e30f3e0f7c0f484490d06195424b85a91eb645b432786730d1e341c025806f00d6019423c8cf107220b546778cf51a1234141b382ad03ca2fe45ff82110dd21d348fe4d078d06125c0f485a91eb612142498d070f421e8c229864f0d1e3414a848cf5045e33da683c1e908a63d6c1f085ef07be17b401d8e6d040647148ec8141004a49ac051811902361b5e6bf822f1ad918c68ec81b506b116a63418497090a19b433486330caa11241ed83df21b2453c025806f00e201946788cf51a06341c67786792a16341435182ad0c6234243bf83870b5118c60f2871b06ce18c436b82108d0723a424286831a0201948a788e90d06340424280650076023c73684530f460f842f787a10bd20f6c2f183df0bda07a47ad916d0c9e080c6e3868f238a47640da8d4f071605046c88365004a49ac93c94fa91d307a4331945c8d07125422484851b6a549c3c5877f1b8a371c32d871b11d2353c027952923ea35bc1b386832a1654ac03591212a5a08b46c0552d823a16d42ab552b9a6235bc0f283e107b61e7c6e182d5055a08445ff882b0dd22342a94c77f07b60f7c8e68390aa4f12144748d9107b60f7c5b19525846235ba2d4c7a10f3e16a25b1d1f516c62382a91c70b1b6d54866e28da11b8e350438d94e4aa3f1c3c6be4f5b8f461e842298f5aaa3b1e7c37854af90121624a57551b8f461e7c7c455198e1e1c0c6c2532b8f461e74387870b19fe4cac681551780920f841ea95168df71e8c3cf86faaa2f1fa463c8296a9f3371c3bc8dc8851f53bc6c0868f1b86545c68b828f29f1545ea77868f1b8636041f083d5014a0a5c24f95158e0e36d2a89c78d1b6551763d187a108a65172a88c041050604548d04d0d858a03ba015c02900563432a87d4af1011543627191628d271e8c3ce8692aa171e8c996c79f265954263d1879d0dfa340c349c285283516a634985a90edd541e24884971b395416248836eaa03) (ReplayFast.packedGroup 6 0x253c6bf8247048a08bc67f8d8f1ada00ec416828b0b0e36f44758d3e815f009c029807b1b6a36dc05780f78dfa36e2057c053004e36dc03d8db5015e345414188e4815f014c0138db704ca239c03d8db50caa000c3d183e107aa1e7c052803309c621fc14b8875061e20346b68235046633fc6c788c11a5e025407b80ae81f71e8c3cf81071afe253c6db86fd1b720c3c6b68235046603ea083c247048a03ee67f84451b1d01ee01386830cc602c4331805311ce009c00187a30f4207a46db80fb1b7219f435181070c9e1a1c3458dbd1ada0d2468a936b288a0a0c6bf822d19fe01ec28e8d2e8693079432c844b10fe21c43f5871b0f0e36ea083c053004e36dc07d8db911ce198c341879f020e3e6c68a84e30dc6290a083c053004e36dc07d8db90e0235fa07dc7a30d0a5472029c7a30f3e014c7818053004e1a0c40a81071b8203ec15ec70d1b0103ee3cf8d0d01f5041e029810708ee009c34188150e1235c411a82331a06364c46087f6820f009c341881500a60f841ea879f057a041c0528297069200ec875820286931c243f442bd8f460f841ed879f0de203bc34882ca820f161408383491aca091c1228cf5057a359a1a4c235045e08cc67b8d79057b017c08981b50ec5041e688822f1a1d03ee28b8d3080f7017c2f1811321921d8a029c515004e239c34188151b9626246e180530e1a3612029c663102a372c26e865900063e6c68c803310fe21d443d880d100e03ec6828053020e01ec28b8d371d1e35cc1188d95057a066c6a240fb8cc63e6c68c85ef0bd2178c2f6900d04ca0d2489780fb012a02ba1a4c11909860d224c4c515004e1a0c40a87091b9523ae193938a91cf009c34187a30f3a23ac6d0866311ce23ac6d080271b3e1e8c3cf86ff1e0636924a7c7a30f3a19a414286d4918300ec0da88c091d7009c6cf85150a2e369469485851ad208d41178cfb23a635ea473c6cd1b4523963858d7e917f51c46db487f8066543240ac7a30f3a51c23fbc5171a651fa668182471b05194609081c2804f009c14784bf0ca21fa49e140278fee194401387771b2e092434c8d088fef009c3f494f08d33000c6494651804e1dfc3c88dd6820707545414027851e009c08187e9097e1e443288dc31a023644a8d95248ca3009c3c884bf020619443d1879f1f123414340c2491b2919460138791097e194467a82491acd1946119823519f111de3d1879f061f0b049ed402782061fa46e48dd31b4e0c3c6e880270e163622013c30f1ba21e7c875802680b706d440740278006009c7cd8d1b09c64ca4438916100b6354c23b8651277235da328c233046a366468581251f1d11de3d187a1002200ec8c08d0b046a35da013c0270066080c1418d1a861f195400187a30f3a4c9433486930d9a506c68d8d8909ae0994019916310ea203407c8d3b0b0a08bc6bb410382060c3c38286fd1b121a4c6e8428b808a0a2a187c1030f3a1e7c31487830fce1e4423b830e8b530f541ed843c861f1bf445f41038e961b643f4846f061e1a6431980031b921e0c3c88d912a42011410181030d2614746988069253a383a081c7910f3e1e7431487e707aa0f6c21e8dc10f2236443cf879d0c521f9c6d085ef0bc60c1c40a82830aae340468b850f0342040c2e784e314f511de1ea83db0b510c3e3f487a30f4207a423b864f23120c3c32887831b91194637e878b0fd21a0470786510d2609246c94681802212fc04687050f0604946c4430f83d21e843d1864f002208148c487e907aa0f7c18786fd0d021fdc1ac929d0ca3194468147f78dfa0c9c1a580030fed1a0600186fd064e1a041a587f7917e1c143498d3d1af64e2c6c346818fd201cc7078693117d0c3e0088205064e080c0018da11b8a1c6c3fa8d4106964a74680830f1b8219463498e0e861f1acc2f785e30f3a1e7c3808dc91b0218a43f383070506345c2878103061d11de340874b0fd2112c001879d0ca219a433688bf0dfa1a8c3808da11b8a37246c0871b0f223644a9088151a0200b40d0847710fe4f9c47244778d0211dc3fb48e5a20623448b186b9131122fe3f480031b82368c6e687050e36360c6e887911b2653946a182492a12205625f81b1101f049404847f780b614746a78d3100ce069c8d247e9897a0a3a3a6c61f09923c023a2c717282a236a187c94f0d7224e2147c00306dd054e1f083d5061d02c63d1879d0d99000e05880031f0e121440487ed051d000e05880032a2602c40a9878d2a051ba62f785e30d26537428746838bde178c28493250a0d0a3e1ea83df0e8a4c5a058c28f02a6000c24294eb1a0236ac0b98f8708c220242478265064e135c2b48db50fd2162468b8d4100560006081819b0162000440a880e8caf541c67e848919f516a6349843c893f45ec8ca8a81039e2b5a153d17719fe12446d4428f82a61214153849109120a3c67d42a78006054c2428cfd092e3674147c1731f0e11849a7880882a7000c24283e107aa00ec0a982a7288607fc7c382050cd20a3c6d594fd0dd20244187c121024a0a5a147c2a71f0e00eca21815300be01840318003090a0a3c1878587024202442d484891b0206d432b430f80060a9c7c3803b28860a3c0a9805f00c2018c092830f09121a0a187c4851b4235a47ca82331b150a9e0a9805f00061214153830f093e1cd4147866323f6)) (q (ReplayFast.packedGroup 6 0x4222230cdc11b961c146c144458a3a3aea1bbc6b90d7626a21a4c4c90dc6106c06a9202861f0064008808e859b0ed48c542bd81aa2482152c41f22e90a3e503845b141905ce00c938482a728e435c8a60821715c419b89d681f3114c22880f8820f171c4c340fb892e390207cd027203e122481a40f7911e139207ac6270c464352058c3f3088502be3cf861721a901ee1bb88d880e318cc64a405b80c6220a027c04f021501267f494a4806b140c2c681c480570fc435d85f90f59009e07089c0800b0b9491440038c0a5322000c0031f0e0f541ef8001000a12c4a5740058056009c0028db4805700040018f8707aa0f7c25b87ed2a1d0016013802b000a36ea015c0270f0636fa002c001004e363c00194ef1f0e0f541ef872d06b2162474280051afe1c146dc8691046635b2000c027000619bc22887a30f4200048c0802b006a36e437e8db70e0a4c646bf4035800600043d184510f4219bc8c087911ba6000c0248c790f2200ac017c6fd1ba100ae00194ef00021a2c0138173005e545c6da4001804e000c0b980012a2e00ac3c98db48057009c00181730002545c36b400180061e4c017803509621e44000805b1a1500063c9802f006a000c337828b29be00ac25888090ad2118426b87911f0e05cc19382651a8e000468d40358006009c6b68735097208d467f402f80063e1c0b994df0cde0a2c013832704ca36d46a08d1709621a6401784611012340426b85690001009e0018f8702e601241ea83df0a4e009c01a84b923961624230873506b206d4047809100be031c0954035800619bc8b8802680531d44003402780f6000c0138071006a02bc474802926323702057c00329de36b46d593190d1602bc6be40358006009c03d80351b5a4c64a8f40358a4e000c07b803480e3000c013807b29de340c67e931911d21a3ca8c8d00806b000ca77868f2a31009e293800301f21e8c00184510f4219bc013918129de1a2ca8c8034804f000ca77866f004e33dc99587071a021a146824027804e1c3c38380f5000653bc3428070804f000ca778f87004e02c46c040278d0a009a07cc0051d0a170c39a40f789421cd207acd85045a35ca03dc52700060a3c03d870900060a3c25b82bc816301cc1f083db1c1e091c9e5407b800a4b92029cdab006b14546e140278a2a3612001c02700061a5c405400380f6009c4748053006a000c3848d8100e308b46b7400380f6009c4748053006a000c0f480711b4235bc016865909ba07948b18871046236443c58dc501ee370c07a867f016103de22987a30f421e7c34790eb0c9d03d669885191b8502c66d08659089202c46e186a30fd61c6ca7c40b1858a1bea038c07100f7009c47480350a4e1a0c03d80f7004d01ee40a8dc0804f014c01a85270d06009c03d8dab01ea36b44a780b081eb009c03d8dab00a61e8c3cf8247046a35f46b5830f0dfa36ba03dc0272a25014e013805311d201ec6be80350a4e1a0c38688151b5901ee029802711d200d429386830f461e7c4a78dad0dfe01ea029c035004e014c6d580f90e1236b2029c05301ea03de07b80f90f464cb46e540f9806a149c341881481ef1c0c01a40f580a6114c01a85270d06000c3d183e10f420f6c0f48dc11b4234049928669129e345c7ad864f1b02137c6b7868f1b860b3415284ad181d014e00194f700a501c6384803480a700d43848d00806b009c01a80710d6603ec02980f51b5603dc68040f58cc623a467e84c1201a47ec0a980f91b5d014e07d8035004e014c6d580f50f1e36ca07ac027020e1a7c0138d8d00e207a43d087a30cc6193c008914d0046007c8c480271b3a090c1188d7d1ad61ba47478f9b16c234ac689830309c603d449c4107a276363434582311ad5014e0298034820b1c046c040fb81f600d40828107004e1a6467e41a380c2068a083c0f72a163412082c0fb006a009c0828daf00e2009c3858db31afa11dc6b5879104663632082c0fb020a542c3c88dd2820b03eca85868081f700d437e807081f300ec36c800307c20f6c70293951ad634ac16a82ad01aa2a8207bc00329e501c601380531b3a36b43498d7d00e236aca7680f719fa0c7413293251a2600cc0388dab0d2635f4001881509ae4ca443a880d01f234ac2c2822f1ad503de0388dab0d2602c66be87a30f3e1c146d78f89015f08b46b540718d2635f49928d130cd21e8c3d0879f03d202c40388cfd020a08b46b5868b1ebe193c2a593dd12ae1b8c6d7407b9e0636ba038cd7d236a35ac1158db30f1e3632029c003094d00d63d1879d0d0622fc0138da911d236d407b80351b1e009c6d488e900a636d201ac0271b5223a46da80351ada01c437e8db911fa239201ac0271b5201ec6dd8d9f006a23a46da879f0dfa111201ac8e91b6a19e40f286550892114c00187a30bde1e842f485e303d245b4145864f1b7a34fc347871b006a42b46dc407b804e36a44748db508a61e8c3d081e90cda193c34780f680a7091412482331afe33fc8ef8d6c804f009c34188e700a601ec6da80fb1b76041c6db80af06923454020820311ca1e7ca888d2f0a3a11168758db88693009c34188e700a601ec6da80fb1b76041c0578db70f461e7c1a491010696363c11982451ada35fc37e830f1b710d262718dbb0bc61e742f68d3f0b1e15c45e386bb199d041e00193250cd2) (q (ReplayFast.packedGroup 6 0x53340e68949060e080a199c74103771f84939415f8da25282083c15f020e277c21580730c8e18e401180190022007c997835d12920ff4991933b130e502491890c902b64d141dc83330daa3bd476e842d1df21e040dd4631a67606ce91c86d682bf057c1ae8a6082bf1e94318815f130e07644a4810713be0ff499d82d70c8e190431c864b0d9a0bd417493791386030c86d415f8c6210b408389df00460064008801f0d0e201ca0485cf00e628ac0af83b90f1a3b7a0afc45102be06cc526845b0d451a1e216810713be01cc22984510b9e28ac3f5873503661a1a39ac0730fd60ee422984510e691fae2298451036a06c476a8edb09123b5a318c80b0b9e202c3188807147118c639687eb101618c44d88a2b0bfe4a6c47f88a500e6171c2de8a4d14ae116ca2b47e98d3a1c62318ca2b020e277c323864108a611441fd87e90fee252431883030dea270c299869d0dce41c482a90830916049472b47e98022008c00f8019281228ac3d281530d3a1fa2318ca2b020e277c03984530032114402481b5036218c4767831b26e5202e0e7898683770044011801f0032502403986470c72114c22881bb01861b541998ef31dda3b4c7738489023e048c2628a2a8fd7041c4ef802300221fac3fb8949100e242430880c50df1201e083885313bd1fde08389df03b2214c4c347eb8f4a054c0088023003e0064a04869b0fd317fc1f587ad1202237c944410786ba298419380730c8e18e401180190022192c00f87e9020e29343a487330fd6059c38d85990daa50241998ef48fd70d745308107149a17f403985bd14ae15745fa4107839e041a3f4c94908564cba1aed0f708564cbc4a480c52472101430986470c720d723b1c1f305da3d9a343c687295238b239ac6871db51c6e01180110802030c9b0816703791bee9ad8e8c8d33042463d89490c8e18e495492390da119e605286538a5a4a2a2c7c6d129890d763688c7b0f061ee20d6c6470c7211542288611018a143c89386ce81f30c14084894880e706b44c381430c8e18e4228819b18a203e4526814513be0ff493d81bd0bba178c30894070d32030c039835d0daa0ccc71d85711cc10d760a181ad130e03e4526814513be49ec2f185dd280e18441fe81bd18a206740cd86470c72030c36a833300e61e2c717407380e603e60a181ad130e06741ae869b08a2115c30685c30b1e28ac3c5878301f10d7634c86790df601ce0a181ad130e29340a289df07fa1ba451c80730c8e18e400c801118a206f453080a50ca6030c08987971362080c36a833306ba1cb48f888f91202223c97f435d80320d6c1ae83b7075a0f5c1ee8a1b13ea504417689c304164d9237dc011003219e40d685c3011d1ba630880c503891b5e3688c7a8cf319e434cc1ad0d07261c340c1cd129119fe20281c48cf319e40d68987028618e401180190022114434087870f2619fc341819100f228ac2e185b9097a29340a289df07fa0d6c1ac820306364dbc0618187147239ac78f84df1e4519fe0d68987028619fa341c7930f0e114471986831c4d1a0633c84510d0238e434c8e2d0f163964341c571149a170c2d886828d3306b40ce89868d0306b40cd89868cf306b44c3845308a219e48208e43033e01e48118a2b0f16170c8398571149919e60d689870286114c3c387930cf238a433fd3b1074a0e7c50d89df0ca227d233cc7930f0e06b44c3845308a2067c03c9025202a28ac2b885c3149919461f98650835b1a0433c8a1b028616f42e785c714ae28ac526855d035a31442cc8a61147217f422d867f13be1ccc2b988a511fe4eaa33fc5c7149a173c51585991472116c62883b30c8e18e4228831b268a48dc19986d50f06417a0d6c5c7149a173c51585bd14ae1a0433c8a1b028618e432589f50d32277c6288a610e9206b422d8a390b33184456e41ad8e66171c22984510cfe41140d6877f1e6e166483146a38f1a407a34fd2cf0d72240444784e88d330ee42e38a4d0b9e28ac34086791436050c323863908a24dcc6288853268a298451c86d51362116c360901a8d2f0ffc1ac4693863610949a046879fe6124424b90148d0728ac2388a568d03252433c932e8cff18e43258451064e0e543998749203919f61f983b5197e024c1eb8307283919e60a18c5107ee070430881530c8e18e436685dd0bc6501c53094e7014a4cd452684510b9e28ac22d853f209613a42ac888f0186240432cd29b136115b62b684e48cab0fbc86b88b08ca30c6c1d48358870f10741c3433394c21b044d8410ba1aa114c22883df07aa00046d983330ca2042c0d8950327cd042e0008d6308a2369c22b8d470b1e042a328c35d03660d5a199c4511b4e00041ea83df0046004419985690ae2351c0b383570002358c32080190cb10cce22880011ac6006400884570caa163c2e186790ca227441998d990f263724120808f1a1519462298db308a2369c1ea80190022121ca818dbf0ca2022a33cc0011ac60f541ef83570f26220c6e482411a1519560008d6307aa0f7c32080190caa275c1ab8659875a1e4c6e48879045235da32ac0011ac6008c0088327066e059c6a3462788aa115c6ea85f08b2f191c31c845508a2141c28482890d9d161e21293bc89bb44fc30f44c381c23af225bc1d312d1129e264852f0b2d02be30380ae8943224447144778a5a) (ReplayFast.packedGroup 6 0x7c29b80e909de248415e86e71d5e155430880cd21f1163e18781d500e5015620e805488a70ea489841b381860a420a9c7d71ed9042e3f0922c80ab0ea402a41058c8e18e40858613020a163a085c453020b4aa4085830f020a054c2ab8073036616e430d471b8e363dc47c082431c0d1c6e38d8e2f04723f7a38dd4d1046e3882229c30f00e6114c085852703a225d44ad9301131d1a0e9d7822704823f32080c1010d0608dc11d82231f711a0e472822527d9195e1da93148c832b0404945e98832466a229c5cf08a6042c18785568a0f10843e544538b9e114a230c5f908ab486c0154453a552042c18785508217042c2e7845282170c3c039871b2552042a229c36f0c8218e422986a108c21a0a229c10b0032114c8fb8c4e88a7042c22a81130c8218e4350846108a5115622a84510a121fa42854453815e114c34e908320ca14747564461861e14c4039445787ee1aaa1bbd2fb1c99042e31c801102160ddc101805c86ef191c31c86d106ee31ec3f0837788ae191c31c86d102160ddc23090810f2208fc81544618c8e18e4368846088af1e3432386390da2042c22b846186ee423222bc6470c721b443c387b282e7394c1138fc882170c3c29b8072820b17a42f181050f1a1e1c08541058f3a191c31c86cf02e6115c0578461020a370a230c0af0e161bf46c24457815e11820b9c4570a0e04740b944578f3a191c31c845308ae1b541bb8dad015e372c28e8d3288af115422985070bc60c3c22884570cae143c6d688eb08a602bc6d78557097a1bf46d544578bd2115405785e30f3a191c31c8457102a44bc3678d331a761e3437e8d30902b115428385e308a2195c287881511d70f541ed8123087a1e442214815800202bc28e8d610a0e0c3c2ab84bd097e370c1208d048caf1e7432386390d9d141e3ce86470c72178c22884550cae1b3c2834657861e01cc323879d0c721b5429b83771b6d0c3e3f286070b9a1724187865711d620541b748eb8b92190431c86a08caf1724310830f02161e1c1b7845308a2195c86a48e98f16000a15ec0e10579239e2e4808e902b114440a46278bfa15740a28bf48217042c31348e59f5608a47ee48e382320162147c28f140123661d78f7c9183184c39f8167038922fe81490170912408245ecf791f4208bc7b248719c7e21c4724489587e221fe15d8bc490f71f5c88648758fb218aa438c4891cb91fa632386390fd21b42325c5c906dd0dde1bb89b50d7a28fa057d3dd015e192a2c5d2730b163142416c30707ea480240ac683159e22f2406c3bf259d195e32b94ea901747543c88ba8900f15ac42e469983ae1a62401c3f717521e3c8ea42a586020a923fbc7e124251fa630786ce8c9701cc0d9c1b30c961cd60e881d712d1192e3ed87e90366108498380230032060c39a879f0c8e008c325801f07ee443c8ea8441060e0edc27fc26309fd1cd6210876107620e2c1e887348fd306cc38d47358fb6191c3208761226e0ec421f918507191c6e0ea81d112311a660ea892e83671c6c34c85cf0b8e0dbc35187e903661fdc39a41b38c8e18e43e981b28fef151c3f5c5f703ae187c9808a0d118a268c85d93451162273a3f4c1d7140d1cd60eb8a208d471084351471b8d3206b606290f703591a0e22984510d062b8424486d7892238da351c7db25b11a662de869903aa250a34cc1d7003e006407485cf0c3a155c2e784530a6e1a643ed8a010d0e24ba34cc4531d6241b406a847112651a1e06a8ea88d07114c228903f01f64192340c88f11911966238851e8b2f073c4c7435d912a187a0a9c61121a9041e21283b10ec2516421f407382a625240848107143601cc99a8a4d0c8e18e4008864b0fc229841ae8a3910a642a44ef87491362081c36787330d7607cc7d1435d94c2054c4a48107143601cc99a8a4d0c8e18e422884d70d721514366835d090a116c2ac904a86bb01cc2e78a2a82a7041c50d807307ee0d7447c90b702a60eec3ed8ba914d22f9c4e14153803219040838a1b07ee4754039907b044227d42cb81532441165e083859714350d760838a1b06ba29842cbc7e10d310d760088023003e00640838a1b07ee4ceca048659020e286c0399335149a4d1445889de81f314b4264912880e7041c50d83f70c8200643408073242603e44fa82210d32054e0838a1b01f2270c1fb86470c8218e408486f512921b9c99d86cd02a6082c7e740738d020d744ef810714360fdc32386410c72008c008864b0fc229841f7878300e607040b385c30b2e054c35d90a926f1165e5158107143629843418a392552155c2cb468385ae4b3c29f890111be1fa2039ca6113be01cc323863900460044308860d0d9a054c52681670e663bd2340c35d13be261c0838a1b07ee487c4fa831507321a043f087db14c229a4a31816f149a16c452b4681820e286c1fb921f13ea0d744c38641004600642218181083e21e40e6816b1386082c4a48f090e360b644d844778f16024a1aec10714360edc1ae880306ba041c50d8333076e0fdc32386410c720064008868326762ea418386cd02a608741018783299d0d764c38681020e286c1ae87db14d20ccc4848a4d076e0fdc32386410c72008c00c801108a2007c99d8ba928121b340a989c30de61b9482d903708b606845158e5f097e11da1aec10714360edc31c80110126)))) (q (q (ReplayFast.packedGroup 6 0x7a491589590d9e275c17a85bf0e92059c4bb87330caa2e1c77a4a578b9a283491585bf12b2262c4af863b001e0084326874902ce25dc2cc873312e23ebc360909e949b17348d44a438b92154a51fc5c90d4128e60f98fa694570f9c207948324dd2886324863b215210043669494870f07ac0f7838694371734a3c4a1380f205141d28de11bbe377424487931bc928362df85cd004251e2503c4c909452806a3282d493eb1e7420290dc93bf1aec4f049d78d76262a4e8c41d139f0fdc86e49c38a5a48ca4dad4e9151e1ae454b49b1936237c4791819f1d8126c64d88de303323b624d8c193032238aa4d4c2d109c20b2a4d1c31b07560d624c7c7970bfa21724c4c4e70bae15d24c3c1510acd21d630b887492f70b6c8b449758aea050c93d49698e6a22c20d3c1a70f99256e0708eb68023006c00a8010851f095c147495784ae008c181828f8596436c1478290929f11c42ce49498c2e1f7421087cc92871acc8a849398c2631ec9398921262124ce35994c4851b185c30287cd034e1f3a13ec27d051a0f8a47bc017001e23da497c109128918261ff87410c112486201921906a64414362805e834f1a3488286a7034d24663b0934691fb01ac89048eb8d4e1a3c02f450b8a16433402e48838c061534315481587f24a4a08bc117234119ae021850308da19ac3dc480f8d52027426a401180223f4a405c01127351fae0088a868f9300449ba47b380224e1a10bc011042d025e00880968e8700443a1476780224d5a3acc01126e11cee0088e968dab00449c0464f80224e9204cc011013116a6008875889c3004464d44a580224cca23cc0110e75058e0088162888f004493543df802248fa1edc01123190a9e0089180834f0044223405f8022193a012c0110049013e016848b009d014e30c875f0f9100be02f8053005e1b5209cc589034e04e20bdc0650b8e4e8c31984a4805f0dbc405805f00a6473434d802f02f60a9c24887b2854f0004679823f19f105ee1ed83df00c61d9c0d58819101e11e2017c2a7101600bc02991cd0d361e8c3cf85a90c5216fc270847927b645c4333817a8b530f5402f83db087a1faa153c02f00be014c8e6879d0f3e0a9c31485a90fcd202e0178053239a07ac34d83e10bde0f543ce879f07be17b444182bf11d6018c0a491d9014623f4405881491fb004440c803d1d2923ae0178053239a0f543ce879f10160a9c1b7480b8c521f9c40585569107017c029869b1106383a472c55d11af17f45fa488387b6017c1ea843d005e014c8e6869b00c61e743cf87e70c521734047803d102b11e41b747eb805e1e743cf87e68fd300f423347b38002363411f8d5a8ecf3a641c582188e6b515447c46d580021cd436a8d588e6b000411f82331aa91b5611f82291acd1a6634c86bb0d722e6a34ccc590d7a2e8a029c0530f1a00ba0e0c68b2765014e02f8053000235746c882371b01014e0008d5d00be3644029823d1a01014e02f81c100a600046ae8d91044a35ba029d1df101e473402941c187aa178c0d881c08c97000411d822f1aa9191e9ef886888f353f423c44e19b0235fc2468d7c866308ec1118d6e82f70b5ca8c952280a7014c6da405f8f2200ba02dc6e70dc630b2017c02f02f63722017c02f1b66016c0008d63047609046c48d0b1f2a049498e8dbe805f016c323805f00b60dbc0178dbf0932342c032803d036a023a017c05f2a16374c01787a30f3a1bf446b8dd0805f13ec017405f86de369c02d817b1b92125c2498d0b1b7e06d47cc8dd3101e017a0bdc79300b5017e3828d8880b736640008d6300b608f4685405b9b3200046b1805b046e362202dc05f024a36640008d6307c217bc1ea85e307be016c9e282251a8e0d546bb83310292018c92d8d1b02f6374414c850f29ae369a02fc001278a017c6cc80011ac6192c0a4925b09c1017e6cc80011ac6017c325c2251aed017e6df83db07be477c02f8dc9091a124c6d98da710322d8a02fcdd31b7e3a3c28c8d3a80b700046b1805b1b3208f41128d0b1c0635da02dc0011ac6016c6c4805f1a160904323c7931b91017e0d7888300ca203c02f8db31b7e145c69d405b8002358c11c82231a16016c6bb44e19ba236fc0008d6307c217bc1ea85e30a1a346c14c84e104d62efa31cc421283d165e0f98270896f004405e914488a33afc6ee818f1bd50a3e0088669193506b600691c0820b00443b3935681eb0eac8aa407387ce49ba008c0f50022075c039401fa5222442008c0110b9e007c5008105002217342de85c700e6284c506855d0bea06b4503828f0a7a454c3f588c51442228c187d28d18a1057e452888c820b007c07a869900e503d62e680118022007c07a892f039e246207ac01f01ea07344b440f5803e076425b402384ae0c0c1684011803e00440af40198a8e13745f34011803e03d44b4830f0b6a284c0b680230032060c2df84850c8e18e400884510c0e48ac37c89a3018a281c14781050daa3cd43608a2081eb0c3c2df86470c72008c008860724561be406281050daa165c0e7845112ea25ec4ad845b0d82368c07a905e8b1f185c3e441058046449c0829478861f007c325815f8e6a01ca082c6470c72057a00fc105003e0c1c323863901864aa491c94e70d9a3a341458294857b1f8491040af8d9a0a5200fc58f020a0c3c03980af0032) (ReplayFast.packedGroup 6 0x1074210841f124e254c48f86e504163f5a47bc92303d607a44b28fbd1f0a08a4113903511ee38d24b2c1eb001e005c0f493bf072e0224a4e8926922b24ac4dd81cf12ca4b9c48a4ac188020a62550c7e107f2025a3dcc60f0f7121b6207924505f621b21c2c7df1a3d0e061c2838107c50d361a693308cdf19bc14545db8bfe13242ed4a8f80124482543c09d09e63e4a440c40527990dce234846b09f213c42bf85f0807700ec440414186fa0dcc0a04a6b87ea47524abc5ff0d7203e43d642cb8846095c16582130f3a100c4ab9449088d255e201879d0846095c899895694d318643af87d3084e1f323a1c3ad0e8524669a28cc284fb000413e41078fb6041a07dc49301f505be1cc816e834700e40d14011801a0042229c41d08a51a4e1d6869287c30f641f0480f8fb2246227bc4f7101d2986331943e895712ac7cc4a578002357a528c0011ac128860008d56941b00046b1432f87da0cba10bc017042d09ae135944a878b0f14a054a09878a513a3a1c4230e851cae2088c528c9f0eb432746d5921238421a1c00106851b2e1d890b487c30f8436a41a786461caa0a9c7d7034e054a14dc40505361b2c066936f1d964d2a4fbc7d30c1527c621087db260d0a363ea828c85430b5c15089f105420b5c51049f183da07bc49989e293d307b40f7879f08420f8a4f1c79d28e9278621383e2836710040d942a185ae0a8417d899e8cff0be4982867e93a3192432184212321257e18a949a92670f3c4998630917b07ac45e895f1f6a08a4804495f844608ec7e64933879e039c324863b1266184c91c933b0da21e143dc493381ce07ac0f481010f02184c91c895e8fe31f843f847498e920a823f8c3f90c63039c324863b0c61039e07389e10fe226f44a247f181ce278c4f480e713ea107c48f842112a62f9c48586e50f321e744e88927080e184c9828923062a1fc448d90a9126a150449949e981ce0b5c15e89e383a224524f0c9bd1375039e07389bd01e626ea4efc395062a522a4ecc3ad06ad039e4de89f503aa039a499c933120d039e079841f01ce192432184210de627044978a6501a610d417586e51d410f56a5083d4939f264497689709393185c3e749c58ace44e24ded283030d26ee4dd81d703aa24aa4ddca1703a625124dbc0e10dce14b47574999937e285c07086e70a6e3aba4cbc6e30a5a241a4cac6490c7648e485486cc92bf192431d84050f724cec36848f3862a518a460c1cf130519fe1f383e9132d192e309867e87ab003c01088c085430f5415083cf03d607bc0f483b706ae23cc080433b83d607a47bc94e11fc50a864af87970c960f5420f8421080e061c4cc833b136e265c4ca89ad07de0c542fc820b0f5626f447c90b70c5e0a843e0433b93320f5420f8421067627144f1433b92be0fc44cc81870c960f5420f89c91376270418a81f3072e0cec4e749c99332082c16c89bd87aa07ac7da84330c960f5420f84210c92190c37989d89333192c1ea841f083a07ac0f48999139226f416c81f31ef23dd421987810201276650486e520261e0480849cf8bf252ca4afc3d5083e1074210895f13c626dc4fd89c5938e07ac0f482d9041607cc7ac495f87aa107c4af89c5057a107c4ae81d1141a27024afd44d0f32257a4b0c6eb01c2216a4afc3d5083a101c0c3895f12c248843f089b31e0e27da4b0c9611e0e273a4afc18713c2276c3f0895e939f277c4d6496193e207444b0464b87aa107c20e84210c96273c4d98a6b13c227dc90a89c4939f273c1ea842113b227a491081d1132127a64ec89cf07aa27a4910841f03a225724f4cbe713b2273c4f4895fa44207444af49e983aa242c85d879707aa10745288999124e4a6c95489e894a3242c1ea8407062a1fc491089df83a225624ecc3d5139e107c21089d9136e265c4ca83ef17ce242c85d92cf03aa2694954891a93b3192431d864b0d9e190c1ea9193139e107c21089d913c626ec4ef8cc693b30f5420f841d0842101c4ec83f10f2e27ec4e383150056093c8b549d98c9218ec367864307aa464c20f841d148a276466389bc948b4ad401549cf8c96061c1ea841f083a10844d68a6513e227044ed8a5d062a0fbc2f4464b8e5a06ea1eac9cf07aa110c32589cf14771e3c198464b939e0f5421e433183d607a41988d811aae08a46b2433183d607a432583311ab9284e4f689b30d722692507c3b7087928260f581e9020127b635d86bd1475276635d89f69317192431d869d0d9e262a45ec1eb03d222f24c5c1eb03d23e7c7e58223200525de1dd808891cf297435d89ac8e9307b40f783f507c512063c38dfc830f1734504863b0c9a28342df87490902003c0108167030e257c4bb898b0e66239c301832a91cf262c324863b03d607a436689710d723f447d182271cc11206007801711cd061e00785cd002e172404785cd0b7e003c01081670b6a061c3c98a0f08a33afc2288197033a376a0c3c0170c861734504863b0b7e003c01081670b9211ac2da848103d607a452b818706de01e46fe877f129227b450989c913c637e44ec49ed93da29446fc8a4494af28240f581e9076237f2507c0170042060a504c965039e25945268a0d1256272c50e922b133e1aec2df85b5141231a45074965949a173448a896514ae1f644c8840f0b9a28344c5895f0c9218ec00780210c9a)) (q (ReplayFast.packedGroup 6 0x3e19d83d5035206bc007878f070e022421487d901cd003e010833b07aa06a40d7878f06620ef400781ed002e00743e440898352003c00b81e903d60084150924f01120b3ca1183cf07aa06bc0d480211266039c01086490c7607b40f481b326761b34509909302260be21c3c43328ca0f540d481af070e0ef2219c0170352003c010833b07aa06bc3c78331077a192432181ed003a1bcc3e287c887ab00840f581e907a906a601081e903d606a41eac1010f1a0cea0d4c3b9035e0a840d441af8676008451d843283530cec3c7851913960cec3c281af004207ac0f4924f07aa06a42f783370ef20ecc7ac8efb1eee0d9c4f345ef804207ac0f48f751f6608a48034433867600842198748835f0cec01081eb03d206bc2f74519867600840f581e90a3217be3c7924e8a330cec28c878f030e008421589bb010e2594493898b06dd14660d78c50847308e470a4435845a382a1eac02103d607a47638ecd04523b4219dc33b05430bc41504387801e07b400b801d0f3e109c3e4433b804222f43c9833a86ab152c09742f983d607a40d1d31302e705cc7e582271ca905ce12082291c25039e49a93f31181009e1fe933a8043039c32486430c7607ac0f48021060a0c1c37a81a305f2009c21888f70d9e1a844918a130dfe152c0b9805c85f3068c324864301ce008418286f5060e18ec09281190fe21b3c17c908d2136146475d42f981ce049417c81a300420c1c3f88a13023e18ec32486cf0a1a179c315892685f3039c01083070fe2284c30189268347039c0108307087610e421a87f106aa0be4092811f21ba18ec32486cf03d617bc0d1838685f307ac0f4878d1bf9068e2868a12804f1fc4010c3d500420be43248643002e00740d186f5137e03c43ec802683470be421383d50f3e003c0f68017003a068a1eac02105f21e7c07382d703d6003c0f6801703d2007450b853712ca267c326842713ea1f2486e8a1d124e272c1f283d503e618c2326c02101ce25944cf8a170a6e0b5c3248643002e007437a89bf01e2038437389991002048c87b8a1c8c8f1aec1ea46318db2017408e82d4898710144fb40278dce130a010c02112a60be401387d30c61009e01082f90f3e039c16b86490c76003c0f68017003a259433f86cf124e245448f8027084e1f2432686d907aa276c20683a10caa191c9a18a488c9b039c2138915124e18ec32486cf0cfe0b5c0f581ed05aa046408e8115124624bc1c987790fa217742f3850d0c8d009e16b86490c86005c00e86f5123603c43738eb7004e0f5629b85f9217d00860e782f907aa1e7c07386490c86003c0f6801700420074303818712120ff43f586f92676109c091811512e21bd44db895c87ab4fcc4c142f981ce0b5c4a288e707aa103c4b282f912b224ec32692650d7a275c96b89709277039c4b2895905ae26f40c389d707fa4cec4e742f987aa2514a1989130ffe519447386e301ce259420782d70c9218ec007802103ba19344de81870c0e1b3c17c890907fa1be4217933b023e06845098e5e87ab239c4a280e705ae1b8c938890b121e42ec46f894b142e14dc38a86b31276267c35d86bd143a280c2028613110203141ea494b937a061c50e896507fa267c99d929b1405239e473894b0b9a285a4a5c94511ce106c07382d724ca25944cf86bb0d7a287496b8a0291cf254c0eb864d81ce25944a2946505ae1924321863b0c9a4de437188e725ae4bbc51a48e78c9218ec36787e711ce426a4a2ca231296254c4a24965932a24ea4a9d2e7030d252e51181cf132125160eb8a648c130ee4304492f8c76192436781eb03d224ba318c4050c6124ee0f681e901862b0249ad3f3142d24be49394d292574efc7de8f85044e38d2493c9271366245435c899f25522692493c9ed0d76247c9548a1c924707ac0f48fd51f4e089c732491f83ae297248dc1d71381191e20681d7085e28d43238a5c922b075c4d648f783d607a47eb8fa9044e399a341c3f125361b0490b44318d064ebc7b282351f410d562f190dc83df17e490d88b083471f240c340e99f3a17c2073c0e701d229344dd40eb884e2722074c3f701d6068c00b801d13d203a40f581ed140103ae0d180e70c92190c31d864d01d607bc4f486490c861bcc06990dd0dce34da0f7c1ef03aa27020f7c7e50882075448a81088347039c21a81a303aa24ba0d1c64d0c761924321841f01d6108420e89d1086210d407381a303de034c3728ebc83df07bc0f4818706aa07340ad895c834707ac4fd89c701a6082c74e40e78346039c4958431086e10ec47b4915876e061a47bd0dd03d6003c00b8d77141a089c4bb8d0a81cf068c1c980e705ae10344a583eb085e21a485d894b07d64b3c49a90a912361aec015947f128a17f449d8909030d068e48a80e711ee10e421a81a31246249c180891f12ca1f6c4a949658c92190c0f587bb0de61b9486e8a511b2a08946b949279296192431d86cf12361aec0f98a5721b9068e21a843901ce252c324863b03d6003c0f68017003a068c367891b0d761fac1c3ca571b2608946b841a3886a10e43248643001e07b400b801d0602247c3ed89530de61b940d18d950fd5068e48f81ef03d20d5432486430f761b9437989650416089411889271c12068c1c3496583d6003c0f68017003a35cc3f548f783d623dc1f9844113a2) (q (ReplayFast.packedGroup 6 0x17d448a4887a66a31440a187670892113c22587f10bea15d445088a90b3a07540b8895512520ebc5e147f183aa24f23b3c077128e1c863f081088bdf01dc2f7894714321c8444d8a668e4301dc4a387d3021117be1bf818d03ae24b434b85f50bde28942a4861f1186442439045ef8bea112422785490c3e23143e988a3117a49ca1bfc07706fe26142f785f50bee17e44bc8973131a52344b392d703be245a2f7c077130a112c22785ef0e96166c3fd88c70fe2187a2f7c767131a17bc4c987d3110d17be03b89850f32248c3f085ef12cd248e2028449089e1134939860b0e5a18ec4bc488780ee26144438421115b075c4b3488798f61acc202861300ee2614224844b089a1f2c36c87f10a3e225c0ea888b0386245c27280c512e51fc603b853713091d9e3b389630f2e113c22587f102e216723b3c767132601dc4c281d712ce0fdca3647f1889e1134456476780ee2614225844d0dc614dc1ae851e8bdf14dc2f7467f8c3e1a04273437f83a20dfa2e9c54109cd163636084ec86ff0dfc03b8a4b0b1a299c0e7816d0ba62864455867f039a251a33fc60d0656050c87c80a507ee108403b890913ba4d8499d89af146e19fc52f87d7178649cc882844307261cb435982d7250919fe3cb8934811302248f7466b8fce04222c6c7990c1a01dc0e7816d0ba61f2450c87fb21f224340e68947018a28dc2ff8a5f00ee5234a198a1888db1014309866b0c96011c2c6846d0cce2202318c3ad0c610dfe0e785d30cfe22ac451876700ee11240e88a671432297c62887d7028649cc396837e8ecf19fc0b68077124e07440e685fb14be251c96b8a3680ef01dc2da892f110e1d9c52d8949084224c23b3c887125e1fc403b87670b92112c2268923145e181c84e832b07ee02940a1815f14824cec4aa80d522362d344fe816d20f6264a0afc449089e11340af49238fe2248c03b49318efe4ac2491c5d512462522443c8870fe2112c22689311142442449d49318fe2112c2268931115e1ff449d49318ece17f42f98933125e01dc224844f0896166c3a8893100061cb41bf8143065524c687889f8925f1f9403b47f18ece1fc42fe85fb00ee17244978a2d147a42740628535129924be03b80030e5a1fc42f987670bf616d42e484490656050c1bf88a1115224c451985d3125d24c696b853b0a6624c23f8c5c90a661fc451788878c0e221a3f8c5b50b9214cc51380770ee625243f88a2c910f01dc3b38449089e0cac0a18575110e2282497c5cd12e51fc63cb874b093501de3f880770b9a259a321c643143d248e36c874b1289221e227844d0f32218203bc7670fe217244ff8449089e24bc4a588ab115e228c44385750bf617f450f8643124601da4a5c5b50fe2174c508492f8c0e1d9c3f88143028a49ec4e647678fe21d9c4974945889e112c226851f1666166a24dc44f0896126a3b3c76707ee16fc52989490fba10847bd49398c42181c195909d0f3e175454385828ecf24e43f885c90ece27fa49cc5cd127124ee371851e927324cc49c841b0fca0fdc90985bf0ba627bc3fd8751218d24e62df8978926b17fc3e449338b6a17243b38a26925f16fc50549278f321f220afc5fb09ce057c2ba49238fe2172429a89fe8ecf112c22685330ecd2486518933512e51f26227844b0f911f5696887d515c51fc62e681cf0fe1247e8a4859c8fe3247c3f889730a9a180c2e4896d10ea14cc2f78992923f17340e981cf122d1e163ef93388bdf112c226878488d311ec8908633001211a224dc5ef1d7101de224844b00ee126a48ad1570ae91936227844d0c991fc620687490a5a1fc448a81cf0b9a263248dc6b30e5a220248ac4050a5a1724224844b0fbe0f34a65873718f609d439686650d66411c17c89150b1e014c907491594a61124227844d0bf613940af85728fe3112422687f08e93112c226852d0e92491247bca8f08cd07b621381ec91d74b3ca4088f891cf0ba4460c3eb0a5a1b9c46647f187d617fc3f8480187d617fc40048bd8e5a15ca44dc40f248a226c3904801889211342a287f18d7249823f5c52d24051f262f788ab0b391c86225844d0dc61c82165c30305951ece371853b24051e163a494328ecf49c43a4c6e324191d0e2a284e68de7112c226852f0a411a5e4b39299141519fe227844d131e22ac2e9464f8f2e1124227844d0bfe218444486b909d919362ff86b91801192648593a68c87281496b892c8c77477445b45d3889e112c0b6859c8af30fcc8c1437f8af2174c2be427b86fe0b043e840cf84f6033a248d0351cba08c47e6448b8922416424590768923125c24890468c630c6c34b45ef889a113c42e45a9957e0754638451982a207aa27dc4fb1ec112de1f494c282a710841fc860f02a511e671282311f69111e17d8fe2886700740b380b7269910a6022944287bf109c18190ee87ab48e496b807118f50e1e3ec858e86771b8c84d43318cca1aa4010400f801e2a82165c00f0595054e007815285f3003c47542a1801e2482146c00f127107b6007828c83d7003c25b4105801e04120f4c00f0f65025e0078096835f003c3a141a9801e1d9a0c3c00f0c9d058e00785a881cf003c23c4089801e058a02fc00f088d009600783de8043003c02f401d801e009200bc427084a086a007c017001e0f541d68186802f0f540d781a901cd) (ReplayFast.packedGroup 6 0x1de0eb805580ee00d402a8a5500ee071403b81d914be073c50c82f9135e1e6403b8449089e11340e68947255228dc2c686c110c2222427680a521f2539c306814305050be603b81cf14321e6485481cd128e4d8406192b90505076603b82f91432103c0ec894725ae1d2451b42f998a2050c3cc8077039a251c954948d050701dc224844f089a292c1d78914838b16f44c2415f889e11342fe91570892113c2fe857482a731ec3c1888081ef140c440403580aa01dc01a80f702a6057c0e28a5513e228620e2c1c514221a8c0e8897c838b27c42fc8797089e113443088c311f2187c0158541134242a4502415f94b227c450f415382a601dc0eb8a5e82a701dc0e981d7128e054c3268a3682a701dc0a981cf1309054e03b93430fe103de02a803514da054c520807714ce03dc4aa85430bf21124227844d038a0294273888d111e229448081df144a0fdc0af8a530aea15cc0a1872d0e6627941db835b06b20f5c21e8283253626e20e2c0f712aa01dc53381c50286539c0ef8a24838b01dc53380f712aa150c2fc8449089e113435c84e5111a223c45289010aea294c0af947f144903de03b8a670bf21e5c224844f089a03dc51288b5116e223c45281c521f2539c30681430aea294a0e2c07714ce17e4224844d014a030c27686c11371054e02a8a5b006a29b42d8815282bf4cd44c9807703b6299a0a9c61100ee299c2fc8449089e294c0af873313ca054c47f88a512e9057e529807714ce17e4224844f0ae6229447f815380ee299c01590a9137100d601a87d3093603de03b81d714cd00d601a840500ee112422792730c161cb407b8a671482294c2fa8573114623140a98a252552144c4aa415380ee299c0ef92d712a903de03b80f706fe49cc63d84050c16184c0e2850321ed03de202860b006a01dc17c80f70bea0ebc52a8153143103de202860b05f249cc39680770892113c2b988a1221203dc02989f10db2057c50c40f780ee03dc52a42f99462291c50581538c32054a07bca1114664aa40ea8940806b101430980770892113c22684d70896126c63d92730c161acc3968035075e0be40e28a5501ee291a24dc7e10fa62892225c07708961f4c5338a5b0a820c3c2d88a52861f17dc224844d061e523c273430f8892113c44688a5061d112e26b84050c2601dc63d92730c161acc396803505f207141bfc1d714a90be626b83af00ee1124227844d14ce294c07bc5730a8203dc45341c58e6e1994224844b260e014c21382f9094a39f47df904123f208cc80a415f8896113429b851e80ab0dfc03b85ef00aa126c0af8947038a4a641d741c580ee28dc0e2910901aa1bca0e2c6130892113444488a10ba607143a145d380ee1124227814302ba15d452545138a72187a0afc37f0bde01540ea849b126e14ac628814302ba24f4a47815e8937126c2c685d30ca219fc3b389370a561124226861f26022314289891c8ecf1634224844d03be28142a1861f260223144d085139116100428984e68cff194424d8077128e28dc4008a18838b01dc05280a9038a10044d746518ba6126c2c6807708921134a7380a50cfe251c51b874300ee4cd45258449089e222444690b7114a15cc39687330d4627745338651238e27ca33fc5d329ce029424d858d089211340ea89370a5619fa327c88b23fd174e24d85d30c77056c0ae88bc8ba7056c0ae807703aa248a24dc94d00ee075452f40558bde0dfc03b8055266a4a6488993030936163451e85f714bd163603b85f90bfe28da24dc0a500ee1124227844d0936297c51b89af0f2e1b04430888909d9126e052844f089a221c3cb81d710c22224327417982ea05e40f543af80ee1a5c52585fb146d01561bf85ef0892113c22580550b1a18ec2e9849b147a1d9ca7380a5075e1674455888b11750ebea73816902e227e422b83af023e06da3b3c14311361e643518a6c8937163434b8449089e43dc628846d028614642ba849b1141174e31d85ef06fe163434b8055031a11242268a4f124243dc628846d014a146424d88890ba5126e227844b089a22a4430849b0b3918ee2f7837f0b1a18ec34bc5f50bee28c231dc37f0bde163402a818d0c7622844438449089e31440a1857503ae1a5a31dc58d00aa113c225844d115221842ce87670c76075c5024767a1ee221a31dc63b18a2221a31dc0a50286146424d846d0a56057c527449b8892112c24d458d80aa01dc224844f0896113452f8a4b146e43dc628846d0bf614640a18575114222a4430859d0937366c0e3806b1a4d015603b8449089e11343cb863b219248c49a285f3014a218424d87c9111223e43a5816902e2015432781d7135e163451b464f889211344d0858d1409015602a89eb2536266a31dc7a50f2e1124227844d118e4e343b3886107ee228447c89250aea18ec0a189d3037a02943274925831a27548eb8920918f01dc49145ef86fe01dc30885ef26864aa406290c921ee231c52f8923949618ec4ee48c78ece221e0eb8a1e8ecf075c44345ef86fe17bc3b388c7266a07540eb892c918f1d9c46381d51299231e42981d5117b24f431d8924910f282c31d89cc8ecf01dc4a38a5f0ece1fc6525863b10a627723b3c077266a074c50c463b8f2e1124227844d0bfa1ccc31d45ef86fe17bc99a8767110e1e6462881430fe2226e224844f089a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f2402687ef83aa04223e4c27d0fc219ea17ec27d0c2619ec1fc87e105fa1e9e8fc864085fb19ec13e83f90fc2484c30990f9298a0ccc9988c51291a1d74939804d23a20a240498789279e0bf410c924e8ecf13dca3d475d802a00240b3474f83223b7a0d4c61303511d269879331110119ee02681d30cf601340e685cd16a51d0e37192028af715ec440432586a6058a064c0c9003906a61508427080a1e74a0787d3012e49cc63d87370e7a01c40d4873b226e0d1c19294970c95025e20287d324e61b1c04b87370e850a863e98353054248643a1c1a90eba5302393c405281e27dc0b346978dce46ba31dc6c90d8a0082289c6e713850a3e876832484fb1a5c13e8513009a0a3c17b8bd8851f09f4026828f0c76144c1758651185118ee289804d05fe18ea289c28f0b9a144c13e8ce68e2318dc88b46f38bfa17fc665457b8e5a15ea2e5c5cb0aa5144e28986978b9a0a3a289c27d0cf610ac289828f009a1a8c67483bb1efa4b845ec467f8dc60c8a33dc04d03a618ea332c401233119461dd8f7c8a2718ec13e85128c9b46cc465451398520a3c026851317b2093c06986a3161a33a2289cc29009a034c14790a919a61a8c2898ce88c8f032c87d4643a1ca22c231dc04d03aa32ba166c301059917be15d803485030924a13427784ee0a041f145d58d721aec5e4428f851e01340e68b768ba702446fe458d8bfa51fa2a1c6d925d5140e3d09132851f0a3c0e9804c806b00d445c444d806a234215dc0350fe50ad601a87ee81af035c3738502851f0a3c2268b53056a150c15d90a90d762c4a2a1c44d16d20ad45a9828f0d720aee3f2841f07ee42748e492b123a2484c22180a502860edc5898b4505ae1edc59b42b5889a0a3c5a9804d164e0aec0698b7905d61b942818cc916d2093c15a45138dca140e35c854505d6233438a83c3077e4302276c3f126bd139e35c85ff26a6222444790b712022034922449b8e5a1e9a227ce911f1642ca226c1cd0099101e37380d711f50cbe85d8797065e459a191c3f10c8d0ad68548b12851f09f402681cd16e909f60ea804c84a31f6c8e841e188421f6c53c41dda1b60a44147832304f901360268ad503ae077457c404d83c20ad4514804c83bb17340ee404d952607841fc81dd056a0b5c3f083bb1562484c5e18407083e2b1c57e8aa70f32093c98290f718f62adc05286b3009907860ee825115f6078457e86a303b907860ee81e104a32b540eb844c83ef097400e41e183ba0ad499a8af109362be49738ab7116223e485b81e115260c0422741e1806a077499a8af109362be49738ab7116223e485b8bc50f7a19ec47f884d120a1ccc1f791c90286063421581e110520fdc20d8797127e4b8c56383150e9e218c19f825103ee234224dc41b056a0b5c24d830121522a9c57486e52239126e549841b056a0b5c35d9264889f2f9c553444d8b9a2be20eec2b514fe073c0e88ad515f242748e483f7014a050c0ee8afb0fc61e6c549896f0d661f8c15a82d72506484c55b87b7158d0aee8e4909d0c0e1e7c30b85d512921c4454389390e4e17c202ac6eb00a9077653f81cf15aa0fdc0e88af90fca484c563818502d60aec1c983b7156e0c54a3181dc85771f941fb9213158e0e7c79642b5856a173415d444ba4da4b3a15ac2b515aa073c53f435b881e057a15ac2bb056a0aec8968a7f06b6112c5498ab714fe0aec1fb87e5243e110c5638185083e05ac8ce8aa703e60b6477d444b86b62adc57e82bb08360fdc3f2921f012647445638393154e05ac18a820b10b20da21add1eb05772be41ad82bb089310841fb8f48875f108443d42bb95f20aec1ad437f8e664d2217cc6c12536452c3a342bb85f22a9c57e8af905762a4c1bf8afb07ee487c5228ac686ff0be41bf8aa685772bf41bf8afb21522ba42fb841f0b2a42a457483f7076e487c55b8ac70d720fbc15d92b286ff107c40a42f995f20be41adc1d715a90c3e375852b24110be657e8af917ce242c48890bb113a0be457d85f900562a4c854924315d10be657c87e12442074453f42b587ee4802141c4210fba24c44a442758602077e1db918a83bb16fc57841db8fca484a0ecc323240d071637384170569057ea4184b681ef10140ed827501ee192a040c08121ee032e05c80cb003901de0f590f680ab093c6644035806a015403b81d102be07140ea8916838b17e43cc844f089a075c0ea8861125a230c31d861f06561844295893682bf057c2cc85f90f32113c22681d710c223e40e283e508020fdc3d689a10d8228120e2c5f9089a113c3cc88611186187c47c8599037a030c295802b134d057e3cc8143038a07740af81d883bb057445641d983ae282a0e2c1430bf21e64227844d255221840af88c32486248203bc077006a01540e281d90f3231440a181d1113652344bc41d980ee01540e8898c838b01544438077006a01540e281d903be077496b891683b7011c316924d110107663cc844f089a076c0ec85f71e02187a0edc52b03b307744b941c580aa071450285f7080a11242268541061e187c50588c51116250c27241c589ae01dc4b3805503b6190a03bc077006a01540ec815d02861e64224844f089a075444d893d149e282c95490f70d2e28c405281c483b31e64224844f089a314450f832b29ce17cc30880a5147a071643088891175) (ReplayFast.packedGroup 6 0x266e1fb91d4933344dc2c3863b0d2526561f9921293270c5431c499188421d8490983b128b1096e12d810a88a74c6c37a869108a526362fb864f8a6e1af43274141828207aa394c3f708421e7c3eb8c7b18a243dc9088bc307aa478413f850707c60dd43944639882218e24c5c3f5243926160c4912693070c1c2ca443f87ea0c1c3ed843e86b30f741e9835885db0f9c17681f328620f2419c497da3464ea40b3497b902e059a318c7410c6118e61cf863888bb0fe43fb4137826e11724b2d3d11185192e1f682f1074a07cc873826f014a0f243254343868625922c9c5410c3e230c46290b722121e6426486e30f7a147c2c9885c8df740e41c646c18d821bec0e881d7169d259e1f483e717351bee36086fb1135251e0f982f10d763dc237dc6fb083e0c144b3493b83e609ba498ca7726aa2d5a403c3ef12611b0637d86c114d21bec36081d703a2201c8bd893b16ae1d5c376897326022c2a403c9f10d83075c0e886c1100e45ec5ac923921ee25ec58548078d820744403834d1296251c87b897b8d7a25e60528746900f1bec20f86c1060a2052360c1d703a21b048bd8b5916ae24cc5ab9361100e2d42499cb4116151b060ea81d10d820d344a5894716822a0a360c6fb083e0744182859507ee0edc4b286d3233a24cc4bc86c112ee25d459e497996760f6c4ba4977a4ee4a6a4bac2f103e63dc2499cb19162e2c1c1f78865a4ee4b3a305c4050c2643dc5ae8c510c1624ca427c865109d25ce20080c30606436c36689718802095c06187648367095c0d941dd8846100412b80c30606061c0d981dd037a000402280e5102e10ca325d46b0c9525b607180e500390776211840104ae030c18181dd0045259e88787910b292596182825712850d0e06183429263105406888d48df724c44f886fa92ab227442249358dce24d241cc54112a620e495046fb92aa259437d81d1164525964aa81d116dd1bee4aa86fb1137075444d46fb83a2255437d9239161e258e12786e505be25760708cc88df707444aa893116da2f9c48590bb00562c3c18380c326c2539c5b388b1166a1bec3598537000925564aa895d03a22cb24aec95512ba22860ea88a092bb25540e8895d21ee48e40528b050d7a1d1e93891e70e8d25764aa81d1165625745a08b0492bb07444aa8b2b26c22c94403c6b90a821e642fb84c924e2242c44590bb100d256616f92d492ab07442a085f701c20d743a449538bee39a24a6c5f709b9252e0ea8a6e928f07549b449458a7a187a4a1c3f7018606cc92494e692830fd4183921e925b44ac01a4927a34606f231dc69127110f6e35c86bd162d096e1eb93f883fb017c31d8297052a096c1ed81fd00411d6e5b2845b16e51d264e186e30dce2cb236bc52d125914e629c892688f3035423c427b884e09ea2edc7970bb50a9e38682a686a30d4436b457980821d22192c7d306490d4e20e857883b31d6c0ec41e187e607821a1cf7d04ae107c18083f50685085e1a9821684d71e5c13540058832001249fc53914f524f62958531192124c629b8930927714ac5a74807a4ba201c8b2445f81864d7222ec45f08ba17ba49ccc7325362e9a496c6e7125915ae8b284e50ad6263a496c6bd125924c60eb8930926f0fa44bd4933a3c6525c0b3493192620744499493585be0c8a499d3f7163e03845a786e706ba270a498c93303a224c2499c79d0fa61864029861321ee31445ae8dcf281a1c9a498cb4f163e0c3c5ac492f87fa05840de492d85be1c52494c6b917c50bce1798c0c924f14ac56848f3a0d2420c244904c840f081c02280410c951b0e30c86c30eda249a23cc0e11559090e1218fe31f7a08b471a424388f2090c479474f8e9e3cb2148c3db0521249e164838c86870d0c14849258cba50f2491c5dd239d158e8f08562917b18643614563917a1bd20d3c563034d1da614b87650d99069e3b481a68923511c14b428189220a0471a82351f79248602e8921047e08947e24921a05208a47db491d8c663a2248bc6370c7e1a8248ad19723f513be7fd82a721021c1484442a78e021c2c84142a58bf217dc5b6428f883e0fd427782a5051e43b487591db054d0a3e20f8257282213bc00a828e91e708ac70a4765852e19a4148417f842605fc3b245ad8eee16b2468c81b157d231e84386fd211922f612d829691771e7c12b89e091731ae4a3f406780ce445245bc6ad01421352456c5f90bea2bd2140c281092121c63c1879106b11b5e00093c081f72b8407d86d7207d122e2458b4b072a2cf2245c39d074630f2064c48b10e102de05b80c891570c844f14889994632744588c408d2b0ed4a1b874102160af414294988c73082c1b4444ba4aa1a5431c434da15216f40ea889b069a45ec180841f13e209d440a93691112074420d8a8307de112a453c53703dd1e2629e9152869b21640ea85bd11420d34854889b13e20ccc9b4841903a22a0c2a086b900090d360ea85bd11422224854889b10b210044f89369114e1f84a46861318a243dc90987b50f3631ec049875d0f120d349e782190861229e0e8880d150522860e88a709137074453d488983a229ca443c52b15dd0c3e20b80e1061d21ee3f0923c90b316f48bd482985220a5432e9110901b0fbc46748018a8207ba3f9c39911e51fc692b8be68c9f193c3a3423984723d9217ec2fd0b9a)) (q (ReplayFast.packedGroup 6 0x122e2df847704fa14843cc909d014a15842ff86b90a5a139c2458a7c8c0b05c43698f528ac31f941fb921304fa2a0c5a485438dc6035442d452188ee09f484e8283014a2a145bf8b730a8a1e5c2ff86b9091511de3f180030c161e6c23b44e581a6216a19dc0350b6a0cea1c2cb2d01c21d2219dc03524560e1409d80350b920dbc19d8b0f0dc614cc178869d0e890cee3f285c909ca1b4c1ed833b083e0c148ea89b70162024c1f28393076206142908b13160e257c58445218a4214a62ff85108a432ddc5a4847105e205c4789433b87b61eec077833a89cb1f942e487bb137a25bca4680ef00e245fc7b0847b0dc614fc479909d02420322248c6e311290e1609d8035070a0fd4416830716f21f942e4894123d64744221836f030a2d2c59683d902e21a74172820b1e2e3c2492d8490870b04ec01a838509530a0c5b743858b920dbc1418b7916320e1429f86b908e225643d282f1165a1b4c18289b71fe9122e2ae8a06870b2c645bf89bd0a5a256459642ffa7a64a6a09dc03505fe04ea1a4c4c90dc61faa17fd22b05fe2d3c53b8545070a0d245ac4385a456181c24542ffa4560e1491590a7014a0bfc272838387d6255a17fc1d32456429c05282ff150a14b426494331216222c3ef83cd18f629f435992f885ff48ac4dc413b806a04ec1c182ff169e0e160e98a7a85ff0bfc1c28b0a8917290c43a43858f4a24c217fc7a50da60bfc1f581d314de0e14254852d25e623342a18a84870b1e941ed829d070a0c3454283c78fb2403a1c1c13b0f4a1b4c01a8383169e2c3c35d83c70a4e4bcc5b787d9101e16d45a1818509162da21e3cb0f0c0e21d45b792f30a6617245ad43bf8dca21fa1c1c03502760efc1c18b1f16164a6c47c90b7221249c45ac92eb0b921b642da83c706dd0efe09d85ff117223e485b8035286617fc45c8901111e1e941ed8383081a0efc2e4852d24ba16fc1b7845b16210efe2ff88b9120a1ffc480888f07d60bd425b83bf0a4e153c466836f0db21484975925d0b7e1d6a290d25d0b7e26ea1dfc60710ea194c05281c307fa0e8459e438387060e162ff87a507b61b941c2889516150e161f588ce8707239c585838516b104ee01a83bf07062d3c5878b2316da0bd43ce81d314f6101487b8c51014a050c3ef9283079a532c63d83d5166a51e4396873d0e6e1acc09d92970e760e542118b42870700d41c1860b09c912a60e98a70870700d41c184a916ae2c5c1ed82f525d912a601a83bf0a422c2c58f86bd0951148630283830f32148420290f7014a1f7c1e685b5220a2c4458986b30bf61574264852d094514869788383877e0e0c3698b7f16560f6c3ec880f261206145a48b77091705c47a94383870607b45ac43c785762d4a1c1c383163207b620281ec87071af417a879d080a43dc62880a5028607b459687df25060f34a6583d5167a51e4396873d0e6e04ec94b873b0846122a0f6c1ed07050efe14e8473077e2c3c5b6824f07060f1c5b744e596ae074c54143bf84fe0efa239c2e905be2c2a13fc4190dca1324296827e878f1bac4ae43bf877e037c58c43bf853a0e0c58b83858c0e21d4293895887071f6430b8383079e3e5c3e6868d0ee247841c243838c0a1f6488287b500e21dc48f08386857713242948658851f061478e403596d600d405383f505762a04084854507062dec35c80d716520c0413a87db243e2ce41478b7d100e2d1a1c1c2bb006a1c8454042bb806a029c1a18035014e2dac59484c90a5a0e0c5bd86e70a5a0b9435c8307119a1c541e183bf07de236c59c883d215e0aea1c1cb29060e0ebc5be84190dce09fe0709202814f00d45b58b150d7a09fc54081090a8a02a417b80a716fa1b8ca0c8715078e0efc92840a78fae029a13fc38316fa2dac58a86bd0a5a1b8c13f8b7b0bfe0fc417890be84ff00d4952827e870709fc01a83458fb6266a15dcc17168d09fe5b58b29162a037e296895881571f5c39440358156037c01a830316aa2dac20080c32472449c0de90db135e25cc2ee88f90c8a1a9c85b840d04fe49145be427f860606cc4d983df227a0e0c1a240df81562d5459482e9006a2dac91c88c116f500d65aa8b6b162a1af417a86d7006a02ae8ca8a80814f4d545bd403584fe2d5458a83e905ea2dac35e8981099214b43938b7b135e17fc60088cd11f2240436c86db0dbe442444788df0eae194c2728b750156029c88585610abe11cc01a852101be0aea393c7d3137d1b5e9768b7c84ff2ca45aa8b1507d22dac35e827f10662df213fcb1516522d545b586bd04fe26bc48088df0dad09fe3cf8b2907d2503c20290f716ba31443e98c7b24e62ce40528727028609fc39692a1102e20d4212884d13be2d1a419c8cf1066523c5bd49cd96921d445bb49cb8d6625ba4e4c39b07422cba2edc8270bb526de4db847a938f4d4416a49c18606436a4dfc427080a31445ae83d5051a1c9c09d91da937b1f8c90849bb88b62c92254c405079a07b45a890f70b6a2d642fd80a516a613242968799095126e652192d08c171f7c30542ff85ea0bfc53749b791fa26da455c257084622aa4dbc68f239a0b3a4d2c419134926ce20088ba935f2dec9ac8b548a93152456149ad814a269e35d802b08eb46cc873447388e611d42f749a58dca4aba4d0c90d0ff643424cfc1ad23451ca621094390e51) (q (ReplayFast.packedGroup 6 0x32a42fd92470ca50a365aa8c71196e101499d8c4702de32bc2d88b55188e43dc0528ca10d7a0fb41cc8c51028632a42fd8653111a224c426883b0519079e16f92cc81cf101499d861303ce108c281831b2942476c03886d101ce19a44ec45038526311c25b8cb71772101499d8ca10d7a43dc05290e724ea20c225bc40526761c9c0f3c2931772101499d81e71941103e3f0943707ae1822201c30505790f767ee90a11ecd0d3e86692c50a1d0d06043854b02510ac62179169081e30c2150c0e10dce4cdc95f91ae851b192c0f9828c8527073c202842b267601da146c91b0681081e20286132556081a0fec3d7029f0f7418f89a880ef00d40a7807719b207f42b8828d268a315a146cca1081a307417491130532333212ac3ab0a4107f6650840d28ee07f46408cd91796095462b82f507d643242f9839b2161095617a83eb072a19542178ccd10d24c0c87e80a521cd07f665094770da60ecc2908c570a0614cc2e78cba80ef053c6508035081a314491c930502862f2c62b896705ea01dc6408395062a10bc434884b03e60ce203bcca124722f2c17a930518ae43dc2bc807707660c241a7414f829e07f412a8cb5006a21941f783f1188e4d145dc4255829e07f401a82550ae251dc17d92ec84ab053c0fe803504aa103c89393450be60bec14683eb0d72233c85883a117d90a362078c2f18ca2f9c133d0ab00e509563dd87e70da651dc15042538d7214420fec14f006a07f491c8bb90dc6106c17886bd120e14fc9f441fd829e00d491c81fc842b103c7a341fd85f60854207930500ee50eca4184b703fa10ba03bcc5102a201dc1d98e9b0ee21ddc9394217873621b210ac30918a24a64982846d02a201dc880807d05f6054c2e7807106de45fc0248c3f249d083e068834883fb0f9c5d041d98dca0ba4809414f806a053c0ec81fd196a083c2b88c08841f2854106c0e1026b0b94373852d09921ae42ff8797082e270c8bc8897113e0f0c1298255111642ec42e8827108e194c92e926303960acc019865b0e3a04d4106820f0bdd07f601a814f03b232dc0fe8c71099214b410a8c090dce0384291889f104e4cdc9f141fb8806095c14990db084e1e7c9c781fb0eb202620fec1fd042d07665dc81d9051a31c465a85ff0f2e1af42968267188e4cfc9188ca9014a281c2ae93e284cf14b42648413062a099c662873328a1099e1f885ff0f2e1af4052930319521ccc93188f911fe2404430862f109a223c133856d067d0a3665a83b317720fc42908c4728a213242ff87970e66498c47c92fd27c5076665b81d91772079e06f8c08829f00d414681e70ac2053c35c8cec85330e8432a414f8ae21ae4617840b029e1ae461786b305d2102c8938401268a030c2ee8c65037a0f9c03983a10286219c434883d109610943b083b30a861b64504833903e20a6412682b101b515862b0857119da239c6184597a7761b322b0c5610ae3095c18189188ac3103417d856107d617fc8588571268a50ea2b8c3eb05f6449c2ee85430db2233429f93e68ac310342cb814f8ac2322c0a7857110ce21449a28c65062a0da40b894a28b2f103417d857110d6237c89385dd0a861b6429687148ae301cc9a28c648a871094a3741e7851a00d4a3b81e719da0fac2ff92cf120a1ffc5f082f507d61034858807307260e6c633852119190f7e807842d2075079e0f383de88ef12a409743df851a51dc5ef85ff28fe24143ff8901111e103401a865300e602949188ba083cf103401a828d28ee0fa40f383df0a8621a425b85610bfe51fc480888f0ca602941cd84768ac30e6c6454543911642ec9678c6524624324264852d014a17cc275444d80fa00721efc3e9064e50ec25b886921fa212c44590bb259e4aec87382ed014a050c8f781bf19c217cc2b8852d24b9079e17a83e9081a00d414694770da60d843b0800707be1e5c2ff947f11f22404482888f11be1ffc25b84c90a5a497443088cd0e32442c38f86750db608fc3aa868311da079c2264521863650a21efc3b328ee1b4c1ef852d0a070e8481584a98b9e1542252c14b06dd11de9188c3a87bf319491881790d250f2e2e78c1285972e8406f8bec85430c2417d900e851b48e41464215884e1f4c15041fd884e0c0c12b840305960394455850303fa085437783de842f1f4c201842507661d849cf913703121cdc88286c5094a39f410b8389071a0c842e781ab00be154409782851bf90cf60708512851b00d4146833d03b22f8219ec28d0a5a132417a86bd03b2184c87b90c9253202946338ce30bf613ac449883b0b2d076621381d8851b14b4264828d18622f841f486bd21ee4a640528ce3254217ec94f428d8a5a13241468b8f2532103437382e901c22f4c28991790bf61ff41e588b50aba16f45ec428d87d21af43e980df0c2643dc62890c9253211dc93980a502862fb46118bfb290a1cb42fd8315067a213c32941d98c263144864840502a21f4c0ec83d524e60a3439291da829714fc0a5447787aa31ec192d1e1226d0a8615085dd25d21f34376832483b34b0c3b09137076617942ee86ef0dda0764010873d27761ec209dc4cb0dba1ad412a86a4806b00d409d833b08ed122e37282eb0e8911de30384770c2a1f9431585b30aa511de23b848b04fa12a453d83f70fca484c2a18b4289cf035499b44a98952) (ReplayFast.packedGroup 6 0x219c41e8231185e07cc434884b046612bc5bd4233884e01dc0539205267616641e8814302a20ce418a8c8b0ec20ecc74d8389003a0afc12e4231814e2f7c16b81e781c21a5a0c1c24f0d761e5c0c1832904d6079a08ac07721520452113c611224d045620683a10229078e00e818981c6097208ac07705ae195408a80770c220b5c1f3842f10d2212c87e86bb031106e61d9838b07a24cea08acbd3039e04520c4c0c5037e050c17641838f2e4b241968125a84209ba08ad343162901ee197886880ef01ec053811500ee0c1c1828bdf17422f2c5c7880d17c101de03d82d7014e01dc2b0812518ca315c6238c6707d617fc1c894a6824b01dc2b0811500f60b5c0538183060651dc5ef8bcb17c22ee41f7812483070c2403d82d7030601dc2b080a7095e15b41f785ff0f5a23e448290b70ffe0ac46048be7196d060e03b8561014e4b6c1f382b110d242ec0c188b10d724d84666418380ee1584053811990da33b208ac07b05ae029c13286d328ee046418281150306319462b8bed18ce0fc44d2929a83070c14053826528ee1b4c16b81f31f4e04c421d83a50676060c3c08fa3065a0fb40dc8189183a17a466d41b999da17a461741898d061ccc12793351845060e09a85bd050d0456100919728be0452098cfa708763e0208cc0a704ca51dc36980770fce06342b0903b077a04647d381f318ca315c6238c67237604962ff94a6823344048508f8d1df242547328191046a3d4c1be8fd4822b42847c690992122397c11a8fce810b38bc0cd8edc80f7029c0428307060a01ec7c68119024a04c408a4141828208fc1128fca82833e7c1198f6280f702141838141214201ec05386d328ee0c14a69868b04364e243ed8990828302143ed814082e7140c0b982330492384a0b9cfcb0462395209ac13502e608f411f8e5482e738bc1209030828301ec0538085060e51dc3698305026204d410091010c6618d437a8f6d0bba0caa09acf811f3e0924703407b8f2601ea08ac9f100b101ee0538085060e0c1421d8131086e51dc369807b1f1a0464092805908fa112c08a413183c604c40f98bdf17962e3c240813482630b2c62b4115877627c40c28c8900b23c341148f4c80f710843cf811500f6068c10081ff0c6618d400586f504c60dd4283407b8f3e04c403d85070d5e461a08ac79f276e05cc989820103fe18dc31a800b001a13fa042c077010a029c2b0811529ba050418186d328ee1e4c25b41418312021208ac0770ac20634042811f0246029c0c483030da651dc8dc822703060ef408a879f05720b04109827b20ba17940dc8140844f10cc989418981860c22042c08500ee089c05384af0ada1ae40c48303214210cc2b087931f010a1e08c812500b1062603b856d014e12bc35c8085031a089c0c48077031a15841848e7108024d840de84290eba44d4a69812510ee137c81541898efa1e3c18489850779021603b83250ac20c0c0c68227014e06242009361037a1d74257856d0d7240c4738869d06de148c14380851d320864212897c8a4701dc2b090311f76148c11481251f0240ac7c384df89be406a2b6c1cf1941148e2b08503a06238bc11a8fba83130c9403b818d077a1d840c443918d7231920c4d1270f220622192c0770ac2029ca3b8227064a140c1c882870aa1140e2b08f8d096f10cc7c04391814e51dc113832500ee15840c1c183050e0dba192c077031a0c241de83250aa21e441c844af839e32d21c8c761084e063498387cb03120b042e181c3037e0f443ae91a507210c9603b8309064a04642578791261112be7c6843300b10c9603b818d077a1d842138791064910ce07381cf03e62ee2192c7cb058a04a2143c18d1c5e066c0ca8edd1e4e16e42e1899e830740c481584991c5d01be037818284f3002c004931e844f029c11384b7060601dc48e818d077a09e48f08542850b021403f801c84f312dc14385dd0385089e05384b706060a1403b891d031a158413c917f0cba1b34353878d226e014c10d8c89030a3c2c7948efd044e37ac08c84af1cfe14747904279814e12dc181891d0a4609e4192821a84f3148c25b8077014e1584142818d04f20a1c3cf8dfd26c204944909127037a17743ae8039258610cc8d188170a061f1c35385968a07014c2814523814e12dc48e807726c2148a2b0c3a5074e311a291c303031a0a1c291821d0eba06f2291c18d050a09e4143879f1bfa049449080e7037a0e943ae8039011e10cc8d18817084a1f142dc850399123ca43818f24896f029c369448181c22e3a207c60f2989101617d82e51811100e31990eb26d9029e91c80a6852750ac0db40dd9f1a238a06cc0dd01b217ba073c1cf188d029e07380a70806029c073840f05250adea02872a8527029c07383bb014e039c15e80e707f21f843fb9491051b43dc93983d5023e086c24040a7814e039c12dc3b707f250dc3a0825a81e303c40d081971bed03c671881951e51029e07392a901ce4a9414680a701ce03c45c78be118a22d74372845d175e05ac105948d0fc2468c3ae928104323c3a078c28d28be101405380e718a243dc5ae8207016652343f091a30eba4a0414980f102d63c1474180e1056d101622e80e685272fec06f8c80851b02ac073c0e7031a4b5c03b40e785262ee420290f72676029465086bd096e32dc073828d1212)))) (q (q (ReplayFast.packedGroup 6 0xaf40eb850b0a360be419283550c3e14ac63542f985f2327a28dcba706aa2eda285cc7306aa32c2283d231014a0af40eb81d515b22b4417c8a8a8a070af40eb8cb9177a0b4c6524019829e07440ea832707e60edc00c801f1752462c541936914de0b5c33f409b84d6187a00cc14f12120c9c0ad885329ce12bc95185cf01360dbc36a8019014a140c672837517ad140e05286d30a060dd466e82df0a8e1af422d8feb0246412a281c3ab179e1e24340814a829f503c0a744ff85be0a820a7c1d703a2096c15e930512122d643608b51029e0a341aa8b3e869310541a444df8baa2f6a25bc15b07fa0c6c2118329134512be1dc815b29ce214ca1694970a4212969f580370b9e02321d5c929179d0a4e1d582928923146c2ce44818b7a09f20c5d23110a6525ca16818a81cb1e7c213938f07f622ec1fd82570606031c0c481f9052e1d94072801c88e712fc2ab43ff8836104c5a5414f8e8222041ff831b075a0d5c33483ad06361d041ff937a81cb03940a7444ba7ca023a15fd0a30de1091e6f582471e4907de15f821303ed0e160008356865b1ae43294329a3b606ba168c32d06510b2ea12937a84bf097c168426b8a8224fa0fcc30304ae0fec0fc401f84d6083c165833303a2112c0f0801f070a4aa4152928e870b230c85b8be7118644240f08384803f4aa4152801f16dd07a60f481bc889707540f081d126d20ccc4848a83115a2f9c485891121762274015861f14de1504854889a859707448bd802712120b2c15281d7169e2d442ae844a88ab176c12e444b83ae2d5c3cb85410e990b2e8bd8027281e48e40eb82ca886718dc319876e877f2dbc1698b1885972d3c1658b5884d70efc135820f03a207540268433268a4aa491c8b6916ee150435c81e1000a2de2219c1d103aa0134219825b076a214c0ad9231014a02f433e844b0a8211541eb8783246d115691890c90be6056c1da90e1023e06dc0b4861f1186207412e444b97920dd466a443396264aa406f8b6887bb222c2e784a4877f16f413583bf25521b0200fc01f17cd0efe135820f069a27c40e881d514de258c54243918ff200aa1bec08308990dee00c836e86eb093c16f864d00550dc60e88b68850f093c16c92bc84d709ac10782bd050e075c33d8c9f051a32c42a0934526022eda143c741260a503c44081d1051a2de4359828716d10af601382bc84d7075c13585bd0d8109ae135820e857b214c8bd426b83aa009c1a6917b05c64c1413542b18d760fc41df428d83a22d4a107c09b03ae2f940ea8a9b25522fa415886a317e2106c14680c3004a0c1c107428d81360ac40eb8be50d462fc40ea8a9b25522fa499a941317021af4146849117dd0a361dd83f70fc21fdc15e82070519026e1588371268a026a1aad1c70ea205c44d0420f841e049a1a7c08706a90cbe1f8884081370dc404d81e1069e0dd42fc83b910a616f414985cf06de0dec19785f90a8e0cec30f896517050cbe6108541065d0dee19d8b8c86e307541a7809b03c22ab44298aa306f60d34067854104fa0dc454e437b8136056ca7380a503aa214c55181e1155a0d3c4da874686eb0d3c04d81e1077230cc0ea8aab10a64d142de8293183e30ac5fe854106e325348e3434f81361a5412d409b87720d3c04d81d703aa303454f934510a616f41498b851806301c17f8bf2869f0d3c0eb81d5153e4d144298b8505a6300a1a7c1d7281e302a149c31b07fa056c918817905250cee2fc802b0a8e486a067d0c90bc6056c1da83f3083a0c6c22b82771d91026e0eb9305181500fe01f809b019d0ac615881d116350ac619d81d1069e1b045918b270bee150445081e1165a0ccc59593010c3e2c144618941216e0ac21a7d2a911410cee0e881d7163d0cbe5c9845518650cb63a7819f03323b12194cdfb1c6a064c6f4428192564284140426b95b209ac54543259186231485b90bb238e24e463542cb9616106423982ca861300ac58542cb8dca1af465e42b1a38e2c72143c541267909ee12c91ac84d71b9c191418387da105c0c14265a55208f43698f7083c748142cc933b02a20f448d381e284c705c43a8837084bb105c913423d87ee4672119c3dd1ece1a6c7c690991c1903763d7826e80ef01dc95480dc824b46e41a7411580ba4b1428540e7a3c218cc87940dd81ba42a403b40dd81ce311c0538cb500ee0b5c5dc86bb022a07cc06280dd01c603940538cb507de16640448143195222c439988ff024a213498540dd81ce311c5dc81f3014e32d435d83ef00ee0b5c06e85270a96325c34e871911ba43f442590bb04de22c41e48ca9268616645aa81430ac20ce206ec077018a039c6238bb903e603740948f8d00ba14cc2dc8c96822b039c16b8c09082e2ee40538cb5188e1aec127811504630fbc3cb87a8837310943b083b3023305d49d440dd81ba04a208ac83f03cd039e03b8227023204540538c6507d601dc5d086bb01ce319c2b08b392686317c0aec5fd0a21039e08a8119072601dc0738427287615843b08b3903723a6c902817503c5039e03b8115014e31945d086bb081a0fac16b8bed01ce166459c815d18be17f43d6837b03cd046608a8077023242a45d0411985ae045420680a718ca0fac03b86bb216217f462f934301ce2ce208ac3a100ee42a41f380a7022a0464053811517be103416b83e7085e) (ReplayFast.packedGroup 6 0xc3c58f41638d62058a155c3e705c24962025c04b005a0c1c30e80252552030c23b42a98dca0c5443982630552216a025c37103ae00b491c80c3268a15c488991270be610040de82ab0286012c1b985410be60d721b9c541181607bc602404b99463274472804b193e16ec64842ab98823124621820f0d721504264833d112e222c85d856a853f207420b8315266e18bc14f82ab0e290d761ae833c83fb0fac93341fb8f3e0c0c21380bf271e07ec4b686c903fa432a1b5c31506d50dc6854802c851b1b0414641dd8ae20772179c30712850b9e17382f285271b041b8428788220a1a13bc00104ed09ae135803483f34d1414940bf817e07e219dc3f717510be6181897083670c0c0d942a5854a00d213dc20f17d9007e193801e817702ec13d425389620dca0f3c69d15c900b62e3802c8297046c9da402d83ce094c01681d5152100b60f3825300322e74016814b17aa0fbc9548bc707ee0eec3518ba917ae233c5c5425385f2094c0f381d5005a1a8c19d837b05022a5a1bdc1d515310be617c825383ce0dec19d802d07760fdc5d4814b255211342fa84cd07de094a266c30f172111365e6896917110dee0f3814b005a4aa419d86a317c620045e7433b80320cec0ea8a888677006401686a3174a0fdc1dd92a917522e6c187820e850349dc45841e783aa0a0419d802d03ce006455a8af5115a1a8c57b83ed10810d065778be715450cee2e785bd005a079c17c83f700320dbc1a081d506764674351827d0bea1874581835503e6151c1bd8acb00ba187c55585591186481487d80b9216e4e9c274434186de075419d8aba85f300b43f083f707761902140c02d0fc20fe41dd864103cf16f40f3426583e60bc413241e783ce17dc28541e7805a4aa40a5938d03ce33541fb92a90d460eec66b8ba90562306a0f3c019005a0a04954938d07ee079c66786a3077633445d482b11831079e01686a3005a4aa417c8457060a229c0f38c1e85f300b41fb92a907762ea417c8bf7190a0ac464142f986aa0be2140d2a9271a31641fb92a90d460eec62d8ba90562083a0a5c02d08ba00b462890f70a3201f400c83f707761f845d483d504360a02016c14b03ae0d045dd802d176617dc00c8b970a82486c8eb43418296075c0168bb32532314487b8bb5028602941a0433783aa2b4a0a9c1d515b1052e2de85c7029503e607c929a8297075c226802d02a6052c658415383ae054c226833705a632aa230d27119590cde0a986bd0aba11840eb8153089a1af401686d30bee00642a082d30c3e231445193e71892116c2ba8573066e0cd43c88f81219a406a230c44d005a1b4c0a985f703ae00642e7836f0a0614f48a9845b118a417c45190cd0aea15cc19b8fa686830d049f3444da1ee02944c6815287230754568415383ae00b40a98ca3003231042e38c9d03de173c49e4153805a075c00c8c4121ee029494c8c9d0b9e054c49e86b322a643fc87343418bee14f422d91ff05db222c451898884970e84176414f8d763372040d3fd0aed00b60a7802d03ae0754545404b8a6207ba016c1d7029e075429b802d08c22b62016c14f03ae075429b8019155e187410390f718a20544065804b09ae063418882f103e601742ab936709fa12140408f711ed237fc35b802d1781053e902859902a2031499d83d32686075c0a78bb525ae2eec00c8b971162240c44e852b089a25b429b856c829f092c96b934303ae497c2cc815102864814062861106820e44266854b0ac21ccc45888ff114a15b42be845929c6142426884cf003a1b3c03e806b0cba13140a7456da686075c26688b11206227496b925f0c3d152e293854b06de07bc28143418496075c99d83d30b32054490292d7018a4d0c1a0844d06de149c281839103de13362668c048723497c0f38c0a8497075c99d83d3079e16640a8920525ae03149a1818912da00741a0844d00fa0dbc29381270a060b5c1c882d70a4e25b4655852b03e61a74464882f11be1c5c36c82d5041207dca6c824a8ac324d4107452b8a4e454a226d1ad089a04a2271d0812092138c7394523862a0e5c925452188361d0a1c8c69d0721079e20b82df251e25540f3451b87421d8a285c5410c3e232446f86bd05e21c64283c69d27cd071616f81c4822b07cc08a45038032312419d8b9689d30ecc74d84230232007202ac2f700a90be65e782f918410dae1cb836a899b24d45da44cb87da20e2252c7e7233d0e160a188d685f324d466e4019803217d42fb82f9070a242401384a383a2075453e438583a224245b342f9803217cc86442bd90a648c4a16949702b60ee425b84a4829f14c41b74137870a4fea00cc1d103ae053c00c813716162d5c15e82d3169d04de00c81d7057a24242818137176a327494d85cf12060dbc44e8944826f140c17c813682970b4c64f41378a0648c40528019057a075c0ea8327151626745d982930b7a2e9c5db805782e215743cb85410d72187c4a984a31186231448184cd09962074454888b259e459499b90d10b3a052c27483c10e5e1fd43a98057026d140e91880a500320af40a781d71776193c65142f986764f9a00cc1e1029e075c0e88019057a0be45858b4f064b0b4c5ab42f99212006415e814f03ae140c28382930b7a0be45da8c9d195631b417f8ca685f3053c00c85030a0e16f41499231014a)) (q (ReplayFast.packedGroup 6 0x13242898d351cc5015e2e592d0809700140768ca115ae3024654855501aa14bc264855d0bf60d0c289402d8d4600a62e680050e422c0200fc5cd196900660028b0305062bfa002c1d7005a006400f800503a20d140258029215243ec4d680aa80970c3c13a829e80530d1444d86b904d617e48eb81ef1202128c447867929a900160e8802d22f6001485480291266006200fc02d0032007c025402b872e257a00fc1d1068a007c3d28373005642a444d80812186233c1f78a72809700b48bd8005215200b401480190bf2074458f82b1161500a601481d116b100b606b815303aa015c06b8019005a42a4889804b0f4a0d3413e8029110e15041a08ae706aa242c2a490bb019e22c45594057805a42a402580190bf200a402b84dd0681015e016911301ae012c00c87a5069a09f40148103041e015c57b8ab50d72233c3728419019e48a41e08ac504c60a8c42d4057803200b48898103041e17e430f88c3216e2f9c02580190f4a00b41a6827d01ae17e40148951157a033c9188057066d040e025802907de07bc57b88cf1549035e00c81d5005a42a4889804b0f4a0d3413e85f900522b6c5698ad10a8207bc30f8aaf1186432485b85e317ce471c4688a9e80330754191801901ae0d1408181d11505040e1a2837102a63dfc57687f11555035e00c8ad900960dd200cc39106f609941d7804d069a006410380d703a229cc3f08ae302050ebe1bd826508ba074453a8355291a128a1c8c26522f60994016911321520d34a338ad10b260bf2191c1d500520e441918265072300a45818adb26d20dee43d802c866f00a463a834515990c8e1a28cb8861310044e041538ca200b204dd2d7150902060e8802903aa2a12014c0290102009c00240818052026c0eb801922f648c4052930521520fec040938d02a60cdc1c886b90a82187c1ee88c48053075c184804b0052026c0e88b30861300a404d81d703aa2aba014c1d700510206852917a805300a43af861901020014025809b2676099485483cf06ea1f4436c81d100962c2c178832280530204002804b013600a42618375215214dc2fc861f118a42ec0e8830880530204002804b013609942cc814306ea074401488e516a50dd60e88b568103026c42c809b0cf645ec01690a9222651a429c83370aba07bc30f8153118a1f4c040435d87a646b2128c13d02cd035e360834d0059026e1a2809b04a2035c0e8830f805a006414fc1d514e5035e04d81a901ad040e0558537297d035e0e88327013618743ed91d1005a040c29b83f7233a02ac4d381f3014a017487d8554815700b44a5409b813602ac04d830f075d026e0e8809b068a0dcc1ae8345069a09f404d801f07ea040c854826b1136035c35c879714e60fbc8eb88f912021f6c46f9213053e29d202bc0a500ad026e91d835c805700b41a281030bf20754537802b06ea240c052889d21f6026a1b9c1d514e10d763ed842107ee110c1858345a55200121a1cd2d1cc50cee2c485d0810349cc451872d01010c9630692a6861f489418542e1a37244040df42d3882613fa154c3d129610a968de9121052701ac093428d8bae147a132d2d7000900a60eb8b50800b001402586c103a209945bb82930d720a34014842103c21f6c59b92c7047a1b4c51c8b1284cb00a41468345051a00a4210800500961b040e8801f04ca2cd459d86b907ee1f6c90992c7030a18145974265851a00a4210800503a2012c1fb826516462db43cb83ef0fb6484c963910f16862c3c16b824f0a450996146804b000a00a41fb801f08421b040e887db24264b1c887823d030a1b4c13285410d7242347a9811d038e3aea132cb1707b628e2014c005051a012c36081d100520a4c5bc8b770d720a94182833b076e0d0c59b826516250a9600f8b27101a2cda014c005051a074402583f7054a0c144cd833b243e1de41db83430da60aa459e8b2f0d3200a2154c39303a2012c1548b6f12be2d0a154c28d047a0e4c00281d100960aa458c83db04c90aa636981d112be0f6c4ba8b08854b012c0e88005054a007c1548b35167a1fc410742a98096074400282a5051a0b4c5918b6f16da0fbc15882a9161e25045a142d3800a074402582e105a60efc5bf42d380960744002841b061e0fbc46781d105a62c12187cb2b18ee2c5a170c005051a0744025894126c2030c19294e702860b845bf88e516e50b860e882a50fe1001614680ab051a4a94146804b03a20b8418787e1291a48e40028b6f16860d545b34005864a007c87b8c7b014a1acc0028b3d09962c62002c54100090c965968b1d06aa2c92187c04b03a20b841ff86c1164e0a4c5bc923918ee2c4a170c45d051b0b8402581d103ae2d3c146835d084e0c3c5858325009643dc05281d103ae2d3c1ae828d05c2109c1878b0b0d7a17dc329804b03a2075c5a7828d06ba0b84213830f16161af400c8b31112620ec873430f8096095c061840103660c3c0de835116610d7602581d103ae2d3c146801f163e2cc418780df16150c3e0259239061e2d5a170c1d10096075c5a78b590bee0b841b98b570d720d7400c8b0b16620fb4288435d80960a340e8936103ba0d721b9c04b21ee075c0e88b4f24722c2c35e897916b10d7659f835516a10b8602581d103ae0b845ac430f8096030c2009361037a2d440a188e485c3012c0eb81d1169e) (q (ReplayFast.packedGroup 6 0x1aec1f887ad11f2240485b8811106e1ef43a58e9b023251043238c570da602a49fa8545217a08a411f82411f76364c0888381038e3c9a016c00501da00ae05c801f005a0fdc20f933501a6467401583bb0d464b642ca82d7016e04940a4861121f60cac052814302a605a635d87b682a7001464388b10d7611d20a4c00505ae1e94369947703e6500c09883971901049600283ef175e2f4c5f087330bfa035a015c005005a007c05c841f0d462ac4645802b19d9034e00f8651005902e600f802d07ee4cd446c845720f6467416b80b701a61a8c09280b9000a07cca0187a526ee1b4c66681f30e661e0c7d14125800a236499a8be105022f4a069c02d266a007c1fb88d920f6115c16b80b7233a117406980b9a1f6481405c877709d1034e0028bdf03e633642a2805d0b9e156205bc00507ee2bcc54a81f307da1f8457f87330bfa22c435d80dd11fe24041e4884d106e0cfc95b827081030014204801f0bfe1ae49ac90b111f20b5c17a881d216e214454a91c704ae2c042138171007f4cdca298368805b00fc016808103a600148548a95016e1ccc2e38af2816f10341d09348810300fc01681d3000a2bac9ac840d0102241201fc00515ae00b401f8c71016e23e44589450807f001456b802d0f4a19ac01f8bb9003e0ecc0dc87611d364d5465080cb01a61ccc9818ca881a700143d28ad70cd62ee406a88fb0db2150c2f393551942184429d82f70d76457448088df0e321a6c188812503ce25d40f98f750b8a325a01fc02d000a007c56b83ef0f4a19ac01f93d9000a31c496788f9016f2074273403f800a10043cb83b303721d8474d80b7064a32a42fe88b111f24bf426493d8805b00b4515803e819f099ca1940818ffe01ca01fc005196a00b4002803f1772106c309879d15ae1eec2c882f70c360354a0c87b30d66131c6289299110217c48ac8986807f001420d8ad705362b7c650402d800a007c0168081003e00140d481d3160100b60028cb5035232da00fc5cd000a007c016827b155200144848c230aba074c60486a31862033c5fd81710ea2167c8e3402d803e00b4069803e8207242c1f886bb2721034e00286a302920ccc4299231014a040c0b480d321861b942728c8081a700149f78c8d19b6034c99b881f104642ec408884311be054a0b4c00515922c0457581710ea2233c37283c1041642e2081c00519162bfc0818cec8293001455c8c3b18ce040e069946081af4f4c3d5403f803e00b4081814907fa214c852803f03a600142d48ca1195205c406b415385d6151435c92cf02221c641e18235055d0526002801f005a040c01f859115ae2b240b88149152a0b6c0028a950f4a0c3435d885303161b4c78c4149800a05c41fe90a915d6429457980d78aba115201fd305015500b600f802d08ba1a8c01f80cf819e095201fc005266a2ae46338c5f18ca17f486182b101ad00b600f810307fa056c8b989a30c621cb4055803f005a074c002801f020645cc1fe815b13461cb431880ab007e00b486485f310a632dc2538ca0805b001456b8b0115e60fac016403f87fa056c1d9831b1d9238049188853007d02ae00280810155040e00280ed80ae311a06bd493174102ae0028cb5260a311a02bc00503a62ae2025c8b115e5007e2e3804b03a60014025801f0b9a2bcc55488b100ae2412014c0050051015635d86b91765012e2e680050156007c1f7804b18124cd43518c23186222c447c90b7238e2fec22b830b000a115c16b90a9183a42f434e83ca80970014055801f00964cd488980d68097001405580d3003e0fbc02580ed0d460eec02a88b111f2207485b933702062f9c6464103883a115c16b810280ab001402a8ce28207001420b879711f2241440e90b7107a072c0b483c510c6093c5f38be081db001406bc4071771012e002801f0156034c1f7804b0d4642a407688b111f2207499b80d7191a233c64040ed800a338c4678ccc81af001420b80d30212157445888f9103a072c0b4838508ae0eeca7381b70b9e1ddc0a4838c809742a402540ab800a007c1f78ad715524cd43518af316021ccc016c5fd23d22f9a00fc01f005a1734002808183a62bfa016c01f005a173400281d3155100b62e6801f005a2f9c48980578ffe0aaa016c01f000a074c1748b01085643dc3e98c7b290e03b40708ea2805307cc5d7401f8b9a0014014802d2152007c02b8aff185e2c845ef40578c220cac0a890fb266a1eec2c887e10f3a49cc63d87670e46159a016c5cd000a00a499a801f0f3200b466c8aff185e33842fd86e505d6151420d80d30aba2f1424589071216243c42e88111086136c0888235056500b600283f70e4200b202ac00500aa2f4a016c00515521f8483d8961159100a600f802921520b8c18687bb01da03bc3718ea101aa1eec0778a9f0dc64b4a014c01f0b9a00143cc8cb519422b5c604841b253231445f382eb0a8a32a40a1890b122248a42ae85fb1146217c35984d90af5007e016801f07ee42a4351802900322f8c619841705ba015c83d82a1191d015e00287e519d9007e002801f005a015c8548adb05ce3034069830d01da03bc7ff4057800a1f5447780aa805b015c040802d00ad02ae002810915ad020699a80ed0d4630cc66e808119c9015e002801f253203b40258057181a32b4652808188f203bc373855d0bf6) (ReplayFast.packedGroup 6 0x1060f883050602107c16b80f9008209940f386bb07e2242419b85fd0f5a240441b827104de0294126835129cd010607c80bd060a0c0416b810b29ba3e6c319866d008207c405581cd0722007c12a885305d60f14a16887902e616ec04640ab814a107c09a81cd04ce056c12a885306b20f142b2942d06da09c443c854521fa02aa09ac90907e2500c09a88530d7609c441b89010f5a17f40e68324826b0fc41e2832704e217f4965410ba46243ec0e6803481f3042c05ec30104b60c04334830527e2313400480011d4a107c38882d907c20b541a98878817311d403b83b708ea01dc183837b014e0dcc35d80270da602f41ba83f301f206f4497815501720d541cf816b1e4e4f244b58476817311d403b83f301f206f40aa81430386178c183837b014e0dcc35d80270da6075c2ff8909061e0b5c4ca8353049a4a6c34188f911fe07c485b88a526fa1cb405c90d302a6075409a828504c2114c93888bd02c504d63c6813481f311d403b830706f6029c1b986bb004e075c2ff80a501f102f61839231076a056c12a811f017a522423bd4d3229a05ca23ac04b06fe07341ba44678fc21fba1eec00325061cfc50d43ab8b9a00d219cc5b500990b663199416857f0e94155426da2320afa0a7c3ab0d7a053a066c9b512de0d7435e8264807f00fc0f382ab070a03341bf841f21ee029462881430c2653143f088150d66474416b87b704c9033601f81e721ee02946288143070a0aac18a839704da099402580cd03de0d740b5899310ae1ff419e426d87da093c16c81f3252a09b201fc03f009607ba01fc38505561fcc19b860d082600fc0c59245121643f485d91d721f20d7405280cd04ca1aec873403f8fb60aac21083850fe60cdc306839907de0c544f882fd007e212447c91d707ba0cac0a1833903e642a4132403f8fe60cdc306839902d60fbc3cb831508262074317825d049a0dfc01f91d121f20cac16b8265014a050c0b4445787320c549114085810a10ec769819b1c4111361b983550fe609ea215c039006e539a042c085034206746f3441983ce1ae41ae42a787fa1ba205cc53f0d7202e2102c2a709de1c1c3879090815f081405744098d76083a203c07d04390016002945e880b00142024077800a01da053c005014d00d6002803487bb00145cc43db800a32221e5c00528750f26002947c878b0014a3b43c3800a4eb21dfc00511dd0ebe00289aa8723001458a4385800a2b221bfc00515510dee0028b8e86eb00145944373800a30ba1b8c00514c50db60028cd886d3001456b435d800a2baa1aac00517f50d360028c3a868b00146404343800a31c21a0c00519150cfe0028c8c866f00145794327800a3332192c00516e10c8e0028c8686270014654430f800a308a186c00519c10c2e0028ce285d700145ec42e7800a32ba171c00519d10b760028b54859b001450a42bd800a32d215dc00519410ace0028ba0855f001462b42ab800a2ae2151c00516710a7e0028c5e85370014630428d800a311a144c00518c90a060028c6684eb00145a3426b800a2df2133c00516f509960028a9484c700145d74235800a2f7a114c0051795083e0028bb8840f00145e941ef800a2a020f3c00515fd075e0028c1c83ab001461441d1800a30220e5c005196d06e60028cda83530014676418b800a2c020b1c005186105660028be082a70014609412984ae51cc86d40eb81122b640e6804b16ad02260028cb502c6001465a85cd01d6001465a862902a632642df808881d700145ab816d02a6326465a8471025222bc45987fd104e0974605815901d632e415d86171106328a0acc00502a6326465a86e3057616fc651854d011104a60028cb50b3a15742df8caa822b1f0c486890f0ff61ff4146859a81d7001465a86d90dc603ac65c41038ed64e82044c089000a32d49158bbb018a009c6248533022902260028cb524562eec65184850112119c655845b0a7e1af4369904a8113001465a80890b923262044c18b01122b642428cb100123a9489085350d0d0226002818b19620024006800b196a181c0f58089216632ac01c815902522d5c068816d10ea32e4a5d88210ff6040a07dc53301f5062e00285b51969058e2da8cb082a700142e48cb482931d441cf8f2a824b1e843d180208223109c7a84109879e25fa081c55d129d03b6303927a807f05c440e8851007d034e002924517c1032e7d591f51fb102e634e9240816f00145d08bdf11622f4a055c8dd138d007630880cb003a0d740e140a9800a2e845ef865517a5026627e8e90810300145dc81f3188d012e00f85bd05f900ae0028ab900962bfa00fc01f0056020416684ae810300ac00f82bd000a02a401583b9003e4b9c0ad9393010248c486493d50bba17842f1866b04ae109c3ac938f013244f4144816281030014015815b26de007c05583b9096e4b9c56b8aeb15920fac2ff817101022c0406b872d246e0c4c1cd836c8103001401592e7003e2b5c25b8ac90156056c9b78aeb07d60ff445d831307360202055c0a900564b9c19380aa81534c14015c5cd0055015e204837e805b475c444402b800a00ac55c801f021200b461d8057188e4cd432886a30fc2317c5d08c6718ca17f408191c6805b0014015801f1572042421183b3005a16541fb93350ca21a8c3f082d718be2e846338c650bfa))))) (q (q (q (ReplayFast.packedGroup 6 0xccc0f385fd17ce0ac44858265217642a413b841909360d5a026c02b019a01340f08368809b0aac02681cf03dd0aae15585bd03dd0aae06689f1039e0da20fdc1e1005503360c582ab03ce0e1401580cd076e242419b85fd02be0ac45f38265121a09b4854885503de0d740b588cf078218e20afc1fb005503360c582ab03ce0da41f580cd215223ac1ae40cd86d20e1415581e704ca057c0f7804d04ca1aec1f585b101990aae01586130556432424f415f86d20e7420a815e85570ccc015c02b00f7012c24f403f8d7601ea015c03f07ee0aac90f921308ba01043ed81e703160fbc0158be7119e5354485835d014a43f485482650d764a82015c03f07ee487c22e80410e6a00aa026c01f00990f4e16c87110edd0e7e3e987ee872f185c3ee888286ff11ec31f863d2242004c00a89c4869b0e7c61a430f890e0dba12fc3a7074a0a32089c1131e863cc42448f3a83ab1354356825e82a7073c1ba81d306fe0d342e3830f11621ccc47f88a50b7a173c0ea81530aba15dc2b9814308b616640eb434d8bfa17fc187934303ad0bce0e1812f025a02d474542c78a660dba136c3bb00964d144c183d905e502c63ed80b083eb0b941058397245d03760fa87310d7e03720fdc37f0082462a072c55d24e20f84485890d131e1fec24840bf817e1e7c213938f12da07ec07280230dda25ca12dc3eb07e2083a014c0290699036e1fe831b084a38043b688bd01b60e2c34882c7271108c631382bc81931f941829221083e0c1422183d301260f8c2e480c90462096c2a6877f0b7e2524201846484b7107c182844307a6024c2e483e30efe16fc4a4812f0086100c2354231807a112a089c25b0926123479740c9860a107c22183d314d6531c1f180c90c061534441892310ea0b64136936c819329ac20f8305298e1b4c01a80930b92110c1e983e30b6a1e4c0c289b706de03249da811302961a74118825b02d605b463f440f832a379a092c1250e75091612282b28817400c37f9004847308e49f0822308690f8e1d88305084616521f0ccc124e10ed61518267128e0e42122c6bb051108ee11d83b51ee209147cf43b5847e08dc801423b9fbe40c411d8f80858f0b1c06d43a3839e0af21c3c27b074207421acc6d3078a40aa1a8c19b032a3b1219acde9031e37ea195ce650dfa399a0fbc1f7118e1bfc381909486530e741d1834c860f0a3415e83130fe60d0a181c375089a0c3a180c7990f2e06a211cc2391f6905160a2845680f7102c127807b126d03e63f3800501de03e216ac1d10576072c406828c858b0e8415142bfa5e20db215cc2f1127508c634e8230853f1ab42864279839e07420e1d22b00ee0fec05381c306060c1c99d8035039e076e16682bd03b6074204fc2dd013e09aa138c4ad237909be4e491b7166109862df85c922e209e4235425b9e863cf42438f3284ab14fc1b7424d839e00d20e1c5cd038508c629f84e283ef426c84b8709211d076e10682ba83874d1403b41478bc2051a051c259016a028c2698768836f11ec907868f070d05de973815d804e00d20abc3f703b504d617d82f1041d04c602f892481a7034c10782e906f5042e16c917e820b0fcc50740f9a026034c1bd815903b2083a069c2df05ea074205cd2b3068502de00280ef080a404a055c54d10e9027e1f5886c811b08d40538264810b027c1f1404181720c0404687ef01560734042839100821f6c99a80b711f242dc0ac841b01a5010605580b90602023404281cd0722010407c87ee810b0734020830506020414042813504ce00d415182750d7643ec052839703e60b5c3db813102861b4c282832a810b04140e687ef010a0c140858135803e1202085c439083e099c01a82a30d7643ec43780a521ce1f6c418883704d6207485b8901026a106c3df8bc511621d2c36c83250216055c0fb41418fb61fba09ac41b05ae0934a2082310c9104160e687ef00821f6c07c826725c209aa07cc7830cad02f614484ed053d02ae233808d81720214020830501560234a1a81ef057e0e7c07c8384811b02e41828041011a02ac0f3830104ca0fc405e8105010a0b5c07c87db05560afc0c581f303de04d447c8901216e20dc956826e826b4cd4015410b85aa4bd41c64105870a0e5c1cf82ab03de07840bb818b066e105493e40bd860a023418080850082107c05e90c50316099415581f31f4e1b8c16c91191f5103e620f83f306360ca41ab40bd815602340428041083e0c14180826503ce02f407c90c5055503e60f983a5072e07bc1c285c7226e0cdc16087330282041432f8fa2817b0c14180826529b60aac0f9830506020e5c1c289f101f244da055c305060209940428041017a0aac0f980ab08723e1207cc2c1058a4dfc6fe847300b102ae046808500820c141808265017a0aac0f98f8101f20b6405587db031644643718f8281f3021420f8a8c817b0c1404680bd0fc21f6c0c58305060209940f383f1121203360ae8336817b0fcc055c0850ced0236182830104ca1acc06686bb081e079a042c30508760edc3f783b1007d01061808041086e0edc8ce40418602010404287ef08724672042c301008245049628305010a099406686bb03ce0fe43dc408580820c14155830122823e3488090a1258a00040b994b90572021481d8ef9066a427a042c2d7087202141c081b703dd) (ReplayFast.packedGroup 6 0xdc419f80dd11f24abc018883d027618bc37080d8861b0d0415b81a8858b20c441b90b712022f9c94d81a8846b070c05382c9046a010416283af041a08a2162c04103c2070c05382c9078a08d4143c5fd07e20b1206cc287062e0c6406c4235808208d406f836c858b0b143d643099202237c2e78307858e0bde99387188593009c03b42c591f220f40e241e1814e0784162815b0b8e0c32162c1e1059201dc05381c3058a171c18983230736214c0be42c583c20b14484807683c301dc0f0804100ee070c18342c980ee070c16483e300820bdc183c909040f029c186820706160fc446792a9064d0bde3ed8998859301dc48481f9058b0c940e78312857305b40724115809a0ae408a888483db48e43ea81ec80bf070c02f42bd890a118a15cc49d06dd01d603a836e856712541b7429189260dba13dc48f06dd09d624c836e84bf0b1414841078fb6041a0f3c31b03cd08ce1a8833483e30fb415c41eba676127a0f4d23912e507762ff832c8263070c09841b780a606da0d3c3fd03d1060e06183088207022456c40cda506033205ec607216600e437c40578cf61dcc13e40538b6a014c4f8849f0096014e0c180bd0eae1bb402989f1020616c42de805682fb096c2068333120a1ffc6084057814e05f402b822712e5015e0e7815f05460e44192805704e9057e194815e82ff0a8c28d839082fb0c1c16e4103817a4c243c880bd0eae1bb430c8103084e4c2402980770ebe05fc0f8817f02fa07ac0ee80a700ee1e342dc8783034e008411983d107120b24093812b23e602b42a84233a67646740de86d3100a19c20f8c42707161b0c1e8832103d6049c09592c10379060e05389f1057a073c2de8266817b060c4f880bd014e0af42de81f0830716f405e818303e3073c0edd0a90069060e05e805313e20a342de8183117a1b642d88313116223e4884840103a203844e1933b0575060e4f882dd014e014c4f885b1060d054e0e78266807f060c01f40bd8b7a029c02989f103b622f436c815b080a096c1198393017a0744107828d082e1aec95785b111620c4a05ec05302a610344f8825b085e21a485d80a700a607c415985b1017907c6053805303e108ce4f8840500a601dc13d82dd0102097c119427b80a609ec0e782a284f7014c4f880a702b6054c2068405074207c601f85b10151054e0a9827a83b7014c4f883bd0796029c03b8405046607c4014808102264e0c105925504364d8c9ce8fe105b21bf438d40dba57e0972029c2f700a60ee406d81da86674d641e2858d064d076e17b83fd26760ccc2da80cd13e2109c0ed433380a61e4498342f780a60ee42da89f1093d014e2da89f100a601ea160c2e904f1014e02985bd01b70ff406d415b8746099a087c1cf0721014e2da80cd13e20af402993090b721d5c05f836f0b621b64107825b0a660c4c35d85fd04ca42fa029c5b513e2014c06682a703b5014e2dc805281b74cec12640538b6a27c4029815b093d014e029878d0b7a043c3ab82f7058227c42da805306de036c19942f7821e16d405f89f10b0e0bda199c26507861a747ee42f78b7a03341e1802706de14cc2a88358822709e41ba410f8b6a27c42de810f004e127a087c5bd0b6a27c424f85bd006a16d42a8836f13e2043c2d88f8b01b605540b082f701f64f2408942f78aa20dbc29980cd239a023c17b81c3080a3eb217bc6d3078a412c84084971c99044e29988bf032e044a047c065011d043e3c68053a60e0f3c02985b50aa24cec2ab40538b7a4c1c1e783d700a611f41b785b513e21d7c08787950c5a0f0c199410f8d0a509435040fd821e3ab407e8e4a821f043c6ec42ef8f9219ec87a827c85db173401542c38b7e18943108e76854316d40ab8184829305244b082fc82930bf43a887e5031a0d840c2816b05060524150841f23a20734161816f15122aec35d8f5707a63d4a161c3f70fca110430391f8854307340a482fd02de2a6a0a4c2fd0fca06341b08185050642741db91eb256205242198f9b0ee252620a4c16b029104562fd82ec810b16d41ce8085082a427401a80c505fa1d442e4836f0a661b8c238811482d314d41b74085810a0a0c84e8035018a14ec5424085873a0d8414183ff006a42a458c909d018a2a1430383f7239205a43ce896f0fc6000c5719287068e0bf40c282f701aa05c41508f151d022cb4161808482d30a0c5bf803521520a0c58c909d018a2a141ce80a52392050c17783a902d22cf21d4d09d006a031485483f70fca0edc320439d85060e740ab8b4a873b0e74371909d006a03141fb87e5242629d420d80d50a760bdc8d5890713962d221cec0352152055c58443958082462c0eb4385825a00aa102c20509de102c27787030e12402a1b4c6e30dce2ab21aec2e51805028627b84d50142049a1abc00d002a023a148d03320521c1c7ee405f80be0a4219bc0a70fc6024a199d02f203e124c81a42c586660b147ed43338e1e1c1481642c58e063f82066c0a701990aae2da8bc884ef1f7c93886430111099605387e7080a02fc09a404980920dba0fdc66722e107be238836e820f0f8c89b86cb0c76041a0f3c3ad296901e603c836e8317097c16282dc82bf09d41ca82a281f7131407d836e819b4c14199849e809b116c1b7402b80f600ac026831b07fa10741d48909215e057c19b81fb0316)) (q (ReplayFast.packedGroup 6 0xe4401a82f5081a025c1338077054604dc1d085eb0caa0c920d7c0ad00ee1122056c02b028200ac0e982dc813707bc7fc407380e6076c58c4073835e2d6403981d3150901ce0d78b5901362dfc20681af16b200d413580c502ee02b459e81430d7601cc43490fd1096092a04dc1af16b200d40e9809a835f0214135417b806a06fc0d787df02f6003c1fc860f0f0a1e9a0dfc035035e1e140bd92d7062106be0bd8035014e00ac3f787e121520c420bdc0cd02f6029c01582a30fde0e7c3f0826b14560b720bdc035019a1f7c3c286c7040206bc1c981bf02f60ef440781c5167a0d6c58341c5806a1e141f38393026e21b458c41bf91d206be3ef8093006a1f7c36380cd0f0a08040bd80350fbe1b1c066878504020bec02c82fb088e08fc11290091f6a1a2c51f417b96162cc409bc2f103e6016208ac15f06860e64146410b863e1ce416540ff84de46dc1a6409da1d611aa047c0f30095007e00f82fc80c7027427984d480b3018c02c84bf1bfe23d408a8f6e80b3018c2e4806300b23dac2568dff00ba23d47b7924f011e3a1c07f8384811f01742c28efe80b304dc02e88f508de03ec0bd8059011e1614085408f91ea023c080417b8b72018a09bc06311ea3dbc25c8dff022b023c1248f6680c723d47b78063026e3da408a805d263a09d47b5817b1bfd045609b8f69022a13f427c806311ea3dbc0d78f6b2a0a37fc0d881be835f04dc7b4811509e213e451085a511c223d492781371ed2045427e8063036202b209bc0630b7a23d47b7930d1bfe48d41388f6a822b23d47b781151bfe04dc7b492351ed6018c2de8270826f018c08a8dff0b8e1fa208ac06311ea3dbca82930d1ed63da408a811d8b7a23da08ac5c700c7018c47a924f11ea3dbc0318dff2a0a0712031c0631ece023e3c88f7880c723d47b78063011e0172031c39311ea3dbc0318f69246a3dac8e6810080c7047409b839311ea00f425a84fd1ee20a540d78efb032e0e4408080630116029c08a41af89f213c427e8a210b4e0cec056411d91ea3dbc01a81af1ed648d47b48805023906be0cb94f51df504de09b805d035e00d40cb819d1df647cc76341c5a39a3daa0d7c54d012104de47a8f6f011f0a4498e8f691ed600f4047411d833a3b1a08ac6bb04cd042e28a8f7281c3002423540dba37a23f409640c18b920b1a03cc0db0389016e72790832a0a41a2007c00f00ee17243f283050386016c2a68397110616d40a380ef0b7e01e408f80c101c2248c235866103ed038616c810b249a06ba03cc6030a9a441c286866704c1016e03b85c900b60b5c07080790dca045429393270e890456070830501de003c0e186d300ee1f9408a879303ed045603b805b01c201e418280ef0b9a00d42da86e502ae06141fb9093023e03c2070c28300ed01e600781c30da601dc2e4805b060a053c03c80ef058e422408e895a80f31b9c02d400f8386016c03b85c90ee616d418280ef019a25bc35985bf08ba01e416b8115026e1b9c16380e103c207c419e945b0bb23e441559327041615340078fc70d16420a0f8c6e7062a104444c889f10aa211c0fa41e18aba05c40f7891f266d04de09b8ba512c22e7a09bc2c70dce071441e88db264e1c4a08ac6e7022a30e45ca80e1058e07bc09b81c4822b0b1c0708115175a4c9c0f787130942149208ac24f038a20fc87e81f080f3070c03b800322821dcc18280ef00b601e43738bab186e0b1c07081f31d26047402e4079822a01e44b08c5c822b337c1698bd680f31b9490a836b17a1016e02d80770b920c140e192a907ee424c8e485b5014a047c09181430b9a00d42df880503c225bc60f8c25264e01e412a811483c301c48bf81af88f603ea02dc05b02fb16d403b405b80ee172418282d702fa4c9c0d78397185a016c1638744835f0c140be80770b9206bc5938079183609541fb90930506047c09180ef00b6393a0d7c5cd00ed05f603b85cd00ee021403b817d035e0a0c03b830503c216fc61341e180ee172499381e10d761e943f28305038603bc371909b0216425a0f0c077060a070c2df8b8a835f0c1403b862705720a0c5f8417d80ee17243f2899502fa0614993816d1e9d05f603b83f303861f941db844107ae1e1c165413b8b7e17249264137908a224429240d98a4e153c17b4077826e04ec06c8077014e073c0fc8266827704ec09b82c903c215a405381c305ae0f141848332827704dc164824c826f0b240e180f3026e0ebc107808d0452083402041378592029c09b836d0112037c020413783860b2405383c503c217f41f887ad120220dc03b80d906360b5c09d804103a2108c1fe91db075a06bc09b413b83860b2405383c5050e078206ec68f2959036616480a703860f1406c823503c203cc16b80dd02060aec2fe83f10f5a240446f813b0786173c12a82f68277029c0f0823503860b241e286d301ba03cc08185fd01b20fc43d688f9216e0d0c15d813b006a05ac0be80532566072a0bec1851e4e1e447a940dd846a070c16480a701b2078403b80dd06da0d040ad839b02770b2405381c30da60f140f0856900ee0ee42e7942f009a406a06ec3e90ad2029c0be83c307360d1491885cf014a0954026869e81b308d416481e10ad2029c0e180f3041e0234131839b02f900c618683f1049e0c0420b85fb058a0ac494d86831196) (q (ReplayFast.packedGroup 6 0x4b9c01a85b5029103fea1986e321d1037e1d380fe805b00b406f41bf9c32386c91a8e1e82f73f6470b95051fb902a61d081f30151041e11582371ec500ee01d817b001e0484260868522760a543c981bf0382041c3c68135201d06fe3c694ce82f700ec26080ad8d0a1a848df91470ef602b20bbc78d201d041e260800f07c6041c48a403b897e05dc01d817b001e12ac0df81c3035601848ad822f04463e7a0dfc1bf20050756115903083873f2c91a8fc282fb4d84200892682f7003c7f58fc1045e414a01dc1770356003c348803b1dee08ea0bbc4ab023612fc0bb8c15246a3aac0e38f3e82ef3a9c0e38f3482c3003c09740eba0c241fc97d8e6680ab074c02a80ea82231c04088406f80de393a088c1111fcd04ee09d9050828b06b48674143a31e448c28740df81be412a037c06f2099045e00290128223387497d8ff081bf0ddc83340d98c5202b2064cf45032a3932056c58f022247b203bc02d0e1a1bfc7f682b31c4500b6016830f04f638ea016d04305663912001c00f0c0e449c016807700ae43e40528003019247ac05640c997ba2f245ed924703b9000e00780030f160cda056c0df00ae01dc30391270192036405640c98192015a06fc05700ee00b466b80df019230b206cc00f047a04da056cc6318aa2fac055c3f1119d015e02b8607224e2edc178802d00ae32cc20d8077193e181c8938bb70d7a265a03bc0572552031400780ad0a9a04ac0688607224e2edc96b80890d76009c622933b07ca00b4659841b04ee23540ef8ca680af181c89380570a4e153c2a6807701562f2417a92f3047e335435987df18f502ae03b80570a9a149c30391270156036411a927e81b30bd45ed84df07d614a2055c0570a9e00bc62887df29960f5463d873706620b0a03bc0570a9a153c0168607224e003c5ee8cd705ea1af403b844f19be01346bd8feb0da643dc62894cb09ee1cdc1614077805a015c2a68cd7079a33ac1c181cf014a4c0c01f40578b7e181c893805725ae17242e68077039e00fc58982c725e501de0e78b7680af17243039127001e113c02b807717920bd405582c7200102ae303912717920bd40168cd70fbe33542ea823e80ef095402690511fce1f7c17a86d309be412a02bcbd119960bd435e825520023ff43ef86d2805b0a0c0f6802d0112015c30380aa805b181c055828300ae00b464f40578b9a0932016c5ff005a181c89385d50506173402b83ef0b7e203c653814518dd00b630391270baa07b43698283001e00b46228b9f05ea0f1a016c2830c0e449c86f80a5005a2edc1c18bc8805b05dc141802d039e327a016c60710ea437c05980a512121bcc303927b02c2449c2ea87970506185c3cf800f0a4e045c1c180df140e301c2ad842703aa17c2007c17b001e0a740168201011100b6016817d001e0a74653814300ee070c65980d9101e31143f98c6e838700b40be800f053a329c2fe81c3065e2eda100c17d019a0a1a091cde5263a378208fc123023e0acc1488e2c8247405c715930d2051047e7138275203103b697d907681cb3d0c1598f3280df4bec1599068805b050c01680cd01ca080408f80770b92070c01680cd01ca1b4c0a1816d0b22063407690df0daa055409182c7209639347a292fb00de419a08fc077005a047c86f42998b9211ea072c0270059036603b860721be048c43a402d828601dc0e785bf01e6070c007814305560a6401691bb188617f40a1800f03862e5c35d80770c0e05b416b87ad1202237c06c887501ca312a016c0770c0e070c17080f3001e050c155829902da16440c682b1176a0a8c0f9802d015a16643ae91a50f223bf2016c00f03862ed435d80770da600b47d388f90fb242dc23042b18c4e050a155c591050d0a8e1d28c42853b073c0a14299839e040a143c077028606343ef83cd25ae43dca658c5107aa11b4091811f0eba120c3c380fa847f0b1c93f417b8b7e01da0a1c0770b9a05ec00780770b6a2d4c2df8b510aba08fc0bb859925ae2cc40a188d7011105ee01f840d02f61efc48987ff05ae24343fd828707d210bc1c980770b7e16d411f81772676166405689c907a20f3c3ae877729550a1e03b85c90b7e16d40e18b13162215740f7859a82f710340e1807705ae05ec2df8287162e2c440bb8299160d0a1e03b803f0b7e16d43a5823f02ee4cec2cc80ad07a20f3c3ae8791234a0e2c4e4835a815b15342cc80c501590986130830f04f638fa130ce490566411a125d08105663952124c291261a393211fc3ab00ed016e38486fd00b508d635e84de841b399483e92fb20bd082e0f7907c8403073c00781c303f30154044418f83f2066c0c78df483f3103c76141f5a5f638d20f8c313009a0aea053c0a70055078636983c5201d077e2e182c680830a7402081de838b40a480b92352041057e0af811505b906fe91a8ff4836f19147d29398835f3fbc7fc92fb1c4904ee72992fb20d90216042813b03b600d40ae826707221aec1f892df007d0576954802a8277029c233802a815b180c315814724d2441c023813a812f095c211881b12f500fe039803f00af0a0c01a85c9036e185c3ec880f00a616fc4418057030a025c8af81ef1e81025e0e98b3f16a203540f0403f80e6076c1c88097015a01dc22480a704ce0dd416e82db02ba00fc1514097806a02b40d782dd004e) (ReplayFast.packedGroup 6 0x27a040c02900d2062c3c9807b0056003c20280a880d30094345806922fa4e2434980b680d300a403d80a7009e04d403487810fce014c0a0879306360ff41654069809e04d43c98029004a1a2c03d802b001e3f8c1fe83c302160c6c21194250249013e03d802b030e02fc03940298b9e00a42de807b0056009402780832416038c1f180690d16003c04086a102ea1984098837d026a045a041c04f297a0092027c02500520ecc027807b00561a2c20385cf001e049c09684b30b7a482c2a880c70f1a024c06981ae809f013c2e78081804a00a41d985bd2416084c211807b00560f8c345800f0d423d7c3bd80f5023204c409a80590f1a026a027c0290766173c014807b0056003c0bc81e30aa204aa014c78d00f600ac014800f244100a6014802503821a2c0a691f510f204d4036818d00f600ac00780a7025a049c06284b3078a1b4c7f58ff51c423c64807804f0eea001a014c07b005615c403d802b004a0704345800f044201a41798127097a031c2a84025804a03cc0408a6100f600ac00783b70391009601480f30102298401280830b0e061c05b4083805201ec015800f00e60f0c05f840500a6054a012c0f3005201ec012802a810300a403d802b001e029c20080c3215220a202cc07b0056003c1758137053500a604080f3201a01ec015800f014e4aa41fb83c50da6487c0418393012616543c087752932001c08380591f620d8c014408380f6029c040802b25521b4c1e280f3201a020c065878f1faa088c7d340cb9f02088c7dd408380f600ac007900f0f1e3f7a040c0f300f600ac0078135010201cc02980830196054e06a83db030a1e3c78840cb81e60204041813500f600ac00781b501531e347f1408380f600ac1e183cb010601f491880b3019502063bd80f302a601ec015815f201a003c09a8059014e055404080530fce023c7da825b0d7608940ac886d041d02060a980f3201a02041d683fd0df63b22040c0f302be403403d802b001e04d402c80a90101057e308807b00560314053865d05b21b3c35086a9098212ec28440a981e6403403d802b001e016420680a702aa09140549343039e0ed20aac07b0056003c0bb415381e6403403d802b001e04d402c80a7078a1b4c8078fb10f1e08947ef414980f600ac00780a701f105063c680d4822f1e340d741138f1a007a087c07b00560b9413287db083e0e544a0816306920d52079c07b0056003c3c687930485035e9b080cf80f6029c16e816505cd032e1dc880b285102e600780c3004a04ba039c0cb00f6029c3f3808f01720fac03983c90056003c067833f24e21b8c48987ff01ae0bec809842f21d60e4c2b8826321e61aec1ef40d7867e01ec015800f01de07641aa40cf80f6029c3f3808f01720fac03983c901ae03cc1cd83eb00f600ac0078fe3042a033c0dc81711e3a06942cc40f385f602e206bc21705c502de03d80a70fce00ac00780b6817302e4065c5bd00e502e603981cb0686023c03d802b05ce25840e8857104b6083c05c83130bfa0bfc06b82bb0e66009c14640b980f600ac0398343039625840e88571041e023c9a182ff057501ce05c81cb0dc602e416e80cb039601cc5e28911104a097408983c300f600ac00780a70fce04d420080c3215207b4094903c8173023c1f5807300f600ac17482f501e6044c05c890b2176043c0c186b303bd01ce1e4808f00f600ac00780a700e6149c3f3811701e602e43718913120e1ffc35986b90d76060c114825b041e0f2403d802b085e009c0af40f38396073c13540cb82d60d0a039c3c9011e01ec015800f078603cc8fa814905ba01cc1f580cb085e219c0a090b70f821e4428a9000829303cc8fa83c3079201ec015800f039e0d0c0e580cb02d601ec015800f0282052428a851710262f120a4c7912001050603d802b001e1e447fc40cb84123f6c06585150a2e3f842c28e9e81e703cc0a483c300f600ac007834305ba05ac78881852386054c01385b90281054e03d802b02a6030c0be415380f600ac00781ff010201620a4c07b0056003c0e780350c22009c85482e102fd050615d890900f600ac00786d503e20522079c3bd00f600ac00780a70fce045c80081ed00f6029c3f3802b001e05bc1538189058e05541a582850471035603d802b001e0f6c14740cf8bfe07f2047c07b014e06a40158089011e054c03d80a700564d1442982bf0119023e03d80a700560224144840d019e06a201ec00f007a07d203dc7ef039a01ec04780f3039a023c06a8035028209ac8d590a9072105060a0807a81e71f84133407b81e601ea05cd433017108063c98dfb032e38d20f0d4e729aa468a08bc0ef022d05be3f3813503c104ee875820480971bc4102401f84c204ea00cc01f1566012c00c8ad08097012c126401f803e0bb401a401f805605bc577801f05062b420b7c16f039e2b420b7c02b067200ac0b781571585007e029801f049907d6021812e83e73fe491a8fee83db030c20081b305f20a2c0de41df8f5a17cc89341dda04e07d480f41c3801e024a0b2c31304620a320a4c2551fcd03b682c80ed1cb9006601592e7006a0a0c0a48aef005647240b2828315ee05541f985b50fca0f741db82fd003211042ae816d083e1154556414980564b9c01a814902ae00ac8e4816502aa2b142da83dd05fa0ae456541498056)))) (q (q (ReplayFast.packedGroup 6 0x54149868fe480cb01c491c891c80971aa4050402180021a4430184e1053e008201cc001006a16642a6800f018a04bc30180390a12131c00080350a9a003c062812b01a20194290803e8073000401c84b90fda16248b8924d0c6618d443a804a80cb030400040618fca000202fc05f00c239441488e5a80c34c34159908480bf415c71e8275209d016698e95051ca1014e0e68368809f1724000404180820002022c5f10b060942020c5c9005d00ce2da80008063044c07d402ba4a60002014c16d0cf5009e5218000804b3cc479d92351e85007606f826e803305a412a8018800b16fc000c07b00560094000803107ea001420f83e301864aa401394e6800b01ec053800100620014012801d031a00ac4a0936106050016002807b014e00cc0d4802904fe0db2019c033005300a4018403380620014012801d00f600ac4a0936100660fbc02088cf067e1fcc1854041803a0d143f983268067001400082af04fe0a02018c01d039e00c401290a9000a023c00082d48063009400e818d080201ec01580c3037a449c2f19361000a01cc0d98045012d009e0db81e8800b0004012801d031a01ec0158005087e014c9b081cf019d005e347801380b2447a002c02500f600ac007898b003a0634029818507b60004012801700f600ac0078115000a095c21383bd1e4a3c443878f230296091a002c01d00a60014160807b0002009400e818d01ae00aa002c01d031a000408a818507b601ec015800f01aa1e447884001803a063403d802b001e009c0028013080a00cc00083c30062014c1ed8f10800300cc000869300da161a019c005004e02da000c07b005600940618001034d00c6002801d031a01cc029818480271e441d68005004e10140198072800b0edc03d802b001e029c018810507ae013c0098001004e009400e818d01264e5c02081091cde117c0d391270bbe177402c85ad0ba201fc00280f080b3003c0328292809f0edc012807b0056003c082804107f60f5c857801d031a024c027812700ce21c2027c00100c2069a020c07b0056030c012403180f600ac0078030802700a4009403380a6009c00e818d13320352018c421016100a603d815c800301ec015800125520004009c02507f600740c681ea8003009412c83fb00f600ac00780b50eca0a5c00d8013004e00740c680a71cde000420280b71c0209e40c0805307b61b9c78d400180f600ac007802507f60edc21e83b7003a0634009801b004a0fec03d802b0016017c000825906a60604013800f016a029c14b891d043a1d94737802901a2005c21080051c1a046c049825f021e065c78d4029804a01ec015800f014e02ec05140278082013c012c0590062009403d80a70056009c044808d07c64aa44cd834106da104c1df81a905e2265a013c07b0056009c0078031083e16543c8899a804f009402c802700520aec02c85ff004a1324296825b259e240444784eb24ba00cc46f87971206217c47c820f059a0bc418388cd22161b7c36d805305ce4bf42af892d0579009e012820f00f600ac0078611004e0a34170813680b3009403d80a700560f149548409020500a603d80a70da6009400b802b001e040c15d87e70396096c2ff900f00524252018c059004a007401881d10292014c173816d00f100c602c807b0056003c954803100d211240b1406983ae01ec053897706e500c603d802b001e0fdc90f80a725521b4c1e2805905be403c3ed8031068a0adc0dc403180f600ac00780a725520f14369805905be403c3ed83f7243e00c41a080ab067d00c603d802b001e029c95483c50da6016416f900f0fb60fdc90f801d031a0b140b58f19238601a44848031040d01a616f824f003a063403d80a703c2029413988cb07da0a2202cc025003a01ec015800f041e0dec95483f70452487c131816b1ea900960e7801d80f600ac00780a7004a007416e805900d20e4417a803f0f761292034c01d00d200d202cc01d006a0164034c07b044e00aa02cc07b014e0074133802505ba0e4417a86bb007e1eec03d802b001e029c3f390eb21e6403a00ec02500f600ac007806910a6481406290a900b20074093801700f600ac007813503fe1614927401d80f600ac2cc81512152031430880a706fa00740c480e711e1016603d802b00d216640a8800f018a0d3c854920510a600940d8813500f600ac00781ff002e049c02c896d076631f4927401d8b320544902807d0236007202cc13500f600ac00781ff002e029c093896d01f2014c152805902f607bc1c386e71fed01a603d802b001e005c03480a701021b4c2548204810301ec01584a9017101a603d802b001e029c0348571268a100406185630cca47b431e80ae80d3009400b807b0056003c05383c50da604d42839002804b01ec01592a9006a0eec1fb807b00562ea495480a704da0f1400786ab004900a6382887e804b005c03d802b001e029c012821b043218cc16c8009040608ea012c01700f600ac00781011c1a021c18e93271f960754801401780f600ac0078017004a10741d88594804b005c012807b0056200c8be4017810200a4034818b0f260094345807b0056003c053877b0f1a3f8c09a84010186020c1138129002e1f2a041c06900f600ac04080290316003c3c98fe3026a06cc2148a610802095c6cc80a702b60094039838105a2) (ReplayFast.packedGroup 6 0x18c1878291204500f6005803d08d5018e80c931d2029017681480b3032e468c7a1405181aa38aa026c19b03423b62003c78d009a001c0288e451c9a4c7472a405180a209d413d906e80a34204a829066809b001c03c807b001600cc10582ee8027010403c809b100a011c2c484fd09e2094c06c8637002604f404685668027011c09e86f8800f019c0038013009a395403d832b0066438a026d4f5261a01e400584590aa6305403581428027019c00382490495001e009805d239a01f40318fcb03ca01441168075034605cc80188090cde537c04b8ef31cea11ec84588fd21c6483c3398f4d1d6602b4003836702660254026406380c601f6009905300cf00cc34440638cc21a248928009012e11aa009c01300bb38ec019807c802709d4031805d00ce11a400980690b123bc40c894f51e89019e02e82750b56019c00980c880cf20140c7405d84ea019c009807d012e2024120805c80fb0014034d12108f618cc0704067806a023c08e401380f2026c278801301b21684032d12108f600549ff406384ea412c03d905e80b312e43f4405780ae4c741488ee080af3bac1878ee480ab048c6f1404b801e3e52024c0591c8e09d4835402d8066002c00780db0016015a00bc00b21d6003c00b86610059005e00790eb002d00eea82931d1bc5008e83b82751c91006e007813a802f012c02a80668027022406f400b800a020c00580010026020404180690015004e03d80170026003c0418081003611940d790131ff2046c28e8ea2802f004c00780830102006c232800b0092005c38080eb20c2046c3c98093004640f200bc0130106020400d8465002e083483e811b0889005e009800f0106020400d84650016012483c905b25f6397c08d87930126008c81b401380160124007847f021a049a005c00f0076004c005807b002e012a005c0130076020c040801b08ca003c03d807d0096002c0768e5520a64bec837400b823601ec04d8079010200ec75a806316be002c032807e80c701ec08d8eb500c601fe0e38f4e80fb01ec01d800f2011019604191c480c706ac2d180d68027020403280130106020400d8465014601fc01d807d212d00ee041808100361194007803b00fe0194051801303e61c1403140a3810239bc91c91e48077020c05180a5007601ec00b8076814b020c007870b00f6005c0f940a3801e028c03d80548147003c03d8067a1361c14807404b80aa425200dc00f003643ac03d804b00aa18cc0418067212e425427d801300fb01dc83b811b0a3a3ad2033c00f003643ac03d804b00aa18cc04180670e0a403c27d801303e5019e007801b21d601ec02580550c66020c84d84fb0026018e830923520fd015602a86fd0e16404a02ad0970e024022025c07b00360124007869b0cba197c49280cb00aa012c02480a480ab01ec00780550f26024a02ac65d00f6020c0078049124a198c33080811f4e417c73c900f04d20bec5d88bb28097020429381f9029e0bec07f401b803601f402480870f9e0f3c053401b8f3e18d431b8081019e1dfc036835f0096015400d84d480ab18dc3cf80490066030c050404b80da00e401980490102003c0938451116e030a00bc0490106005a009c0490106004a005c09b00f2002c26a80d88093026c03c808300aa018c31e8049006611ea024c05500c618f431a800f0242038c041806700920154041812101c601ec03186350c7a019c076804a80ef01dc83b9047261a3922025c00f0242020402a804b00f6038c080406781061a8202ac0d900aa0484041806d0f2600e448b80f480ab00cc03d806d007203cc06c806701ce1ec408180f90102028c02a4103801e024c0c28379221d039e2f680e681f3048403d80f301c603e4080c0830419019e07c807b00da00e407980e30242020c106800f01060484071806701db1c2c0764067837e019c0ca8f1681f30364041847b224218fc00a80050acd01de03b92352a0a38fa07ac005006617b40618f9d08a103ce0518083010201fc06c86d318a2162c939813d22b200cc2b340e78b02234a071c0810106087c74886350112018c06fc09b0afe036602085f080ef397497d905880df3ce41878f4a80af0b1c83681ef00ad00b603b806f005a01dc08840d7827e45ba06ac19d1bc502ce777819d2051006e00d80b3017903460688eee81a737c46f682911be501fe069807f00da024203fc0d3003201fc48e807b00da00143c8878d006a3d8407d811f296e06840cb8df081a701fc05186d281a33ba491a8ee280ab01544da81cf03f102b67e58eb3055a4242026c2b510560842011c069001e10b4011804d06ba0bc41678bb31ebe0a52000c0ad0001033e06c80008197347c000405780ae0002001c0030001031e14c8000818b0a8400040bd817a0002061c2c3000103068838000817f15bc00040bb82ae000205cc147000102de2278000816b0a0c00040b190ea0002057c80f000102ae8e480008153532c00040a7a1260002052d09d0001028e9158000814342cc000409f8c46000204dc6210001025e2d78000811f1704000408d8b6e0002044c6010001021e30b80008107153c00040818a9a000203fc7df000101f63ec800080f718a400040798c4a0002039c607000101c6301800080db17340004023801e0bc41728bb5180a0424011406980ca45fa033c69b037e)) (q (ReplayFast.packedGroup 5 0x9c010804f0066000c470806d006a008c0088029001e3832013c04f29ea000a010c0330042013c3448002804b01bc00140218006001c0278033000a0044035809b00f201041bf4011800600cc1384003809e001c0088027000600843c68050800701b401a8023006605b4001867a8043013c003802700c600440368035032e006e16380248023009c036804f006600440a28011006640e40038023009e008400d8062804301b401a80070046013c0ce805700371e34027802c8023013c0188007809e0014003809900260282003c04f000a01cc058803d27ae11ac926801b000a013c01e846b0c6e493437b93d700e602c405b802f0076008c019806d0cf6010c3bb809f008e0054008808b000e012401091b1014e0aa48759143004600cc33d804f00da001402d80fd005603c437f805c805700fc3a88a74804300ec0278005007a4f5c02486f700da00cc01780b708d618dc0238011215203dc03984f5009a01140158021055200fc3a889cd0d762c22023c03d00e61be42b3850080870014027803d08d618d4319924d27ae01cc05886f103ed00f60218047014100ee0198005009e01a2011c04f00660014029806900ea01840e1803d0076008c027806700d501d6029806f8066013c344406780a601840e1803d0076008c0368033010a013c0028067037603343c3811f0326066403789b11bbe0a446f2406f8eba4482033c061038601b4019808500ab05b413e405380c2070c01e8023009e007c03081c3007a00ec036808500a61fb41684053809e001403081c3007a00ec011806d0066021401080470c5a11ac3ca80bb016a10ca028c06f1e8100f6036804f0121008e011803b80da0312013c00b004d008e030949f016a013c005806d010a0244077805301e100860108023136206440cf827b1e41008e01080671362064c6f9931d1bdd005e01980168043015401d8eeb04f63bba00bc07f01ba00dc40c801700331e440114017800a01fc01b8075002e010c04e4017806e206400b803d000a01f403f806d00ea202400c90ed21d600842e9404d808613d4235863701d1006601a8019009a014203fc005006e00f403e8017016e02ac05090a910fa0c44102407d901204e41fe81e68077015401d82751dd101d6057803c809301248428e5b04f641d201ec03300da061200bc037103200140b0804308d618dc7ce8e91007a00bc2808087013e21f400b403d8b5652b4319803c806f01d40d5800506ae0e3c01b80bc80af015c0684075a9ea03ea035c0d301ca4c3413a8f30804701d4011806b04f6397203ad08720da5414729406ba63a008a033ce2b1c524c747164063838a) (q (ReplayFast.packedGroup 4 0xc000879301f6013ca7a40078006013c00087930031000e001804f00664484002806d0012005403c809b00820dfc03280d909e61be2001c00b009e01b40488003000e013c00280990141001e00087910f26013c03b400380021e443c9804f002601da000c00500da00cc027800300220034000800b00f6001c0488076801b026c038912108f60054004863f0df2159c27980d88003013c48b8001000601b4019801700e200140d691b080030044001806d0066013c011877b0d12005c03d8071000e001400080a7017a1be449782a9003a0772000c01100da013c005800d002a022c0008033009e0044344807b000e08040d081dc8003013c008800d00da002c00a808b000200cc344807b000e006a00bc0010066013c00180110d12010403d800b000e01b400284f3002e3e742b380c3002a4f1c228801b807e1b8c0754017813601c406c4001809e0002008c017009e01b404880110f1a013c011802c802f00cc02780110d121e34003801e8023001c027801701f653d40358011009e00cc003801700da006c011806b01f6238408f920f00be0e341b2915f03a62cfa00dc04f000e005c0368037007200440354017806609c40278021000e005c00d40218042013c036803901210086003804f006609c40cb80628023065c08f4003804a) (ReplayFast.packedGroup 3 0x4004804f0066001403480068003002400180010f26013c002804b03f645c402c8071016204ea004c04f00da0024048800b0002013c3c8802c80170024000804f00da00141db83570856059c0554009800600043c9804f006603ec00580db000600043c980fb0f2202e43c5803300da002401a80bf018e076c05482d8801300043c9878b0006013c004806b006600340dd8054801b00043c98003009e0024006806a8017013c00080030f2603ec004806b0016003c027803300021e440368005224200341db875d046500360198028801700043c98003009e00cc07d88e10f2202e40368035017e030499284308013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34628 : (runProg 6 (evenMask 217) (s34628,get4 s34628 0) p34628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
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
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h39 h56 h64 h78 h79 h80 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s34628 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,(R Z7666 u64 64),(R u1 Z5 1)⟩,⟨(R Z931 u84 84),Z4516,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5532,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2356 109),Z6795,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z176,Z3647,Z7803,Z176⟩,⟨Z1132,Z4746,Z1132,Z1132⟩,⟨Z1815,Z5675,Z1815,Z1815⟩,⟨(R u49 Z2589 49),Z7060,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3877,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1229,Z4897,Z1229,Z1229⟩,⟨Z1968,Z6008,Z1968,Z1968⟩,⟨(R u56 Z2844 56),Z7311,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z559 u79 79),Z4101,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1400,Z5418,Z1400,Z1400⟩,⟨(R u108 Z2165 108),Z6472,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 Z3089 124),Z7517,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,Z7697,(R u65 Z31 65)⟩,⟨Z988,Z4548,Z988,Z988⟩,⟨(R u93 Z1583 93),Z5558,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u108 Z2466 108),Z6824,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3707,(R Z7848 u64 64),(R u65 Z233 65)⟩,⟨Z1152,Z4816,Z1152,Z1152⟩,⟨(R u108 Z1846 108),Z5720,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7114,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z392,Z3996,Z392,Z392⟩,⟨(R u93 Z1292 93),Z4969,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6120,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u113 Z2921 113),Z7344,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z582 16),Z4327,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u20 Z1424 20),Z5438,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u108 Z2217 108),Z6548,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7556 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3539,Z7735,(R u65 Z67 65)⟩,⟨(R u20 Z1005 20),Z4619,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1655 u80 80),Z5599,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),Z6848,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z286,Z3756,Z286,Z286⟩,⟨Z1181,Z4839,Z1181,Z1181⟩,⟨Z1863,Z5769,Z1863,Z1863⟩,⟨Z2754,Z7180,Z2754,Z2754⟩⟩,⟨⟨(R Z455 u77 77),Z4027,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1333,Z4992,Z1333,Z1333⟩,⟨(R u56 Z2044 56),Z6212,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2985 124),(R Z7369 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4402,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1469 29),Z5468,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2281 108),Z6656,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7592,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3594,(R Z7765 u64 64),(R u65 Z116 65)⟩,⟨(R u93 Z1088 93),Z4704,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1735,Z5638,Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z6875,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3830,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u20 Z1206 20),Z4863,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1940,Z5845,Z1940,Z1940⟩,⟨(R u56 Z2794 56),Z7248,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u78 Z502 78),Z4074,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1360,Z5016,Z1360,Z1360⟩,⟨(R u45 Z2096 45),Z6388,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z3032 124),Z7495,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),Z4462,(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R u93 Z1497 93),Z5502,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z6755,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3303 124),Z7639,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R Z7677 u64 64),(R u65 Z19 65)⟩,⟨Z936,Z4526,Z936,Z936⟩,⟨(R u29 Z1554 29),Z5537,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),Z6802,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3671,Z7808,(R Z188 u84 84)⟩,⟨Z1137,Z4800,Z1137,Z1137⟩,⟨Z1821,Z5693,Z1821,Z1821⟩,⟨(R u113 Z2604 113),Z7084,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3881,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R (R Z1249 u84 84) u120 120),Z4954,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1972,Z6024,Z1972,Z1972⟩,⟨(R u56 Z2852 56),Z7320,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z563 u79 79),Z4113,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1408,Z5422,Z1408,Z1408⟩,⟨(R u108 Z2177 108),(R Z6492 u64 64),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3093 124),Z7523,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3470,Z7706,(R u1 Z36 1)⟩,⟨(R u20 Z993 20),Z4570,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1604 u79 79),Z5572,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u108 Z2478 108),Z6830,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z263,Z3716,Z263,Z263⟩,⟨Z1160,Z4821,Z1160,Z1160⟩,⟨Z1850,Z5733,Z1850,Z1850⟩,⟨(R u113 Z2713 113),Z7137,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4003,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1309,Z4974,Z1309,Z1309⟩,⟨(R u39 Z2031 39),Z6132,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2934 113),Z7349,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z599,Z4336,Z599,Z599⟩,⟨Z1440,Z5444,Z1440,Z1440⟩,⟨(R u108 Z2223 108),Z6572,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3180 u64 64),(R Z7563 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3563,Z7742,(R u65 Z71 65)⟩,⟨(R u20 Z1009 20),Z4654,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5606,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6855 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3761,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1193,Z4844,Z1193,Z1193⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5788,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2778,Z7206,Z2778,Z2778⟩⟩,⟨⟨(R Z481 u14 14),Z4032,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1344,Z5000,Z1344,Z1344⟩,⟨(R u56 Z2050 56),Z6248,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2997,Z7375,Z2997,Z2997⟩⟩,⟨⟨(R u16 (R u15 Z730 15) 16),Z4422,(R u16 (R u15 Z730 15) 16),(R u16 (R u15 Z730 15) 16)⟩,⟨(R u29 Z1477 29),Z5475,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z6672 u64 64),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3258,(R Z7611 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,Z7772,(R u65 Z126 65)⟩,⟨Z1107,Z4708,Z1107,Z1107⟩,⟨Z1761,Z5653,Z1761,Z1761⟩,⟨(R u113 Z2555 113),Z6887,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3848,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u56 Z1210 56),Z4870,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1947,Z5856,Z1947,Z1947⟩,⟨(R u39 Z2801 39),Z7257,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z512,Z4080,Z512,Z512⟩,⟨Z1381,Z5023,Z1381,Z1381⟩,⟨Z2136,Z6412,Z2136,Z2136⟩,⟨Z3041,Z7502,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4478,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1502 29),Z5512,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),(R Z6763 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3317,Z7646,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,Z7682,(R u65 Z23 65)⟩,⟨Z962,Z4531,Z962,Z962⟩,⟨(R u29 Z1564 29),Z5544,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6812,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3677,Z7833,(R Z192 u84 84)⟩,⟨Z1142,Z4806,Z1142,Z1142⟩,⟨Z1828,Z5708,Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z7089,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z376,Z3885,Z376,Z376⟩,⟨(R (R Z1253 u84 84) u120 120),Z4959,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1976,Z6056,Z1976,Z1976⟩,⟨(R (R u56 Z2862 56) u64 64),Z7332,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z567,Z4118,Z567,Z567⟩,⟨Z1412,Z5429,Z1412,Z1412⟩,⟨Z2189,Z6512,Z2189,Z2189⟩,⟨(R u124 (R u108 Z3097 108) 124),(R Z7538 u64 64),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3527,Z7718,(R u1 Z41 1)⟩,⟨(R u20 Z997 20),Z4595,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1637,Z5580,Z1637,Z1637⟩,⟨(R u49 Z2505 49),Z6835,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3722,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1170,Z4828,Z1170,Z1170⟩,⟨(R u108 Z1855 108),Z5741,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2731,(R Z7151 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z406,Z4011,Z406,Z406⟩,⟨Z1321,Z4980,Z1321,Z1321⟩,⟨(R u39 Z2035 39),Z6148,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2963,Z7354,Z2963,Z2963⟩⟩,⟨⟨(R u108 Z606 108),Z4352,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u124 Z1446 124),Z5454,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6596,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3205,Z7573,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R Z7747 u64 64),(R u1 Z91 1)⟩,⟨(R u29 Z1051 29),Z4670,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5612,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z6861,Z2522,Z2522⟩⟩,⟨⟨Z300,Z3767,Z300,Z300⟩,⟨Z1198,Z4850,Z1198,Z1198⟩,⟨(R u109 Z1906 109),Z5801,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2783 u120 120),Z7232,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u78 Z486 78),Z4045,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1350,Z5005,Z1350,Z1350⟩,⟨(R (R Z2077 u103 103) u120 120),Z6280,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3018,Z7390,Z3018,Z3018⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4432,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 Z1485 93),Z5488,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2290 108),(R Z6688 u64 64),(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3263,Z7624,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,Z7783,(R u65 Z130 65)⟩,⟨Z1118,Z4737,Z1118,Z1118⟩,⟨(R u39 Z1770 39),Z5658,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2574,Z6987,Z2574,Z2574⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3857,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u56 (R u20 Z1214 20) 56),Z4883,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z1951,Z5968,Z1951,Z1951⟩,⟨(R (R Z2834 u103 103) u120 120),Z7267,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z531 15),Z4086,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1386,Z5037,Z1386,Z1386⟩,⟨Z2156,Z6432,Z2156,Z2156⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7507,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z883,Z4494,Z883,Z883⟩,⟨(R u29 Z1509 29),Z5520,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6771,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3323,Z7652,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,Z7691,(R u65 Z27 65)⟩,⟨(R Z983 u84 84),Z4535,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1568 29),Z5552,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2420 109),Z6819,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3683,Z7844,(R u65 Z221 65)⟩,⟨Z1146,Z4812,Z1146,Z1146⟩,⟨Z1837,Z5715,Z1837,Z1837⟩,⟨Z2626,(R Z7094 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z385,Z3976,Z385,Z385⟩,⟨(R u29 Z1267 29),Z4965,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z1987 39),Z6088,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7338,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z573,Z4322,Z573,Z573⟩,⟨Z1416,Z5433,Z1416,Z1416⟩,⟨Z2209,(R Z6532 u64 64),Z2209,Z2209⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7543,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3533,Z7725,(R u65 Z63 65)⟩,⟨(R u20 Z1001 20),Z4604,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1647,Z5592,Z1647,Z1647⟩,⟨(R u113 Z2509 113),Z6842,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3737,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1175,Z4833,Z1175,Z1175⟩,⟨(R u108 Z1859 108),Z5752,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 Z2748 56),Z7165,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4016,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1328,Z4986,Z1328,Z1328⟩,⟨(R u39 Z2039 39),Z6164,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z2976 124),(R Z7361 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u78 Z714 78),Z4367,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u124 Z1455 124),Z5459,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6616,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3209,Z7582,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3578,(R Z7758 u64 64),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),Z4687,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1712,Z5623,Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z6871,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3823,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u20 Z1202 20),Z4857,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1930,Z5809,Z1930,Z1930⟩,⟨Z2787,Z7240,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z496 78),Z4062,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1356,Z5011,Z1356,Z1356⟩,⟨(R Z2082 u120 120),Z6360,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z3026 124),Z7489,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z794 16),Z4446,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1490 93),Z5494,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2309 45),Z6742,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3296 124),Z7634,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3639,Z7787,(R u20 Z161 20)⟩,⟨Z1125,Z4741,Z1125,Z1125⟩,⟨Z1811,Z5666,Z1811,Z1811⟩,⟨(R u49 Z2579 49),(R Z7030 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z356,Z3873,Z356,Z356⟩,⟨(R u20 Z1218 20),Z4889,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1961,Z5988,Z1961,Z1961⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7286 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z546,Z4095,Z546,Z546⟩,⟨Z1392,Z5046,Z1392,Z1392⟩,⟨(R Z2160 u44 44),Z6452,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u124 Z3085 124),(R Z7511 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z926,Z4507,Z926,Z926⟩,⟨(R u93 Z1530 93),Z5526,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),Z6777,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3331,(R Z7659 u64 64),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3351,Z7673,(R u1 Z14 1)⟩,⟨(R Z932 u84 84),Z4518,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1535 93),Z5533,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2357 109),Z6798,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z178,Z3651,Z7804,Z178⟩,⟨Z1133,Z4749,Z1133,Z1133⟩,⟨(R Z1817 u103 103),Z5678,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2590 49),Z7064,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3878,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1230,Z4903,Z1230,Z1230⟩,⟨Z1969,Z6012,Z1969,Z1969⟩,⟨(R u56 Z2846 56),Z7312,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z560 u79 79),Z4102,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1401,Z5419,Z1401,Z1401⟩,⟨(R u108 Z2166 108),Z6476,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z7518,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3464,Z7699,(R u65 Z32 65)⟩,⟨(R u20 Z990 20),Z4550,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1590 93),Z5567,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u108 Z2467 108),Z6825,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R Z244 u77 77),Z3708,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1154,Z4817,Z1154,Z1154⟩,⟨Z1847,Z5723,Z1847,Z1847⟩,⟨(R u49 Z2682 49),(R Z7117 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z395,Z3998,Z395,Z395⟩,⟨(R u93 Z1293 93),Z4970,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6124,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u113 Z2927 113),Z7345,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z593,Z4328,Z593,Z593⟩,⟨Z1425,Z5441,Z1425,Z1425⟩,⟨(R u108 Z2219 108),Z6552,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7558,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3540,Z7736,(R u65 Z68 65)⟩,⟨(R u20 Z1006 20),Z4620,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1656 u80 80),Z5601,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2514 113),Z6850,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3758,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1182,Z4840,Z1182,Z1182⟩,⟨(R u108 Z1864 108),Z5773,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2768,Z7183,Z2768,Z2768⟩⟩,⟨⟨Z459,Z4028,Z459,Z459⟩,⟨Z1335,Z4993,Z1335,Z1335⟩,⟨Z2045,Z6216,Z2045,Z2045⟩,⟨(R u124 Z2987 124),Z7371,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4404,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1470 29),Z5471,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6660,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R Z3237 u47 47),Z7600,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,Z7766,(R u65 Z117 65)⟩,⟨Z1091,Z4705,Z1091,Z1091⟩,⟨Z1736,Z5641,Z1736,Z1736⟩,⟨(R u113 Z2552 113),Z6876,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z329,Z3831,Z329,Z329⟩,⟨(R u20 Z1207 20),Z4866,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1943,Z5846,Z1943,Z1943⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7249,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u78 Z503 78),Z4075,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1369,Z5019,Z1369,Z1369⟩,⟨(R u109 Z2121 109),(R Z6400 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3034 124),Z7496,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4466,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5508,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2316 109),Z6756,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3306,(R Z7642 u64 64),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,Z7678,(R u65 Z20 65)⟩,⟨(R u20 Z941 20),Z4527,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1555 29),Z5540,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2361 109),(R Z6805 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z189,Z3672,Z7810,Z189⟩,⟨Z1138,Z4802,Z1138,Z1138⟩,⟨Z1822,Z5700,Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z7085,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z369,Z3882,Z369,Z369⟩,⟨(R (R Z1250 u84 84) u120 120),Z4955,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1973,(R Z6028 u64 64),Z1973,Z1973⟩,⟨(R u56 Z2853 56),Z7321,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z564 u79 79),Z4114,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1409,Z5424,Z1409,Z1409⟩,⟨(R u108 Z2178 108),Z6496,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7531,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,Z7707,(R u1 Z37 1)⟩,⟨(R u20 Z994 20),Z4572,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1606,Z5575,Z1606,Z1606⟩,⟨(R Z2485 u80 80),Z6831,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z266,Z3718,Z266,Z266⟩,⟨Z1164,Z4824,Z1164,Z1164⟩,⟨Z1851,Z5736,Z1851,Z1851⟩,⟨(R u113 Z2714 113),Z7140,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4006,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1310,Z4977,Z1310,Z1310⟩,⟨(R u39 Z2032 39),Z6136,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2942,Z7351,Z2942,Z2942⟩⟩,⟨⟨(R u108 Z600 108),Z4349,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1442,Z5447,Z1442,Z1442⟩,⟨(R u108 Z2224 108),Z6580,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3181 u64 64),Z7567,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3564,Z7743,Z88⟩,⟨(R u20 Z1011 20),Z4655,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5607,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),Z6857,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3762,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1195,Z4847,Z1195,Z1195⟩,⟨(R u45 Z1879 45),Z5796,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2780,Z7207,Z2780,Z2780⟩⟩,⟨⟨(R Z482 u14 14),Z4042,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1347,Z5001,Z1347,Z1347⟩,⟨Z2069,Z6256,Z2069,Z2069⟩,⟨Z2999,(R Z7376 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4426,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u29 Z1481 29),Z5476,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u108 Z2286 108),Z6676,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3259,Z7618,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,Z7774,(R u65 Z127 65)⟩,⟨Z1114,Z4730,Z1114,Z1114⟩,⟨Z1762,Z5654,Z1762,Z1762⟩,⟨(R u113 Z2556 113),Z6921,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3849,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u56 Z1211 56),Z4871,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1948,Z5862,Z1948,Z1948⟩,⟨(R u39 Z2807 39),Z7259,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u15 Z518 15),Z4082,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1382,Z5024,Z1382,Z1382⟩,⟨Z2144,Z6416,Z2144,Z2144⟩,⟨Z3042,Z7503,Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4479,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1504 29),Z5515,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z6768,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,Z7647,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3403,(R Z7684 u64 64),(R u65 Z24 65)⟩,⟨Z979,Z4532,Z979,Z979⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5546,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6813,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3679,Z7835,(R Z193 u84 84)⟩,⟨Z1143,Z4807,Z1143,Z1143⟩,⟨Z1830,Z5710,Z1830,Z1830⟩,⟨(R u113 Z2615 113),Z7091,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z380,Z3886,Z380,Z380⟩,⟨Z1254,Z4960,Z1254,Z1254⟩,⟨(R u39 Z1978 39),Z6068,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u56 Z2863 56),Z7334,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z568,Z4119,Z568,Z568⟩,⟨Z1413,Z5430,Z1413,Z1413⟩,⟨Z2203,Z6516,Z2203,Z2203⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7540,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3528,Z7719,(R u1 Z42 1)⟩,⟨(R u20 Z998 20),Z4599,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1639,Z5586,Z1639,Z1639⟩,⟨(R u113 Z2506 113),Z6836,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3724,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1171,Z4829,Z1171,Z1171⟩,⟨Z1856,Z5742,Z1856,Z1856⟩,⟨Z2734,Z7158,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),Z4012,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,Z4981,Z1322,Z1322⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6152,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2965,Z7356,Z2965,Z2965⟩⟩,⟨⟨(R u108 Z607 108),Z4362,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u124 Z1449 124),Z5455,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2273 108),(R Z6600 u64 64),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3206,Z7575,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3574,Z7754,(R u1 Z92 1)⟩,⟨(R u29 Z1056 29),Z4671,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5616,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6862 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3773,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1199,Z4852,Z1199,Z1199⟩,⟨(R u109 Z1917 109),Z5802,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2784 u120 120),Z7233,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z488,Z4046,Z488,Z488⟩,⟨Z1353,Z5006,Z1353,Z1353⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6292 u64 64),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3019,(R Z7391 u64 64),Z3019,Z3019⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4435,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u93 Z1486 93),Z5489,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),(R Z6700 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3291 124),Z7625,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z7784,Z141⟩,⟨Z1119,Z4738,Z1119,Z1119⟩,⟨(R u39 Z1782 39),Z5661,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2575,Z7010,Z2575,Z2575⟩⟩,⟨⟨Z353,Z3861,Z353,Z353⟩,⟨Z1215,Z4884,Z1215,Z1215⟩,⟨Z1954,Z5976,Z1954,Z1954⟩,⟨(R Z2835 u120 120),Z7278,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z536,Z4087,Z536,Z536⟩,⟨Z1388,Z5041,Z1388,Z1388⟩,⟨(R Z2157 u44 44),Z6436,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3082 124),Z7508,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u20 Z894 20),Z4495,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1527 93),Z5521,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,Z6773,Z2329,Z2329⟩,⟨Z3325,Z7654,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3430,Z7692,(R u65 Z28 65)⟩,⟨(R Z984 u84 84),Z4536,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5553,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6820,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩⟩,⟨⟨(R u65 Z226 65),Z3684,(R Z7845 u64 64),(R u65 Z226 65)⟩,⟨Z1147,Z4813,Z1147,Z1147⟩,⟨(R Z1840 u44 44),Z5716,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2628,Z7099,Z2628,Z2628⟩⟩,⟨⟨Z386,Z3990,Z386,Z386⟩,⟨(R u93 Z1281 93),Z4966,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1990 39),(R Z6100 u64 64),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u49 Z2895 49),Z7339,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z576 16),Z4323,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u20 Z1418 20),Z5434,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6535,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7544,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3534,(R Z7726 u64 64),(R u65 Z64 65)⟩,⟨(R u20 Z1002 20),Z4614,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1650,Z5593,Z1650,Z1650⟩,⟨(R u113 Z2510 113),Z6843,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z283,Z3738,Z283,Z283⟩,⟨Z1177,Z4836,Z1177,Z1177⟩,⟨Z1860,Z5756,Z1860,Z1860⟩,⟨(R u56 Z2749 56),(R Z7166 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4022,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1329,Z4989,Z1329,Z1329⟩,⟨(R u56 (R u39 Z2040 39) 56),(R Z6168 u64 64),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨Z2979,Z7362,Z2979,Z2979⟩⟩,⟨⟨(R u78 Z715 78),Z4370,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u124 Z1458 124),Z5462,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u108 Z2277 108),Z6620,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3211,Z7583,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,Z7759,(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),Z4691,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1723,Z5624,Z1723,Z1723⟩,⟨(R u49 Z2530 49),Z6872,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3826,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1203,Z4858,Z1203,Z1203⟩,⟨Z1934,Z5810,Z1934,Z1934⟩,⟨(R u56 (R u39 Z2790 39) 56),Z7242,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u78 Z497 78),Z4064,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1357,Z5012,Z1357,Z1357⟩,⟨Z2083,Z6368,Z2083,Z2083⟩,⟨(R u124 Z3029 124),Z7490,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z795 16),Z4450,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1492 93),Z5497,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6748,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨(R u124 Z3297 124),Z7635,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨Z163,Z3641,Z7789,Z163⟩,⟨Z1127,Z4742,Z1127,Z1127⟩,⟨(R Z1812 u103 103),Z5667,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2586 49),Z7039,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z357,Z3874,Z357,Z357⟩,⟨(R u56 (R u20 Z1219 20) 56),Z4892,(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨Z1962,Z5992,Z1962,Z1962⟩,⟨(R Z2839 u103 103),Z7308,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z548,Z4096,Z548,Z548⟩,⟨Z1393,Z5049,Z1393,Z1393⟩,⟨Z2161,Z6456,Z2161,Z2161⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7513,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z927,Z4510,Z927,Z927⟩,⟨(R u93 Z1531 93),Z5527,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),(R Z6778 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3333,Z7661,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3352,Z7674,(R u1 Z16 1)⟩,⟨(R Z933 u84 84),Z4519,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5535,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2358 109),Z6800,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z180,Z3653,Z7806,Z180⟩,⟨Z1134,Z4750,Z1134,Z1134⟩,⟨Z1818,Z5679,Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z7082,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z365,Z3879,Z365,Z365⟩,⟨Z1235,Z4952,Z1235,Z1235⟩,⟨Z1970,Z6016,Z1970,Z1970⟩,⟨(R u56 Z2847 56),Z7316,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z561 u79 79),Z4103,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1403,Z5420,Z1403,Z1403⟩,⟨(R u108 Z2175 108),Z6480,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3091 124),(R Z7521 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,Z7702,(R u65 Z34 65)⟩,⟨(R u20 Z991 20),Z4551,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1592 93),Z5570,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u108 Z2472 108),(R Z6828 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z247,Z3710,Z247,Z247⟩,⟨Z1155,Z4819,Z1155,Z1155⟩,⟨Z1848,Z5724,Z1848,Z1848⟩,⟨Z2705,(R Z7127 u64 64),Z2705,Z2705⟩⟩,⟨⟨Z398,Z3999,Z398,Z398⟩,⟨Z1304,Z4972,Z1304,Z1304⟩,⟨(R (R u39 Z2002 39) u47 47),Z6128,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u113 Z2928 113),Z7347,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z594,Z4334,Z594,Z594⟩,⟨(R u20 Z1427 20),Z5442,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u108 Z2220 108),Z6556,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3158,Z7559,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3542,Z7738,(R u65 Z69 65)⟩,⟨(R u20 Z1007 20),Z4650,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1657 u80 80),Z5602,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2515 113),Z6851,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u78 Z288 78),Z3759,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1184,Z4842,Z1184,Z1184⟩,⟨Z1867,Z5781,Z1867,Z1867⟩,⟨Z2769,(R Z7187 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z475,Z4030,Z475,Z475⟩,⟨Z1341,Z4996,Z1341,Z1341⟩,⟨(R u56 Z2046 56),Z6220,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z2988 124),Z7372,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4414,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1473 29),Z5472,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2283 108),Z6664,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3246,Z7606,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,Z7770,(R u65 Z118 65)⟩,⟨Z1095,Z4706,Z1095,Z1095⟩,⟨Z1759,Z5645,Z1759,Z1759⟩,⟨(R u113 Z2553 113),(R Z6877 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z332,Z3842,Z332,Z332⟩,⟨(R u56 (R u20 Z1208 20) 56),Z4867,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨Z1945,Z5852,Z1945,Z1945⟩,⟨(R u56 Z2796 56),Z7251,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u78 Z504 78),Z4078,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1370,Z5020,Z1370,Z1370⟩,⟨(R u109 Z2122 109),Z6404,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3035 124),(R Z7500 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4467,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1500,Z5510,Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z6758,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3309 124),Z7643,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,Z7680,(R u65 Z21 65)⟩,⟨(R u20 Z942 20),Z4528,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5541,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6806,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3674,(R Z7811 u64 64),(R Z190 u84 84)⟩,⟨Z1139,Z4803,Z1139,Z1139⟩,⟨Z1824,Z5701,Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z7086,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3883,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1251 u120 120),Z4956,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1974,Z6036,Z1974,Z1974⟩,⟨(R u56 Z2856 56),Z7327,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z565,Z4115,Z565,Z565⟩,⟨Z1410,Z5425,Z1410,Z1410⟩,⟨Z2182,Z6500,Z2182,Z2182⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7533,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,Z7708,(R u1 Z39 1)⟩,⟨(R u20 Z995 20),Z4583,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u16 Z1623 16),Z5576,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2494 49),Z6833,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3719,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1167,Z4825,Z1167,Z1167⟩,⟨(R u108 Z1853 108),Z5737,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2719 113),Z7146,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4007,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1311,Z4978,Z1311,Z1311⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6139,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2946,(R Z7352 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u108 Z601 108),Z4350,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u124 Z1443 124),Z5448,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2241,Z6584,Z2241,Z2241⟩,⟨(R Z3182 u64 64),Z7570,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,Z7744,(R u1 Z89 1)⟩,⟨Z1042,Z4656,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5608,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z6858,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3763,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1196,Z4848,Z1196,Z1196⟩,⟨(R u45 Z1880 45),Z5797,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2781 u120 120),Z7215,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z483,Z4043,Z483,Z483⟩,⟨Z1348,Z5002,Z1348,Z1348⟩,⟨Z2071,Z6260,Z2071,Z2071⟩,⟨Z3011,Z7383,Z3011,Z3011⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4427,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5479,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6680,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3260,(R Z7622 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R Z7775 u64 64),(R u65 Z128 65)⟩,⟨Z1116,Z4731,Z1116,Z1116⟩,⟨Z1763,Z5656,Z1763,Z1763⟩,⟨(R u113 Z2557 113),Z6950,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3852,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u20 Z1212 20),Z4874,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1949,Z5868,Z1949,Z1949⟩,⟨Z2828,Z7260,Z2828,Z2828⟩⟩,⟨⟨(R u15 Z519 15),Z4083,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1383,Z5027,Z1383,Z1383⟩,⟨Z2145,Z6420,Z2145,Z2145⟩,⟨Z3044,Z7504,Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4486,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1505 29),Z5516,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z6769,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3319,Z7648,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,Z7688,(R u65 Z25 65)⟩,⟨Z980,Z4533,Z980,Z980⟩,⟨(R u29 Z1566 29),Z5549,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2409 109),(R Z6817 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3680,(R Z7836 u64 64),(R u1 Z195 1)⟩,⟨Z1144,Z4808,Z1144,Z1144⟩,⟨Z1831,Z5711,Z1831,Z1831⟩,⟨(R u113 Z2616 113),Z7092,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z382,Z3974,Z382,Z382⟩,⟨(R u29 Z1255 29),Z4961,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1983 39),Z6072,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7335,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u16 Z570 16),Z4314,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1414,Z5431,Z1414,Z1414⟩,⟨Z2204,Z6520,Z2204,Z2204⟩,⟨(R u124 Z3100 124),Z7541,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3530,(R Z7722 u64 64),(R u1 Z44 1)⟩,⟨(R u20 Z999 20),Z4602,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1641,Z5587,Z1641,Z1641⟩,⟨(R u113 Z2507 113),(R Z6838 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,Z3733,Z276,Z276⟩,⟨Z1172,Z4831,Z1172,Z1172⟩,⟨Z1857,Z5745,Z1857,Z1857⟩,⟨(R u56 Z2737 56),(R Z7162 u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u1 Z421 1),Z4014,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1323,Z4982,Z1323,Z1323⟩,⟨(R u39 Z2037 39),Z6155,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z2970 u60 60),Z7357,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u108 Z611 108),Z4364,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1451,Z5457,Z1451,Z1451⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6608,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3207,(R Z7577 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,Z7755,(R u1 Z99 1)⟩,⟨(R u29 Z1057 29),Z4675,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5619,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z6869,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3774,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1200,Z4853,Z1200,Z1200⟩,⟨(R Z1920 u103 103),Z5805,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2785,Z7238,Z2785,Z2785⟩⟩,⟨⟨(R u78 Z491 78),Z4047,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1354,Z5007,Z1354,Z1354⟩,⟨(R (R Z2080 u103 103) u120 120),Z6352,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z3021 u60 60),(R Z7394 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4443,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u93 Z1488 93),Z5492,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),(R Z6708 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3293,(R Z7626 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3635,Z7785,(R u20 Z157 20)⟩,⟨Z1121,Z4739,Z1121,Z1121⟩,⟨(R u39 Z1783 39),Z5662,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2576 49),Z7022,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z354,Z3866,Z354,Z354⟩,⟨(R u56 Z1216 56),Z4887,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1957,Z5980,Z1957,Z1957⟩,⟨(R (R Z2836 u103 103) u120 120),Z7284,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z541,Z4088,Z541,Z541⟩,⟨Z1390,Z5042,Z1390,Z1390⟩,⟨(R Z2158 u44 44),Z6444,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3083 124),Z7509,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u20 Z896 20),Z4496,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u93 Z1528 93),Z5522,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),Z6774,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3326,Z7655,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3460,Z7694,(R u65 Z29 65)⟩,⟨(R Z985 u84 84),Z4546,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1580 93),Z5554,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,Z6821,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z227 65),Z3686,Z7846,(R u65 Z227 65)⟩,⟨Z1148,Z4814,Z1148,Z1148⟩,⟨(R Z1844 u44 44),Z5718,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u56 (R u20 Z2647 20) 56),(R Z7106 u64 64),(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨Z389,Z3991,Z389,Z389⟩,⟨(R u93 Z1286 93),Z4967,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1996 39),Z6108,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u49 Z2901 49),(R Z7342 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u16 Z577 16),Z4325,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1419,Z5436,Z1419,Z1419⟩,⟨(R (R Z2211 u44 44) u47 47),Z6536,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7545 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,(R Z7729 u64 64),(R u65 Z65 65)⟩,⟨(R u20 Z1003 20),Z4615,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1653 u80 80),Z5597,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2511 113),Z6846,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3739,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1179,Z4837,Z1179,Z1179⟩,⟨(R u108 Z1861 108),Z5759,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u56 Z2750 56),(R Z7169 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4023,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,Z4990,Z1330,Z1330⟩,⟨Z2041,Z6188,Z2041,Z2041⟩,⟨(R u124 Z2983 124),Z7364,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4374,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R Z1460 u84 84),Z5463,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6624,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7587 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,Z7761,(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),Z4702,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1729,Z5632,Z1729,Z1729⟩,⟨(R u113 Z2549 113),(R Z6873 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3827,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1204,Z4859,Z1204,Z1204⟩,⟨Z1936,Z5816,Z1936,Z1936⟩,⟨(R u56 Z2791 56),Z7243,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u78 Z498 78),Z4066,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1358,Z5014,Z1358,Z1358⟩,⟨(R u45 Z2084 45),Z6380,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3030 124),Z7492,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4451,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1493 93),Z5498,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z6753,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3300,Z7637,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z172,Z3642,(R Z7790 u64 64),Z172⟩,⟨Z1128,Z4744,Z1128,Z1128⟩,⟨(R Z1813 u103 103),Z5671,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2587 49),Z7054,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3875,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u56 (R u20 Z1220 20) 56),Z4893,(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨Z1963,Z5996,Z1963,Z1963⟩,⟨(R u56 Z2841 56),Z7309,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z554,Z4099,Z554,Z554⟩,⟨Z1394,Z5050,Z1394,Z1394⟩,⟨(R Z2162 u44 44),Z6460,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z3087 124),Z7514,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z928,Z4511,Z928,Z928⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5530,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2335 45),Z6793,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3335,Z7662,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3359,Z7675,(R u1 Z18 1)⟩,⟨Z934,Z4520,Z934,Z934⟩,⟨Z1553,Z5536,Z1553,Z1553⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6801,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z185,Z3656,(R Z7807 u64 64),Z185⟩,⟨Z1136,Z4799,Z1136,Z1136⟩,⟨Z1819,Z5688,Z1819,Z1819⟩,⟨(R u113 Z2603 113),Z7083,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z366,Z3880,Z366,Z366⟩,⟨Z1241,Z4953,Z1241,Z1241⟩,⟨Z1971,Z6020,Z1971,Z1971⟩,⟨(R u56 Z2850 56),(R Z7319 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z562,Z4104,Z562,Z562⟩,⟨Z1407,Z5421,Z1407,Z1407⟩,⟨(R u108 Z2176 108),Z6484,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7522,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3467,(R Z7704 u64 64),Z35⟩,⟨(R u20 Z992 20),Z4567,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u93 Z1594 93),Z5571,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u108 Z2473 108),Z6829,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z257,Z3712,Z257,Z257⟩,⟨Z1158,Z4820,Z1158,Z1158⟩,⟨(R u108 Z1849 108),Z5732,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2708 113),Z7132,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4002,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1307,Z4973,Z1307,Z1307⟩,⟨Z2030,Z6131,Z2030,Z2030⟩,⟨(R u113 Z2933 113),Z7348,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u108 Z595 108),Z4335,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u20 Z1430 20),Z5443,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u108 Z2222 108),(R Z6568 u64 64),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3179 u64 64),(R Z7560 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3543,(R Z7740 u64 64),(R u65 Z70 65)⟩,⟨(R u20 Z1008 20),Z4651,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1658 u80 80),Z5603,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2516 113),Z6854,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z289,Z3760,Z289,Z289⟩,⟨Z1187,Z4843,Z1187,Z1187⟩,⟨Z1871,Z5782,Z1871,Z1871⟩,⟨Z2777,Z7203,Z2777,Z2777⟩⟩,⟨⟨(R Z480 u14 14),Z4031,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1343,Z4997,Z1343,Z1343⟩,⟨(R u56 Z2047 56),(R Z6232 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2990,Z7373,Z2990,Z2990⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4418,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 Z1474 29),Z5474,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6668,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3255,Z7608,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,Z7771,(R u65 Z125 65)⟩,⟨Z1101,Z4707,Z1101,Z1101⟩,⟨Z1760,Z5646,Z1760,Z1760⟩,⟨(R u113 Z2554 113),(R Z6880 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3845,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1209,Z4869,Z1209,Z1209⟩,⟨Z1946,Z5855,Z1946,Z1946⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7252,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z509,Z4079,Z509,Z509⟩,⟨Z1380,Z5022,Z1380,Z1380⟩,⟨Z2133,Z6408,Z2133,Z2133⟩,⟨Z3038,Z7501,Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4470,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1501 29),Z5511,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z6759,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3314 u120 120),Z7644,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3376,(R Z7681 u64 64),(R u65 Z22 65)⟩,⟨(R u20 Z943 20),Z4530,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u29 Z1557 29),Z5542,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2363 109),Z6807,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3675,(R Z7814 u64 64),(R Z191 u84 84)⟩,⟨Z1140,Z4804,Z1140,Z1140⟩,⟨Z1825,Z5707,Z1825,Z1825⟩,⟨(R u113 Z2613 113),Z7087,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3884,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R (R Z1252 u84 84) u120 120),Z4957,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1975,Z6052,Z1975,Z1975⟩,⟨(R u56 Z2859 56),Z7328,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u16 Z566 16),Z4116,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1411,Z5426,Z1411,Z1411⟩,⟨Z2187,Z6504,Z2187,Z2187⟩,⟨(R u124 Z3096 124),Z7535,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3512,(R Z7711 u64 64),(R u1 Z40 1)⟩,⟨(R u20 Z996 20),Z4587,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1628 u64 64),Z5579,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2498 49),Z6834,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z270,Z3721,Z270,Z270⟩,⟨Z1169,Z4827,Z1169,Z1169⟩,⟨Z1854,Z5738,Z1854,Z1854⟩,⟨(R u113 Z2720 113),Z7148,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4008,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1316,Z4979,Z1316,Z1316⟩,⟨(R u39 Z2034 39),Z6140,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2952,Z7353,Z2952,Z2952⟩⟩,⟨⟨Z605,Z4351,Z605,Z605⟩,⟨Z1445,Z5449,Z1445,Z1445⟩,⟨(R u108 Z2269 108),Z6588,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3183,Z7572,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3569,Z7746,(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),Z4667,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5610,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z6859,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z296,Z3765,Z296,Z296⟩,⟨Z1197,Z4849,Z1197,Z1197⟩,⟨(R u109 Z1905 109),Z5800,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2782 u120 120),Z7227,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z485 u14 14),Z4044,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1349,Z5003,Z1349,Z1349⟩,⟨Z2074,Z6272,Z2074,Z2074⟩,⟨Z3012,(R Z7387 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4428,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 Z1484 93),Z5480,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6684,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3261,Z7623,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,Z7782,(R u65 Z129 65)⟩,⟨Z1117,Z4736,Z1117,Z1117⟩,⟨Z1765,Z5657,Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z6951,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3854,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u20 Z1213 20),Z4875,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1950,Z5960,Z1950,Z1950⟩,⟨Z2831,Z7266,Z2831,Z2831⟩⟩,⟨⟨Z522,Z4084,Z522,Z522⟩,⟨Z1384,Z5028,Z1384,Z1384⟩,⟨Z2154,Z6428,Z2154,Z2154⟩,⟨Z3051,Z7506,Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4487,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),Z5519,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),Z6770,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3320,(R Z7651 u64 64),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3420,Z7689,(R u65 Z26 65)⟩,⟨Z982,Z4534,Z982,Z982⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5550,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2411 109),Z6818,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3682,(R Z7839 u64 64),(R u1 Z200 1)⟩,⟨Z1145,Z4811,Z1145,Z1145⟩,⟨Z1834,Z5712,Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z7093,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z383,Z3975,Z383,Z383⟩,⟨(R u29 Z1266 29),Z4964,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1984 39),Z6080,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7337,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u16 Z571 16),Z4318,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u20 Z1415 20),Z5432,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2205,Z6528,Z2205,Z2205⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7542,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,Z7723,(R u65 Z62 65)⟩,⟨(R u20 Z1000 20),Z4603,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1643,Z5591,Z1643,Z1643⟩,⟨(R u113 Z2508 113),Z6840,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3735,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1173,Z4832,Z1173,Z1173⟩,⟨(R u108 Z1858 108),Z5746,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u56 Z2747 56),Z7163,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z429 u13 13),Z4015,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1327,Z4985,Z1327,Z1327⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6156,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2973 124),Z7359,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4366,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1452 124),Z5458,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2275 108),Z6612,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3208,Z7580,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3577,Z7757,(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),Z4676,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5620,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),Z6870,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3801,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1201,Z4854,Z1201,Z1201⟩,⟨Z1924,Z5806,Z1924,Z1924⟩,⟨(R Z2786 u120 120),Z7239,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u78 Z492 78),Z4048,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1355,Z5010,Z1355,Z1355⟩,⟨(R (R Z2081 u103 103) u120 120),Z6356,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z3023 u60 60),(R Z7397 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4444,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1489 93),Z5493,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2306 45),(R Z6712 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3294,(R Z7629 u64 64),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z159,Z3637,(R Z7786 u64 64),Z159⟩,⟨Z1122,Z4740,Z1122,Z1122⟩,⟨Z1789,Z5663,Z1789,Z1789⟩,⟨(R u49 Z2578 49),Z7029,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3868,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u56 Z1217 56),Z4888,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1960,Z5984,Z1960,Z1960⟩,⟨(R (R Z2837 u103 103) u120 120),Z7285,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z542,Z4094,Z542,Z542⟩,⟨Z1391,Z5045,Z1391,Z1391⟩,⟨(R Z2159 u44 44),(R Z6448 u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7510,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z901,Z4506,Z901,Z901⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5523,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2331 45),Z6775,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3328,Z7656,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3462,(R Z7696 u64 64),(R u65 Z30 65)⟩,⟨(R Z986 u84 84),Z4547,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1581 93),Z5557,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6823,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3688,(R Z7847 u64 64),(R u65 Z232 65)⟩,⟨Z1151,Z4815,Z1151,Z1151⟩,⟨Z1845,Z5719,Z1845,Z1845⟩,⟨(R u124 Z2662 124),Z7107,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z391,Z3994,Z391,Z391⟩,⟨(R u93 Z1287 93),Z4968,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6115,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u49 Z2907 49),Z7343,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z579,Z4326,Z579,Z579⟩,⟨(R u20 Z1421 20),Z5437,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6540,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7552,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3538,Z7733,(R u65 Z66 65)⟩,⟨(R u20 Z1004 20),Z4616,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1654,Z5598,Z1654,Z1654⟩,⟨(R u113 Z2512 113),(R Z6847 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z285,Z3741,Z285,Z285⟩,⟨Z1180,Z4838,Z1180,Z1180⟩,⟨(R u108 Z1862 108),Z5760,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2752,Z7177,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z447 65),Z4025,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1332,Z4991,Z1332,Z1332⟩,⟨(R u56 Z2042 56),Z6204,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z2984 124),Z7365,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4378,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1468 29),Z5464,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z6628 u64 64),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7588,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3593,(R Z7762 u64 64),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),Z4703,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1730,Z5633,Z1730,Z1730⟩,⟨(R u113 Z2550 113),Z6874,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z3829,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u56 Z1205 56),Z4862,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1937,Z5842,Z1937,Z1937⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7247 u64 64),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z501,Z4070,Z501,Z501⟩,⟨Z1359,Z5015,Z1359,Z1359⟩,⟨(R u45 Z2095 45),Z6384,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3031 124),Z7493,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z797 16),Z4452,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1495 93),Z5501,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),Z6754,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3302 124),Z7638,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨Z174,Z3644,(R Z7793 u64 64),Z174⟩,⟨Z1131,Z4745,Z1131,Z1131⟩,⟨(R Z1814 u103 103),Z5674,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2588 49),Z7057,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z360,Z3876,Z360,Z360⟩,⟨(R u56 Z1221 56),Z4896,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1966,Z6000,Z1966,Z1966⟩,⟨(R u56 Z2843 56),Z7310,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z558,Z4100,Z558,Z558⟩,⟨Z1395,Z5056,Z1395,Z1395⟩,⟨(R u108 Z2164 108),Z6464,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7516,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4515,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1533 93),Z5531,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),Z6794,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3339,Z7663,Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34628 ok34628)
