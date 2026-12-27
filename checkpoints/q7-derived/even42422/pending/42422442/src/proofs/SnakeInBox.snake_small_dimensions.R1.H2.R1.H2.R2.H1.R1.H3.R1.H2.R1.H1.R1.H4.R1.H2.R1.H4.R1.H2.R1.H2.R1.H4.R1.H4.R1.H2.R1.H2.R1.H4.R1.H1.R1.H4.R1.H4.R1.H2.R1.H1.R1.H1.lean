import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s27150 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087522846) (lf 57349) (lf 57349)) (node (lf 11745468587) (lf 900815594260594734) (lf 11745468587) (lf 11745468587)) (node (lf 130856783528078) (lf 1130522263658627092) (lf 130856783528078) (lf 130856783528078)) (node (lf 69826975031351) (lf 747680006213517334) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 110512261111941) (lf 1135006073083625524) (lf 110512261111941) (lf 110512261111941)) (node (lf 12282388627) (lf 117659287601196) (lf 12282388627) (lf 12282388627)) (node (lf 1827019) (lf 1107976778201088038) (lf 1827019) (lf 1827019)) (node (lf 141304359002305) (lf 1153052357631524902) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 29139004465157) (lf 1144037461594194016) (lf 29139004465157) (lf 29139004465157)) (node (lf 8389107765) (lf 9371810780636921724982) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 138005219033168) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 1108015258624950352) (lf 3350935) (lf 3350935))) (node (node (lf 1843359) (lf 9371909845535072895004) (lf 1843359) (lf 1843359)) (node (lf 12027736542807803314182) (lf 85221278613512) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1049465172316979368) (lf 9076861008551869251592) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342711))) (node (node (node (lf 1335443) (lf 1376419) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 900825489865244736) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564237461) (lf 137998776188950) (lf 14564237461) (lf 14564237461)) (node (lf 135805189939383) (lf 1153040261929697302) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 13758472331) (lf 1135007172595253302) (lf 13758472331) (lf 13758472331)) (node (lf 1499191) (lf 9297978763947629002798) (lf 1499191) (lf 1499191)) (node (lf 1843421) (lf 1098975076504469552) (lf 1843421) (lf 1843421)) (node (lf 3514795) (lf 1153040263674527792) (lf 3514795) (lf 3514795))) (node (node (lf 118208171532435) (lf 9297870667660967264284) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592311) (lf 112163071557696) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 1130538761970434152) (lf 7852597349) (lf 7852597349)) (lf 3342663)) (node (node (lf 10773132750418740527108) (lf 9371720695450234617886) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745221) (lf 698140415009931276) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127639725) (lf 1153029266142167052) (lf 139104127639725) (lf 139104127639725)) (lf 711654507528044572))) (node (node (node (lf 11074084997) (lf 13087637548) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943850287122169894) (lf 14362673238) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215151126) (lf 1130494776941264932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753864818904) (lf 1153029267752779812) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1171595) (lf 1144019869408149568) (lf 1171595) (lf 1171595)) (node (lf 450613) (lf 123156980039726) (lf 450613) (lf 450613)) (node (lf 8523603999) (lf 1071964473856475204) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 140750642348100) (lf 3391773) (lf 3391773))) (node (node (lf 5972877321) (lf 9297933718055750565916) (lf 5972877321) (lf 5972877321)) (node (lf 17114325175) (lf 9372081006510169096264) (lf 17114325175) (lf 17114325175)) (node (lf 16443547845) (lf 666607517010395144) (lf 16443547845) (lf 16443547845)) (lf 3318163)) (node (node (lf 8412526040113556504708) (lf 7084369466302363254814) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127557845983368) (lf 1062934733606715404) (lf 127557845983368) (lf 127557845983368)) (node (lf 17114718443) (lf 7969876223440722624526) (lf 17114718443) (lf 17114718443)) (lf 1008895937198424092))) (node (node (node (lf 4764852231) (lf 1144021519413788718) (lf 4764852231) (lf 4764852231)) (node (lf 97318524526761) (lf 7527082324569524437036) (lf 97318524526761) (lf 97318524526761)) (node (lf 1777879) (lf 140754334023716) (lf 1777879) (lf 1777879)) (node (lf 9445872513899808129212) (lf 9076590809066900946982) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1450127) (lf 1135019264605519939) (lf 1450127) (lf 1450127)) (node (lf 1564843) (lf 9371846808334429126708) (lf 1564843) (lf 1564843)) (node (lf 15101321433) (lf 138004682096710) (lf 15101321433) (lf 15101321433)) (node (lf 3211559) (lf 1062968266563715142) (lf 3211559) (lf 3211559))) (node (node (lf 10478164998020038606860) (lf 7896026204447548293148) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1663171) (lf 698134917183275016) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 882780298453483528) (lf 15638257831) (lf 15638257831)) (lf 3195245)) (node (node (lf 92919941079177) (lf 9371909846634584522782) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 1130538755930636302) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007283) (lf 8707601874500905631764) (lf 2007283) (lf 2007283)) (lf 878301993499017246)))) (node (node (node (node (lf 548875) (lf 1144001175226966046) (lf 548875) (lf 548875)) (node (lf 15772016811) (lf 819754099502661684) (lf 15772016811) (lf 15772016811)) (node (lf 1513262256791060552) (lf 1071941933398343700) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577880247) (lf 9076590800270807924758) (lf 16577880247) (lf 16577880247))) (node (node (lf 5033271307) (lf 864791194952532022) (lf 5033271307) (lf 5033271307)) (node (lf 7852171301) (lf 9372080991117006307372) (lf 7852171301) (lf 7852171301)) (node (lf 2056403) (lf 1130511270421233712) (lf 2056403) (lf 2056403)) (node (lf 17249050817) (lf 8560172052492199690288) (lf 17249050817) (lf 17249050817))) (node (node (lf 99516339626117) (lf 16913031292) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953559221) (lf 112162400469046) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 1130533263338471512) (lf 1876131) (lf 1876131)) (node (lf 3506497) (lf 1153051261475323992) (lf 3506497) (lf 3506497))) (node (node (lf 1843393) (lf 139648446742556) (lf 1843393) (lf 1843393)) (node (lf 48933166964805) (lf 1044920334828765192) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726091) (lf 738667309400621068) (lf 15906726091) (lf 15906726091)) (lf 3375485))) (node (node (node (lf 872488965) (lf 139651064332414) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486564) (lf 1144019869743693888) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1098999269854691524) (lf 1130522263792844822) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16577896665) (lf 1153055655092715542) (lf 16577896665) (lf 16577896665))) (node (node (lf 11611119757) (lf 900825483422752832) (lf 11611119757) (lf 11611119757)) (node (lf 7986405399) (lf 105564793733166) (lf 7986405399) (lf 7986405399)) (node (lf 1810637) (lf 140754334122032) (lf 1810637) (lf 1810637)) (node (lf 3211529) (lf 107757508804676) (lf 3211529) (lf 3211529))) (node (node (lf 118209782210711) (lf 918826693429919772) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 9298122889031309770816) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 1108015261108060268) (lf 7315693637) (lf 7315693637)) (lf 3178833)) (node (node (lf 88255274414894044026257412) (lf 7379481342685233922078) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852041) (lf 1130494775330652172) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307497500845) (lf 140746884169740) (lf 130307497500845) (lf 130307497500845)) (lf 810737553593761820))) (node (node (node (lf 13221601413) (lf 810743601377476654) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 1135030262674980960) (lf 131403384938639) (lf 131403384938639)) (node (lf 999917878962176150) (lf 1130511269615927332) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2089211) (lf 1062939679261245476) (lf 2089211) (lf 2089211))) (node (node (lf 1302671) (lf 963880277192015939) (lf 1302671) (lf 1302671)) (node (lf 516157) (lf 7084369478396991160372) (lf 516157) (lf 516157)) (node (lf 1827031) (lf 140750642962500) (lf 1827031) (lf 1827031)) (node (lf 3359007) (lf 9076770969544670511172) (lf 3359007) (lf 3359007))) (node (node (lf 729109) (lf 7084333436405832597532) (lf 729109) (lf 729109)) (node (lf 1581121) (lf 138552156323916) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 6124994647185017716744) (lf 7449944167) (lf 7449944167)) (lf 3490145)) (node (node (lf 10847144912192639614982) (lf 7527136360068471586846) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772262603) (lf 1098963530625744908) (lf 15772262603) (lf 15772262603)) (node (lf 17114718383) (lf 140747018387470) (lf 17114718383) (lf 17114718383)) (lf 13087506460))) (node (node (node (lf 9597689991) (lf 918833290969448500) (lf 9597689991) (lf 9597689991)) (node (lf 11879702697) (lf 9297969755648862617644) (lf 11879702697) (lf 11879702697)) (node (lf 15101272265) (lf 91269867552806) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902398014) (lf 7969876236634862157862) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 96766553849992) (lf 1008923970718318659) (lf 96766553849992) (lf 96766553849992)) (node (lf 1466523) (lf 8265105214304626065460) (lf 1466523) (lf 1466523)) (node (lf 17248821465) (lf 138005219033158) (lf 17248821465) (lf 17248821465)) (node (lf 3326247) (lf 1108013059601662022) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 7527136358968959959068) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 1130484879457419272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365787996326) (lf 1153029265873731592) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3342703)) (node (node (lf 128104447402121) (lf 139648580960286) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306960629957) (lf 738675560972320788) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980549861) (lf 972858889278636052) (lf 16980549861) (lf 16980549861)) (lf 900806791725080606)))) (node (node (node (node (lf 1204357) (lf 100066833752118) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 1135006073419169844) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 140754333892628) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 8560172038198548529174) (lf 16577781975) (lf 16577781975))) (node (node (lf 42333143932939) (lf 918834384642531382) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915996881045) (lf 98967723868206) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956932425629850) (lf 138000521101360) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3187075) (lf 972874282441424944) (lf 3187075) (lf 3187075))) (node (node (lf 810733704834072708) (lf 1144052854756982908) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685058221) (lf 123157516910646) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 140754334449752) (lf 1990891) (lf 1990891)) (node (lf 3195205) (lf 9076897092324469669996) (lf 3195205) (lf 3195205))) (node (node (lf 319523) (lf 864783498035593246) (lf 319523) (lf 319523)) (node (lf 57729796874311) (lf 1071941932593037320) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224444023324234301610) (lf 1153012773467504652) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506557))) (node (node (node (lf 1409392645) (lf 864785697394393132) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488437388) (lf 13423149128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098999269451923604) (lf 1130533258909286422) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17248985321) (lf 792723699739787300) (lf 17248985321) (lf 17248985321))) (node (node (lf 112710479093893) (lf 963875879145463872) (lf 112710479093893) (lf 112710479093893)) (node (lf 135801968320663) (lf 109962840309806) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832738461) (lf 138001863278660) (lf 14832738461) (lf 14832738461)) (node (lf 3195149) (lf 1098986069003124804) (lf 3195149) (lf 3195149))) (node (node (lf 963870386419851410) (lf 1134999475544096796) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341871) (lf 139650862661696) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 1130538762373087342) (lf 6778560549) (lf 6778560549)) (lf 3424599)) (node (node (lf 99517145063557) (lf 9297942726354516951070) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107668906181) (lf 1130511268005314572) (lf 128107668906181) (lf 128107668906181)) (node (lf 1067481769849749676) (lf 140746884251660) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 864780749122306076))) (node (node (node (lf 7231862348606289805445) (lf 864786790463569966) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8781505959783715651726) (lf 1144052855092527228) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1108007568553951382) (lf 1044925283906158628) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020088513050675216444) (lf 1098968476817162276) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 96217938911367) (lf 1135017065582231619) (lf 96217938911367) (lf 96217938911367)) (node (lf 1007679) (lf 9297978767246163886132) (lf 1007679) (lf 1007679)) (node (lf 1826975) (lf 16844980294) (lf 1826975) (lf 1826975)) (node (lf 3522847) (lf 1153051260133146692) (lf 3522847) (lf 3522847))) (node (node (lf 253979) (lf 95667980976156) (lf 253979) (lf 253979)) (node (lf 17248559293) (lf 9371954913417183887446) (lf 17248559293) (lf 17248559293)) (node (lf 7986864231) (lf 8707538817509052563464) (lf 7986864231) (lf 7986864231)) (lf 3195235)) (node (node (lf 127005875314855) (lf 9371810767442782191646) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772246155) (lf 738675560569667598) (lf 15772246155) (lf 15772246155)) (node (lf 16577896691) (lf 1153051256509267982) (lf 16577896691) (lf 16577896691)) (lf 92369916772382))) (node (node (node (lf 11208351879) (lf 963869282075697204) (lf 11208351879) (lf 11208351879)) (node (lf 12953460909) (lf 100067101294636) (lf 12953460909) (lf 12953460909)) (node (lf 761939) (lf 1130522264866586662) (lf 761939) (lf 761939)) (node (lf 141304358887615) (lf 1044926379994955814) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12013707411) (lf 1135024764781297750) (lf 12013707411) (lf 12013707411)) (node (lf 2056347) (lf 9371954894725486215220) (lf 2056347) (lf 2056347)) (node (lf 827459) (lf 138003205521488) (lf 827459) (lf 827459)) (node (lf 3211569) (lf 140753863868486) (lf 3211569) (lf 3211569))) (node (node (lf 10671546511) (lf 9371810766343270563868) (lf 10671546511) (lf 10671546511)) (node (lf 112713432342661) (lf 747682759421771784) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621353597059760200) (lf 140746615734280) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3228021)) (node (node (lf 128104984289417) (lf 900814494748966956) (lf 128104984289417) (lf 128104984289417)) (node (lf 1062970472097464460) (lf 792718756500865044) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443547829) (lf 140747421122580) (lf 16443547829) (lf 16443547829)) (lf 963859941058854942)))) (node (node (node (node (lf 1335431) (lf 112163273637964) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651596) (lf 1008906383364194358) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309215443) (lf 1130494776001740822) (lf 16309215443) (lf 16309215443)) (node (lf 140204310421687) (lf 140747555258390) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 9887797112474035109892) (lf 1008906378532118582) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1098981675319574676) (lf 7379517380278345973806) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510321693) (lf 1130531061630828592) (lf 6510321693) (lf 6510321693)) (node (lf 3318163) (lf 972874282441506864) (lf 3318163) (lf 3318163))) (node (node (lf 5838921751) (lf 6420178592157042720796) (lf 5838921751) (lf 5838921751)) (node (lf 16980091053) (lf 7896107289032050409536) (lf 16980091053) (lf 16980091053)) (node (lf 1990819) (lf 1130534363923857512) (lf 1990819) (lf 1990819)) (lf 3162439)) (node (node (lf 1368227) (lf 6420241643651337650206) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 1130538755527983112) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 1153018271025725452) (lf 68726792233005) (lf 68726792233005)) (lf 3408255))) (node (node (node (lf 4630683653) (lf 1008900885470511148) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060967) (lf 1008918477992099916) (lf 61026184060967) (lf 61026184060967)) (node (lf 48934106488855) (lf 1130538756467507222) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753999134952) (lf 882795691616272420) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 9961448981879698046982) (lf 12885450816) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1107986125593821334) (lf 9371864819434403758126) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8523620447) (lf 1044942876092203076) (lf 8523620447) (lf 8523620447)) (node (lf 3244303) (lf 1044942872669454404) (lf 3244303) (lf 3244303))) (node (node (lf 1543675913) (lf 6715389547731715719196) (lf 1543675913) (lf 1543675913)) (node (lf 12953575583) (lf 9371909869724328706120) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 140754334695542) (lf 15638241445) (lf 15638241445)) (lf 3391835)) (node (node (lf 6641602578041397330052) (lf 8264952079822667284510) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127557845983428) (lf 972862741059141644) (lf 127557845983428) (lf 127557845983428)) (node (lf 1957999) (lf 1153051256375050252) (lf 1957999) (lf 1957999)) (lf 918823944650850332))) (node (node (node (lf 2617319431) (lf 1008901984982138926) (lf 2617319431) (lf 2617319431)) (node (lf 35737416622125) (lf 95669054717996) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973401673) (lf 1071946881670430756) (lf 5973401673) (lf 5973401673)) (node (lf 141304224653501) (lf 8707836070477622345764) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 9597722761) (lf 1008918477656555596) (lf 9597722761) (lf 9597722761)) (node (lf 1548459) (lf 9371810779537410097204) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348696) (lf 138004279394374) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260709) (lf 134148203872326) (lf 3260709) (lf 3260709))) (node (node (lf 1269899) (lf 98966515908636) (lf 1269899) (lf 1269899)) (node (lf 581699) (lf 138553498501216) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 747672309632122888) (lf 7986798631) (lf 7986798631)) (lf 3211625)) (node (node (lf 127005875298439) (lf 112160789856286) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928820162629) (lf 1130522263255973902) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007157) (lf 675621313334919188) (lf 2007157) (lf 2007157)) (lf 810734798842003486))) (node (node (node (lf 11342520455) (lf 12080021539) (lf 11342520455) (lf 11342520455)) (node (lf 3691421747) (lf 7527172396562072010796) (lf 3691421747) (lf 3691421747)) (node (lf 1810635) (lf 1130533259983028262) (lf 1810635) (lf 1810635)) (node (lf 9445881521099197104318) (lf 140748629082150) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1220629) (lf 1144031966183538774) (lf 1220629) (lf 1220629)) (node (lf 4362575901) (lf 7527136373262611120182) (lf 4362575901) (lf 4362575901)) (node (lf 876611) (lf 138004547862608) (lf 876611) (lf 876611)) (node (lf 3277113) (lf 1108004263508508752) (lf 3277113) (lf 3277113))) (node (node (lf 1302685) (lf 112160655638556) (lf 1302685) (lf 1302685)) (node (lf 13758931077) (lf 882790748243132424) (lf 13758931077) (lf 13758931077)) (node (lf 15638257833) (lf 140746615816200) (lf 15638257833) (lf 15638257833)) (lf 3162487)) (node (node (lf 1044931881915957384) (lf 11544100908) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16040845455) (lf 137998641971220) (lf 16040845455) (lf 16040845455)) (node (lf 16443547829) (lf 9076861015148939018260) (lf 16443547829) (lf 16443547829)) (lf 1008893184392585246))))) (node (node (node (node (node (lf 548869) (lf 1134996726899245086) (lf 548869) (lf 548869)) (node (lf 11611234443) (lf 11678318638) (lf 11611234443) (lf 11611234443)) (node (lf 15973728398) (lf 1044920335634071572) (lf 15973728398) (lf 15973728398)) (node (lf 13798700558169410289718) (lf 7969741119849947774998) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 13490266249) (lf 1135006070465912884) (lf 13490266249) (lf 13490266249)) (node (lf 16308953267) (lf 123156845821996) (lf 16308953267) (lf 16308953267)) (node (lf 2056415) (lf 1130538757541249062) (lf 2056415) (lf 2056415)) (node (lf 17249067233) (lf 882802288686039088) (lf 17249067233) (lf 17249067233))) (node (node (lf 99516339626131) (lf 1144037459110920259) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009373) (lf 109963377180726) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 17181139024) (lf 1925349) (lf 1925349)) (node (lf 3375425) (lf 140753326932048) (lf 3375425) (lf 3375425))) (node (node (lf 1581213) (lf 123155772080156) (lf 1581213) (lf 1581213)) (node (lf 98531217821732469624815622) (lf 137997836746760) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 1153051256106614792) (lf 7449976939) (lf 7449976939)) (lf 3449251))) (node (node (node (lf 1597587) (lf 1597608) (lf 1597587) (lf 1597587)) (node (lf 130304812884133) (lf 1008911880922333248) (lf 130304812884133) (lf 130304812884133)) (node (lf 16443449493) (lf 85222218137622) (lf 16443449493) (lf 16443449493)) (node (lf 9372058511608756486326) (lf 1153049058022850582) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10537246853) (lf 1135007169977540662) (lf 10537246853) (lf 10537246853)) (node (lf 4228309031) (lf 9371765740242601426990) (lf 4228309031) (lf 4228309031)) (node (lf 15101305037) (lf 1107982275759226928) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 9003074054247129382960) (lf 3547567) (lf 3547567))) (node (node (lf 118209782145171) (lf 9371657643955939688476) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592303) (lf 9298077853035035983936) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 140754334580840) (lf 7047258181) (lf 7047258181)) (lf 3424585)) (node (node (lf 10773348927599370608674) (lf 6641611579735509680158) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48933166948361) (lf 738675560435449868) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307900154029) (lf 972854491232124940) (lf 130307900154029) (lf 130307900154029)) (lf 878288799225069596))) (node (node (node (lf 13221568645) (lf 1135001675037114412) (lf 13221568645) (lf 13221568645)) (node (lf 131403519221927) (lf 1135024765116842070) (lf 131403519221927) (lf 131403519221927)) (node (lf 135804250415255) (lf 792723704772952100) (lf 135804250415255) (lf 135804250415255)) (node (lf 1024123) (lf 90165322760228) (lf 1024123) (lf 1024123))) (node (node (lf 11745222791) (lf 1144019866924638272) (lf 11745222791) (lf 11745222791)) (node (lf 532535) (lf 138550143057966) (lf 532535) (lf 532535)) (node (lf 15101321431) (lf 1098986071620747332) (lf 15101321431) (lf 15101321431)) (node (lf 3440925) (lf 8560262135479863541828) (lf 3440925) (lf 3440925))) (node (node (lf 729111) (lf 9371720694350722990108) (lf 729111) (lf 729111)) (node (lf 12819226783) (lf 117661435084876) (lf 12819226783) (lf 12819226783)) (node (lf 16443547813) (lf 7969660047360073564168) (lf 16443547813) (lf 16443547813)) (lf 3375457)) (node (node (lf 1368103) (lf 100066161770526) (lf 1368103) (lf 1368103)) (node (lf 1044953874296242312) (lf 1130533258238197772) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040943791) (lf 1153029266276384782) (lf 16040943791) (lf 16040943791)) (lf 1008892084880957468))) (node (node (node (lf 2617434119) (lf 819754099167117364) (lf 2617434119) (lf 2617434119)) (node (lf 106114751783085) (lf 7896017206044386557996) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622509769) (lf 792724804284579878) (lf 123709622509769) (lf 123709622509769)) (node (lf 9335178535360133824700) (lf 1153018272770555942) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1155209) (lf 1135019269370642508) (lf 1155209) (lf 1155209)) (node (lf 1564827) (lf 7896125296833490157620) (lf 1564827) (lf 1564827)) (node (lf 17248821471) (lf 134150821412934) (lf 17248821471) (lf 17248821471)) (node (lf 3227943) (lf 1071975465952673862) (lf 3227943) (lf 3227943))) (node (node (lf 10537312397) (lf 100066027552796) (lf 10537312397) (lf 10537312397)) (node (lf 1728707) (lf 1130480481410842632) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 882780299124572168) (lf 16577847527) (lf 16577847527)) (lf 3244397)) (node (node (lf 128104447402149) (lf 123155906297886) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947140) (lf 140754333843470) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443662517) (lf 1153018271562596372) (lf 16443662517) (lf 16443662517)) (lf 864780749256523806)))) (node (node (node (node (lf 548883) (lf 1144021518340046878) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 900818892795478068) (lf 1417261) (lf 1417261)) (node (lf 184723389907016) (lf 1098963531162615828) (lf 184723389907016) (lf 184723389907016)) (node (lf 17114783975) (lf 1153018271696814102) (lf 17114783975) (lf 17114783975))) (node (node (lf 9597722763) (lf 864791188510081078) (lf 9597722763) (lf 9597722763)) (node (lf 7852171285) (lf 6715425586424339398702) (lf 7852171285) (lf 7852171285)) (node (lf 1728667) (lf 96767425691696) (lf 1728667) (lf 1728667)) (node (lf 17248821441) (lf 8707746005082144538672) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537312389) (lf 17046986878) (lf 10537312389) (lf 10537312389)) (node (lf 12953559213) (lf 9371864823832450269238) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 1130537661385048152) (lf 1925351) (lf 1925351)) (node (lf 3522881) (lf 1153055659521900632) (lf 3522881) (lf 3522881))) (node (node (lf 123158188507292) (lf 9372080982320913285148) (lf 123158188507292) (lf 123158188507292)) (node (lf 57729259987013) (lf 1130531058946473992) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 738667310071709708) (lf 15906726059) (lf 15906726059)) (lf 3391869))) (node (node (node (lf 1409359877) (lf 810742501865848876) (lf 1409359877) (lf 1409359877)) (node (lf 8707655931444491223180) (lf 918844286421270600) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 990910679371776148) (lf 1044920335768289302) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 17249001705) (lf 1153056754604359702) (lf 17249001705) (lf 17249001705))) (node (node (lf 13758603405) (lf 918839888039215168) (lf 13758603405) (lf 13758603405)) (node (lf 65424633258007) (lf 9298023799943902789678) (lf 65424633258007) (lf 65424633258007)) (node (lf 2072797) (lf 107762541969476) (lf 2072797) (lf 2072797)) (node (lf 3227913) (lf 972885277557702724) (lf 3227913) (lf 3227913))) (node (node (lf 118209782145159) (lf 963862689703706652) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309023) (lf 9371909865326282195008) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 1130538762238869612) (lf 7315693605) (lf 7315693605)) (lf 3211601)) (node (node (lf 99517413531813) (lf 7527055295275178770462) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874249) (lf 792718755963994124) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127393965) (lf 972854491232206860) (lf 139104127393965) (lf 139104127393965)) (lf 810733699330375708))) (node (node (node (lf 11074183301) (lf 819750800632234030) (lf 11074183301) (lf 11074183301)) (node (lf 7010555477762724118670) (lf 1144037461929738336) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798002144061571222) (lf 90170355925028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056435) (lf 140748494782500) (lf 2056435) (lf 2056435))) (node (node (lf 1433743) (lf 963880284506996808) (lf 1433743) (lf 1433743)) (node (lf 499739) (lf 7379517383576880857140) (lf 499739) (lf 499739)) (node (lf 17114587351) (lf 140750642700356) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 1153040265016705092) (lf 3408159) (lf 3408159))) (node (node (lf 729097) (lf 7379481341585722294300) (lf 729097) (lf 729097)) (node (lf 1441187619047702576) (lf 139651667968076) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986815079) (lf 675614715594063880) (lf 7986815079) (lf 7986815079)) (lf 3514795)) (node (node (lf 100617059377319) (lf 7896071241543333707806) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758980235) (lf 1130537656284774412) (lf 13758980235) (lf 13758980235)) (node (lf 1144045712696983726) (lf 972855590743834638) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 1134992876326379548))) (node (node (node (lf 10134560903) (lf 918833285130903604) (lf 10134560903) (lf 10134560903)) (node (lf 12953460911) (lf 9371756731943835041836) (lf 12953460911) (lf 12953460911)) (node (lf 1843417) (lf 137999849930790) (lf 1843417) (lf 1843417)) (node (lf 14093884496544365527102) (lf 1153029267886997542) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1204243) (lf 1008923977362178134) (lf 1204243) (lf 1204243)) (node (lf 2056371) (lf 117659824472116) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942040) (lf 17181139014) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457325) (lf 140753058463814) (lf 3457325) (lf 3457325))) (node (node (lf 10551960965571011592206) (lf 7896071240443822080028) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11953940559313576148996) (lf 1130485978969063432) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 74772159971336) (lf 1908841) (lf 1908841)) (lf 3482023)) (node (node (lf 97318121808009) (lf 783720904437121068) (lf 97318121808009) (lf 97318121808009)) (node (lf 130305886822541) (lf 1130493676355878932) (lf 130305886822541) (lf 130305886822541)) (node (lf 2072821) (lf 140747421040660) (lf 2072821) (lf 2072821)) (lf 900827138461597726)))) (node (node (node (node (lf 1335429) (lf 105564391891008) (lf 1335429) (lf 1335429)) (node (lf 59926672416781) (lf 900819992307105846) (lf 59926672416781) (lf 59926672416781)) (node (lf 1761491) (lf 738675561106538518) (lf 1761491) (lf 1761491)) (node (lf 16577781943) (lf 1153029266813255702) (lf 16577781943) (lf 16577781943))) (node (node (lf 42333143932933) (lf 963870386754863158) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702322458773) (lf 9297969756748374245422) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 972874286937866288) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 1044931877553094704) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 1144052852273938499) (lf 1237015) (lf 1237015)) (node (lf 12685058205) (lf 138550679928886) (lf 12685058205) (lf 12685058205)) (node (lf 1925315) (lf 1062977065811017832) (lf 1925315) (lf 1925315)) (node (lf 3227973) (lf 1153056760375722092) (lf 3227973) (lf 3227973))) (node (node (lf 352291) (lf 918826693564137502) (lf 352291) (lf 352291)) (node (lf 44535120453641) (lf 1130534357481406472) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 792710504929165324) (lf 1941613) (lf 1941613)) (lf 3539325))) (node (node (node (lf 2483134469) (lf 900814494413422636) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 1135017068535447624) (lf 1433647) (lf 1433647)) (node (lf 1098999269854576788) (lf 1071941933532561430) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 17248985305) (lf 7969786163542802956324) (lf 17248985305) (lf 17248985305))) (node (node (lf 112711552966797) (lf 1008911880586788928) (lf 112711552966797) (lf 112711552966797)) (node (lf 855784546461073558) (lf 9371846805035894243374) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353181) (lf 972885277557686299) (lf 16980353181) (lf 16980353181)) (node (lf 3244301) (lf 1107993268392083524) (lf 3244301) (lf 3244301))) (node (node (lf 963870385950048390) (lf 1144006674798854172) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341855) (lf 9372081002112122585152) (lf 8523341855) (lf 8523341855)) (node (lf 15906709733) (lf 140754334629998) (lf 15906709733) (lf 15906709733)) (lf 3490135)) (node (node (lf 125906229469349) (lf 9371729702649489375262) (lf 125906229469349) (lf 125906229469349)) (node (lf 119310502109321) (lf 85221546967052) (lf 119310502109321) (lf 119310502109321)) (node (lf 1135037413930401964) (lf 8707836057283482812428) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 864776894858919964))) (node (node (node (lf 1105927) (lf 878307492130979886) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715618958) (lf 6641611587432091074604) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1777753) (lf 1130531060825522212) (lf 1777753) (lf 1777753)) (node (lf 14020088513050138345532) (lf 1107975676206120996) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10671480967) (lf 1135017070347386952) (lf 10671480967) (lf 10671480967)) (node (lf 94905178124558540946620442) (lf 9371765743541136310324) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587295) (lf 118757658394694) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 118753162035270) (lf 3178789) (lf 3178789))) (node (node (lf 1286299) (lf 9297942725255005323292) (lf 1286299) (lf 1286299)) (node (lf 17248559281) (lf 138552827412566) (lf 17248559281) (lf 17248559281)) (node (lf 7449927751) (lf 1153003977105915912) (lf 7449927751) (lf 7449927751)) (lf 3260771)) (node (node (lf 127004935774343) (lf 7527172388865490616350) (lf 127004935774343) (lf 127004935774343)) (node (lf 1679437) (lf 1130493675953225742) (lf 1679437) (lf 1679437)) (node (lf 16443662547) (lf 1153052356020912142) (lf 16443662547) (lf 16443662547)) (lf 878296495940796446))) (node (node (node (lf 11208417415) (lf 963877534721294388) (lf 11208417415) (lf 11208417415)) (node (lf 12953460905) (lf 9371765739143089799212) (lf 12953460905) (lf 12953460905)) (node (lf 104576584825608356753915930) (lf 1044926383417786406) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445881521099734106334) (lf 140748629000230) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14161191059) (lf 1135024762163740739) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150015983770) (lf 138550545711156) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827427) (lf 127553751547984) (lf 827427) (lf 827427)) (node (lf 3244337) (lf 1044953867785797712) (lf 3244337) (lf 3244337))) (node (node (lf 14966579351) (lf 7527172387765978988572) (lf 14966579351) (lf 14966579351)) (node (lf 15369576645) (lf 1130494775062216712) (lf 15369576645) (lf 15369576645)) (node (lf 197919140266056) (lf 972852292208951304) (lf 197919140266056) (lf 197919140266056)) (lf 3277173)) (node (node (lf 792726454291169416) (lf 918828893258481708) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854107422429315212) (lf 882790749048438804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007221) (lf 8707836061681529323540) (lf 2007221) (lf 2007221)) (lf 963857187447791646)))) (node (node (node (node (lf 1597575) (lf 117659019796566) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 12215189558) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564352197) (lf 792718756635082774) (lf 14564352197) (lf 14564352197)) (node (lf 140204310323415) (lf 972859988790345750) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 9887797121270128132100) (lf 12215148598) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1098977826827436180) (lf 7527091332868290822190) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8389369933) (lf 1062946279485440048) (lf 8389369933) (lf 8389369933)) (node (lf 3350935) (lf 1062946276331094064) (lf 3350935) (lf 3350935))) (node (node (lf 47832447049751) (lf 7084261378811794538524) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091037) (lf 109964048269376) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 1099005862830047336) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211591)) (node (node (lf 1400995) (lf 7084324430306089467934) (lf 1400995) (lf 1400995)) (node (lf 48933703852101) (lf 140747891343368) (lf 48933703852101) (lf 48933703852101)) (node (lf 13429720636300764741676) (lf 882782497476739084) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3506559))) (node (node (node (lf 4630814725) (lf 1008913530458210348) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060943) (lf 13691584588) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426915254295) (lf 140747891458070) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753999134936) (lf 882795692287361060) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1215997189164187654) (lf 13087801408) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1107989974220062870) (lf 117659421818926) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510338079) (lf 1130531062973005892) (lf 6510338079) (lf 6510338079)) (node (lf 3326231) (lf 1062957271447371844) (lf 3326231) (lf 3326231))) (node (node (lf 188437) (lf 7527046286976412385308) (lf 188437) (lf 188437)) (node (lf 17114341567) (lf 9371954905720602493000) (lf 17114341567) (lf 17114341567)) (node (lf 16443613413) (lf 1152998479547695112) (lf 16443613413) (lf 16443613413)) (lf 3440987)) (node (node (lf 8412526040113757855906) (lf 98966650126366) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 118760746287240) (lf 1130522263121756172) (lf 118760746287240) (lf 118760746287240)) (node (lf 69826438324271) (lf 738668409583337486) (lf 69826438324271) (lf 69826438324271)) (lf 918820090991370268))) (node (node (node (lf 4764803079) (lf 11678277678) (lf 4764803079) (lf 4764803079)) (node (lf 1369129474381430828) (lf 9371729710346070769708) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6510288969) (lf 1098968479434702884) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513900345131228) (lf 1153040262869221412) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1171597) (lf 13691543628) (lf 1171597) (lf 1171597)) (node (lf 1548443) (lf 7527172400960118521908) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348688) (lf 129752774836294) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309861) (lf 135247849717830) (lf 3309861) (lf 3309861))) (node (node (lf 1286173) (lf 9371756723147742019612) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 139653010145376) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 7231916385199915925512) (lf 6912794663) (lf 6912794663)) (lf 3228009)) (node (node (lf 8486285992611741450374) (lf 9298077834343338311710) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388872717) (lf 1044920335231418382) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727329300533) (lf 7969669061156398088212) (lf 68727329300533) (lf 68727329300533)) (lf 878300893987373086))) (node (node (node (lf 13490004103) (lf 12080930868) (lf 13490004103) (lf 13490004103)) (node (lf 12282405043) (lf 109962706092076) (lf 12282405043) (lf 12282405043)) (node (lf 2056413) (lf 1071947981182058534) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 1153040263003439142) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1946329107) (lf 15033720928) (lf 1946329107) (lf 1946329107)) (node (lf 8389140541) (lf 7896071254737473241142) (lf 8389140541) (lf 8389140541)) (node (lf 942147) (lf 138004682096720) (lf 942147) (lf 942147)) (node (lf 3359035) (lf 140751984590928) (lf 3359035) (lf 3359035))) (node (node (lf 12953313437) (lf 9298077833243826683932) (lf 12953313437) (lf 12953313437)) (node (lf 15369543813) (lf 1130511267736879112) (lf 15369543813) (lf 15369543813)) (node (lf 15638241481) (lf 8560262102494514708488) (lf 15638241481) (lf 15638241481)) (lf 3211639)) (node (node (lf 1044931881915941000) (lf 1144008874627416108) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 15973728458) (lf 85222083919892) (lf 15973728458) (lf 15973728458)) (node (lf 2023543) (lf 6125057705276382412822) (lf 2023543) (lf 2023543)) (lf 1008913529518686238))))) (node (node (node (node (node (lf 90119) (lf 1134993975838007326) (lf 90119) (lf 90119)) (node (lf 15772000427) (lf 1135002774884286510) (lf 15772000427) (lf 15772000427)) (node (lf 130856783528078) (lf 1130531059751780372) (lf 130856783528078) (lf 130856783528078)) (node (lf 17114783987) (lf 1153012774138593302) (lf 17114783987) (lf 17114783987))) (node (node (lf 900812293645844612) (lf 1144013272338382900) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1482805) (lf 138550008840236) (lf 1482805) (lf 1482805)) (node (lf 1826971) (lf 140754334040102) (lf 1826971) (lf 1826971)) (node (lf 17249067201) (lf 882802289357127728) (lf 17249067201) (lf 17249067201))) (node (node (lf 10537312403) (lf 16912769148) (lf 10537312403) (lf 10537312403)) (node (lf 8389107757) (lf 9371846809433940754486) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 17181925456) (lf 1990885) (lf 1990885)) (node (lf 3408193) (lf 140753863868496) (lf 3408193) (lf 3408193))) (node (node (lf 1843357) (lf 9371954881531346681884) (lf 1843357) (lf 1843357)) (node (lf 1646665) (lf 972862740790706184) (lf 1646665) (lf 1646665)) (node (lf 7449960523) (lf 7969633027961332547596) (lf 7449960523) (lf 7449960523)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 138549740724348) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 12886278208) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832672917) (lf 137998776270870) (lf 14832672917) (lf 14832672917)) (node (lf 17249001717) (lf 9076861016248450646038) (lf 17249001717) (lf 17249001717))) (node (node (lf 11610988677) (lf 1144014371850010678) (lf 11610988677) (lf 11610988677)) (node (lf 3691307031) (lf 7527136368864564609070) (lf 3691307031) (lf 3691307031)) (node (lf 16980386013) (lf 1130538758212337712) (lf 16980386013) (lf 16980386013)) (node (lf 3383707) (lf 9076861030542101807152) (lf 3383707) (lf 3383707))) (node (node (lf 100615985488007) (lf 783718704608559132) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592287) (lf 9371864829330008408128) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 1130534364192292972) (lf 7047258149) (lf 7047258149)) (lf 3293515)) (node (node (lf 10773348923200854310916) (lf 6715398556030482104350) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 1130493675819008012) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590605) (lf 1044912086343794700) (lf 139104127590605) (lf 139104127590605)) (lf 92369916755996))) (node (node (node (lf 10000375941) (lf 1144008874291871788) (lf 10000375941) (lf 10000375941)) (node (lf 131404458762415) (lf 1144031964371599446) (lf 131404458762415) (lf 131404458762415)) (node (lf 135804653068439) (lf 1130500274499485732) (lf 135804653068439) (lf 135804653068439)) (node (lf 1040507) (lf 972867685371658276) (lf 1040507) (lf 1040507))) (node (node (lf 1171591) (lf 918844280247222339) (lf 1171591) (lf 1171591)) (node (lf 532533) (lf 139649654702126) (lf 532533) (lf 532533)) (node (lf 1843423) (lf 1130537660042870852) (lf 1843423) (lf 1843423)) (node (lf 3490077) (lf 8707836088069808390212) (lf 3490077) (lf 3490077))) (node (node (lf 172041) (lf 6641611578635998052380) (lf 172041) (lf 172041)) (node (lf 17114325167) (lf 9298122895628379537484) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 8707529810309797806088) (lf 15369543845) (lf 15369543845)) (lf 3408225)) (node (node (lf 10846928735012479320070) (lf 9297978755151535980574) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175328511995280900106) (lf 1071941932861472780) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 17114718439) (lf 972855590743752718) (lf 17114718439) (lf 17114718439)) (lf 10940022812))) (node (node (node (lf 4764917767) (lf 864790095440904244) (lf 4764917767) (lf 4764917767)) (node (lf 11879702701) (lf 8264952087519248678956) (lf 11879702701) (lf 11879702701)) (node (lf 15101272279) (lf 882796796832153638) (lf 15101272279) (lf 15101272279)) (node (lf 2089087) (lf 882796791127900198) (lf 2089087) (lf 2089087))) (node (node (lf 1450125) (lf 1144026466477916236) (lf 1450125) (lf 1450125)) (node (lf 2056383) (lf 112162266251316) (lf 2056383) (lf 2056383)) (node (lf 15101305049) (lf 138005084799046) (lf 15101305049) (lf 15101305049)) (node (lf 3260711) (lf 140751984590918) (lf 3260711) (lf 3260711))) (node (node (lf 121506572181645) (lf 9297978754052024352796) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 698136016694919176) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 7969876220142187741192) (lf 16040911015) (lf 16040911015)) (lf 3309933)) (node (node (lf 97318121824393) (lf 9298167906335885885470) (lf 97318121824393) (lf 97318121824393)) (node (lf 130305886871749) (lf 698140415546802196) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980549875) (lf 882786896194338836) (lf 16980549875) (lf 16980549875)) (lf 864777994370547742)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94569275613228) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 918833291304992820) (lf 59926403964941) (lf 59926403964941)) (node (lf 184724396580940) (lf 1130537656821645332) (lf 184724396580940) (lf 184724396580940)) (node (lf 17114783959) (lf 882787995034877974) (lf 17114783959) (lf 17114783959))) (node (node (lf 7453250302387237781643) (lf 900819985864613942) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 7084360467899201519662) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056395) (lf 138000521019440) (lf 2056395) (lf 2056395)) (node (lf 1157564759124213952) (lf 1153029268558086192) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 12147990677) (lf 17046683715) (lf 12147990677) (lf 12147990677)) (node (lf 12953559197) (lf 117659958689846) (lf 12953559197) (lf 12953559197)) (node (lf 1892547) (lf 1130538760896692312) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 9076861061328427384936) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 783718704742776862) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 1062934733338279944) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 7969732107153134878732) (lf 16040943819) (lf 16040943819)) (lf 3416479))) (node (node (node (lf 2483101701) (lf 810742495423397932) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486540) (lf 963880282695057480) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1098999269854691476) (lf 1130531059885998102) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17249001689) (lf 747687703466000420) (lf 17249001689) (lf 17249001689))) (node (node (lf 13758734477) (lf 918839882200670272) (lf 13758734477) (lf 13758734477)) (node (lf 65424633159703) (lf 9371810776238875213870) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810589) (lf 138001863196740) (lf 1810589) (lf 1810589)) (node (lf 3293449) (lf 1044942872669372484) (lf 3293449) (lf 3293449))) (node (node (lf 819742003734659206) (lf 1008898685977493532) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523341879) (lf 123158187999296) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 140754334613612) (lf 7852564549) (lf 7852564549)) (lf 3244369)) (node (node (lf 95119098552453) (lf 7895990176750040891422) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745161) (lf 1130500272888872972) (lf 57730333745161) (lf 57730333745161)) (node (lf 1135037413930598604) (lf 1044912086343876620) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 819744752848519196))) (node (node (node (lf 13221666949) (lf 878301994572759086) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715651750) (lf 16912810108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108004270019068054) (lf 137999715713060) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056427) (lf 972867685371740196) (lf 2056427) (lf 2056427))) (node (node (lf 96217938911371) (lf 13422362691) (lf 96217938911371) (lf 96217938911371)) (node (lf 1007677) (lf 7527091336166825705524) (lf 1007677) (lf 1007677)) (node (lf 14967038111) (lf 140754334285892) (lf 14967038111) (lf 14967038111)) (node (lf 3440927) (lf 1153049061109858372) (lf 3440927) (lf 3440927))) (node (node (lf 1261056275651919880) (lf 7527055294175667142684) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953575601) (lf 9372081008709192351820) (lf 12953575601) (lf 12953575601)) (node (lf 7047274567) (lf 675614716265152520) (lf 7047274567) (lf 7047274567)) (lf 3539297)) (node (node (lf 96218610196615) (lf 105563719991326) (lf 96218610196615) (lf 96218610196615)) (node (lf 1925323) (lf 1107970729880502284) (lf 1925323) (lf 1925323)) (node (lf 1990771) (lf 140747018469390) (lf 1990771) (lf 1990771)) (lf 1144000075715338268))) (node (node (node (lf 11208302727) (lf 918841538447507508) (lf 11208302727) (lf 11208302727)) (node (lf 106114751766697) (lf 7084369473998944649260) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777865) (lf 91269867634726) (lf 1777865) (lf 1777865)) (node (lf 115457101795695841518534718) (lf 91264834388006) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3422740499) (lf 14362001475) (lf 3422740499) (lf 3422740499)) (node (lf 1400987) (lf 9371909858729212428340) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 17181925446) (lf 843877) (lf 843877)) (node (lf 3359023) (lf 1108015258624950342) (lf 3359023) (lf 3359023))) (node (node (lf 10551960982613777399830) (lf 105563585773596) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940561512599404548) (lf 738675560167014408) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 197919140266084) (lf 972852292208869384) (lf 197919140266084) (lf 197919140266084)) (lf 3178869)) (node (node (lf 128104984289445) (lf 810742502201393196) (lf 128104984289445) (lf 128104984289445)) (node (lf 1062970472097464516) (lf 747682760227078164) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16980549813) (lf 972858889278717972) (lf 16980549813) (lf 16980549813)) (lf 918821190502998046)))) (node (node (node (node (lf 1597573) (lf 109964250382408) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 918834390816620598) (lf 59926403915789) (lf 59926403915789)) (node (lf 1990867) (lf 1130493676490096662) (lf 1990867) (lf 1990867)) (node (lf 16577650871) (lf 82468741365782) (lf 16577650871) (lf 16577650871))) (node (node (lf 42334217805837) (lf 963877534855512118) (lf 42334217805837) (lf 42334217805837)) (node (lf 846776247694688404) (lf 9371756733043346669614) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510321741) (lf 1130522265537675312) (lf 6510321741) (lf 6510321741)) (node (lf 3227907) (lf 1062946276331012144) (lf 3227907) (lf 3227907))) (node (node (lf 3691241495) (lf 1144052856904466556) (lf 3691241495) (lf 3691241495)) (node (lf 16980091061) (lf 139650191573046) (lf 16980091061) (lf 16980091061)) (node (lf 1925283) (lf 1130533264412213352) (lf 1925283) (lf 1925283)) (lf 3293509)) (node (node (lf 417827) (lf 1008898686111711262) (lf 417827) (lf 417827)) (node (lf 57730333745223) (lf 1098963530357309448) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792478797) (lf 792710505600253964) (lf 68726792478797) (lf 68726792478797)) (lf 3359103))) (node (node (node (lf 4630618117) (lf 918828892922937388) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060971) (lf 1144024267790205000) (lf 61026184060971) (lf 61026184060971)) (node (lf 1761367) (lf 1130537656955863062) (lf 1761367) (lf 1761367)) (node (lf 16443580633) (lf 8707655926492527198244) (lf 16443580633) (lf 16443580633))) (node (node (lf 7527046286980775231620) (lf 1008911876090257472) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1107989974220161190) (lf 112161863598126) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826911) (lf 972885282054144068) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 140750642266180) (lf 3293453) (lf 3293453))) (node (node (lf 963870386419851398) (lf 6420241642551826022428) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953575607) (lf 112163608428616) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 1130538762775740532) (lf 16443580645) (lf 16443580645)) (lf 3539287)) (node (node (lf 99517413499013) (lf 7084360459103108497438) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595131529) (lf 137998105100300) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298226494919463764140) (lf 1153040261258608652) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 900805692213452828))) (node (node (node (lf 1006706695) (lf 900827139535339566) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959233624260750) (lf 6715398563727063498796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287348809) (lf 1062939682415673380) (lf 53332287348809) (lf 53332287348809)) (node (lf 114852565098911132447113276) (lf 140748494864420) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11745222791) (lf 1144024269602144328) (lf 11745222791) (lf 11745222791)) (node (lf 1564861) (lf 7527136372163099492404) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 138003205521478) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 127550328799302) (lf 3195173) (lf 3195173))) (node (node (lf 1302683) (lf 9371729701549977747484) (lf 1302683) (lf 1302683)) (node (lf 1153027620231151792) (lf 139652339056726) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449927719) (lf 738665111048454152) (lf 7449927719) (lf 7449927719)) (lf 3309923)) (node (node (lf 100617059360903) (lf 109961766567966) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162635) (lf 85221681184782) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577880275) (lf 6124994653782087483412) (lf 16577880275) (lf 16577880275)) (lf 783715955963707422))) (node (node (node (lf 1122313) (lf 1008905283517022260) (lf 1122313) (lf 1122313)) (node (lf 864788446912544936) (lf 7379562415175108132908) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1827037) (lf 1130531060959739942) (lf 1827037) (lf 1827037)) (node (lf 9445881521099734106302) (lf 972868784883367974) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12013723795) (lf 1135024766928781398) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 139650057355316) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 138004279394384) (lf 942183) (lf 942183)) (node (lf 3178809) (lf 1062968266563715152) (lf 3178809) (lf 3178809))) (node (node (lf 122606218043535) (lf 109961632350236) (lf 122606218043535) (lf 122606218043535)) (node (lf 13490495621) (lf 792718755695558664) (lf 13490495621) (lf 13490495621)) (node (lf 197919140249672) (lf 1044909887320621064) (lf 197919140249672) (lf 197919140249672)) (lf 3309941)) (node (node (lf 1044931881915957412) (lf 963864889532268588) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1062970472097415308) (lf 1130511268542185492) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16980549861) (lf 1153040261795479572) (lf 16980549861) (lf 16980549861)) (lf 963877533244899358)))) (node (node (node (node (lf 1204363) (lf 123156577935456) (lf 1204363) (lf 1204363)) (node (lf 103915728511141) (lf 1135007172930797622) (lf 103915728511141) (lf 103915728511141)) (node (lf 14161584277) (lf 1130511268676403222) (lf 14161584277) (lf 14161584277)) (node (lf 140204310323383) (lf 140747555340310) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10537246859) (lf 12214362166) (lf 10537246859) (lf 10537246859)) (node (lf 9002857884217955877012) (lf 7896026214343152943150) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241755165) (lf 1130533260654116912) (lf 6241755165) (lf 6241755165)) (node (lf 3416479) (lf 140749300170800) (lf 3416479) (lf 3416479))) (node (node (lf 84023517546408279781031942) (lf 7526983236581629083676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9298023808193998979228) (lf 9371846814931498893376) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876069) (lf 1130537662458789992) (lf 1876069) (lf 1876069)) (lf 3227975)) (node (node (lf 1466531) (lf 7527046288075924013086) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 140754333794312) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429788191944845393964) (lf 882782498147827724) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3539327))) (node (node (node (lf 9463472261) (lf 11543085091) (lf 9463472261) (lf 9463472261)) (node (lf 61026049810447) (lf 1135019267558703180) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426780905495) (lf 140754333909014) (lf 65426780905495) (lf 65426780905495)) (node (lf 135256306680024) (lf 7969876235535350530084) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10671480971) (lf 1135012670153392192) (lf 10671480971) (lf 10671480971)) (node (lf 9076653868811560468630) (lf 9298122879135705120814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523604055) (lf 1062957274601717828) (lf 8523604055) (lf 8523604055)) (node (lf 3424537) (lf 1098986069003206724) (lf 3424537) (lf 3424537))) (node (node (lf 5972877333) (lf 7895981168451274506268) (lf 5972877333) (lf 5972877333)) (node (lf 12819292335) (lf 138551887888456) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 5534689829625983565832) (lf 15906676933) (lf 15906676933)) (lf 3490139)) (node (node (lf 8412490009117514285188) (lf 9297969747952281223198) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127556839309448) (lf 1044920335097200652) (lf 127556839309448) (lf 127556839309448)) (node (lf 69826438291503) (lf 1153012773601722382) (lf 69826438291503) (lf 69826438291503)) (lf 918841536836894748))) (node (node (node (lf 1543626759) (lf 1135002774548742190) (lf 1543626759) (lf 1543626759)) (node (lf 167129056133164) (lf 7084360466799689891884) (lf 167129056133164) (lf 167129056133164)) (node (lf 15101272279) (lf 1130537657895387172) (lf 15101272279) (lf 15101272279)) (node (lf 9445872513900345131196) (lf 9076861023945032040484) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1171593) (lf 13691805772) (lf 1171593) (lf 1171593)) (node (lf 2056381) (lf 7896107282434980642868) (lf 2056381) (lf 2056381)) (node (lf 1585320401457315920) (lf 138004547862598) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326245) (lf 17180524614) (lf 3326245) (lf 3326245))) (node (node (lf 10478164980977407000588) (lf 7084369465202851627036) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 680003) (lf 9372081019704308629600) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 792708305905909768) (lf 16040927463) (lf 16040927463)) (lf 3309929)) (node (node (lf 8486322021408760414342) (lf 117658348077086) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132727140365) (lf 1130531059349127182) (lf 51132727140365) (lf 51132727140365)) (node (lf 1675403390463279156) (lf 8707538824106122330132) (lf 1675403390463279156) (lf 1675403390463279156)) (lf 819744752982736926))) (node (node (node (lf 11342520453) (lf 12080144436) (lf 11342520453) (lf 11342520453)) (node (lf 12148170899) (lf 112161729380396) (lf 12148170899) (lf 12148170899)) (node (lf 1810587) (lf 1130534359494672422) (lf 1810587) (lf 1810587)) (node (lf 17249067261) (lf 9076861025044543668262) (lf 17249067261) (lf 17249067261))) (node (node (lf 29139004465171) (lf 15033172035) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094074925) (lf 105565330604086) (lf 4094074925) (lf 4094074925)) (node (lf 548899) (lf 134150821412944) (lf 548899) (lf 548899)) (node (lf 3391803) (lf 1062977062656868432) (lf 3391803) (lf 3391803))) (node (node (lf 15100797085) (lf 117658213859356) (lf 15100797085) (lf 15100797085)) (node (lf 8412634141899923931268) (lf 85221278531592) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241449) (lf 8707836055084459556872) (lf 15638241449) (lf 15638241449)) (lf 3252619)) (node (node (lf 1400875) (lf 810743601713020974) (lf 1400875) (lf 1400875)) (node (lf 14899822734) (lf 137998642053140) (lf 14899822734) (lf 14899822734)) (node (lf 69826975260759) (lf 738672807629848598) (lf 69826975260759) (lf 69826975260759)) (lf 10940039198))))) (node (node (node (node (node (lf 548871) (lf 1135014319085289502) (lf 548871) (lf 548871)) (node (lf 11745452171) (lf 1144009974139043886) (lf 11745452171) (lf 11745452171)) (node (lf 53331750395977) (lf 1062934734143586324) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880279) (lf 8707655918795945803798) (lf 16577880279) (lf 16577880279))) (node (node (lf 1006739467) (lf 1144013269854871604) (lf 1006739467) (lf 1006739467)) (node (lf 3557072917) (lf 139649520484396) (lf 3557072917) (lf 3557072917)) (node (lf 1728715) (lf 882802294390292528) (lf 1728715) (lf 1728715)) (node (lf 17249050849) (lf 7969876242132420296752) (lf 17249050849) (lf 17249050849))) (node (node (lf 12147925139) (lf 16912449603) (lf 12147925139) (lf 12147925139)) (node (lf 8389107741) (lf 7896125297933001785398) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 1130531064315183192) (lf 1876163) (lf 1876163)) (node (lf 3473729) (lf 9076861052532334362712) (lf 3473729) (lf 3473729))) (node (node (lf 15101075613) (lf 138548935098396) (lf 15101075613) (lf 15101075613)) (node (lf 44535120453701) (lf 1130522262853320712) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 7969669056758351577100) (lf 16040960235) (lf 16040960235)) (lf 3219847))) (node (node (node (lf 1089541) (lf 139649252352126) (lf 1089541) (lf 1089541)) (node (lf 6936768500368374268044) (lf 1135012670488936512) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16443285653) (lf 972862741730230294) (lf 16443285653) (lf 16443285653)) (node (lf 16577896681) (lf 1153052356557783062) (lf 16577896681) (lf 16577896681))) (node (node (lf 13758472325) (lf 1144014369366499382) (lf 13758472325) (lf 13758472325)) (node (lf 7986405415) (lf 7896071250339426730030) (lf 7986405415) (lf 7986405415)) (node (lf 15101304989) (lf 140749300785200) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 1153052358302613552) (lf 3178761) (lf 3178761))) (node (node (lf 118208171532423) (lf 819747501627588636) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523358271) (lf 117660629778496) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 1130537662727225452) (lf 7852630117) (lf 7852630117)) (lf 3391821)) (node (node (lf 10773348927598900822020) (lf 7084333437505344225310) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333810761) (lf 747682759690207244) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104127590573) (lf 1062926485121712140) (lf 139104127590573) (lf 139104127590573)) (lf 774708756574732316))) (node (node (node (lf 11074117765) (lf 810743593928343587) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971431) (lf 15033761888) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568621101266) (lf 882795697320525860) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2072827) (lf 1044925280483328036) (lf 2072827) (lf 2072827))) (node (node (lf 11745353871) (lf 918844288233209928) (lf 11745353871) (lf 11745353871)) (node (lf 171528109342772) (lf 9372080992216517935150) (lf 171528109342772) (lf 171528109342772)) (node (lf 17114603743) (lf 1130538759554515012) (lf 17114603743) (lf 17114603743)) (node (lf 3522845) (lf 9002983993249698086980) (lf 3522845) (lf 3522845))) (node (node (lf 5972860937) (lf 6715398554930970476572) (lf 5972860937) (lf 5972860937)) (node (lf 17114325151) (lf 123158993305676) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 1153002877594271752) (lf 1892455) (lf 1892455)) (lf 3440993)) (node (node (lf 10847144907794593103878) (lf 9371765731446508404766) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679563) (lf 1130534357749841932) (lf 1679563) (lf 1679563)) (node (lf 16040911023) (lf 1044913185855422478) (lf 16040911023) (lf 16040911023)) (lf 10469531676))) (node (node (node (lf 4765048839) (lf 900818892459933748) (lf 4765048839) (lf 4765048839)) (node (lf 106114751783081) (lf 98967589650476) (lf 106114751783081) (lf 106114751783081)) (node (lf 14564384969) (lf 1130511269750145062) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902529118) (lf 882796791798988838) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1450121) (lf 1144026463994478659) (lf 1450121) (lf 1450121)) (node (lf 1466539) (lf 9298077846437966217268) (lf 1466539) (lf 1466539)) (node (lf 17248821469) (lf 135250333057094) (lf 17248821469) (lf 17248821469)) (node (lf 3309863) (lf 1062977062656868422) (lf 3309863) (lf 3309863))) (node (node (lf 8117414155484147122316) (lf 9371765730346996776988) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953832472922519257092) (lf 698139315229851656) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577781927) (lf 8560172030501967134728) (lf 16577781927) (lf 16577781927)) (lf 3285391)) (node (node (lf 128104984289447) (lf 138549069316126) (lf 128104984289447) (lf 128104984289447)) (node (lf 112713566560397) (lf 1130485979774369812) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662517) (lf 8560172037099036901396) (lf 16443662517) (lf 16443662517)) (lf 878307491057238046)))) (node (node (node (node (lf 1106053) (lf 98967322124340) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 12080971828) (lf 26941055082509) (lf 26941055082509)) (node (lf 184724396580936) (lf 1130538756333289492) (lf 184724396580936) (lf 184724396580936)) (node (lf 17114783927) (lf 882787995705966614) (lf 17114783927) (lf 17114783927))) (node (node (lf 1155085) (lf 900827140072210486) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 7527082325669036064814) (lf 99517816152213) (lf 99517816152213)) (node (lf 1663131) (lf 96767425773616) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 96762392526896) (lf 3162371) (lf 3162371))) (node (node (lf 12147925125) (lf 17047249022) (lf 12147925125) (lf 12147925125)) (node (lf 16980123837) (lf 9371909859828724056118) (lf 16980123837) (lf 16980123837)) (node (lf 1892515) (lf 140751985139800) (lf 1892515) (lf 1892515)) (node (lf 3178821) (lf 9076870070726705397868) (lf 3178821) (lf 3178821))) (node (node (lf 303139) (lf 810740302507048990) (lf 303139) (lf 303139)) (node (lf 48933703852103) (lf 1130533257969762312) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943787) (lf 1153011673955860492) (lf 16040943787) (lf 16040943787)) (lf 3473789))) (node (node (node (lf 4630585349) (lf 819749701120606252) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 1008916278968844360) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098997070428668052) (lf 1062934734277804054) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16577798361) (lf 792723699068698660) (lf 16577798361) (lf 16577798361))) (node (node (lf 95118293049477) (lf 963875884313002048) (lf 95118293049477) (lf 95118293049477)) (node (lf 100617327796375) (lf 7896107279136445759534) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353229) (lf 107762542051396) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 1062957271447289924) (lf 3326217) (lf 3326217))) (node (node (lf 963857191810515078) (lf 11275567132) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228243487) (lf 138551351017536) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 1108016360619688046) (lf 7852564517) (lf 7852564517)) (lf 3408215)) (node (node (lf 125905692598437) (lf 95668115193886) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527523827993837576) (lf 882790748511567884) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1135037413930598572) (lf 1062926485121794060) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 819740898585133084))) (node (node (node (lf 13221798021) (lf 864786796906020910) (lf 13221798021) (lf 13221798021)) (node (lf 8781442908838841073806) (lf 17047027838) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1108007568621101206) (lf 1130522264732368932) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2072701) (lf 1044925280483409956) (lf 2072701) (lf 2072701))) (node (node (lf 11745222795) (lf 13423370312) (lf 11745222795) (lf 11745222795)) (node (lf 516123) (lf 100067638165556) (lf 516123) (lf 516123)) (node (lf 2089183) (lf 10402529350) (lf 2089183) (lf 2089183)) (node (lf 3490079) (lf 9076861041537218084932) (lf 3490079) (lf 3490079))) (node (node (lf 237595) (lf 7895990175650529263644) (lf 237595) (lf 237595)) (node (lf 17248559295) (lf 123159664394326) (lf 17248559295) (lf 17248559295)) (node (lf 7047274535) (lf 7969669054559328321544) (lf 7047274535) (lf 7047274535)) (lf 3162467)) (node (node (lf 100616656707719) (lf 9298023791147809767454) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663115) (lf 1130538755796418572) (lf 1663115) (lf 1663115)) (node (lf 7986913395) (lf 9076861011850404134926) (lf 7986913395) (lf 7986913395)) (lf 1144021518205829148))) (node (node (node (lf 10134610055) (lf 963869287243235380) (lf 10134610055) (lf 10134610055)) (node (lf 11879686313) (lf 7379517379178834346028) (lf 11879686313) (lf 11879686313)) (node (lf 778333) (lf 137999850012710) (lf 778333) (lf 778333)) (node (lf 141304358953199) (lf 972868784883286054) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (node (lf 2056363) (lf 123157382692916) (lf 2056363) (lf 2056363)) (node (lf 942181) (lf 118757658394704) (lf 942181) (lf 942181)) (node (lf 3178801) (lf 140753326932038) (lf 3178801) (lf 3178801))) (node (node (lf 10551960982613777399822) (lf 9298023790048298139676) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13758963909) (lf 1130493675550572552) (lf 13758963909) (lf 13758963909)) (node (lf 1621353597059760200) (lf 1044909887320539144) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3195253)) (node (node (lf 128104447385737) (lf 819749701456150572) (lf 128104447385737) (lf 128104447385737)) (node (lf 990904631520952460) (lf 1130494775867523092) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007269) (lf 1044916484390387732) (lf 2007269) (lf 2007269)) (lf 918841536971112478)))) (node (node (node (node (lf 1204359) (lf 112161461657676) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 963870387090407478) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728659) (lf 747682760361295894) (lf 1728659) (lf 1728659)) (node (lf 140204310421719) (lf 972859988790263830) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9887652997285959254020) (lf 1008906383028650038) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1098981675319574692) (lf 7084369475098456277038) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8389402717) (lf 1044931880975925296) (lf 8389402717) (lf 8389402717)) (node (lf 3293443) (lf 140749300088880) (lf 3293443) (lf 3293443))) (node (node (lf 5838725143) (lf 6346391615862070296604) (lf 5838725143) (lf 5838725143)) (node (lf 12684992669) (lf 9372080996614564446262) (lf 12684992669) (lf 12684992669)) (node (lf 1990851) (lf 1071984265065775208) (lf 1990851) (lf 1990851)) (lf 3342661)) (node (node (lf 1351843) (lf 11275583518) (lf 1351843) (lf 1351843)) (node (lf 48933166964745) (lf 1130537656016338952) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792429645) (lf 7969786150348663422988) (lf 68726792429645) (lf 68726792429645)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 918841537910636588) (lf 2483200005) (lf 2483200005)) (node (lf 26941189316623) (lf 963882481718313036) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426915254343) (lf 1107970730551590934) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248887001) (lf 1153018272636338212) (lf 17248887001) (lf 17248887001))) (node (node (lf 1171471) (lf 12886237248) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161174) (lf 9298077843139431333934) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510338135) (lf 1130522266879852612) (lf 6510338135) (lf 6510338135)) (node (lf 3162383) (lf 972885277557784644) (lf 3162383) (lf 3162383))) (node (node (lf 7896026205551422750854) (lf 6641602571436743295004) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575599) (lf 117661166649416) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 140754334679156) (lf 15638241477) (lf 15638241477)) (lf 3359067)) (node (node (lf 125906229502117) (lf 7527082316872943042590) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906121) (lf 85221547048972) (lf 128107668906121) (lf 128107668906121)) (node (lf 1135037413527748780) (lf 9076861010750892507148) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 900827138327379996))) (node (node (node (lf 1543577607) (lf 918829986595848227) (lf 1543577607) (lf 1543577607)) (node (lf 1450033) (lf 7895990184446622285868) (lf 1450033) (lf 1450033)) (node (lf 6510288983) (lf 1130533259848810532) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719085) (lf 8560262117887677497380) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745353871) (lf 963882476215304259) (lf 11745353871) (lf 11745353871)) (node (lf 1548467) (lf 105565196386356) (lf 1548467) (lf 1548467)) (node (lf 12986944728738600517712) (lf 127553751547974) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227941) (lf 129749620490310) (lf 3227941) (lf 3227941))) (node (node (lf 1269907) (lf 7527082315773431414812) (lf 1269907) (lf 1269907)) (node (lf 565315) (lf 9372081014206750490710) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 1153011673687425032) (lf 7986798663) (lf 7986798663)) (lf 3178857)) (node (node (lf 127005875364007) (lf 7896125284738862252062) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 137998239318030) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224480056519836713138) (lf 6493929535256949604372) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 810737553727979550))) (node (node (node (lf 1188989884648439812) (lf 1008905279020490804) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1466419) (lf 105564659515436) (lf 1466419) (lf 1466419)) (node (lf 1810643) (lf 1062940781927301158) (lf 1810643) (lf 1810643)) (node (lf 9445881521099733975230) (lf 1062940778772955174) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7748434236364146507923) (lf 1144031961552699459) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 9372080995515052818484) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 129752774836304) (lf 843843) (lf 843843)) (node (lf 3211577) (lf 1098997064119550032) (lf 3211577) (lf 3211577))) (node (node (lf 8191210140077751713934) (lf 7896125283639350624284) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15369609413) (lf 1130500272620437512) (lf 15369609413) (lf 15369609413)) (node (lf 15638257865) (lf 1062924286098538504) (lf 15638257865) (lf 15638257865)) (lf 3342709)) (node (node (lf 1044928033423917192) (lf 1008900885806055468) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040681615) (lf 85222083837972) (lf 16040681615) (lf 16040681615)) (node (lf 16980549813) (lf 9003074038853966594068) (lf 16980549813) (lf 16980549813)) (lf 1008895937332641822)))) (node (node (node (node (lf 1597579) (lf 123158389915744) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 1144014372185554998) (lf 97318390243469) (lf 97318390243469)) (node (lf 16443449541) (lf 85222218055702) (lf 16443449541) (lf 16443449541)) (node (lf 140204310192311) (lf 8707836062781040951318) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11610988683) (lf 13087719478) (lf 11610988683) (lf 11610988683)) (node (lf 1098981675319459988) (lf 100067235512366) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8389369885) (lf 1130534360165761072) (lf 8389369885) (lf 8389369885)) (node (lf 3449251) (lf 8707836077074692112432) (lf 3449251) (lf 3449251))) (node (node (lf 100615985488019) (lf 86871887822876) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 7896125303430559924288) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 1108013062084804712) (lf 7315726437) (lf 7315726437)) (lf 3293511)) (node (node (lf 1351717) (lf 94568603549726) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 698139315498287116) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639757) (lf 7969876222341210996748) (lf 139104127639757) (lf 139104127639757)) (lf 100066497421366))) (node (node (node (lf 10000343173) (lf 11544059948) (lf 10000343173) (lf 10000343173)) (node (lf 61026049777679) (lf 1008923975550238806) (lf 61026049777679) (lf 61026049777679)) (node (lf 103366625961301253300994070) (lf 747687708499165220) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140753999036632) (lf 8560172045895129923620) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 11745222795) (lf 1135012667535679552) (lf 11745222795) (lf 11745222795)) (node (lf 4362526773) (lf 9371909855430677545006) (lf 4362526773) (lf 4362526773)) (node (lf 6376054815) (lf 1130533261996294212) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 1107993268392165444) (lf 3375389) (lf 3375389))) (node (node (lf 188425) (lf 94568469331996) (lf 188425) (lf 188425)) (node (lf 12819292319) (lf 139651399532616) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 666607516339306504) (lf 15906676901) (lf 15906676901)) (lf 3539291)) (node (node (lf 8412526037914533249156) (lf 9371756724247253647390) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1044953874296242312) (lf 1130531059214909452) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1648378493627318318) (lf 1153018271159943182) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 963856087936163868))) (node (node (node (lf 2617368583) (lf 1144009973803499566) (lf 2617368583) (lf 2617368583)) (node (lf 167130062790700) (lf 7379508371979579588652) (lf 167130062790700) (lf 167130062790700)) (node (lf 14564384969) (lf 1130538757407031332) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345000124) (lf 1153051257985663012) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11879440521) (lf 1135019267223158860) (lf 11879440521) (lf 11879440521)) (node (lf 1564851) (lf 109963242962996) (lf 1564851) (lf 1564851)) (node (lf 1585320401323098192) (lf 130852286480454) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162407) (lf 1044953867785797702) (lf 3162407) (lf 3162407))) (node (node (lf 10478164998020038606868) (lf 7527091322972686172188) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1614019) (lf 139654889193596) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 8560081958509419560968) (lf 16577798375) (lf 16577798375)) (lf 3342697)) (node (node (lf 8486322024707295297670) (lf 9298122870339612098590) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162573) (lf 1062934733740933134) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980549875) (lf 738671708118220820) (lf 16980549875) (lf 16980549875)) (lf 819741998096760862))) (node (node (node (lf 13490004101) (lf 13087703092) (lf 13490004101) (lf 13490004101)) (node (lf 16308936883) (lf 9298077842039919706156) (lf 16308936883) (lf 16308936883)) (node (lf 1827027) (lf 1130537658029604902) (lf 1827027) (lf 1827027)) (node (lf 141304359002337) (lf 1153051258119880742) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 3557007381) (lf 15033983072) (lf 3557007381) (lf 3557007381)) (node (lf 4094074909) (lf 9298023804341949300790) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 138005084799056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522875) (lf 1071986461069115472) (lf 3522875) (lf 3522875))) (node (node (lf 1581215) (lf 9298122869240100470812) (lf 1581215) (lf 1581215)) (node (lf 12027736550504451858498) (lf 137997836664840) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638012073) (lf 1153040260990173192) (lf 15638012073) (lf 15638012073)) (lf 3277175)) (node (node (lf 3154485291) (lf 819750800967778350) (lf 3154485291) (lf 3154485291)) (node (lf 15973564558) (lf 972862741596012564) (lf 15973564558) (lf 15973564558)) (node (lf 69826975162455) (lf 6494001593950499291158) (lf 69826975162455) (lf 69826975162455)) (lf 10603749406))))))
set_option maxRecDepth 524288 in
private def p27150 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18d47298e510b9e0dac04281e91c5a019c81c8fe886d7009c021803f1c76377c296828b06d61a642ee507d9bfa41f41db908382863932840c0e71c6141fe1858226a0fb390c6fe8065028604ec7268ddf0c5e00fc729808503d241a4716444d8c2a113283dd03720f302ec35c871ca027121c24084468d27156c033819106b208dc04381c720261b8437481690f0e1c043498721070610d4800812f1bbe03ac018800ca0ef38b407380dd1c6236ec11b8a131402400c19e82e7049541d606e8dba8ddf1bbc36f50738552180a279c4f309da0a940e45071890e111a833c35f0092419a82fc4210846417c71d506fa06e40bc7f4506d878e10027f4c1911fd141ae2c1859aa0d30d641569019208240be817871ea0cf0fac1be50658992124281cd0390dd1418e1ab836aa0c3154c1c0505f8a5a394282ec05b0701416e302851aa0b3016c81b505789da3f42828d0511c9d415638087808ea31e1c3a884fe8e2b06640ee46998d321c52829c6030ef31db43c28778a0a3113c827c6371ca9413672886311ca9412e0c880591fd315647f45049886a0a84099504786ae00bc1b55045a06a394a7edc6c10d951c467ed8710a08700bc81150418322156c0e4503f88420dac71d503d805e00ac6ef84211c7540ee11b81c6a0731c043908670a06f0d642ab8437070540d63158e548ebf1d7c374503382320e0a38dcf510e35406e3c3901aa06304fc6fe502f8e821b9a816d0270ae140ae2b890298702409e7e48756a04b08e40e3502386ae14b41b550218d5e1c043908380889f052c726444d889a11fc227501f8826112a80ec5d10a82146a80dc71106d50a7e156829e8ebf1c043af856ca033155c21e8382a02f1d0435642bb80d6021215cc2b905be0aea7dec18f1f790a7e0c8829ea02b064415381c91faa15ca809c191046e071c05c90118dc61ae63be86b8801f003c097429f8a9e018c0e4429b853e0b5c14d500f82a2191425c83330cd23c740b64f578992111a3c7c3451ead04d623d8475068219da098c135002e04c233ac60f0ce906e60cb804703711dae19284bb1f5516de1e383fc8b6703bc08845038b6e140c2d9421984321e3c375c76b0dd540362a68570a0171c6433850098a8a0702803c41d092140162c385caa0070cf4159500181de04ba7ffc5010a06172a7fec7010ebd3fee29e8f469ff31e1438c8380834b063c019821503493fde08682989feb06640efc56703bd3e9e19b8fa68dff0b4c38686fe9fe710542eb4ff19fda1c6a7f7c7591fdb1e1c3b74feb8336080c012466f8cde172a7e8c05b1fa13fa615381c89fcf006428d46718ab60e061ac8380848b091433885ca9fcb0d6403383829fc71b643b9c7670ee53f8613d82f29fbf06642b2851a9fbb1c2c35346d580ee1b547edc7870d513f663ad86f38efa1bca7ebc56f038e3f5638587568ddf1e143774fd39f921ca27e8c35907023f3e03b87190f0a1a9a7e6c3ab07222dfa7e5c20104951e2e1438c0c8d3b1e2c34e874509b10da61ab83689f931e1438c4fc788fa123c1f74fc5854e284a7e1c18f03493f061ab8523073a0da27dfc6b30dad3ef61438525006e069a7ddc523074215c27dcc5f70cbd3ede26983470cf13eae7d584d89f6b12a41b783ee9f671924265861f0ced3ec60a8832b022a05b27c1c3231f0517962f2851a9f5f0c142cc86529f5b136c7d5c34b1f531d243a587089f4f080413182509f4b191c25585eb0cc53e8e19d86789f4311047cfc69f0d99198625786609f3b0f3432684cf0b8219e417085909f37191c32f86610ba214ec28d4f998c92181433b847f0bad3e5e26d866b1f2b1e543a146bd8f061af27c9c3450cf53e4629c81e30b013e3e2a485729f1b14940d24675868219d27c5c28305e53e2625483f09f0f17cc31e4f8584f60ad27c1c2fb06953e063c287569ee7054c7b94f7f81de04ca33dc6490cf51be63b386f89efb0d7c0cb804f00493dee20984908eeb12a424846998d321dd27bcc6dd0eb13dde2a2804f06f93dd63a087148dbb1e1c36a40f181e20bca34dc69b0db902360ac808c9ee7124416e81669ee3128c7aec3c707dd1b267ae86c89edf16e412846a58d921a947b6c74309b53dae29f85b09ed319240ef85650ace19ea7b3c56703b93d960cc81de81eb03d40964f6381de04b27b0c20104c209427afc0d704a13d763cb87429eb7042c08280249eb312a42154f578c92133c2e486789eab1c4c359c77d0d651d8e3be87629ea7191c3304f518f0e1c427a7c6c10e891cce79087448e631d2c399469f8d3e1cc27a6c7150e821b6a7a5c30b1e7919d632486749e931c443c387589e8f161c2d74f45840209327a1c6a10f213d0604785931e793cfe0cd819d05e53cf6100822c9e770f2c2484f398c8e0c642d586629e4f190c7934f378e0a1b063c686c09e6b06ac18882269e670d841b184909e6303e42ec842c9e5f09ec796c20106220bca795c14f093e057a794cf210e093c9e24f86508e9f1b4c385c7850dbd1a8e351870a8d231a443a784fe8ddb1e5c3764f2581de0092791c41308593c863c6878a9e3f1e5c3644f1d8f361b3e3a586ce8f2b1e5c3ca4f1b811e08b278cc31104511b163ca87970e051a8635086c489bf053c24c82f902bd13760a884bb064a05b2237c4df08de137278bc59105da124278ac3cd07f5) (q (ReplayFast.packedGroup 6 0x3f4c2074fb38ce240bc7b34faf87b63f0271fc391070e38fa7c0c0611f011ba637486709f470e04813904e9f2f14f41be4f938afa18bc31a85d70a353e4623f848707f93e3619e82b49caf02ec80881c68f1b1e3472283911cad3e06338855b046e1ba639086e9038d3da62b281da9e2f3c5c72283871c793c5e1cd838f1c711e1e23a87868f2f13142db478d874e0e3c723478788f20ff23c2c35f1f2d1e0e2a790148eff153c7eb477d8a3e15ba3b3c54f212d0ec61d890768eab06647b447538c9a3c5a3a5c395209d10ce153843289e7018c279474986be40723a0c06720d11cfe1ac90188d27019c349473d831e3e32386c6431f5d19563238fb882bf053c0af416f82a205ba1b6c6430ca9068e0c781a28353063c0d441a1831e06820d3c18f034d05860a7816082bb053c0ae436786ae0d9a0e2c35706d905b60a8816c82d705440b54191832207121c1c3590705071e0c881c68cdb191433646698c8a19a2333c6450ccd194632186508ca7190c329466b8c8a19aa368c70d0da11b1e38686c68dfb1d2c37e47018e961d22357c7010d5d0f163a083c48d2f1d0434b471f8e821c7a35ac7410d691c8e3c187228d2b1e3434a42d38f1a0b4a393c78d0e4d1c963cb87248e771d9c3bf472d8efa1cb2358c7870d611a3e3c2868e89ff1d5427f47398ea613fa239c73f08e51cde39d84728e4b1cdc23946fd8e7a11ca34ac73908e50f1639283c485a71bf4169400d8d2a0032347c68f00191a5e34b800c9eef01848304f6780ce410279cc39720b13cbe0cb90089e4f192c7f941a58a560692338c0670ce1198632386609cab19247d14e538ac23e4207bc15701ed175e32585d68ce7192433946778c9219da33cc6490cf1076e0cc81da82cf054c0b341c1832e07020dfc197037d06ee0cb81ba837b065c0de45918c9a164232fc6470cbd1976323865c8cb7191c32d417782aa05da331c6470cc539461838f2686fb0d7c1be4e4d80e63d9a721c4cf1f2538ee1a08fb29c5b19247db4dfd86be3dda6efc4af1e711ab617382e1056902e63568e430172018483a437f8a9a0d64816837e9b77104c223476f8b9e177205ec0bd00491b7e1d08fba8d3317ac34642318cb21a320e4c54f03223f540e4422b84560b64118436b81ce07d20eec54d20923e0480640b986d6393434c86ad0172077436f8dfd00d6390c2a6836b1c9a0e5407790490f0a1d5c84246df83ba390c1b58e4d072a02e409e86df1bbe148429190068e3314f483346df832215341ac900d0eae1e1436f87192066072235bc33d1e5d0dae35690810172070c0ee8e430d5a15ac12b81f50d6e0e2c71d909106d637f235bc1dd21161ada05cc1dd1c86153405c83950716393471d908b083e39442108ddf051639543168e530b9e1dbc3c38d8b8eb215b205cce2d0172377c7218d8b1c9a050c6fe80ef213a1c7c3a0875d213e07726c5cddf20be077435bd09b1c8502e671686ad1c86077409d81491bfa393484590a103be0ac42218233026240340b481710eae36ec3c280e30d6e02e46c5508ba1160772850ce531caa052472681dd1c8618cc72885210516413c2e787590f0e1dbe3b785dc8dd31c04374504983220d6436f8719039241241c1509f8a9a421284ec6ad00da07741ca854d06b20e0c81b84351ca60ac4099509b8a9a40aa84cc3c707e13f5e0c882391fad424602183b305753c562c38f149f7700e48488fbaa12f3fa47eacfd50ae13d9e0cc82b11ecd42562438450a1270f1c1fd50859f76413c803d0851c7535561ac8d54884b109480350918eb2406e1ab85232035423e0c881c8a1171484845508d8a9a4082845ce510a46107c71d41df80e6066415881dea11315341c0508782c60442842c4271ca141f60678024a0a312842754d5588720e0a356cd5502961ab2812c19120491ab66aa81451c9a35547218ddf00b607741cc842120be38ec356900ca09f148480650298a9a40a2356c02f0eba1d043568076a09b3d248064ffd8d5e3ff42b750359ffa1aba7c9c5c91f253e5e026837d084a420a219c0590865393e25c8f9683bb41446aa904f1c9a077403581431bf90dae210836a8ec31e1c3b041dd9c86413c0ee8e4d071238ec7278385072e355483e8e2d00ce156c81a8e53086e0a9c7f486e90e021e0430185cf209940d681a8e4ea1070f1c248507d8086100e0f4808487ff0ffc2408402a09f413c727507b8a5a177283bc04301094156109852907c241aa05cc08701714116377825c8ed300fc04245bf8b7e1ba438087688eef1ba42ee87010eed40f60b8812ea077133c79946fb8f2e1bec16943f589520fd2227c57d0a3507760ee844f1c9d40e6072822ea063064481d500b898a13aa227c44f00d637f4841806d00d60edc03c8e2d1bfa0a9483b444f9c863554805844e8d771c0435d500b80a640c40398e2d207a0d640a28ddf20161e143879038a07f14cc2c385b0a073417c81f4e3189da0e02349c2a5208110ce2ac8fe90b9e180c82a86e886d704ec6ef41dda0a235547278e4320fa0dac2bf8577076e39340ee8e2d01c61a4c6c5442f885e11dc219469381ce037471886931b7507760cc81dd03b60ac41198e5301c6362c06e8dbb00c2021c83d436b9c860dac81c8e2d06d63934822906f80ce41ba81cce4d03d2021401f86998292377a1b5c3590c5e) (ReplayFast.packedGroup 6 0x156c0e346d58daa3eda786c40f21f236023a5c40f1b0243e47768f0d0a9a103c6c08399204200bc767802b1bf20e04786871f0eba10843a55021881e360478683990a9a40848204f6980e242f2783c02d0daa44026e7c40f1b02373c86e8eec9b9f3bb42078d811b9e37e40158f0f013213cc73e8e258ab63f426e7cf0f1b9e02642798e7d1c4a03bc2ad840f1b02016404c8171207a3d8c21a82a120c13896787809909e639f48168e249b9f026403790e089e701c47b4409989e6437c2078d811b9e01548338ecf005e01dc35486b121d2056c0b18db7010e02641ed8f0089e7437c2078d811b9e01548338ecf005e01dc3548f5121d213cc02590f689e7437c2078d811b9e01548338ecf005e01dc3548f5121d213cc8618e5d20c60a4c2968f1089e7437c2078d811b9e01548338ecf005e01dc353870b0d523d448748f071cfa16cc71284f320c5419e87790e89e270a1c0d04f07881e36047898e5d005a373c02a90f50d521b748798f11029605148338f06a18714c48614f13881e36047898f0d1a5634a40f190e12196012c87350ff8096150c14981be9e273c4c2078d811b9e015488190ff1d9d440e2078d811b9e0154789840f1b02440c882c07721b7405c86d5103881e36040158df921df108487751018a4a3eda87fc02f0a4643f603b8fd70d513ff62a68399005a14947fe50e1a1c238927aac5250a923d547db50fb8052015403b50f980b63bb2877d0ef1e0d433e0148076a0f300a42a48ffd9ffa01da789c40f20f23602787cf131e1a103c6c08f0f20f30eac7805041881e01dc6c0502b808a058c2d98285219e418a787ceed1e1e3c4c7868549081e360402d8fd1004e00bc0158ecf1bf23c0481590410a4241e41e0474b884e3c1c3a58f10a057152481550f79cba14c483150258aaa4092879c28921e543d62078d8100ee437e86f8eeca1e714bc0d34f13a1de3c4a878c38d070143be207814b1b0140462989010a1db154c0148fd09e273c4c783459187921642875c27b056d43a66fc840f028a3602873c1451bf1439603b8fdd038d0d9e7a88366a1c71c7c1c050cb80e6432a870c40f027e360286fc40f1b0243761c98f00a1b30e442b74e5780be395a7dbc033041e3f0a207cfb7081e3c3283cc4231e213f6603182a5211d3ede7768fd91f6d419e2118df8a067150c0df440f881e3c4e31b8f129fb30e447804f7980760e2c0d38f7920193f5612e8fd90ae53e0602080848e530c4479e440f881e39747838eed0e523c341ca80e31faa078473e906701ce3e047524fd59faa103c72e80411b6e40cc0df831120f140ce7838eed0e523c341ca854d2066103c72e80410a8a150c7678f11006a408c3878fc91aaa0aec71250799faa039c79e8f071dda1ca478683952066103c72e80411d4a436473e907920cd43660368084a0f308dc50047299dda3c1c394838f1e011ca68338f01081e39740f780410a7206fc7ea8eed032e039c071806106223a946db822d010e0b9c10290791e1e15743948ecf06be146c2f98f269fab40cc776840f1cba010478380dd01c6373c7808db700c20e3c7ea8f0d03de435629c81bc9fab15341c087290e3a3b3c3968fd51bf940ce7769033010601ec1c2840f1cba01040738ea51a5634a41dc90cb1cfa3e04833c0dd1b9d40ce1c283b51e1a3ede2a680dd1b9e01848194f558dba1d642b7440f81ba3c040738ea521aa38946e78f551e0e103c776838f1f0239f483383b51f6d419e0358043010a07a47dbc4571e1a14941bf440f881e0184776440f9f6e103c86c8f0c881f3c1c1d39067081d436e3ae8572a1b3413c25483c721af038c1f85065882641927dbc385076a3bb47db8f0ca1ab050c78350d3895242627aacecf007614c478380e71d4a03740718dcf1e0236dc1cd820f07b6021c7aa50d1807614c48318287219f1c5c34d81a6a19b422c2b750cb8ac214e438a81db037e1adc0de50c98a8a06fa863c54503794316264906ca18700ec83150c18ab6019c11c86e8a09b148c8268faea17f3d741e3847507f541062a6839107021c747e4872d0eae410285ec2490aca3d927b4c2491ed138fe71f8faea1770cfc15b4d5580ca355285cc3d30b5938c619a83548e5300d41ed87288e57136434a87448e53102c39587291ea23f24718507980c23ddc11d9078a16f09ec14a50b5884e0a5a859c2831e4d42c6104851aa15f121424783fca15b13440bb50ab822242a62f984289eab026c7aa8368a14f05a4852c4d50315428e1ec8fc0a14312a41e383eca13f0d04179509d8d82137a84dc7250d7d425e250842aa12315cc845c7571f9219c2842c5870e91420629181c8a0ef12a47ae5075878e3ed207bc10701ed41a629085709f5f00d47d750678e5a1d6c2b95061a11e40bc1c15041881615bc1e99040a0bf134405dc33f02ed003600680baa0b318dc725504f8086412629b837c9caf021c11b8e5683231c2c0c850418a3a0df2819c381204e15ca816c2a51f651ae62768368801b1ae4006501d885615d624383ee8ae715d42768572a03314f484c501589a605da626cc4b189a1242808c3db06d138c67188368a01318d421850078e263d26396840a9c7f3d247dc4e399c7e391c1ce8e3880733ee429180391fe71d647ebcf5120c53f561e9840a9f77153c0e34fb98a4615ba7dbc54d0702))) (q (q (ReplayFast.packedGroup 6 0x2fa40268c47071a312a2cdc52b0a921d9463b80390dde160c7fc81a50dae1d8c2cd83df1702152463b80390dde160c7fc852b034a1b5c3b1859b07be336c63b804d028a2fea2a4c76505b60bb41168c7700721bbc7fc847d090a123c2458753004e2e8c5b0852b1f861b4c3858549174e016481245498b062e8c29580271f861b743ac86d3031e004c00a82db05d215245de85611eca20b45d7835714a61a442e6851b0a6a2f2414b828914cd294e2a98bb2905b2e8c0c78013002a0b6c174804d0a6e2e7c14a851b050e17344168a530d2215442de8bcd0c3229aa2a4c5490ade0e645d94c0985b60bb411689f88ecb31dc01c86ef1ff21d945d1852b0086160c0138c091f851d9623e848f18ee010c1f982db05da08b401c86ef0b063fe43b2852b034a302636b876319b6166a4f5c23b04b91d960218c4700fb0f8403e89f28ddf31642958bc5034a1b6c7ba86ef008601345c8814518111bbe5e2802719820f840e2403998ee0b6c176822d091e055c0a9847d02b23df402583f3007233045e28c0907c2084c49d89f3036216fe07f8a60807311f4247815902ae3df41f98c7700820b6c176822d0b061bbc3b28b610b7e2e9c0ed85470ac200e45de476584261d941f08a7c8ecb084c5bc876518ca076c2b08cab1972016c1cc851f20f11d9611c89ea8ddf012c020815902ae3df401391370eca2de42aac14517e5071e11c855500b2097437781c68ecb0f8429490550eca44e67ba81c4a26f160c0208b610b7e2e9c0f18bbd0a9200e22dfc2390aaa01642df81c6a267016c898c077206a3ee2871c48f090a0fea7fccff922622f027fcc20f0426315263bc2db05da08b4247847d18ee326c5d58ff907e2310c10a8d1307be323a7fccbab19360b6c176822d091e055c23e8159032e3df47f9802507e6321c1f08529006a322c7fc88c706d2020c38b8b750d5e44ca7fcc38b071a325c0f78b749fe7055c0ac90e298ef31dc16d82ed045a3fcc247847d07e2055c0ac91370426344c66d83df06be3df46368ccf004a02e42ad80670a1206941be86d3070a3fe289bc15702b244dc5d182111a26336c1af883f004944de0ab8159032e3df40128cdb11b944d67ee8076a1c706f40cb85070049344e0ab8159106a20dc0124cdb99b60f7c1ec8bae99b72edc1f08cae98ef0b6c176822d1fe6055c0ac8c771a2600948718cbd19b6156c5e0819718aa083c40680330a1244d41be83851fa2020c5c65135891e11f41f850e385b60bb4116819718aa2f04107848f08fa0d941f991351069344e16d82ed045a3fcc5e0848f08fa0d7c1f98cbd1a2644dc62a4d1398ee336c2ad835f197a00d428381bd21c6344c0f78b8d071a3f42871cc7719b6019c2ad835f197a0e2c29190e30ab61d7486c8cf69fe7123c0ab847d02b20664012835f0a0e0fcc7f98bc1197a336c01a913918aa06f40f081e3171a344c1d2913b8a9a3f4289cc35f197a44de1078837226b0f6c67b513380b601da7f9c47d091e0d7c1f98ff308fa123c1af83f3042220dc8998baf07b22eda899c35f22653fce283835f1fe6084c41b913387c20f7c6574ff3975e2ecc5d18529037a07840f18b61177a00bc1d2854d1fe615ba898c211174500e60ac81571efa2ebc020804b16c22e7c1d2803882d7045c0b5512f8956195618a8654a25b02540b0512b86c61122894c53d0a7610a2893c4cd0c2a04a422551258c9a16362c68490a247066c0cc824aa24312646fc511f821e17cc217511d8242049c012510b897219140a784990d290a4e149910aa237081c128511986be0d841f640b18162059a240c4870902112a88bc16f212b1b2426c44058992425420251158826132422f8f570892403e2fd8113201d444e25c84bb13a1444675c8d75071a3b52887c4ad0d0e17ac886c31b0cbd437625990dca217150c0e051098b92093a129c60d099619da127c25305c2093a883c60d1c85440e0e582b8a1f3072c87bc6ad049943d63628668a1df0c3c7a950e98666130433550e78a7e06f272ec0f91cb93dbe05b8f6e837714fc0dd50e18c1e19da86fc5430a7e198a86ec31b1ea51c3624d870ca1971a1c32a50bd879e0304046506783aa400a830c3270cd11cc63988440a05b029481650418402099406585c9068a0942816c09f0049408e13781ab03e53c9613d82989e233ca43294f0f885a121c1f84f0d8f2a19aa780c1d50186092a776c227037f14fc0df4ecf860e127c2c986529d4b06ac14b4e7d8826112272ec5d90531144603880248a0b14142884e01866619a478e816e9bf303fc0af4dcf85ce08a26dbc413085136062cc89869ab31bf43cd4d498c0219a2398c7310f3534ae11382050b5934a60268f968a2314442d6474b822617ec15b40658396092a031c5390375015e02b806300ce01946a4406380ae35640318d4a80af015c02c805b1c01103e2988fb687ef14e402081bc82cb00ec8798f4d204503ce0378f2481330264787840f1b0234ac69483f907ee03cc017802b1d9e10946fc40f381e63bb42078d811e020e4c786807681e73c3c04c8eed081e3604780839307ee0fe4786874b1b9e34ac69486a90d4e3d4436e8fc90ce20e0473e84ed033201c40f381e31d4a39747db802d21e63f0c0d38db71e22082c143808b1bf201142138ecf06d20f4c05a81651e6612440798024a043) (ReplayFast.packedGroup 6 0x20b41d283ab195d20b65c0839d16f10dc60d8804102a605541b88b6116da2e041079101074e1b5c5c286f304be0d240c584e917350dc61d58399199d06c61b8882d06e206c40208371127615ac247848508fa122c6268f071eaa016402a8cdf18d22f540fd84f28eff32ac3bf8c46836300a42b5848f02ae11f40ac8f7d07de0ef40d8899da27632aa0d8c0290362333c2a691328363065c0ab815302b20f6c71f88c7145625cc2a680250362012c56d80ff17ed20b60ab8159176620b42a6805b1efa2ebc0179130927700a489d482d97462ecc3bfc05b1ff91c4e033877e86e30dc45bc8b610ad6123c23e8b8107de0f6c1de8b3486e32d84020803905da055c16d81591efa089c5b6820f1eaa2e442c3853d06be055c0ac85b114f620fc1b880248b3b01342d9425d84ba15942b18c8084bb34bc2b38c7a826f1d642b940818b0e3f7a020c0810b3a097464b80810e2601040cb81991886318c292854f0ae21d5c09b8c8a8083097464b80810e260104229815702b200941af83b906be321c12e8c9701021c4c5d5848f08fa323c1f783db118d01060218041007e321c62190d117e11c4e1d38c8e851b152c2b8408184ba325c3898081051a2dd41d58c8e851b010c643839d191d020612e8c970e2624ec0138bab091e054c23e828d0086010401f8c8718862fc464783ef1f5e0f6c38b869b034e03fc494808112e50a3612e8c970e2624ec0138c9316ea20b414680769277148c2928c87009e310a146c6a90dba3d440139063190e013c1468c42905b016c64547139926097464b8bab02ae05646478713004a065c0cc8c4318c600cc292854f105a24ec2b787590dba0a360d38421083e2fc41468ca092770e44645482d991e2eac6438763873a38fa389cc8f04ba325c5d5835f190e3ebc389872d07b60e74205425d8072123c0ab847d02b209743b1802506be0fbc4168ca70c6e324a416c35f0a2614cc23e848b08a6329c2d686570851173631a85cc8ec71d8c01c47658bd6197a3b1c19918c6065c62182db05da089c28a853305c611f417485af0bd6328432f862b056a0a5c65182890b7f0a9c43141378332318c033855b02ae05543858fc91aaa0e0c60d8435026e0a847b3450b8a1616d22cec14b16e909762df825d16ea052c649425d8b7e167423e848b04b91bbe03b83670d5116762df859c8b9b18dc32f41a9854e282201ccc77007206a4643859d009e01345d58c9b188608545f882db05da08b4247847d05d20fc464783df083e328414e828d14c116fe31b8ca68b3b01345f880430b7e2dd20d4c0391756326c63b81a9042a167462145bf828e324a0d4c03918ee06a42cec04100962dd40a28bf0835311f4247836507e600e45d58c9b07c214a463b802705b60bb411681a916ea310c1f08529034a1b6c7ba8369073e323a0d4cc4302a624ec013803f17e203fc0d4859ba2721b6a1bac0b7215d00e601c8c770b362e3402082db05da08b42ce8cbd17823fe401f8c0719ee11f424783f307b60dd22cdc03918ee167465e8027178216fc62a804b0b3516fe20786db1eea16fc8088cf68b7f0e7c67b459d808601345c6859b828a301a12ec03f085501f6043809a80730b6c176822d18ee00e412e8213091e11f403e83f117020f7c53e407d84ba123c23e804307e601f4021803f17e6084c66d837480fb11f4247804307e6084c03e437582a624ec01f804105b60ba414a85be84bb009c5b08043008200fc5d78ff9174609745de859b0c6a11f4245842a84bb1cf436d8f7521462eda031d00706d100e601c8bb3007231dc0318393176d018e013805b00ee1aa47a886dd04ba2e8c295806284bb009c0ab81591efa2ebc2948cdb06d1018e7fc8fc3174500e6031859d00c6123c23e83f1007231dc16d82ed045a333c109807504ba0eac66b40fb86ea29e2031c48f08fa0fc401c821300ea31dc16d82ed045a018c07d839304bb29e41ba83bc81f7016c03a815702b233cc7fe8399017229e47be83bc80c7016c1ef8cdb19e6013c7fe80b88073084c63b802705b60bb4116848f02a611f41748039033e063c2958fb70da6018c1f8825d06b2016c36a838d072632bc67e804d053a2fec146893714c2024407d868e84bb018c013825d0a563edc36b86b304261b54002809b0b3b0f7c667425d84ba155631b8cea84bb11f42458cd30746097465540638a563edc36b86b30426009c031809b000a1b5431a85498a92333c1d48cd28a930e4c1cb8cee80c7336c02683df083e2fec0a38cee8073084c63b82db05da08b4247815708fa056401c80630a923df402581b107e6166c2ce83e10aa916760a9893b14c203fc5f9857f0c6a29e41d18bfe8b3711f424584308a9301d40f9425d809a10b2031c213181100e6109803918ee0b6c176822d091e055c23e82e902b2152412e8f7d0096018c1f9829913e618c41f08cc884bb13cc12e454998ee078c2e686ab0e5a02e462583df0726102a12ecbd1010e084c01385cd0d521ac404d83e104b900e617682e30072032c128440d828a2fda12ecc47009a05145f4403980721d942cd854916da0b6c176822d18ee1bbc2c18ff9091e11f40aa85cd0d521aac3b086f30e5a27ac12f825d06460fc405c83df081610344ce859d0752125c3a9c4bb222d1736013848f090a11f424585cd00ee016c62645cd828a)) (q (ReplayFast.packedGroup 6 0x16c2068c51044a011c05a83d30d55103612e8cb90a62016c01790fc84bb00e40ab815302b20d7c02483eb0e3202d4105822518a200b42068c730332009466b805300e201cc03b8bdb18561aa435386dd1f923f0c7bb873f0a5e345c68f825d16f11036016807500b201dc35486dd1f8614bc68d841f07810a4e2a7856e804f102c03a8039081a0004013802f005a00ac38e854d0e5a0fac3bf8bf3044a0a4c7d18cc28e5b054c0ac80b5044a311c5f4871908420f02206c40d2276333a206c40d0e5a1aa403b805b00aa036c5ea472d8072123c0a9848508fa122c0ac8f510dba1cb44ce8fc107a602d410582250e7a44ec626472d80ea00e42478153090a11f4245815907d61c6405a83c1083e082c112873d189a316c02d854d0a4201dc81a90d8881b011c02280490e5a1aa403b805b08191cb680d877e8e3b123c0a9848508fa122c0ac8c4d19560fac11280b488170104857807108162dc438e8ba718d243b463d471d808242bc038840b16e21c743968a09005200ac5d58bb3178a2e7c3898521084e2f22396c54f0082014c03b86a70e163eec39682391fa2322a396c04100de04fc619471d8082014c64b8bbd18e6345c0148a6088170104857807116e2102c66b8bbd18e600a4712440ba15e2dc4020806f00a6102c37390170e3e01dc504802900562ecc5d08b9f084215346aa8bb8881742bc5b88b8d0072161c020806f00e2014c00c801b05b611f45c8854d1fa20e0450480290e3a14f45db87410e5a158c5be8f9b2172102a5c8d0af171a00e4020806f00e231a460f829f19ce158c5be8cea971b030c0204741977a2e845d38bcd07321d025c4c54d07323f425c0c52306d12df62c3866e96f3421468d4b7196e20e641c98cf296e3335c1d58cce96cb011c5b24973809e25ca5b6c61f05792d9629f822503792d8606c80df00812b6e03490ae94f3038c0204a2b80d20ff24b9c22121cd0dd63a78fc28073123c24283fd0072036c5e0403994562e341ba8bdf011e00e403789728073038401c4a2b86ea2f7c0478a2a94a713040b74a2b80d2037c01c4a0d80963fca383c49f060e194a375c6eb0e0d27ce1c990ec92e704fc617493b80820dd40628b64925308e48229024918f14cc2c045498c1a111a207c03b0a621524207470f8a9e395a35cc38b0a9a3ee22a4cf4d06d10dc627983fc86cf055c0ac835f008600920d8c67d0cbd0106020848f090a03ee06e83fc808303ec5c08ccf00b61c3c0208bb70362231c247848507f60ff41b38e2518da24a45c880b886cf03ec6678b81008206c4463803905da055c16d81590a920e341b38caf1efa089a07dc039008206c4463848f05da055c16d848502b203ec1e986b90e1e0fec1fe903f044e3df41b8892912760f6c6558e2518c924ee5d98e25174d1c3e0ab815912763df450446b981f60f4c02081b1118e00e424782ed02ae0b6c242815916c20f6c5bc8f7d044e29e207dc039008206c44638533091e055c242847d02b203ec5b08b7d0d722db47be83ef16f200d41c390e30b0e16b41fe8b9b0cae2e5429683690e1e3f243388b711253078c27946ef819603a235cc48f090a0fec16d82ed033e089c02080390362231c299848f0b0e157481f85af1f8e294c7da85cd83e616021b3c5330b9903ee01c80410362231c29982ed02ae0b6c0ac80fb07260e7c2a48cab1efa089c1b38cdf0b9b161c2e685ae86cf123c24285b907f503ee07d8bb300b6055c0ac836717463df45048baf0d5701dc3548f5120ae0da21b3c05b005a01dc7a486aa81f701040d888c70072123c17682db08fa00a435c819f1456089c07d83ef195640fc8768cc081f70d9c35c82db05da067c11386ef01f6344a377c35f05b60bb40cf8227008200e40d888c70a66055c0ac8379004a066428a85af0dde00a46348ceb00b2195c36a852f19c51bbe014805b17211ae602081b1118e00e424782ed05b6121423e848b0d72089c626805b005214cc876807718b21a9c2c3903f1f922e2235cc367005201040d888c7091e055c23e81591efa0fbc35c8cab1252078c63480590ddd24a60ac8157032e054c4f989291032009402581b517ee03fc50646b98052016c7e7805b02b2055c7be8029008206c446380770d523d444b981e30d7125ce074848f090a19c41c084ed07f60da42798c648d7319c41c086b918c90d9e4b986a71f921aa4020820f041600a401c81b1118e14cc1b390ed15b631642c3903f171316bc7e38a530ce230fa529c35f05b611f4174848b14a63f7a56dc20b091e055c242847d02b23df41f78a79a07e0fea1b3c20f02ae05646258f7d06ce32aa4b9c041041e082c0d888c7219e016c02c8c691896078c7f9804b0819231e0ab8159177a2e246798cd700520e4c02d8bd1118e083c6288f7d0dde32e2463cbbd171233cc66b8bd10726123c0ab815308fa05645f88c51032e3df41f783bd12e629e44638025009606d460180ff15b52fc602d839300522e425e8c05b072600a40ab815907b632e47be8c511723415c36a4a2b873e28aa5bac4c11c01298603b8fdd2049294e2ef85d70c56197a515c40f1e9a4042504c029005e2eba4f5cfbf0135173616d847d0b9924ee016802917451556025829286e30dc41c683a319ae15546694371995632e41cb8cb50c6e33220d8c1b102ae05641b88f7d105b) (ReplayFast.packedGroup 6 0xa542a181bc8b8f14fc2d745c38b86171c28d50e18826117c863c4a906de10a20fec795207e191419581511e3e1e5452990c7016e1bec0fe8250a1b3049408f8024a1ab01cc12550d189524152863c32d09822fdc155816c99b7192c66d50c384a2092c2b2871483630c542f681b09ef712a47bd50bb8bda19f461950b9882610c4216845f0e311b1636290b185ee0d2a6fcc5f71bf13ee619f8fb88e9713041998f1f0f2a1d2a842c34121c1150e14a8543053141f619f82b4997309ec65c4cfd852e14fc67e50798f361b3c5d550638c8e20b282fc59321a5416e193834aa0af01bc096505588c23c8a827c4cd02ed413630782b69e533ca41a54baf897e2eba269c647174238b426985631a5d4116340912ea0871304199827b056a40ac7b0c5fb02263d8281fc5b921d140f61838f2aa06b176414b45d78832181c2f185d6a063172412a4f55866613047aa90e8a05f0e2c6b54f1d86663c72815c27b05651876183861ca023023c8084b8d860e127c5c640bd817a42b2810c5f3052d406e26483faa03316e41ff4b79899e182c5bc8678823712fc1998bdf02363d5280ac28f05e540463508b90a00f19a45f987989ffb09ec7fcc60f05693fde31881f69ef33de47fac06b02653fce8748fe78f361b3c7d74f1d8402092c7a280b70b723c745294fdd80da1c527ebc1fb03ea01b47fa4fcf807640aa78ecf1d21d13f1e3078ba09f770d0c7964fb98c2a04a415b4e3f862206ac13d8e3e998312b46604faf89823ec27d0c49b07be194a7cac46108262f227bfc4b121313df67c88448995709ec79786b70c9632aa30ecf2b1ca203e430e4f0f89523c3a50cc2c314311d5626983470ea93de613e80ef05293dde17d8650995709ec35b833d0c9a32aa7bac5f305353dbe2f982988be30c446518294826b19f430781350cbd06ce2f881b3053534be7998f9a8eab1d546978cc29ed3195c14d4f658afe19025e0c2df05ce2f027b0cbf71eab3c740b6474b97ee1d2c0b64f4d8e0a0d2a679c19d19e53d268748f6f14a533de2e48cf6840b193410282f29e5f0c440db85f1052d3c4e2dc80b721893c1e3078d1e99c702cc67140d3836e17c414d40bd81a602f2752c5930bb22e6a72ec49f0ca5035606a907c9c9f055c13e8f2c81a3127c1838e4f02bd033606880cc9c9f3d0c7284e3f821a0a520edc4ad1e65042603981da8207040c08480249c4b3cdc1a54ccf8952333a700c29b188610ba6fcc3131fed373e18882e7051e089a3aac1df0eaa01c45b04d498afe4352697cf690eaa01cc0bb4d1f899e19da68dc4931e65345e17382d905da337a689c2e705b20a5a066c0cd0049175e13f85d699fb0a5c14c804b037920ee41c883b0a3523ee47d88ff0a3533de1a28cc30402035c5e88f611c9a0952679c27d0049339e254836f195f32bc2144ce38962059a30ec5d90539186630e861899bf3cfc85882f299b709fc1794cd786c20fea2eac5d50a35333e1b783ec9987134c1a3867a998304340b346198c32146a65ec60f1c8532e619f82f2996b046c25f816c995f121c1f64bfb86262fea655c51b1942075c15a4ca784f631ca651c2e7045d328630486130a35326e13d90ba992f06ac0fd4c9389921002647c6451c9d1d062ad8740991714c47bc4c8787224132640c54d21b12fee2f98bfa979312b45e44bc5878e2f1263dc05b21e105ae25f816a98ef0bfc6fc4c7386223a92636c0371e2531a6037903c98cb00cc8084c6380be40c21e2c35b0789301e1818c0697ef13045fb4bdf865a2f7a62dc4c520d931662628bb2973f0c545cf4b91860e2e42305c4cf0c153156251909898a3019c8104c4b8746410a623c06b20012f462688bd09887013c8634c33896644321fbc1ef07ed30be1da904e9837013c7974c0986663c7c3ca84c117ee05b42fd81130895301e24e912c9807042c0b34bfb84f63fda5fbc3330cd12fce183849f0d823c840af8e5d1ca12fc60e5900297bf12f46a44bdb898e0d0433b4bd589823c7c3ca816d055219a25e8c34301ae05da5e6c4b909b12f2608685f308592f1680c83ee978309f42884bbd822a13725ddc4b7093213625dccbbb177212425dbc12920bd2ece25184ea975f3e840b64bab897e045c0b64ba789b22e8e7ca866880cb0cf40324ba189a60d1c33b4b9f8bda1972288c24d04a2022c2884b9b8622373c14b4b95862206ac6e78ea49723127c0b0460b8b8a182c3394b8d82c21b1c3c9865296fb11742754b798b82146a352c6a502dd2dc6305905a96c30d1c80a4adb87ca0fa42484a618a760202504cf512185267603681e9076124ee2548413210520b625483c720c91dfe0358f7e8e8335548178fd884bb055c0ac825c8e7f00ec7eb473d80d22d82396c72d19a6333c1cd8caa8e5b1cb465a838f195d1cb61c4838719dd1aae05685ac804f1aac013871d12751aae56d8a788817019c205460581c607ca245c03b0a623f0a013c71d004d00e600d8fe6804f0104013803921c6006400d85330b0e157428d86ab090a0b8c174848b0c0a19dc31885d68d57123c24286ab0b951c7624784850dd3036c1fe46ab81aa0ff22b7c0db00811036065824a8817156c374402780ea00e42058027070a1c644168027081600e41c2871919720e7c679425d832e011c0124027804e102c12e8cb9005e00e40a9815919ae)))) (q (q (ReplayFast.packedGroup 6 0x286a22ac455240e291a243c57d0a6e189c317920f0c5618bc31385390a6615f432e860b090e482c512851d0586286c13d8f2f13f23c242cc859aa41f481c22d8a46a41715f49058a0ea41b1b0481e5175897245d4830520b8afa19741628a24890f15f45264479890e11e42144caf88fe13aa5d1c4b917452e6e25484288cbb18ac31786270af614e429985370afa19745cd84a9195d482607283f48b37396c785803b0b3643ca5cdc1891462291c22d8a3b1e12396c7858599051227e450782711735481e22c84a10852104c520465d8afa189c299862b149a0c3c32e5205822a0cac84a4f23894211747914fdba07a3f6c0b651df98ee3f6c5d54bc184fe170c5e04ba18d1243ba330c5ed23bd167e33e860b1742167c33045e58cfa17928c4c689231116462cf85908b4b16942fa8662a4070cc45d34d5f9abe0e941cc8e82a243039466050e785fe4482176c2ed004e164c16d822c83bb019c0ee4511a1ce1442900c4c907f93e4e2bc8f92a3ff02a466051fd81b60ffa786c4b91e1a1362838c4c920e147ee07083fea3931e9440b880d1026472441351f9864e0c8c1908aa2a3ef02ac66051f589a2032483651f3884e0a528f8c3050ca147be1818160a3db3e0c4d951eb9196223c46a811b0fd547a625c84bb096e278285ad0b50529479e7a1870ca3cb0c945d551e380e640028dfc6c11722023c188822d05ce2fca78dcbf317220b9c78d4e89899211226afce89071a3a4a6aed1bd1aca46fc6bd4d5b9abe356c1c58d5ca3c3121c23c842ca3bf0c543315175a2ea1e6a5d1cba309b53c367868742a3bb12e483051db85be0b5414b51d980b21e0a8ebc4b9064e3eb28e0c197238147562598662a3a711b41e051d1864e323a8e7c483091a0fea8e6c497092a28f28e5c4c919ad47261938f3699830c4c66040f7882e03da65cc1551971471e5f98744a38b12e426d51c385f205828ded1bd1d860e3476f41399ae6386c09c8deca383066c11451bf871635b28dec399074a3aaa82dc2fb20b546ee39d8602a3731c344a951b78422083c6d751b5827e386a8d9c5350a720a5a8d8c3271c653ca623a8f28974f12e45d34103862633cc14c8297032e040a8d7c1df088d46b61979094a347065c8d151ab86fa004c28d427d996a22ba053c0a7004903de13e80f68a17140428551a9864a0d2a8d3c497093212544bd51a58a6e10a28d1c19903e546867698ef3073235ca838d07107f5250617c82f705f625028cfc2f91261425625d909502d9427e324827b213d276e24b849513b5467617b82fb1085466e24b8f76a333125c24a8b22a2eb1c0426d51678976136a794c47907f538ce17d8f291eed365e6cb82151c65457e25d83250d49445e25d8325222d44f62f0913c9f3b0f1c0568f889e6f301c79b90b08c1712ac8af45e58c16133c2f2859f1f3917962f2866105aa19da0ddc32f175506e662181bb03720fd271dca4723321e3c139817f03062bbc4c189e315820b041978e3b1621397618386c11e422e4472e808f22e938ee71d8e31169e0c3c5d58fdb22cd46668cc8aef05822c428ccc2731c620cd416b830f061a05fc5ad898313c62bbc8b3874b0d7d465e13c82fc86e70dcc2144f478a663d1a8cac1cb0d5a01922eacf330baa12428c9c4ab0851338e1438e3698070c5c67140af895a0c5c0578c02a3230c643b2518f899a407a8a7c33d229d463630a812ea3170c3c8b5c33522d546261878764a30f08fc7315185899230228c1c15310592f460948bd0a3030bec32942fd83fe0bf4169517f905a16c28bec3cd0b6145ee18d87648c7f07a431f4f61867a072c19984c117e23d8415a51798c2a118431d517786320bca8b9c341099e45cc2e0867a89a70d1c32481551e7e134c7a951698c1a45a2269c5a109a545d62c9822aa2e7133c28d86190b8a19ea8a6c33b0d0a0d5278ec263066e0c2c8a6426184c2072c19e8f1ca2e309840e5833d1e8945be1a180d722453d2678f87951e91459e17f916716b1455e2f58dde9e573cac72880f922ad451e2fd9146a2db065c0cc81f48ecb12ac3b2516b8d120d528b4c461203d459e07f8f2aa2cb3c7c3ca8a5321d202dc8b1466196e212bc33051638b720952330c5a50bd2196a2f2c4af0cc2197c2cf85a50bc9458616b82b6a2bf17ac32d515d8afa07e28adc67d1f8d45562bf81f8a1ef0cf40e5826722aa1b3c3cd8bf721d217ec2dc90f6a2ab099c19984c114a605b405b811322aa01928acc6850ced455e2ec90549e0f0d04783515585ce2fc268fc3410c1e1a1468f505f811e417a8a9c6850f1d45460ea824a855f0abc1254f278bc23c9a8a7cf1f0f2a1d2c1738f48a29b08047a087990d963d228a5c535085d45267ac84871f69451e2ec863aa28b127c63b4f41860e127c3608f211e813d261998f48996b0cac65a4f4197223d0432951438d82057a864c04f2191450611e86faa27f098c1aa46a18f221a8463b513d8bde146a89dc4c102d9085e17b8216a2731e5483051378a4a069a67ec31519fa198a899c29900960a5a898c4c1066605b2896c3150bee12ac3314a538666294a886c4a907e6121c2184a2380860fd250cca19144543f60a58d828487090c33a50f1878e17242004f7d89923df27acc36f1eb143b629d85aea1cf066c0cc824ca0cf0754833806f049d438e1e69064837b) (q (ReplayFast.packedGroup 6 0xa7c1cf8cd0853f0a7c3158cec853f31ac02c8ce9226a412a126c48305ca1924175848907d60e3420582b5049a15fc46a888f054e180464288cb0c6e111a126cc83194a0bbc172857f053e0934698823910a9102e23d84890c4e18bc21443eb87d6331c3158ccc87d7319c82586e70e3e3ce465b8637199904de02b8deb171615e46c68b7b026e2e643158b9c826f2dfc5b982a71f662dfc1c38b8280af37ac02b813716e62dec6f58b7f0a46153c6f5806707161d9c5cc83eb20d22e5c3128b9c87d70e2c0339028826f04dc136c3990ae60e6402d9028826f015c65683a503ba3d4409b41dd8a460e948234057881609b4243850b00ae1d7c07785c707d6077429082938296342a0eec39905261d740a5901703ba43ec0378bd88a17109c3af43eb9bd615ac0fc87771b1a191c28f85211796349c10f83eb0a151dde205826d090e171c1cc908b05251d7e0a581451801121e205826d0732016c243875f083e31fa3afcd8d0a8e3e8a243c26d0816107c6c6854708420e6424381451819121e845906884db102c6f5856b03f2015c5b9875f083e019c6f582dd05d62e5c290842116d20a641458c1b04da121c5cc8fe90b9e1dda243c2570c8e19242fd844315e62b5c57a848715d51d7e6f58b87072a4242205cdeb16fe37ac2b581f9081613be2778cdc8d731a3431c45c7829631c2219c14b1a19102e28f8d8d0a8e31ac2058ce91be2052c66a440b8ebe412a14fc64d0c92172c119840a80af10cc0f68057053e15a42198057053e1ae42e385728d731d5c385904b1cf5171e1d5813f184913be32686470b8d0a7e0f68deb17162dcc5b5829f0e161d5c372873b054e153c6f5856d09de148c290860316f62e5c21d841f170d171e11085c68ad304fc6164057886607b417582e5056637ac2b48d8d00ae343c74e86b91aff0e641d28cac8d7337ac7778b7e80af015c35c8d7f17162dcc5bd82a5210135fe09f86b98c9619246168c39184230746bf8623086a0e0c81386b88ad337ac2b48b731cf704fc60c45699bd615a42b18b99027e30e22b4c5471bd6015c21981ed0ad23b741528b6b185a30841cc90291cf53bc62108c049ddf37ac5c58b6b071604ec5bd842116d13b762a3908f0e161d5c0f68edd0a8e37ac66c8eef20d233b43128ce49ddf2dfc1d68df119a93b762a3908f0e161d5c0f68deb1cf63b7409f8ee597160e445c14edd9bd615cc09f8b8a9cf72dac616839920d230f43128c34886737ac0fc857908653316666838d173910ce0cb82eb05ca0acc6f581f90a7239ec326864b090612246c6851b08a23b9431a86370afe3b747778ef119da3c141c68c1d198a10f42194f0596d60a9c21e88949de32e64674838d198d3bbe5b98c6b071a319a772ce9d0afe3b76241848908a20bac17282b30c92223c46588d51d43180464182a518713a7674e8b8719aa0e3465b4e9d9d3a2dec1cb8cac9d3b0e241d18b7e9cf7193432584830c92157c311851b0c5e44aa72dce5b07220e746564e5b99a20e2c6584e4b9c960e2c1ca8cb69c9733541d08cac9beb37d41ca839119e137d666a83a719a137c63168cec9bd7123424180fa9b6b31bc0338cd09b1b1934325819706be151428d477d8efa41a46934d7f8a9a153c6354d0f99b232ec1c68b8a8917156c631874f09151dd61088d8c8def150479146f5886e155c3014529870e0f64294838100020da236dc55d0b0115d6254857508610abe17382ae8d270c5425290ca89eb0cec8ac441d878e1dd21f3c06b0ed105d6315862f1fc64844317862b02ea0f9c73d81e91afd0f9e1f3838f1afe07a473943e79df639e40f4814b1af105d636d92110c4e18bc3158d7f03de07c461786f702ea3bec78280b91dba3a7429783e702863874416877f05423d9c37086dd1f6e038c6d843e79df605246f841758c5618bc37b8d7f185e0e14254921103e207bc36d862702ea3c2c7728e5b1d420a24297841d0da61c2c7b38693054238841f3842d20aa105c7fa43e787ce1dfa20ec1a31f6e08446da87191e110f9e315862f0c4e3c2c0f78e5b0a5e0a240f88ea108aa157c30383e7088a13342618e210d260a9437a86e1058e1b741a48fb70316058c6da43e7883a30bc1af842515b60f9c1e48f091b6a08ac28d920f107d05d6317862b1afe30bc22a8385095248440f881ef0db6189c1c78ef11d2e392c144852f1bea1b4c36c870b0ee6177427a8fd91c3205d42228d0f20a905d61c78ef102ea05246f54175870a392c144852f1bea35fc0ba8d0e9beb068c7db82111b521c6477741758da61b6438587730bba13d47ec8c631c3237240ba8c469a1f0e1420e87850def340c675838f1a1d1bd637b86f51fda1c2c83c46db8c5e18ac6888d05071e33b235ac033041e01f437186b509da1b6c7db46e398c601f435986e29aff35fc6fa90f51dc937d61cb83a91db935fe6bf8d79071e35c26a3cdf51afe05246a34df5829605146fa4fe39fc6484a87ac3931df53f8e7f1838f21e9484e75a8ee5073643d2908c4550abe0e142c0520f841608541fb8e5aa417087c621520780b201da7f2c55b1fc943d676083891db941e62ee84f51fb13f8e76583871df519767f181a68b370ccc83c8bf68afb389426f4487864e12f487a905a88ab15f42bd8a310c5618bc31385370afa19742438ecb144a115452086150586) (ReplayFast.packedGroup 6 0x103a015cf5321ba12940c54005800a1a4467887211b1a120c17282eb091200ac67a855f0ac2111c15a8143029230940a58bfd0efe2e0a015c0050d2233c4015804f21fe05245fe404f800a1c846c6854703ba33fc834800503ba1c846c6802b21920a143488cf119fe14840278cfb05ba0bac14c856b0eb21d5c7f68fc90bba173c680856719a231bc6da814303921c4c7f28c250542324421a877f0782018a027c5650ac633446da81711a0100a63088446800b1c84015804f091a120c0028097076600a204bc7211b1a025c2b191ce812f025c2b5872100563e1c86441718b9e40dc7f885dc812f00143908097076a00ac28f8d1512e632641d98d0719b236342a2835f03ba193432581710b8e31d20b8d06f218234842b18d18812f1c84002802b009e1234241802994560212002c29f16fe13bc14f851f00561c84621820b1b1a15141af81dd0c9a192c2b985611fbe337466c8c8d19c22d945da8f8f1faa00a43ac875b0eba08ec35886f3202e2f5c12f8077027e0d240a58005184233b466a809709d205c40ad818a8ae713bc14f802b0e42310c1058d8d0ae633646468c6b0aba01644948ce08ae713bc14f851f0e4236342a381dd005633745b28bb5191a31ac014876700b21e0c11c8ce90ac63382277c29f0a3e13ba14fc51f0e423634015829f00c6482c4b98b8f178615cc4f98d248ae715748e9429f8c9a1c841af864b0a8a171c28f87211b1a00ac2b985b5053e327464c8b650aba2eb44f98c9e853f07743908d8d0ae616d428f854700560a7c2ae85631a2a2d943548fd0853f1dc4390854500560774326864b032e430468c829f146116d637c8b8a8ae707742da857316ee2dcc8608b928ae7147c01581dd00b61dc486d807700521ddc5b2857319391dde5d690c1178d1dc628f802b18f231f45b289f3175116d62b5851f0e42363401581dd0ac616d402d877118f22d9435491048ee31c8402d8d8d0ac6147c3bb805b03ba1dc490347778ad6077401586a916ca1e0c04c477183ba4232354c1dd00521dda2dac7211b1a158c0ee8b731732019c3c1451f8e4236342a381dd091a120c3b886a90b6a2e2c28f8b7f07f615948668b728b6b00ac3908c430b260bbc16e85b5045a123424180d907f916d63908d8d0df21c84031848d090611b42da83c08eef2efc5d491d9179d1dc634880750e42363437c83c103ba00ac518476d8ed210c23b3c05921c91d8e06583fc86e3123424183708ebf018484447218d5200ac0ee8a3108da0ee2354c1dd0056065c29c86a90c9a192c40a851b0df315748e746a98a7200ac326864b032e0a7e411829e8d2300ac0ee846d1461171e7ef91ce8b6b037c1fe4573a18234922aac5fb09060b941758489185a114415b843d0552285a294c3530d19121e244847b08510a7e2bb851a83bb07742948e9d090e18dc14f45298a520774210854f8a9e2dfc66883a919a9153e2a78b83071e2e1a2a7c393072e33c2294c48703ba00ac23d84890a5243248048e9c8a530b74276c2eb1edd121e27681dd1716121c66c450b9afe2dfc1c58b7a89db07741f8cfcd17060e6466841dd83ba01a4241848d07f9018e0318dfc84db336465d838719e907761c2802b1f0104de1d3838f19b1026e04d813719aa0e1c678413787360e24668409b995a32c41c78cb680c700ac246847b12e6482c1f840098bba1db43b886910d66002404d4057873e33d2015c0630056015c0f18deb16fe33641d58cd080c7018c0158cd080c7018c015826d0296051466a842317f1018e09b859300c609b4015805703c633643be87591ea2052c0a28cd517f21084656802f214504de136802b026e052c0a28cd508422fe209bc4ed00c609b409b853f197e07743be413789da018c136802b0c9a191c6728cad20d200bc3b18759176a3d447e083d3026e3372276c02b00ae078c66c40638056015c0f18cd900ae078c015826d0a8e36346f5819700c632b4326864b0a9613b429f851b077a233a276c0991a4e15cc3ac8f51189604fc68482c71861018e65684ed005e0f64031426d805637ac5bf402b9bd600ac2858b7b04da2e0a163c443049909b602b81e31bd600ac5c5852304da153464087630eb21d5c5b18f511f9214a4163853f171d0b1e2a6864d0c8e42242948001171e2e0411282c68a17015c326848d0c96120c1af85451fbe0fea136c05703c637ac772802b80ae078c136848700ae078c136805b0a9e155439086af0a1600ac602840b8842102a2aac54f1b1a151c82e454f80ae078c136805b197600bc28586a71f92155402d83810aae153c690455580b609b402b81e3197600bc28586a71f921aa47a88d0718963ce468e8d210c4a348a285c05703c6142a163c3d30b69093632586490ace0ac431141dd8eb23d440ee421f97060e9c5c34137844a16d202bc057049a336402b824d18ea04dc2e38d2120961b9c80b8059043e32ec017850a843f093402b81371bd607e463a85c71a42412c373871f1e72341c80b8059058e087c5df80290a150b1e690904b0dca1be415386470c92306c14282c7028a0d2460285550c7213a434645c78296341c2a7c62d1a45142e66c8deb00ee343c1cb81451de2341a243c39319e9102e0a58d0687d70514602424d8af2093214fccc519d909360cb853903da04dc326864b1b1a146c1268cad005e))) (q (q (ReplayFast.packedGroup 6 0xffa465c6492075223e1b0835f095a02ac1f7487f84f61fd2436c0e706a9215625880ab02cd210618d8166906f0c2440cc5f31e491fee1848f248feb17b418a82988f9f09ec1a0904c8f6f3b041f08db08f0709ec3bfc33505651df60d5829a8eb73d3c237472d864e2e9a390c4b5097212ec25b87208e2f0d047fe46f582261372379c0310f9d103e26280350a2614341b0835f07fa026c06585cb0d0613ac06e83bb081d1b8e25284c70cfe13aa253c2631e95103e25284a711a600c43db41e191ba166442041c59d2a38bc10a8d9282e30cdc7e54035838a00d41c2850d0a0e0d7c37a8171081e0e3c37185810c6207a43158ebd1cce3afc2e7806703c1103e0b886f5038a00d41c2850d0a0e0d7c37185810c6207bc0f4862b1d621bcc2078e6482e3071401a8385003600541c4839b02e2021237ac35f1fc51b8e1af86e31d5a0e9c75446e3872a0e3c75c429f898613aa0e2c35f006a1c5c0e286e303d20a7c73481ef0de607c437a88cb1d950a7e1af81c50e2e00d437181ef0de607a41c3803b1cea019c7f181750c623be477b829f1fd1071601a835f1d561c5c0e28e6f03d21cb23a7c0e31b4507161af8eab0e9e391438b80351da60e7476f81f11d22038c0e283db1b451d3e1af8eab0e2e00d40f7872d9dbe0e747694717806a0e1400d801501091bd674c83871d0d1bce1af8f1701711b961078db28dc71b8c75b838b1de51b8e1c883871d851ad608a81190fe91a6e8de8397075a0e8c756454987120e546b340fb8bd6152201ac03501f5197626784f48a930d7c1b191928a2f032c8ca44e1899e152207dc35f01f635946b683871ae503ee1af80fb07260e7c75540fb86be3adc1c68ed28137131466b403181f600c428b836106c6026c3bf84e909c213941c38ceb19da124204dc35f01361cb432e409b86be026a32ec35f0de63f8a28bc36106be0d8c28b8fe309ce138c04d872d0921145e1af84e909c213946668cc91e650a7e3a790f2806303ec1af88190062114c7f18035053e05c41cd83a71d5a07bc0f48f171cca18c40ba8eb1081f3acc14482a710fe227c8ed8f8482e300d41af8ea907423b540f780b906be3aa41d08ed508a63f8c31881751db23b6c14485cf02e10a7e07d803506be114c7f1838f07120e5475c81e91cce019c31881751d7a3afc2e781e19fd20a9c372873b0de900d614f835f111d00c640c80fb0c9e103c018839f0cba0e1c1ce851710aa0e741c385130a0e038c06e877d0d3607bc0f08dc71b4a3bac73880350d6a082c10985af1dcd1ad637185590c5a3ba234dc387073a1df406e80e30e2e00ec298869b03d21ad234dc387073a1c5c3be869b0eb51df60738e970c6e3a4a3adce730c6e39c238bd0591c8d1a6e1c3869a8d6b371c6d28087041e27ac7db469b81ce037407181f50c6e372435a8da88a2f103c07d8031073a0e1c32e839f10320d7c6b68edf03de07a40f88f171cde3a440e2c0e301ba368c35a8dc48063103c40c803103890e961d2902e838b144c28685070a2e23ea018c35f08de1d143608f210eb640f45c88e510e0e00c4047852d0b260fd40e287170d36069405c914510da06ac3c18836881f0d7c2078ec11d523adc07d877d1ac60e6431b8eb88efb103c289850d0a0e145c3fd86c10e8a1df23fdd03d01f20d7c20787fb1ca2176406e83630f0e10c23fdc5130a1a141c28b87910e021df623788fa881f03ec32785130a0e0d841af87fb11d63ab41d58d6101c60374207877d0b59103e1af8d9b1d5e0f7c20748eb8ff60d7c75586371d691fee40c80fb06be0e4c1c887fb1ad23b3407181e903e203746d08e6b1d1a370c2ad8e568ff703ec1c8839306be24a46b380dd0ff6101c207c787081e23723fdc02300360d841af84ef24021fec09788eb022e3842494c0fb103218dc1c8839306be3f8c6b28ec303de07a40f88f171cd23a1c465c06706be18c40ba8ec71d9214bc7f486e10dba3edc40fc0e31b3d206607d83850036005404280fb06be206440f888f904635841c78d6290470e6c1c48d6a903f0d7c40f8d731ac635e46b5838b1045207e40f8387073a35b442acd710c6e35ba40fc35f1ad235946b083910c6e359a40cc0fb06be207c40c8745053e11bc1cf839307563ad475586371d590a7e1d1829e90330d7c3608f2110aa2e44383808f0b260fd440c485581f60d7c354875b053e3b0475483991d6e208e31b91108b8f171c81e4815a3ce301a389cf210e261c1a3c1ce510bb240f407c864f0a26141c1af820b0b5e301c88688dc8eff13a427084e51a063414799477d89520fba07dc8cf08da03ea2dac27b17e503ee2da847501f516d61af83630b691dde13781ab04551dc62ec80d081f7233c1b0835f01f51d7606e83ba8a930d8c2a4475b8d823c845c883e10e0d1c861b187f50a92202a389c593237d03ee07d83ba89df0d8426884ee8df3052481e46f389c6139c79946b188ae23ba354c3070d823c847d08b908b6b16d4214469191aa294c3f5465d87b60f645c645c79e861c1a2dac42b0ae7176407c80d08a3f19242638f3289df03241fe440f86c20d7c88c83ef0b260ed60478b8c8767115c465429f86be0ea41cb8ea884bf039c07181dd9b5602e41078e988393161c2c5825082e314bc01d865d20f5025e6af8d5a80c7083c01983df034a3efc03e404f87b6) (ReplayFast.packedGroup 6 0x122431a829709de1da41d8843089df00543178d390c9a0bac24481e91f2616fc642449387c2001416e82eb1a46124c67684ef096b00146308289050e12d469b44ef8c520a5c682839115bd124e69183e11a7218e42a58493096b108c6084493800a31842928fbd0dba362a1f0c3e1190a00540cc8d11000a31840738ca905ba0b941aa864d05de192c241848919da124c25a84ef088e159c72682b10a3607a4320853b0a82348c6968229199a08446458a6f057e29d2277cd1119da124c25a824d1a7210dc31f8a2c896b34440a18c3c892700540cc864d0c960e541c48d23199a158429b851a87c3039c6548d1107c21b9c38f8ced0ce20e3c6824455800a27fc54c81751fad0f86676855b18c603745f143b385ca0bac2fd82b51f890e96209845d08510b6617382d905290d8e2af84550b010d8671c80b8814f005405080a6813b0274088435f802a14fc040425d802a0974020400f8022003a0edc1db06be36ac1ec8d9e86bf0f7c1f08eb683b73bd46d983db1d8903ee07c84de8137095c8a740358402147a018c3270972125c2494023a13a1d1200dc20104ca094200ac09b11fe00c407d809b11fe00c427780150316054c25688cb111e0c6c00d83ff016e037406d8167084630cc22988ff06c218dc011846f0d920d7a018c4ef002a135401881db031500c60188453006a1ad41d283b280630d8c26a8015031612d444780b70196036c4718cc109b21d0c78f80310fce0b143ed43a58036472a1afc35f077a0e94348451f86863d7a1fdd1170ed608ec786436188da03ea018ca5302de0cbc430401582fe0054138830b00360d841fd84cf0992060c400890f11de00c408d916b113d144e19a90ea8a1b36fc8c38ea68a0f0cdc1318f44896b006c1ff41f18152089a033c6811ca900ee1998baa803f125c8f84015802a006c1af90bf003647f200ac09b11fe007c00a80238fd6233a00ac01f0a1a141c28f858106be008c2898ebb0de602e401d85311dae147c03381e903ce35dc74d838d00b61b5400a8dae80cf008c289835f1d761bcc05c853100363bfc76b851f1cee019c39081f11d36409437086dd1f6e12d46d747218de609cc0f946f38036008c2898eff1dae154c1af8ebb0a3e07b40f183f71d3639dc6bb8239071a00bc3b345138a26141c2d8451f8a26141c2d88023003e0d7c76b8ebb1dfa0e2c46740238b26006c0118f29174112d606c83fe816b08541078e9a803f006c1ff80b706c20fec26884cf096a406c35a8453013623fc0c187bd09b21d0c3a28f1f0d82147c52987ef0f46301c3e9401581b6005400f80b501d11ad600d83ff06be1d7205ac18301691a7634e86528adf001405c821119210ee617783b88137006c04d451f901605ac47c44e5861238c2220c2111b1d0fb61968c8e83c31d6c87340d781c215ba018c7c900622422011c1e11211006e06b801b088223fa00dc0d70046131c1b083fd0036036c272851f01c20102130c0ad1ee1035e130850d0a26172c06b850706c20d7c065878707fa0fbc1f684c5015602b42d783f9a312062a130c50d0a26172c1b08261098a1d8a1dcc0050451098613088ff11c6143428985cb01ae008c22985b906c2032c1fe84b507f2060c47583b90a2f0ccc78643f991fe238c37942618a1a144c2e580230b721c8423a84b50992131413083f911fe1fac1c280d708a611bc3a386bd0a2e0e9431a86370de630cc3de451788a6006c00a807501c6039c0c580850636059c3b280f90c5a053428b86b48fd7101c46e43f98a26143439084750b961a2440342618a26143439084c511fe0fe426484b508ea172c06b80230b7220a4344826082bb03e4047815c84c323fc41485130a0e18cc42686630b62062c13280a901d211b400d801511aa1fac8f582610109213618d818a9053114c403876506361ef437948078a26141c19b830f21de44fc2d846f389b21d0c3ca890f1e1a43a437947218a1a144c2e583610ec5142e2858d0e8de70c9c3f3440f8606084c0b043b98de624521b1c4b90976202a011c40f11fe00d42dc85130a1a0d7c22085cb01ae008c1b188d5077215fc4144363900243a43cd86cf0666103c47f872106c605b40898e8911764794477402386be0d8c06581830f0e008c21540d786c2134406b83fc8fc3098c0b846b1895e16ba011c023002a0d7c1b190aa89c305146ed444189de1102249c2fb1f551106220849311760b0c44f44939e0e200433e802300361384097860f0682124c15b82e90c92133c79984ad16ca045c47a44938976110465e84cf0046006c270812f0c1e0d0432487e11e3e1d0c24986b1184e346c26c449388a6136415b849305d23cca3f0c4bb09ba05b4197885289c3118427046b58d6a225408b87e089eb0c241aa4441888213d48c4880689eb00c40c187a288831a143c78d1f08820cac42644418976133c27a85fb0d0a0cec129836116d21b3478f869f0e860ff45b5887308ae045c220847109b121ce44a82c110e52dae18480e106a92da67d88bab11292d9601887c8874b0d7c1d2911107160e646b143a586be3aa41d28ed496c70d240c54a2b88ae045c84a41db82a6192426781da942f0d1c12948eb91d61e8a471c497092a238a426c32f109927ce7a790e692e70d0430791611c6124a619791de91d700c440347bd893212543de48d38b96)) (q (ReplayFast.packedGroup 6 0x1b747e481a51aaa027211fc0ef210d027600a819905122f2c61a807301de027401241e7800a0bac16e8297039e2b7a0f2c21f039e04dc0278005091a0b74241847b05d61224627852519aa40343ac86dd1f7a300421382971a16079c8798a0b034600b40198b871772079438c8c950422342210fc1cf009e087c65b8005189e149411f8cd4843f073c09b804f0072087c292826d195a153480687590eae1b747e48fbd1aaa052c5fa8c1d16f60f9c0f28c892202038c5d8426d82ca14941368ce514121d64146862519d109b6292823f847e403210fc01503320014246848308f612246248c4d0a46153405c8c81190e1b7c3ab8ba517d63f240228d550ebe30545e9808b01e5073e6fa804e826f013c09b821f009e15ac002813703ee28c209bc04f0ad6001407381f504da28c417282eb039e0acc002856b03ea120c244813708920bac02182bb05ca0acc326864b0c8e1924311850106fa16bc246847b21ad04de2b5863d0912120c22582bb0ad6001432682dd0c8e0bac21390ed052a0a4c1d88399026e1e32149c64913de27ec4fa89ed0c02015a136c039009e039c0e780050ad607d424386251c96192451a82e505d60acc50984830912112c7508a2c839f00142b581f508f612241f381cf0855079e1448d0a83b30a24672404f83b2039c02741a98552306203ecaf314ce1664572404f809e00e40ec800505ba11ec175848904da2dbc31b807d06c618c414b8b97051206a42b091a50b0106a65cc82e505d606a45b9407d83ce01f43188b9680fb2dcc0028b6f0c9a192c16e82e505d61764144829700fa18ac5cc407d802a17ec15382b510c601f2136c04f007218dc00282c7009e076401c826d03ce153c1d9862b086618ac14982eb05ca0ad400282dd052e052c6388289054e2b2a1d9c04f0c6200e2163c14b189d09b61b1863704da14dc2c0854f05d60b942b082b50912120c2238649146a28b45098601086509b63188637090d076602780391bd618dc01c863108f612248d2864b0c9a076436d91ce83b300548d1807c834318c414b418f800a063c62e828b17d5063e144878a81d700140ec8c45175a085464e407d8af2113a02bc00518be0a1c607404f8072001416e82eb07d6015c1d981f5009e01f414a80e3180a00146298c9905de123416e848308f6191c3248489177e089c7b9820f18da29a453589370db2052409d849f0ee6341c61684e9058e299469084b909b21d147908e510a5e1dba03ec04f00ae00141d981f500da45b464c8015007e0014629818f05de123406e80e317ba02345df8cf500c6021c0128033041e345407580ef034230b436986d700ba1acc347807d06ae0f4c6948cba809f015c64c8451197609b40028c5301c62efc0278cf48767015c0028c53077232ec20583b314160a241438d1d180a00fc1f38c2d010a01b41f08c7487670ee465d840b00ae001416e82eb052e0a5401f808500da0eca1dcc00505ba0bac22890b5077111460028c5305120a1c68e84271809102e1b2826c83530ad40d44057800a314c16e82eb171607ec20582971a3a0a245058057077332640028c53057627b4108820f0771102e0028c53171600b40fd8c9919b2114402d83b3081632ec29881450daa30145df84551a423f3c2aa44559c9a15a21d9cc75076618946904451971633642858397083e341a02bc05719750fae0738b8b07d615a2205c427180a18cc0a48d0687d72e2c228840b07d511465c58cd900b600146298cbb0a1614c40a28c0508a23f3c5df4451800a314c67a843198ca1c4486743e199b2108c68383890e810ee65df87191a29087e10f83ab075a33c2136ce5b04d90ec664c8c910722323209bc2570732084409b8d08873315bc67c41d9800a0e640ec8c56873308441078bc28577001417782dd044e1c641dc423f8e7e1d620ecc2131749073e02182ba80730ec45ce80391a4633b40028c610a4a076201cc3b1173a00e40a58d10807300e43178d38807300540e78039000a31841d88b9d005a193417584890c6a34dc87986d30e16412c64281990ac23e4c38a41cf99da00540e7819907620014630864d05de192c16e82eb047e348c2b0851b086214d429b85332366079c69b8cc51a5a32a411482890422297a11fc00518c214941d88b9d03b30e64016900d029605143ac8d1118221b7487984231a6d073e150800518c20ec45ce802d05ca0bac64281cf056900e60028c6107622e74016823f05420f8401c8c85039f33b47b386e10dba43cc0a58d371a22189c25a91371a4500e611f800518c20ec45ce802d0c9a192c0e781d919da00e42188b891a4510c60028c6107620b7417585350a6e46cc69b8cc50512282a1f0c2e505d60ad403982b6847f0ec45ce823f00e610c211fcced190a156c1f08d39000a31841d88b9d005a192c324814b1a2218a469b90f30da61c2c6288fd9187a01bc2218be30c4608fc2b18d3287c33214029800518c20ec45ce802d054e3fa437086e70dba1c7c8798d3719da0f847d94431827e30f21f0cb9d1e72331420f8d1087630bbc24182e505d612240738ca9076201a4036806b17c6092c6428ced187a0acc11b82a508aa34e4228843d15390ec6172847b05d612241f0849308620ec43178635056a26740f4876c8863001463082890c6a34da1d8c49307c2001416e847b05d6) (ReplayFast.packedGroup 6 0x33c1128f68819f44b404bc069066e0bac79683091e7e080404b8f19036e011c172409780d202b40228069044a0a6c29d83370b5a036c0e4406985d61adc19b8f2d04020c2479a8227036a01a414980cf218501a61848201044e0cdc17587290a7e336c79f81fb1f4e01c4283404584020bac1848337008a373c17682f2808b0cdc10080451e320c24175828f0e3a0bca022c04505d60cdc7278201039e0c242c98587004e336c04b853d01b601a20d1c69b1aba208c2a48d60812f080419b845501b6092c29985010a3a0bac2c980270d6e089410582850466025c0718c96812f0d247ee83bd012e096c37886dd03460d845184097812e28c222ac33705d6164c0138f2d06123cfc02282e485d70c241758005204101a6034824a841313242db417d8646096479b416384121642051c0a302c63304567416383060b1457e40a38146060c57e81791386061458880a9015629c458482f7092a05f43b540a381460614588849501562c22051c257030a2c440bc89c30976060c57e80a914e2096454f8a1b014602ac0718b0902c6136c26c840708a62c0c228c57f0781058e0c18afd02c6226c3a28f210e1a0b145898acf03660b943fa444f9efa0ffc08985b91ea9040e22b84d8803b015c33b4017803a005c08144498c36185c029443988ae2eea21bc5c907fd10ce17d8f11069502c618d84b3021602c2218c60d0bbe088c1f3442b8402092c79e835f044d0fc63608f211e550ee607c920c86d710b42ce842882fb114c162817d14362b3c58a836b0d062c4422b845b161a2c0c306857f1f0d0dae22985f30c763d9430683b882fb0b145678a1b08a605f42f9863b0c823d940ba8b0282fb0b145678a1b0292114c0be8b130d0e17b458884b908ae116c5868b031f2a15fc4b1863d09be17ec89c86be82fb0c9c332814902860d24327868d02fa258c81e86bf1e3e060489d89c282fb19941a4864f0d1a114c0be89c306d60fc4586440b9e3e13721f8cf95058a2b3a1f5c4131ead0f9e265867287c3129480543b996061164586436b962a1a2c0b484350262045c57e91e50d961b3c3608f210f361a1c5fb8b130bf60b145678f87143615fc58184591c362bf417d818512c62e441b58fa116110dd63608f21207a3cc432842238b8a17040294059873e10c2016c02d00b20dd4847421b8436088c17943b38abe1732154c2a9054a39821d8ce09054e37fa045cf911ead0056045804500290e662fb90b922590e0e14d8c432219015e2b18f530b0e015a1bfc60f17b50d8e260836286e31afc3c4836b97221c1c047859318a90d8e1998f1f0f2a294c33580b70b72316a079c4c31b75005600a80f285cb00545e042c7802a167a15dc0152355040e00a810285270054679428d802a1792136c0152279093600a90d8843f00548b941fb802a170a0fbc01516f102f600a80bc81ab005406a41e7802a337a0f2c0151a2d077e00a8caa83b3005430c41cf802a14420d4c01516e1020600a8080834f005453041a5802a328209bc0152239037e00a8f5a819b0054816409d802a3faa034c0151fbd015e00a8f9a80a7005428d4025802a0092027c54b0a4215b201cc2a7035100de0028c5f051234d2000c00100ae013c06e83f08003013c01b8001007218b4319805305de0b9412580050ad607d417582dd052e0ad450d8069188231fc1448a0e80d3001417582dd052e00141538ca518be34d45f08289046e27f202bc037009e15ac002805706d607da02bc001007201a43248037146a191c519800108a60b941758497097213643a1879500ae17ec15a8a1317be118451640578c9200dc51a84b90002114c3238a33092e13643a1879500ae0bbc17292030cce458c5004057809e00dc00084530ad600e400286470c92015c0fb8a33146a027412b80cd145e00c41a98a20819b00042748038813b192402780370ad6001402b81f7146a191c519800108a600e417782dd01b6089c4f880eb060a164c030806989d228ba030c49709721a7202bc04f006e00042b58039000a0b74175806901be07d43b48295141618cc0c7403780ae013c2b580051bd607ec01b405780720004029c6470c9213a4294403786e2473a000c01503ca087c0e781370332013c2b580050c9a1234325848308f612240008c4d0a9a00dc02b809d0ace146c3a4851d031e403402687571f9235541c18c1500a601840ef82b101de2f4c0668f62813b001431e842702922faa02bc13703ca0004244848d000a120c23d8c4d006e013c10f81cf0ad60b7417580570bf6111c56e91f30c79015e00a813703ca0004244848d000a120c23d8c4d006e013c0e781990c9a192c62f85670a3614741bf4037800a10d421b843918be093460a4001802a013c09b821f039e0664002864d0c960b74241864905d6122429280010a82109c28d82950a8e159c2b884470eb21b7402b8a0b15c22b740d381d1006e2b2c3008c0e80af00540278525026e073c325864d0332087c00085410a36109c2b381e500ae027421b837e813b0a1c5fc4001802a013c09b821f033215ac326864b000214f428d85670c7900060278525026e07940e7856b013a3374693854d201a0a243ac87570dba3f2431e81a71aaa00046188383086a093204ec00505d60b7414b804f0a4a04dc0f2821f039e079c0ec818f0a9a403402687590eae))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc0cc819d02522db211cc4c316f9068624b84d8831b03e479141758f72439c4344173800220b20b2c649068e3cfa075c4b3108102668d1916d003e06640cd8197013218ac31880eb006e115406e8165049503ae00f80eb11360b0c45b40eba2da0264315857f0c62468c075847b0032038c0208001003e14542848199033a065c15a829f05aa476c1a0827d0d1a062c259917f0cc503ae0cc82b901d6226a04cd1a3003e06640cd819701ba063404c8037049601940b2d1db039d02668d1818d01ba007c28a85090332067404c85af0b6230cc257865f0caa0b5413e81cf0566062c0b985b6813345b48d1818d01c6007c0cc819702ca18bc0ba81a1039e0a6c5cf842108c20fd423d830d01d6381c0e28099087a224a0e7c287039d06868b6862f2346037428a850f0332067415a84550682234a0bac199033a065c4188239058a0ad48ed882a82cb45b48d1857f031a0374071801f0c7605940ba883282cb45b48d1816521a630ba0b2c5150a1e066c0cb83f502ca0c345cf82a7186606840c58fc700ca234a0b2cea31c6a3a2c74d8e9f0736059211cc831058620ba0d0c2a3050e06820e7c86303430b14444418d8be6007c43d82c5116d00de42d883f04b222da00fc01f006e0b5412a40eb85520ec200fc037066a226c0d0818d01d600dc19b831f10b609f40a8883f10f609e418086430a2a143c284851903fe1bfc3c9801f11f5068601b8335067206843eb418d806e0ce40c687d706720cd40d0c2c10fb906360c680370676221419a82c11149063601b818d066e073a0c6c18d0c8a054401b8335063e06848c48843232e22020d0d189114106362608037063e06643cc86cb02de02dc18f866b069e0bf2075c037066e0cd419d8339063e46240c688431222220440188a101d621720c6c1a1006e0cdc19a833b063e190c11f8151097606344428845114a217c18081ff04f20b4c3658fb0831b00dc19b818d039f212419a83370582212a0c6c1a1047e12ec0e78497006e0cd419c831f031a006401082890cd243a42e785510b7621ec2ed812d04721e7c39c8a2b237508e60cc82391cc60ab47054239833208e408a8e0485fb16e4286823b047236f2144c23f034200dc19a879b0d9e0a247d7886285131e643608037066a3f9c0c190e70f5908fe01b83390ff9073e1a78036834309f401b8337066a0cec19c831f107224043fb889710b221d4075c27902a2191417e86cb1f5d00e6234900a806f06840e782dd06aa00dc8b68820806f145428486470b5e00040cc8013033a18c4315857f056a2034075880f1022063c01b823f007106860e782dd033a065c14481a106a90a268b681cf05ba191c0ce8197104a060c14b82950ae61e92112c30d107d073e0cd819d039e0c3c179847d004e164c5d041cf907e073c1128288861b24142cc88da8513066c00c819d14f20bca112c351039e0a240718197044a11046cc8225832e08541098e36839f08948d181ce844b0d540cd819d06a208941794289804e3cfc186830905ea0a242ec887b0f8a241424f86a106d90a263e285150a1216bc43d80130042065c08880ff1bee0a246f041cf904a0c343d2849f0612203c0bf81890fa2207463b84bb0d7e3c7c7d881cf102111ee0cc801900420674097907d026511560cc819d1f190bae41f870d11b5073e0cc80190042067419a81cf05d50d36190832310950bae0cc819d0efd0a7e0cc819d067e04a430a82bc84fb09f40c48185053e03fc43d427d830a062413e829f8f520b143d8427d830a06240c0802100260444175834d058a22f43f1849f207a128435f8f1f04fa1a0c06888c10bb20ccc82a91df115d09f6235829f04fa22bc1bf8bab0666230214fc4a1053d0f8626383bd89420d8623584ea869b0bac43287d71102128481e86bf1e3e4794437877120a90bae23582a7a21e0a9a172c68707c10a9e010801302221a1c25285eb195e10b2152c68718b109f613e88888547218c12d830f050d0a4e2f59054851f132c8b4425b8042095400c825b025a05fc143c2c10586219212dc0210026095408882250332066c0ce825b050e0bcc18f82c10586219419b8339067621243eb8885022a13047d78dd50d9e0a9c1a6879b1bae08e4336428797de0a945f3425b8582089412a825b050e0a9c152850f0a320b0c0a4886506720a3c79f84610c92188c61c42878332066c0ce82c1058604ec4328c1906720bca12dc13b04aa08940cc819b033a065c1498c191bf60bcc143831f0fae1ea40a48e0308d6096c24c887485270b041518255044a1f5c3d482c3029221948c48881093e096c147c19b033a30a4179834f1c41096e230846b10de28ac43a42258332004c00c802102aa054c12a8111044a04b412d828f0fae045460b8be5054e052461b8c270c5e11b460f8c2318560e44433428f804200640aa8225025a06640cb828f050e304c1528c3e851f2fb41528be484b7008400c8155044a04b4009815304aa044417181970f5a218c07f8be917ca0b141448143027e22246058bff16ce18cc436422585c605540cc8019004206741124255833a065c810425182a6191c18d8f3e844b0acc0e7d18d0569072619e8254819f186c1f3409783963e12040c15702b2009406b9122808b0114242848f0dd20bb2034c2510102092a022c069008a0cdc1848355012e) (q (ReplayFast.packedGroup 6 0xdc0b284af2132046c10cc2e301c208c208dc11b04d2059401b84af21320f1c0e4c0e10c8e196479f848502aa094428a850f0802172c33f818a8237059401b84af2132196410c864704ae143c2848199033614640ce8275101a032c1a282f7104e0c9c1a587030236079c8b281550fa1046e0658345104e0c9c01b81650432203417b825706961c0c3ca85150a1e09141a1833d03924314408811b10350866056822e82cb0acc01b85090a2a16bc07290d2812b02ac7bf403786a60acc16e803702ca120c04a88b682cb0614346409585ba467401b817904ae0c141a587051e420bac482403785ba039c12b8197043210f404a803712821f14346848302ca09d418e8287077214041a6829b01f215f221ec26f087a204a10cc2b305ba141c04a80370d1a120c280409584ae204c04a82690431141e16e825709aa1a3424188db116e0c143e28f37107d0b7633e82dc8907032c1a242dd8a0e120c07382dd08f609441dc881304ea0cf41618810877306640cb8ff685bb141c28582570a1a22dc1dc82dd0695143641f88db0e0a1b0460387c48a17095c13491c88a0f120c0cd8197063240e2241c5150a120acc2d842318a2a143c1ff85b7048a120c26784c504623cfa277c19909dd0c1619183250fa9025641887b1012a22aa10cc84f106222f445581ff060a166410c870c8a03145428785090a3222cc41d88d910b205f43e044ef9cfe39e46c8821507be20d2269cd3b042a360a25ac0b91b1e0f7c72f41c9878e316c0e48c930fee1f743f8860123b90d160cc819b068a40c2249c311213d123e24b84328897104c22e844a891b104c23084c90051121e20984611ead003602e8087001910762f9863a882b105420e447d8826449a23dc31b23a90bb60ab80cd05d908fe11f90e688ab0b144c744498276057a12dc25b092a28ea05ac0b51b29086e002821a873312ac1cc444582aa3eea16fc68512e50abe16f82ae845f0c6411742878c1e0a1a11cc4a10471110e2508038852712ac14940f388ba03ca00bc011002d110619a8f84874b12841d242e1895e16920f2c2e103c91086051896286ff1a0c1bf43e1860e3caa1b6c6471a5d0bbe18c84d283cb0bbc0f2425b81b2096c18d82c5141e043442a434fa15e20b217ec4cb089219da12dc499125d0956187833b0039019e209845f1d110076340801d00cd094e3239182846f19f43b241639c8617240b181d882e70cec342825282e344540b940d9892e473424c89310156060c6608a27058a2842013c36d0a2a143c0cc819b033a065c12b80d902e20c2c8e082270b26009c1f08255039e172c19a834f04b6036c12b82fd1ba608dc740425b8616095c0cd8197109607c412d43e183360674324833b05e5095612b830b07c105c61b6819b032e095c0b891c11e320c6418b8255116d05c61b6819b032e095c45b817105aa089c154c0e3234620820b8c2570b26009c0cd819d02e2073e323917682e3095c0cb819b03e20f8418882c502e9036606c836d0332066c0cb8257116e0c2c210817081b30db412b843d032e066c0f8916f069206640098019004206748b691a30106000415481cf0222019422a900301b21cf4313812f088610bc209822b088a2b6c617443d858a0aa4407442181b6089a0f8c31703e10db61b6880c8477294c11d90e887c31454284819b032e089c35591c0806700cc4f58fc287730bdc17c87a6845f066c0cb822e85bb0c9c191885e839306640cd81c8845f16ac11742b384de208214fc2f9093a057a0bac17510c909561628174847f1b043a2843882eb00dc3e28199033a21d4440825502ea1d0c3a28f1f0f2a1b0479084df233603e42ec829f10de12dc8f287d7067e08fc7fc8884847f06640ce90610bf60ad20bac255056605d42ec80d1047e466a159c013004204420bac25509320be40ba82b302c105d612a817505671afc78f829f087221ba14fc29f0826118482a86150fae11d437a844a82eb095417c84df047e05d4383423f8f123c7c21c886f053e1f5c09d84dc82eb126421c886f1e560a7c25487d7047e05d212ac349039d08fe1ef9166806f0acc22e82b30f8a09f412a82db05ba0c4401b8843047e130c1dc8f371276237a1dcc2570132209201bc7c504fa095418882d5050a0acc0cb803704a6108442283b904ae02641f044218f8a0acc13e825505aa0c4421e8037869209f43418037084110f640a827d0986065c129843d0772095c04c8bb3102d10f65d9843c847f0c9419383211006244411f88a0831b17640c6443d91ca20544224421832e0ee448543e1901e2034188842085670ae415943b18d06131c82842b98d060f82159c27d04aa0c4415982b911e2210c25e82c3104a22841d885fb064e026433482570d890ae6159827d04aa0c443e281970772095c04c818105861f4415c8810806f06640cd8257081a00da1dcc49f2362416c2ec870507720a6a159c27d04aa0b540cc80190042067416182b3114910860ce819707d70a5c2b9829485731304193849f05f206640ce904305720b542fd9006857306640ce819705720ad408982d502da0a5436580f922850ace1598181025d0ec60cc847b05710db612b80988673104c186c6151ead0aa61888254854f18341f542a38c6e45b2144c63122d90a1e0cc819d06820ad213cc4bb1f6105960aa8164847f) (ReplayFast.packedGroup 6 0xc3c3e3801d05260c7412984b90c8a0d5c1ae835b000e002c24a84d70e861d14392872707c6164c23d8427084632ca003c0f9000e002e18282c510d5001e24a84070972191405d84fb0016001c00184f709b21cb43a382c30d7a180c3c086af0d7601dc08e814c863b068418786450f8e0d1418e88ac868b191c8c187c6863b125417082ba861f1f1c00e801911d200647ca887705820ab444c4305821a0e6407542c788be404a12ac1790f8d06863e3801d04aa068416342fd91e605cc45f41a183420bb447941a18032068447e42eb82260a3a0d0c1a105d60bb6306848685d705e43f942c78032240c3e382551226068416342e186ba0d6c0a884bb0e550b1e0bc880884fb1a2433e88c284ab45ec33e890c834312ec0a8835b06ba190c24b86950e8a068205dc35d06b60544395401d803a045c12a8119022602ea12ac179003a060c08c81170fca1f7c1628bfb0fb108be18d823683b305e4402401d858e1f1c00e81790ffd058e25581d8803b0d641ae84b7087e1cd43688151045e05b465a913105a209f424a849702c61f343d987bb0f96133c00e416382da0cbc0b1818304a9058e0c188bf11162144456831b05c2058a163c0190f8600641638019045e060c45a42c782f21fe215dc1790fc902ee3d087af09a2032405d40198312006445c42a5a07a127c84d42a3829e05443d9817f0f4109f61ae835904f9063679086c1207a063472842318986112a01cc36306e1006623584a1046224340c2801903020aec01c87ed0f7608bc16388d711c20a36343823880730a3415d818500720bac235822f05460b1c15288f2851b0aec0c082ed051a1fca176c03905d50aee0c080190072128415d87ed0fd211643f982eb80020b76416834f018a035a15dc18505760b7416382c30f5e185407942dd88a6061415d84c309d61a1c48342bb88a6006401c82bb05ba0b1c15288f308b2234216ec7bf08b21ed2163c4c1093e08ea15dc8c508b2235a159c26d08762fda156c615090d006600c868309420064263836085530df41d2401980321a1c00c912f058a21f211dc2fb06b60d7432281510dfa1e4432883270d2a1b2c27d84f117560b1411d87790bb900660c0803909f60d5c1ae835906b6233448687ff120e191419381510982126c17d826d0dfa1cdc3cd87910e46050c09f82c517ee194400c83ae854708bc3df428d830208bc3ff41b191ee06c4438422f897e08bc7cf91e4807300e40c087fe85130b143ec428784f63ee210cc36f0432176467384790b260ed47da427d843e1cbc21f42518bb2194c2c98ce6807309443438251094a00e2136c15106ba0d6c23986d102d909462218251120d099e22780b702de2dd436785fb0f3640fc838425183121a0c12884c1097e230c47b80f30586185445342518d0609440c287c684a3190c0a8835d06b6127c18387250d2a1afc3c486cb207a31dc3288fb10bb2094409d8255a26205b419288c284a303e409d9131110e1fec453424d8c1a3d5a122d0c70f7508ee19284fb09ee1e643658bf720e605b2118c4c70d0613aa117c35d06b2045c21f422586123f82016c2ad0059088e78f87950475087e1ad835d0d29086625480d11ca203e43c89011203902d68db80b4842b0cf413390f883f738940b0401d86760c3c257801c83ef131484941df8b120082009c01305d90076009801c83b3004c12a41c980260bf20b1c01302c5005600980148353004c11140578026015a0d2c0130861029e00980a6833b004c163419b802617520ccc0130519065e009826c8323004c12641758026087a0b2c01303f504de00981f6817b004c05e40d58026035208dc01303bd037e00981d8819b004c1b64099802606a2043c0130349014e0098366809f004c09b40378026037a013c0130199009600987488043004c029401f8026009200cc5210bba3fbc02740138236021c01380371042026428a85090332004c0cd8019004206740cb801f0316059479a822b044e044416a831902ea07d40f980dd0b5a0724144862b0d1a064415a8b6107d2415409941c9806e065c6718de2832320840cd80370132059479a811b0026008408882a3051210ba0b2c0370551007e41080370332065c302801e823700dc41080990336065c0f8408784fa20840cd803701323cd40cc81970c09009e01b88210132082c013405f8c1a330a00fc0370336065c83f801e80b330cc0c5405585c6121433c40378a2a142401b80e701ca0384410826f00aa01640b285b080b3065c1fa811b11b60fd40cb84b509de01641ef83d91b4101666e88d831b723b4402f805880ab021c410826f04e6038407280e7006e095c28a8509032e07242d88215096a13bc10c82251e06360c6dc88b707ba24146e8805521f610cc35383210646064210cc509039200dc410826f0a2a16c407384ab0cb6109c20f8d46842b236c0e4c82101c209a428a850f0391021e410826901c2145428785090a320e1404382bb03930ffc2e584cf0b6d021e410826f01c2039407380370a2a1424043920902cb1ac47ae40878a2a14240cb85b1023605947688dc31c823684295821507be00ce043803282cb065c1cf8d571a76134c1ed8834823736c405c8dcd1d823c0c0438531042a1edc019403786a6039401b8165095e0f1c84c811b102609a40e48165006e12bc10c90988237))) (q (q (ReplayFast.packedGroup 6 0x1e0038057120e190c0b88499029e0d741ad872b08ae23b202bc01906ae0d6433e860b0956067471682ef0b0e16c429e8eb480ab1afc3a1878917223e8426d4019800e000c00c400988be0862001c00302fe1ffa001c00702e2126425d805500ae000c17084d90c860b443a18745212a3c7c3608113036222fc08b8c771f6223cc44188a30c3e144a001c0030c860022001c05700aa05c425d80070932053c1ae835b08e61bf43688791019e000c2ec8e51026e32d4451860f0bde17840ba4137800e053c1ad835d02e2126425d86fd0f22033c00185d91ca211cc368805700aa23cc09b82eb09b904de02a8007029e0d6c1ae8171093212ec37e8791019e000c2ec8e5105fa015a067c007029e05c425d8499043e1d141ad835d08e61b1c02b805501f2091426f843905f9000e0038171093212ec1ad835d029e11cc368805500060be417f8307117e220c3fd8fb11145000e0018007029e0d6c1ae8171093212ec37e87910b261c1c004c055120d000e0038171093212ec1ad835d029e11cc3638161011e114c8f086fd0f2201547c480030e0e241a001c00702e2126425d835b06ba053c23986c702c2087c3a284db00aa0f7c4708003115a002419588910ff6439c4354009800e05c424c84bb06b60d740a784730d8e057c09e826c8007001c0a7835b06ba05c424c84bb0dfa1e44728821f0e8a136c23986c702c20f7c0af86a309fa13ec00184f709e213e400491a880af01540b884bb003a001c24c814f06ba0d6c4898643060e091423986fd043e0b8407c86c70f221d1422981611ca2194c26d808f1f4217642c98f0f11cd01560b884bb000e126402a82e109b20b441668745212a1b042244055826e104c255845304fa0a1c265828b2252072402b83e7019e015202bc057088d072626582d505b619e489281c88517132c20984ab0c8e196c7a985f505aa0b6c0e4858d0cf10a1e00e890c84fb06c413e401982b600640c5427d803a09f20d8c169000e056c00c8b62826f06c42298171097600740038499029e0d741ad9189026e11cc36886c7050e230c8f288f6850f17ac255800702e2126433e82370c160b5417a815f01f210bc216853d08fe19dc33c8587013104de003817109320b4451585eb003a0d5c47b867d046e182c66582d705aa14f47cc8136836305c425d801d000e126426c87450d8212ac14390e703610a1e003817109320b841688a2a823b114c08e401d82e2001c24c835d06b619140a784b90e56116c14386c718ee442c3a2843908a60a2c199832d003a0a92159c6150a250076003817109320a1c36382c902c2023c0af80f9003a12e41ae835b22161d1426d8645029e1cac22986fd0f2246248a482b3106e220c7d0886a8567001c0b88499050e1b1c1648161065a12e41ae835b22161d1426d814f0c8a1bf43c888a31f422242152c8c90fd211f444642a38be64382145c1710972001c24c835d06b6442c3a28645029e1cac21c84530f3201dc476401d82e212e4003849906ba0d6c88587450c8a053c39584530f32007414584391162104c893888b065a01da145c1710972001c24c835d06b619140a7872b050e1b1c14440098516103c004401d850e1b1c1ae835b02e2001c24c8645029e12e4395801d0513052426f401d82e212e4003849906ba0d6c8858645029e1cac22986cb0f321f94874801d14a644c45fb85b9116202dc08985fb02390a1e00381710932053c1ae835b0c8a12e423942558c22181c010425381f20a4a126c41323090916003814f06ba0d6c152423ba16606a2066d13303210156324867900aa0b5406684910b123d4a0efc0c916c105de3ca807682cf0c5c054816682e3006447e4015899a013c0bb40078032001c47e400b882608241e38f59002a3ed2003c00b000e114c22b87bf082605c412687cc82e3002c25c8645000e115c3df841308b61ed4229835d06b63d5c30a87af065a01dc3cc82c10f5617cc12284950d2a0b0c151411d8902324a03bc66b0cd216e42fd90708017002c0038077023a244c2298457054e23ca08ec453063608dc22b81d911ed01de0058007023a115c22d845302e207640bc807683b30c6c7d28647095a054c2098487091a4194894860703bd05c618d8fa50bd64624256817103b21c646db88c883b344544764171895a054c0758cc1021605c488a8871058a22c20b8c8c9082605c4214912906f906861b7817b88f20fba08ec11d100a05ec45f845711e63e541628882823b047422b88f2823b114c086c413090e403c74440bd868e02f203bc4570fe5002e005800708a601dc22b817910120a9c3f94077892e190c0a884bb043e1b2c03b80bb8286137203bc4530306230c22b82a7116100761ae835b02a2356400e400b82f2001c22b800a803b0ccc159400b80161fcc00e81831161007625c84970475002e003845b02f2060c00587e5222a22a2005c4b9092e08ec7ca8288800f00743e381a1061e001c0c18645092e0b8415d849706ba0d6c32284b90e560b2c26c87451e4219441678ba709f613dc27882c50586414c2ee400783420c3c3e3801d000e23cc18d82550fe6002c46b818310aa22c408682c510e1002e322849505c1001e00381830f8d001e0d0830f097219143e38007117e002c470849501760b14402888305860a1c451400b82a605c40ec40078342) (ReplayFast.packedGroup 6 0x17a40d2400d809e10d417680a504aa024c1d7804b051612ec26d87430e8a3c7c7908fb1058a0b448e891750aa23e545498847151e46047bb85950b2e0032168c3af0976136c16287431e3e3ec43a28f2115722a8c54a8ac704f60b447bb8a5b0bb231cc503428b875e26ac4d989b10972136c168874513323c840549181058a164c4d187771319012e1d7804b09760c9426d87430e8a3c7c3608f2102da0b141828953129a251417782d11eee09ec49a85d918e62492025c3af135626cc4d8891909720b4402582c509b6266412b89a308e61d12049c1d9009e4292048ce510b9e2e443838093012216542cb828a84ab029402789a705da2ab41999113154a125426d87431e3e05b40898aad066612545d185fb191e16e409580b708090296176804f014a125c24a825513b60d160868b4c84ab076424a849912f1029612a804f014a0d1425c84db0e9a1a8c0e0810d0972136c16287451e42113a239c3110d82137c16180f9059e20644e2444f93ce26ec4cf899723023ddc0d5826f1d490d16052825505da013c1a2444b931624cc4a1896712b63ddc0d5827b062240d21a2c32313d212ec26d87430e8a1d3478f86c11e421a8c0b681c1060a262454382c515ea02a45af8a4f2302164c3bb43058276137a052c25506460bb402783450976457c26d80b70e863c7c0b68113014a45d42fd91d10b721012052c255009e0bb41a284bb09b61d0c78f874d0d460b140e08fb10e8a1b04052830503b2256a182c305087724cc4a182db12cd0d164f484b909b61d3435181c1058a267c4dd84c906ed0956176804f04aa12544e4810d1649095612a833117460ca62fd848684ab013c176911309b61d0c78f89d11f620ab45804253a3fe062a04fc3230875017e57f870d14d9013e12a80c9176e0d1412983af009e0b0c2258aa2809f03245db8179089e013c4a8805f05862a6a02fc81505862952027c0c9068e027c027805f058a0ca4548444f976e0b0c550434584aa0d14227847d01922edc239447b8586259a239c49708f612e426d8fa908e511f6227834504aa03241298179234e112c5448b4d02fa262a227c34501922edc12a8a17089e11ce0e08478889f1c24380846f08a60f321a2c25504a611cc21e80c9176e11ec25c84db0e8a10c41a2844e88f70b0c58a447585862c4a239c25501922edc1a3809f009e017c194844f858a0b0c5674449858a2bca14ec29d0b26328a194c4610bae447c1bd81a884ab2aa417680c9176e094c8cc8afd0652104c2308b31174617ec7ab425388920d9c12980c902f22edc12a82ef0972126426d844f0e8909560648bb705862a8a129c367089205e423982551312094c24a897884a7094c49f4255899a05e426a837708c20952239c0c9176e11cc17c849908ea475c12c8479858629c223ac2c314e605f45854473893203245db84cd08960ddc17e444f8d820292225d01923a111260bc896d08920d9c24c8a771642301c3608b310e8a4712224c179089225b40bc84d515ae07842298254889313341bb4447980e31dc52e443d82f2469a21dc2590b32123a218c2c308410d16188832305f23eb41618257059e2c4a177c2c3128d070619181c084a70bdc12c91d68383096485840a584a6137a04fc347014a027c06d80148097125c17740478382012c02380ea81eb3d8c07a8344885746bc74442cf9e423b3c16744238c9a438a1e2d0af09920ffc3c38f91078900b62ac802c883f161c2ae85ca882b3ec458243f38c8e12ac832404fa15a048400a83cf009d0fae5288bf312650fa67cb84270cc501ae0358e7c879b13241ff83fd20260f342b1866e87cf14ec1ee402988ee11d401443e386022562131c26304020c2c77684a681e3055c07843dd9a5608aa1ecc1ab1a263cd20cbcf6301ea41541028196878b44942e543b982260aca1dac22d0a7e089a1d7c497092a2ada1ccc41308c242a217ac5f905e90dde23085d7082644b401482e086e30c9c19089c686b3132c33e908484ab0d9c18c84130eca0d6412a436d892e12644b743678cfa285a1b0c24d1ed90d7658e8ad912e2116c0f0435b80863e5a1acc68d0d3212ac1b5412b89761a92091c12b0246007a15ec4f305790d5e1938bd50e850af613d82bc869b16a42d18020868b189414c431d800a4052027c127009e0274046430f8aee15ec01042fd85860b145694255a31e09547d242f586ee2e6a0ecc46103b109562d385a104a90436230810c85df0bec8eb42eb83563cd411586571a2507ee17c81fa80af105c02b42e18b4e168401042db8bda329a16bc2ff02c10aee1e282ba85170a2c15d42d1892e136c399870c859f1b0478d428f8bba1dcc14742cd8c963e2a165c64b08290b26193832513c100362e786030e760a3a001c00300190aee00184fe854b000c3a8428f80061ce2145c0030d2d0a1e101819084fb0b0c586426d85862a72099ce4f0d6e04ca022c263008909461288650848b3cf4113842b0506086a10fc51323c611020e4c311035609ec1f541b184f6471a059c4b30b56377c1e380b31806109c1f9419d972205c682f8706826f0c2413d8bf3003104a613d8f60819f127c35f8789081e1c1a02bc1051eb1007616a874a80331b2c3cc8bf72262001e2fd81130a25000e00e890d0032001c1478129000622e4161889c800f05c400384b711d9)) (q (ReplayFast.packedGroup 6 0x296052810d1399042e085810501a90296148810d092a001c25d82ad048a136405182c308b60292122c2ad09760a443a18f1f1f62028a054c33d02a60c5c10080a904ca091400d42ab84d2072c041915480d30ed40344291821a4292052d10701490a2e49c870d12c902960528b1a849b0a2435f8143081504360c1810c83fb31dc6038a68821b0434003826b03fa46244f341fd82e607f48c48b5e83fb07f48c4898683fb462425d8337032e3c7c7a48fb105ce1d2c5894197892a1afc63b8c0715e60114542410d800e09ac0cb891f02e612ec08681fd1e3e3ec4210914f131107f63c4870d127d04360b983370402262425d84951e921d0c26c845b0219065e135881503fa267c13581fd02e60a44185826b1e821d1419b849509b2114c20980cb091a3a247ab87e10f0e42bc0398615032d07f6183881502e60cdc25d824d150e01547a481fd05ce1d2c5384055860e125402a424d897605cc1858f411e3a1b2c7d8841308c20c3458a41d9822a0cac0d2417781fe044c7ed4077a312469a006c1770d7d001e0038ab5001a05cc03b8007169501de03b8007001a12640ec4077801a05fc003807713b107660c1897880ef001c03b845b222a2cd203bc3310515001e0038407001a01dc558817f135e44540b98ac480ef001c203831d001a05cc03b8b3f16be119c0bf83c513d202dc25d832f02de1b2c3548183131101de0038407063a00340bf8077167a44544f3407782fe0cc425c8407049a275423380770f321aa40ec424d880e125408e86a90306043688a897480bb116c5a04007800e0174086800c800f00340b9805d000e05fc2338495049a136c148c4b913d109363a1879513d212e41988076847b279c386899e80bb001c02e84950976136c3a18f1f047a3ec454f423d88ce0ce20f0ca9121ce2542095c4950029017600384950976136c3a18f1f065e0b440b64007800e003402e810d82fe26ba003c00d00ba05cc003810d08b62aca086c453092a12ec1b04007801a01740b98ac5001a01740c1849502d2001a076c45b13510176006817300ba03b40bf82d481db114c24a84bb065e136c3a18f1f02da044c07684c9203e185425d845b082903b625d84db049a1d0a048c4131d110176006805d012205cc0bf89e881230034048805d08de05cc18e81830e8a1b04076827102fe0dc2076c30902fe279c08682cf123d024602e800d0122060c0b9823c81231254194920280bb0ab40068173063a01740c1830908de1d14360849501220ddc60383af06f609c45434091861205a4048827105c502460b4846f0e8a125490282e316260b3c210405d8306125402e8377240a0a4202ec495065e04ac8d6805d02a211bc3a28f210d82480c78681e10b7a065415580ed1626024421042a597e6248a11ec17f0549078623787430c8a3c3411e86fb07c62bcc0f0898687c70c1c1f1424d88a609321e7d20515410ebe9028b1686f712541bb86c1059e48141494377a40a259a1b8c10d04490d9e07190bc8213159408443458356009c3bb83e707b10c768c4800c85c711bc3a286c1092a043490282a685ab116c4ea42a78842301c53842a5924607844df429392ce301c539429183c22b4a018c10f003d001e23787430f2a3c7c4a889af006207848988bf7000e2a42112c9a1180e248a0ecc183123d043624a84b909b61d14360804f933e301c48f4031935e00569028a9e801b0054027800d05da0764112803113b6125c1a24031854e0a44018845b021a274a018c435179a3c345d387450aa23c845a480311eee460416185270b9e160c301877b0ec20a94835825910ad08960ec804f001a0bb4112846705220b142098bc9021a26da148c2c3055a2c2a011c13b0045089685281d9801a013c0648bb700b1002e22f800a834312a40d0400d87a6003207ac291063902ee19a8224812f0c941b84081867a025a025c30707e100a61718080802b0034027804b005207645a58ab5054e005459a845b13b202ec4bc40158c8e13240aa80c90826118414985eb09560fcc21483cf0f0a0dec00a82d507d101661618b08805307640258467078a032420985eb00ce12ac7ab836b00de185418a80f50051012e26a867d00960d9c02c40bb89320be41fd408b858a255a006c00d009e022c20382c3055a2c0a049c2c505862b2a045c00d009e022c04983af08ce125426a83c5016e0ddc34683fd09761d4c0b786cb1e3e1b3c79087030f360b1403b8af5158a2d7c0e080bb05863e5422543fd88ce27a44f384b900ee1e647908f77058617648bc89c286ef119c1e280b7075e13241fe84bb02de3c7c36787030f360b1403b8af5158a07041bb8a8687fb0ebc23384c9135e27a425c80770f3a1a8c16281c113760ddc4cf408b88ce0ff430680c901150ff606483c587fe0f142b1808a875f0c8c193832513650c161918325135d0b46089806681771aa436580ba858f0bec17c897a854f0c8c1938ab88517480c7868753212a17ec2dc80b70226101208ec4bb0f321b2c3a28bf721d244c452984d90bf616e408980b70239013e590800d009e101c58d404f809e024c052c0a51399024e23382a6809f119c0068093009e285a12ac9cf240a2bfa0d2c0ff1fb500a65cf86550052401479440a5a22a2cc2049cb21099a101c58d80c9078a0ffc1fe8563058d013e06483cc8097) (ReplayFast.packedGroup 6 0x47e404b8201018e09940aa912d19b601a20aec2f909b21d143608fab0586095c2f6815d143d082e17c84d90e8a0c44105832123f22c5c144c2651e81082e26c87451f560b0c12b8235162d078e1618b0e835b078c1448495096e115c13d82a104160b3c21d84d90e8a1b040d642cf89b21d1479082850416112c26c87450d820c4426f80f9052a06ac1f5428984f617cc6398a4483c7125407d84b708ae13643a286c115ea439c4c441d1858a2bd207dc2c515d900d602a849503a2115c396860101f600d40f180a3006a015407d81d117f6078e24a84570e5a18040f18495179a1d1436082a683c7125422b8bcd0e9a1a8c3a286c10e5a17ec0f181c1180e2544040892e83c709ec24a8457179a1d14360872d0bf60ab41a484d513f224fc02784df067e03e415a85f310fe0a6c0f186b883a303ec02a800704fa00d402a800703a22fec01a41d183a21c14360897d180e2a020e8c28f03a22aec167828912f90b3e35f879523ba17ec0408a40851f070454041d1892a1cb45e685fb0e8a1b041a180811256301c4fa41ad89be03e443f409f927a027c4bf40fb806a015400381ad01f609f424a84570e5a18045e687450d82286c210826f0bda057207dc1ad006a015424a800703a20ab407d817905b6265a07dc1d1092a115c5e687450d820b6c43f80fb125d074616d8a40835b00d402a8007035a125413e84570e5a2f34300874d0d460744051828e83a3095c137905b143906b601a84d500aa0d24346800703a247fc0d64287850e326a0d6c49508ae2f343a686a3064e0b3c0d6825704de467c1a541ad892a115c5e687450d821cb42fd82ad04f60c444c389e7149a0be40b08155067e3cbc04782050b5a06b2167c49508ae2f343a686a30e8a3c8417d905b00c2466c12b85930bb246fc5ca892e83a30b3c8ff81d0859f125438187090f2a1c041b541d1892a0b3c0e887990e8a0dae8ee8bcd0bf6114c20e42cf84ae09bc82d8a42851f125422b8bcd0e8a1b043968601046a25941b58a1c846b3c8417d919b0ca617642c98b95237e249a0e8cf210d8209ec18881d103560a5c14a85d901f2466c26f897e83a30c4452182cf125500d602a8007051e0b141b8849508ae0ab401a89bb02f212545e687450d82299c6038958806b1254156803502f226ea01ac03505f2256201ac9590972125422b83271f56095c3968f0d0b722f343a68745055a26ec5078035029e18042fd81d115161b042dc917103c1074618c8fa50c8a08d456786ff067e09dc15a8f2703a20b82147c055092a001c1b884570e5a17f42ff82c515e612545e682c50e8a3c8417d80610ca221e42ca8597051d0dc61628aea86d717cc0ae422d8c021cc20d6c22d04560b9c10181ad03220ada1a1ca57180e253a02ac05506860d760c18b3086870d0c02a800702f212541ae436184d2075403c81f286bb27341568b268687060c02a4339a3122af20e7ca9d1f6226b204ec70d1501015602a809d166105760d583d902ba0a6a0cbc6470622055419f827b1972081410185ed1e5e44cc043819121d50276003898902fe12548f48b5508ae13643a286c118ee301c04e8af5008a2a1a04ec49516aa27a40678ac480ab125400384d5097201540c58b2708ae13643a1879517be2bf44b684950972115c26c87450d8231dc24a84b909b21d143608c07067e055456b8a77062209ec06490ad023e04945f98b2f039e17b4899809c80ab12e424a817f00aa115c15684d90e861e545ef89c3092a0ab448f84950972115c26c87450d820ab463b86c1009e26ec1858271059e462c4f3405592fa05fc25c805513ba4624194405582fe0154135817f097227748c4819680ab0cd40a784b90c8a277455d833323122d4c02a83071e3e1e543a58a53066343a413b9140826743540994329961a3ec478f8b5300aa25f218ecb5312fa20545404197a29e01540cb42e380f603a2156c333145509362ff828e83e313541fc4127859e1d12067c32f145501de38180cf2161001e0038077055a07c202cc2c505c500368cc920515f1001e03b8127000e031c5db800d00b1008e24c84bb064a093426c8023212901de03b800d16410c3663b8ad485c70b0c566412780ee4292090c6890ca901de0bf800d00ee05cc5a54077830600344ec80770972001c135800d12f2048435f874309b2462437c8b4882430cdc78f8f491f620b9c3a58b08814b2b34873895e8127247463b89b6801b00340528007018e10da00dc4110e49003605280070686031c5db904f02f2003400d809308f210c440a84748127191c26681550826118425585eb09220dac21486610a7a45f200dc343018e413c0938121176e125410082650036009c86185b91e6a024c0638bb7040209941a1904f0242049c01390c31e6a0bf2006c0a5000e05e40bf80c7176e0b8c186840712da2bf45988a7716360cb425c8c0708ce0032186c0a502fe2cc400380a505c605e40bf84950972136c3a286c1061a301c4b6430d82fe29da171c343018e413c093812102f205fc5db820104ca006c01390c30b723cd4171840701d2020c58d42e3976e1254171830d06b9024e8e8840701d2020c049430d810603a2171c4b907da136c4ae89f315910b56161893885a3267c2cc89e685230cf47f040a585220ab40f880a4848b0b0c4e341f18586028a086c20103e1)))) (q (q (ReplayFast.packedGroup 6 0x6b60bf8191806a064424b8b48832300d40c882ad13b1064601a8007168503ee57182c501f504665ef81190459042653f81c1156d040e1628ae281f7060c58f40f585862c1a069c32709723eac5e680610e8a1b0420740cd861a25a205ec17f163d027e33a871702121f3a04bc26b09e901f619d827109e9017e08c81171381015625d81d8809f0c440aa833f04f63c948998297040a3cbc07a8087050d00d624a8007006a013c02a805f00fa1c143848f210e0201a404e81790e121c043828f210e0608bc24a8069012e277a03ec05502f2001c01a804f00aa017c24a809f00d21d0c3a28f1f1e42479411e90bb00f9027e0ad828f157632f4218407d858a26ea02fc05502f20154027800700fa017a04bcf1f099e12540a884bb177a136c26c8b0d080e2d4c22983410c1e2cdc3219181233612b433d83d50bb21c94859841106e606a202fc2c50586017a03ec495096e115c26c87431e3e47940ad82c5086226ec71f899680d312dc081405f82b610845758e3f148101560278035092a001c02a805f00d219f43c78f0705aa01f425b845709b21d3435181c105dd01f6161896080d3017c02a804f006a001c33e878f1e0e01a421c87450d82301c23c4069858a01a40be826c80d344bc531405f80aa013c01a8495000e01a403e84b708ae13643a187450e9a3c7c79086a323ca02f4161828b0c1e330c2e4805f038224fa03ec09f129e0b0c65e896080d301540278035092a001c18e84390e8a1b047908c07053e03e403e82c3054e27e430785f3216606cc0ba405fa37224d202ac035035a013c01a8495000e01545a984b708ae13643a187451e3e1b048f2805f00d2025c67b80cc812f254c50284df035603e47ba4069892a12dc22b8323062213643a286c1130e293417c91c309be06ac7d5808f01f2034c12b83dc80bf125426c87450d8206d202ac035009e125403484b708ae13643a187451e3e3c848f2919b0586176404b831101f6017c67b8055153d017e02f89ae81f713643a28f212302164c8cd85d90e9a1a8c1618f8304ae08d45ca8055132d025e24a84b708ae13643a28f21233617643a686a305861d0c78f91e50d82025c67b81e11f060b14507825712b22b3c72e860f035e08ec6614069800e00d4027904106e201a407d826d02c717cc02a40fb81922d841b8849501f61c143608f212302164c4be91c3011e1ddc52040fb86223e0c13e8a4104ae049408f834480d30dc418884cf00d20d0413d87cf0e2e183c0398f2f0cf640040d485e31e49033610089212386023c4cb82651e69017e144891e80ab055424980df1a25013e02a8035000e0334027805f164e05e407d8315046d03ee24a84b708ae13643a28f210d8229dc603870d12dd017e01a805f019a42ec07d412b84f637e207dc04f2149017e02780cd00aa00d424a8007214a0c4c59384b708ae13643a28f2100be09ec3e7860f0e2e003c0399001037a02040f1870d14ed017e24a805e809f05fc066805501f6060c01a849508ae12dc26c87450d820cec34284f504d6013c783812a81f7033401a9045006a001c0c18d1f00d103360668179006a0334117849502c612dc22b84d90e8a3c8402a80cd030600d407d8cbd00bf095402f870d240a266a0b1c0cd0306001c593415d819609a40e59108819b015424a8007019a05fc59384b708ae13643a286c1088e25b2066c4d50316015401a8163019904ce1398e30819b12540038035019a115c25b84d90e8a3c843608191019e01f48a9895080fb07f463b807d0e0d03360b1831c817b245c386892080ab02f48ff8055017a033401a8007214a077c099826f144904ce1a381550c92057410080c7026505761888755144a06ac7bc81f2819b09c401a833b06220d54342803480d301a44ee40bd80aa00d400380bd019a2c9c0bc9041092a05741608a97019e2702066c495164e12dc22b84d90e8a1b0406641ad8cfa464205ec1ad030601540038035017a04ac0bf8190836b2bcc87389868323125422b84b709b21d1436080968257125422b80cf025502f60c180bd02c7133c0b140bd80d205fc4ee406989760ca202ac0350c921354034827b00aa011435b844502a6062a02ac05500d2001c59380350622192407d8cb901be080c13d80bd0529041e79086c10c39037e0d580de817b043c08381910179037e32483111972080c1a0827b02aa08140db81b501be064466182bd16c1078e55580cf139d01a603481ada08200d2034c00700d2060c0bc80fb02c3060c5934069892a01a425b845709b21d1436080cd00ab015401a4069806a001c034415d936a033c54640fb892a27340678aa8819b2b5c873896c812f247c63b89ba80d32c9c02ac30b04e21a14718403580d200d402a8495000e025c0f184b708ae13643a18f1f23ca05e4122409780d22fec0038055006a01a424a80fb096e115c26c87431e3e47941628179137d01a601a8055000e01a404b847b03c610e43a286c105860a4a04bc00700aa00d4034849516aa12dc22b84d90e861d143a68f1f0d823c8435191e5044a025c4a1870d0382262c4aa864702ba09ec18a8cb9040e24cc2f680cd17e10576162895a812f00d402a800700d22d5424a84b708ae13643a286c1006a301c5434069892a06b417e81e3096e115c23d84d90e8a1b0418882f902c2023c105815d063e) (q (ReplayFast.packedGroup 6 0xd441b407d88ae045c19780cf08e22ebc2fd8bab0d9e1e6c24c8497001a048432e84350306065c4c54069836a0324004800700fa347c13d800d0242115c1848435106e2fec10f80ed0bf601a44f39203054a1d1203ec1b50192001c0b88685067613d400681210be647dc076807d00d209cc3a289e7011e247a0cec649099e420a0b8c9c301ea27a2093cbfb031500d61978435019e045c2388baf0bf643ac8f18f84800f03240da800702e200d40ce89dd16862d4c0c180ad12fa049c229845b0be6068459b4127892e09c425d8309024e13620ced157001900d61e9803482e303240da800713ba00340ce8121150205c42298b53033f116c10c8b3682e3126425d84d90e8a1b0479091ef02e22d4a0bec17d080106760c1897c80fb1a1403e419582da3ec408982b3162504ae07c8194800f006400340f18d823c840ce40ed892e1264490401980ce0bc416e4015a312254a004ca91019206d402a812101e203b40c1801508ae00240cf894e8013116c02a812103062b0c004845b00aa0c240d5812b04f600645f98950801325540048ab28357116c13c86cb0be612a402590e11295005656184970976136400a87450e860c2419a827b0b6a1d2c4aa40ed81e226cc25c8055024226c424b83090306246425481ab00d213644d6800b01d906ae25c87430e8a3c7c2da804b039e03d44d240f180aa0484184833b02e61a141aa89af03a601f413980e5013e005422980f10355005624b801483a7015409089af06121a1419d835502e62af422b818312a609cc24c809f079d06de28b8f130ea506d6064800d23ee4292090c4af024106ce1e38cce83330664006408f9e421b041838b91207a194c04780f90b260e0a033c82d0002002e0058066835f16e48fa41ad8e8a116c26c41ab88ae116c557419f88a6115c22d8abd04322aba0ccc6490952058a0cbc42117be25f2064c0c9001906562f990d082570a8c54c4119825604620c9cf9d05960d320bec3c709523e247fd8f5c820f11b4078c36f1f6a0f241fa90ed034103366ba91a1072a35aa03fc04d06f901ee03f807b003d01e60be817f00f20334083817d032e286203cc0cd020e0c6432381ab0bda1df468991db01e201e20bec107225e1a240be4079a25e44b42fb826f05d631cc013827f00f20b840e9902282fb062c08391ff0199041e08381188197032c0b2824e823304645964175817e446a066c0cd23122cb2097c0cb099205f2095c3531c75041e3448e3a8183030406280a702ea007a066c12f020e03345a380c716c604ac08c4107819a2d1c08380c913c5041e5418ac1020e03345a3819316b62b0419190b10e063c7c529803b016e08245a74193819a06645a3417d878e4314248841902c9031e063817c819303240bec4d10b6d05d61bc83ee82c713440aa83c701923e442484135899e032c8784109814e4262066c12f02120f4c06681550c8e0cfc16281b315dd03365418983180e1afc78f834913c60c945d58b4f026a2d6c0668faf22622c4408986152206291a09ac359025d0426084817913c50426084812f85862c42084c22f16b60c6c2598a83023217b4330827b0212164c14b8ac1033e041c0ff81c10dd6085a08cc2c515dd042613d85ed025233f2023c31b0966437c023410784b22a0a081c49d03f5033654180cd130503ee14d86570be1037e0c981950df50336560817d165902f61838374814b06ac79a83d90ae60b62049c3270d7e1b041118f4c80b3099479e4017822608c2006c00d002e0c5411b808a80ab005c06f800c802f015400b803505862c8200bc035002e2c2202ac00d002e022c01a800706761a140bf818309ea469c1398a3700d21d0c78f899304f22852006c017006a001c006817902fe040c02a805915a9015611f895f057e25a2006c00d011608bc0f8400d801a05e48d3800d002e00d402a80690e8a1b040bf80cd0586029202ac007006a005c0068b07058602f2006c055002e001c01a809308ae060c02c800d1391024e58382c115c5015600b8035000e469c02a845700d21d143608093240a029202acb45160e25dc4eb805515c5034e24b9180802f005c0bc80d2802f03ec13d80d30626022c003860f0f9e1c5c039812f2002005c2a185e302e903ee04580d301f60c6c2f5813481f7034c01a8183020e001c01a80d301f6060c03487431e3e0462083c49723320b14573410382062c7a069c08b01a6456c0d640dfa08a022a069c03512f2469c00380350116034c5a180690e9a1a8c0d681af01be2c8c51e860f02c6020408440df8e8a037c590874d0d4629f40e08ab50c1e020451d40df84f6037c1888106835f469c0038035168601a43a286c118ee2b920d6c0d3214904664ec91e51641034e68f808b806a2d2c0d7808b006a001c0698b0901eb115c25c832d0c0204642388ba681a703d458f408b81a606bc0458035164204ac01a81b6811706d40d780d30c8e00d40d68155067e06cc01a808b00d21d1436080cd036f0b14572408b8932022c4b441b5835e034c3238035000e2c7c4bb8023058a275c5718155067e06ce18a827b197244b42fb858b052e086c7b541afa312034a0d6c9d912f2064624c82ac81a7064421e819102f2001c01a8191168601a43a1879517be1d1422b81ad16922c247908b2112f20b1c16280d323362b9453e85d9009d) (ReplayFast.packedGroup 6 0x5fc005891e80c3008c01b8059000e43dc13584b9229e1d0c06c84d880b3002c003805900ae2f440c9405980b2002c162896a80b3003401b8023000e002c02c80c700160154076819080b30b141b682ac806f46240068007018e00da02bc00b214d011e19981b7001900de00590a48047003400380230932439c360874509b200640068055018e47a2011c0550016262200ac49913e61362005c055011601f4005801508ae116c575805715bd00560bc8067002a002c03e802300b2125c57940238046002c03e8a668047019c00a8055011602ac00380a1001612c403e826502f2059c08680a9015e008c0858037037e164c0e68061049e125c2dc89bd1fe62b4200ac055011605e4033800700fa002c00a806900b202b402382c3159e015404580a1015603ac01b836104b501a602a808b015a299a033c055001601f457a4061802a002c03e8bcd0e8a3c8406989bd240a2b4202cc015001601f40ad8007013626ea00ac183001601f456b400b858a060c005864f00aa022c0a9801508ae116c0558061020e0162030c055011602ac00380a10962054c1328167021600dc171805980ce2c6200ac01500160c0402a808b00f60182011c31700b1002e011800b00aa022c0a9806705822bea011c00b00aa022c0a98007004602840588b2708c2048c226402380ce2ca2005c0150582008c0bc800b1381008e0bc801500aa022c258807d000e028405580a90016273c02380eb006e0d844c8400b80aa022c00381171eaa16e40058b2e802b01541ae400b815603ac08583fe801311b404b40078192002400389bb0012002c0068019123e08fc4ee400b8012001c4dd8009058a060c4e64009801601a400a8497001202cc04a401580d2002c00480150932008c11f90e70d82047406b40158016002406182c50029030e005818300120b145544095801a006419980091456253c0c182c5154d01a60058055001a01a40b88019157d01a602a800903060b14556400b800e002c0348095092e0ab425d800d003202cc07887450186136204ac00b00d2001c24b82ad012a2564006815300ce2baa04ac497055a003404a801912f90256180800d02a6060c055809500ce41d42c98061058a116c58c40698016001c0348497019e0cbc02a8af5001a0c1c24b84bb00aa439c07f86bf0d8e055c78f879308a6116c0b78251016e00041a78b3880d3002c24b8007019e003402a806900322602034c00d00aa054c0c1805d058a019c595405d80aa2bd2005c06900ba002a059c49905fe439c07f86bf02ae3c7c0a1913080bb067424c800700ba02cc63b8af281671b0408e8b5280bb003400c802323122c9a005c0690932001c0068055033a02cc57b8b5705fe03fc0ab800b00b902ce003800d0032015457682c523122caa034c0690165041600c897e8167001c4ac898723120b144b64069833201a400380b3001a054c03383708167060c003800d058a06ec78f8703038206540598a6680d3054c006806900ce0582034c00d0156060c00381171eaa16e40ca80eb07fe041403441998306054c003800d00aa06640cf82c500ce2bb202bc0ab00ad067e02a8b3320c62caa0ccc05503a2003405581830976015459980eb019e06ec08b845701f211c43668f1f0d7a1a7c3a1814d087e11bc83a8393163905c60048055047e255204cc0ff02ad01560cc8055001a02ac11784cf013205c202bcfb50796015a03dc5930129015e22f836f00ae01ec1dd40a982ce042c054405580aa42920cec499019d030e229845b04322b7202ac055099e030c03485b6832f1b0416b419588922cba056c0ad0b560c6402c4191847e064411f82ad03270b1448d4191858a25c204cc4cf015a12a47ce80c3178a168c034809920da17140d4819305d23c9a084c4a9021105f601e8a22818712a40614121864a0482086c2650219001e1428006816b02d405c4171878e12a4061806902f9058e0b18d9704261dd20b1ce590dca3a7a0abc4bb02c61362095c599165d0486199832f1559006e00d80bc81bf1afc3c483e08007191419980df0005005600a894881af0ce455340c382ae105c0ce401d803a16d204dc2f7097613643b580c301361d0a061c4bb09b20d5c2104097861e18f2047c2430e2d000e898800314a501f626a8285000e023c03e804504a501f600691f7011e13540c58285000e023c04b8309018601f406b8121092e04ac4c48b5508ae10e490287450b6a2c52095c497055a25f409b8b0d240a114c0cf412196a6261c0c88b5e81af279c48f89dd087206c40b8407d850a001c04780970186035c25d807d16be262424b85f30952438402581ad167d01f604780c3050a001c04b80d7066601f424b81210256116c15189748257481484a83b90841048624b808f050a001c04b80d7097604dc2f984a921c2012c365874504f2136422d8b0280fb12ec4c38a85032a1b2c360812b00f9035e07689e7123e27a425c85f30952438402581ad13a9025e19b8685012d030e00691f70242023c85240bf8186035a050c207017e0f2c050808c82cb003c0de400584f60a440028296811f0034142808f000d058e8a18744811f12a40aa84d10596058c0478489000211b417a40c187263b7a047c16523e901f6181849902bd01a625483c7018100d62708d4e800f001c22b81b500120324034807d066a))) (q (q (ReplayFast.packedGroup 6 0x2a407f80cc806303647aa80c6800b01141848183031201e405d80f9006211040408087048e00142ec80cc810f00c422081d701a2144a018c087056200c404380bb04d613941848045048e1894002c1cb03aa09ec14b8a0d0009021e05d818902fe09ac272827b06120cf481580ef017a18543128c4718d20a5c125858f0c5a18ac0438545012d02f6135827b02fe02ec06885630c42419c80040bb82fe0c24022826b067a02ec05e85630ace093c06e855f01e502f6184826b04f602ec14c85d10a8613b419e81e703ca02f405f915081e709ec3108567205607e40b240bb861242dc276826b0882144c0ea81d704ba02ec12380d184f609ac8338309017a09ec135906702fe0cf40ba9001021e048a066c0af01a202a204bc3bf012d00c613d826b20ce0c2419e81750f06075c05e80f7006102f613d833d09da42dc14c854304ba179c0f3404f803609d2026c2a900570e940268f22803b007470b813f1ad900760a1814b1a95006e027818504de24bc00e8319019a00ec027818104ca09c400d89cd15521a1c197849d094a197c2fb823900ae477c593401b819a00ec072801b003a013c0c0826504ae0b1402b912f060a0b1402b82f906961c14360829f01f203ea00ec04f030209bc4cb826f009e0614497827104de289412b826504de013c0668a03065e00ec24e82c500ae0be400d80e506961c0c3828f1f0d8206ec14f80f9005600745a9402b862238cc21985d9053900762f98f22803709bc1328a03019a0874110804f030a0994138802b00360b1408c401b809e09c4132826f030a06040668221043a00ac07984e709d20c1401d8257003a279c48f849b1f0610cc081870507ae063400d89dd097a1a0c4f4401d858a0b0c02b8a4d125e286c3418a4f003a3e0a015c18101c227344b6810d00562cbc235803b017a1b2c0dd8239164d02f625080bc821b00ec24e8181139a13a4273810d0d961b0405e8c77165e04668968056817b3c84360849d02a2190c5c8870707ae063405e8b27082212fc34a410d83760f3459340f3898a0ef2078c0ed072235ea076c07d01820e9c1c78d6e81830eac1d480c0819b013c051c0e10f2d013e138800304de44840c585f3009e03c203ec0cd23420eb41cb8ed4807701f400b81891641005e03e846b00fa06144bc84c501462d2c19384a1030213ac4ec82c31612005c5a1803b058a3c7c02b8037147617cc13d8b4918e601dc53e401780fa005c3438b4881470ec403e408f81f2171a00dc49f0c86053c381801b0e09022603c80ec803b09ec381801d0e09015602a899f0302030a02ac10d1502030c0a884bf00aa24fc0478a77064a045c8f280f30d961b3c02b86c11e421e6c3498a850c86127c7ed8b91094217cc07c842d08221a5423c808901861a4c5428325097e20f41bf8a870cd219ac72887070bfa17fc2c2852707ae0aea047c0c30d16015407980570612028c18f833306560cbc1aa8a8714e2023c52c40a38186015407980570d262a145408117127e043434584bf02d23f6c07c88370be604c414d864107ee00d202ac0c300aa061c53b405585860b140518bfb00a9043623580c281e724fc07f810d150203cc5438333098204647ed828d1509046608981150462185453840f38c1a03ca086c10d150e0dfc1608a70821b045c25f893f01fe0ccc7ed8a8523120b1453b410b8666477a083c463008d04160828ddd028a3542082c13f0276351201ac0350296052469e410185a22762064c93f1b0225e204bc1a303f2025a02bc0c900ae06044dd40fd831a1c1202bc0c9020203f43438af30d062bd402a805715d612fc56b832512b221e408b8bab1eaa1b2c3678f210f361c1c72890610b06173c293824c8203032423580c9020208e457541018192128402a895901fa2b5c19284bf17561b2c36786c11e421e6c0828af50202299c6038c5915c9041606484c709d504068c88af3093e41848a38f7681fb062406440038006046203cc00300f103d60018e3a81e3000c50c40ed80062d62075c003169d037e0018b5081b3000c4dc40d78006278a069c0031659033e0018ae88193000c57740c780062bc2061c003150502ce0018a3e8163000c4fb40af80062922056c003130902ae0018a4a8153000c496409b800628e204cc003148d025e0018a2e812b000c204408b80062b0203ec003168d01ee001898280d3000c588406780062792030c00316b501760018b5c80b3000c59d4017866613040c687990d962fdc0b685fb002d015e0018aef09862564343868308ca2bcc57a84a10826302406f40558006061457740478982099a01bc4a50d0e13aa011c64b0c9a008200ac53903de1602006c0031329002e2628490800f12f4830400380fa032400189bb0016001c24c800d00060ab400c8aea8017000c02e400780162564001c015000e0034001845308ae116c10c8019166d005601b800308ae003400c8b52800f000c22b800d0032002c4be4003804612e400a80030016001c0bf891e800f0164160800b058a2572001c059001a002c02a800300ae001c24b896501ea0412003c00300164814156804712c1000e25d8151000e08cc24c82ff02ae136408080fd0e861d14001819680af462402b405580b2015424c82ff0131015600580550582259a02cc0230972005402c40039e3e000a02cc05900c2) (ReplayFast.packedGroup 6 0x352402785f3067a0a6c8008073056a18ac87e40bd8006023400d800d00ce028c281807f022e10d400b801f01ca06140608131001e09ec009857f1a92013c2f9833d0536400403982b5016618ac78440b381460034033807f086a006c05980c923ca015436586c10179030600d85031b0e386c70f83df0075023607280a3086a01fc08b800d011a004c00b80b5001e412400d80670a06076c01d40a5818e35f2051c00d00ce006c001846b0be6029407280e1014502d670b8e1b010e353a052c003094603940bd40a398aa3fec62d400d801a0294001801b0146140a052c00301ca315405580b504ae01fc00d801f001a065405280bb086a04845d586cb0d82030205ac003030a02d2063c0871dc102968f282fb014902d605a80bb04d2007c03f800d032a28a408b84bf0666031c0d28056818f007c4b640c180aa25b405ecc07007502d6162805680ff01fc00b80ab123d01fe03f8067017a030c06080f90be602d414d81eb03da004a060c2c3002e030413489968183005c0018257018e1b0438280c0818f005c81e89e6818711ac00140c193ce416c4e1837f23d902f600b801f139902d600d80f90be6380203fc017003e01fc22a899080ff02ec001846b002e006c13491fb098a3ffc05f803701ce140c08080bd011a35f477a8145016a01fc6f940bf8146000a05ec57f23a50036006800281770ae400140a59e3e0292053c0a7150902d604b808f1d8902ce00f801b14ee04ac01d40b185f20bdc49f40af9b3a36b404c8daa815b130c7bd40959fa60252055c185000502a638986ca814f279c4c383251e6d029638191a881433b5c03b8eba800b010c0024027816a058c03e8026812b0e1404a409f870a0da204dc385070100261d1800881330e840044097873e0022049c39d0011023e1d48008811b1164004408b872e0022044c3950011021e1c9800881030e44004407d871e002203dc38d001101e61c5800880ef0e240044075870e0022034c3a70011019e34980788047008c0cd40658a6e01fa030c39b00110116077812d0c2a400201ac045006900a6014814b2369017609c805d027a051c6a6405d9bda37640a08d4080b3068c1e18008801b13140064051939a045c59340458276050c09f8d42806315741ff40299ae6050c6a64027838a009c6c482111b4d009e10782131c91004e1e080130013007c0048b1a803f062400140098012000c15c8b3e801b1a1c1de400980122cf400680028013000c00b89d505862c0c51882c500ae04a40048ab0802f0604001400d86921a4c02b82c51635002617d8093001206144ba400989820c9417d849f0392057c09d816d1e3e01dc53d400788ee32ba002c6f706f9000e0028003058201a2002c057000e0c2404c8273229a01840048089030605fc03d80d7060e44c400286ca8013000c034811500610016044849f1e42194c3608b91000601a419581510c862fcc13b82d3041a00140614007800601a416180d2800b006c3894003801a002406b801700c21304002808b065e001c0c1807b0112015c0bb8002802f0224003818300f6127c002808b0012035c02b8173125203aa006c007003d00260148007800e2fec03d4007800e011406b400781120024069827b02aa3ee407580070116046c0618815002e0034193813500c1003600480d30112055413d8fb901d6001c045811b0186205400b800d026a09ec7dc80eb00c212f40d7866a800f0024069827b0646003401385fb0c1e001c030402781320cfc7c281c31936049408f800901a60c8c04480270186205403b825903fe005c37681af0481009e00d80270149003604487990f2a0032022c00902d2049a006cbf300ee0c44061400980121a140048309001a04cc04f400980120182018c17f01ad0026044818302fe01ec09b80d680070224321805700060c0401480d702a2007c19a8183001a01ec0459145065e0b7c35f806100123c7c3ca84c10c2a05bc19882b6803f007c02b402980ae05fc00fc2c501a5004e03e80ed018203c46b6400d83120012004c07b00c2035c02b802901d50016002817f003e003400980090bf6183c30a8031019e166c0634031830602a405580b30053127c085401f82fe035c0ae81cb066e09ac0c180130012001487b80ad018e03fc8a286bf0d861824309861505563c7c35e80df00b205ac08b8459016e0534125807522ba0792009c079001202bc0bf806721ee183c02e40098312002410a809880130024002818901e90026135802900260d44004400b89460f1c0054013867a3c02004c18900f200a40c180090022004c00f8045039600c2022c33d04d600a42064031815e02c40548815013500a612386ac803f09ac0048011014e010400f826b067a092c1668029007e05f402181a70ae900a613580e8803f002400880a70026062403c826b0306001406e8249003e04240f985931ff60144057808f0151007e0dc8c1b03f23d1c1fa4013867a09ac1008013004e0b3479e8227076a0d7c0654009867a09ac0c1800500520b9c14182810222007c06a80a104960abc03280450012009c1314009831201e401880e3010a02341e880088063140c0184045831201e481981a704520d9c018c105015e02c42cc809a805309ac014818900f205fc2dc833d0306001415a82b70396091c08985b305e61924018818f0bb2)) (q (ReplayFast.packedGroup 6 0x1b040078c07165e1c4c53b4003803e005c17680bf011a004c09880028003002400380008017002c1618015149e02fc50d400b8016030c00880088017001401d849d00120c94006800b23ca477c36580570d82019c00a8c0700aa02a4526400b802a2902004c017002a265a003c333019900160048007000202841b783bb000a038c32b81a08013000400480e320e90026000836f0142002402c400783660002002c0c10003030c00040039c3a00140038e13187630f40058e1900fa000c710400b8142029a003c00700c2030c7104007800a01ec1e9800706ca30ec61e80191aa600bc70c801b1c4e157404e90a1078e002c2998f150042008c2e98e2b1c52155c2968c7b0e36027a00dc05b000a0f4c0394019800a001c1db80a6800f03040034005818200146a980871c3100160608e19000a02046178e22802b030c000808308a1004e02f801a80230c94023400f818600da004d0a120ee032c06d803c800f38740498e22800b034470c40038836002a000c00701ba031c0028007000200346fe80e306b608ac01380548003001c0028001003230ba000c005000e000400c8002800300240518005000e010c006841300d6005c0428001001e37f40fa400f814601ac02180d50122048c7b1400988260014003804300da021400481cb002e003c7b18e88801f0014003806d0012014c001807b01c6000403f40098146104c2154007800a003400380e90092004c0639048800f001c06d8017000a00340098537018a0024020837d001e00ac04d84870846157c012400f802614dc1be80650022003c04b808f00fa34fc09e8d4a800f005400280130a6e001c5c280db002e00241be804d0022026c24380910846415c3108024802b00140098537002e00541be8065001e026c01a80bc802b036c004c005002614dc064800921a5001e00b8007010e005473a8071005205140188dec802b036c0038087001a00540ee80b9000a004c29b801703860ecc77c801d00de00b40a28dec805b121c800401d816a017401684270a5e3bda00ac00501b637f48698007010e00146fe8cef19e20f94056801515b6109420b8096802b022c77d40079da6001c05280db1b4600347488005002614dc00b80151c8a083c0048ee3038e39bc038801d028a37a4018d001008a121a004c55d0b0e00240108095011a02ec0588504802b3b4c00380a519aa334c00b80051bfa0f94056801d028a01bc8008de880130034377841e800f036c6d18ed30b260f7c869803a800b001c002800901c603746c28dc11b960f6c83b803a800b001c03c8009000e00e4006804b000a3aac2ad8e57103d0016006804b001200c400a803f000e01d400280330e9d00c605b8030807f02dc0278031009e001c0068e991d6e002401c8015017200fc769404f8072001c0068009038602dc07180ae807f097c245403d9e8e02ca003c009009e001c027803f029200f2027c03f0112050c0278e0f00ee3852027c017188e013c3158486807f018403e8063007e050c70680170156311c2d9809b0731018e03480610132001e21780cf0c62001a01cc03900c6034c030807d1cc9034e73380771cd902660a48de680c7002406c8088807b379404c8dee806714c410780328073003404480090096037c0708e691ca615840f480d31c7a231c01e803900c6035a070c0df0012022403a80d91cdd037e00480891cea03662b081e901a6160401f914a81af36ac6cf80751b45034e036840281a3384c03a8e1c80670f6c01940af815e3bcc74c8dcb0e1e39d204bcc6900b9022604480788097034c06840098012012c00480971aca01d46b640978012021c04b8eaa8113035c034808881af035c03e80611d59035e75c80771da9022603c808901323aa206ac07b02b23cea069c0d300fa018474140d39d1e01dc74240d19d223a6403a8e8680f301e475b8eab01023b0a03cc0d11da601e477940d180ea024c76f4005817201d47224003800a000a067d097000502b60568002800f001c001402b8056000a026c04d0005002e0058002819b041c00140cb84c2000a01bc037000503260fb8002818f1e5c00140c18886000a05fc37f000502f6805800281771b8c00140b398b6000a058cbb30005029e62c80028147130c00140a188d2000a04ec4c50005026e2508002812b131c001408d8d06000a045c4e3000501ee251800280e7154c03940358c6e00d2039c0950135012e047807d00c2358201cc0390142018403e8eae80733bd476280751dc100260048eb71ac6022c75440098072002403d8ed2807335ac03b8d728037272c08a8afa801b02ec001846b05ca003401c8b5304ae005c00680390156006c02580b105920d2c3828f21013a02fc01d404b801a00e400f8b2680730bb400f804b1662006c53b8017139a01cc5978003015625b440a80390075012e0018185009501ce0398003098600da025c01b0162005c17680730006130c12b808d0942104c14680a323521c0c3828c0900962d7a051c9e913ce03f482d408d803602c400b80730006095c49f891f23521c0c3828f21011a00ec38682e5014d02361768363131101fe5e2812e80e71174001404f8472000a006c00308d6039c05e808d0146003403f8017003e006c02791210165013e0338503022e10d4027814b1aa1013e098827b001e019c28180130afe) (ReplayFast.packedGroup 1 0x40558015125d0006005801f0002000c5984001800a00ec24e809d0016002400f8017001a0ccc0008051164e44c48ef86cb00ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27150 : (runProg 6 (evenMask 217) (s27150,get4 s27150 0) p27150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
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
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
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
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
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
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h64 h72 h76 h80 h99 h103 h104 h106 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27150 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4240 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),(R Z5330 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6208,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z3018,(R Z7323 u99 99),Z3018,Z3018⟩⟩,⟨⟨Z183,Z4462,Z183,Z183⟩,⟨(R u93 Z1292 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2319 109),Z6442,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3294,(R Z7629 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z476,Z4706,Z476,Z476⟩,⟨(R u29 Z1507 29),Z5662,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),(R Z6624 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3613,(R Z7810 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5182,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1788 u39 39),(R Z5998 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2677 u120 120),Z6876,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4298 u20 20) u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,(R Z5363 u20 20),Z1134,Z1134⟩,⟨(R u106 Z2177 106),(R Z6260 u99 99),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3045,(R Z7382 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u72 Z277 72),Z4506,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1360,Z5530,Z1360,Z1360⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6482,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3337,(R Z7672 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z551,Z5071,Z551,Z551⟩,⟨(R u29 Z1554 29),(R (R Z5721 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),Z6668,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3651⟩,⟨⟨(R Z904 u20 20),Z5221,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1832,Z6038,Z1832,Z1832⟩,⟨Z2769,(R Z7000 u64 64),Z2769,Z2769⟩,Z4123⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4356 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1170,(R (R (R Z5404 u20 20) u56 56) u120 120),Z1170,Z1170⟩,⟨Z2212,Z6352,Z2212,Z2212⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z7530 u64 64),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4550,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R (R Z5577 u56 56) u120 120),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u45 Z2398 45),Z6554,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3452,(R (R Z7747 u64 64) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u12 Z574 12),Z5100,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1592 93),Z5788,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2556 113),(R Z6756 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3756⟩,⟨⟨Z934,Z5247,Z934,Z934⟩,⟨(R (R Z1869 u99 99) u104 104),Z6082,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u103 Z2827 103),Z7130,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4420,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1228,Z5434,Z1228,Z1228⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z6400 u64 64),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3208,Z7576,Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4615,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u93 Z1490 93),Z5616,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2468 80),(R Z6588 u99 99),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3500,(R Z7777 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R Z695 u16 16),Z5132,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5954,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),(R Z6839 u99 99),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3811⟩,⟨⟨Z1018,Z5302,Z1018,Z1018⟩,⟨Z1943,Z6164,Z1943,Z1943⟩,⟨(R u124 (R u106 Z2975 106) 124),Z7210,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4251,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u93 Z1083 93),(R Z5340 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2051 u39 39) u56 56),Z6218,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u124 Z3029 124),Z7341,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u1 Z201 1),Z4470,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 Z1322 28),Z5508,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2323 109),Z6456,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3303 124),Z7646,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z502,(R (R Z4716 u56 56) u120 120),Z502,Z502⟩,⟨(R u93 Z1527 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),Z6636,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3618,(R Z7826 u64 64),Z3618,Z3618⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5189 u56 56) u120 120),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1820,Z6006,Z1820,Z1820⟩,⟨(R u113 Z2713 113),(R Z6950 u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4312 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1143,(R Z5372 u20 20),Z1143,Z1143⟩,⟨(R u106 Z2183 106),Z6268,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u124 Z3081 124),(R Z7396 u64 64),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u72 Z287 72),Z4515,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u28 Z1370 28),(R (R Z5538 u56 56) u120 120),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6492 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3352,(R (R Z7733 u99 99) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z557,(R Z5079 u20 20),Z557,Z557⟩,⟨(R u29 Z1564 29),Z5741,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),Z6682,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3689⟩,⟨⟨Z908,Z5225,Z908,Z908⟩,⟨Z1836,Z6052,Z1836,Z1836⟩,⟨Z2779,(R (R Z7008 u64 64) u99 99),Z2779,Z2779⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4370,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,(R Z5410 u20 20),Z1193,Z1193⟩,⟨(R Z2237 u99 99),Z6364,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7534 u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4567,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u29 Z1468 29),Z5587,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6566 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3460,Z7752,Z3460,Z3460⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5104,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1606,(R (R Z5812 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2576 49),Z6766,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3762⟩,⟨⟨(R Z960 u20 20),Z5259,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 Z1905 109),Z6090,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u103 Z2833 103),(R (R Z7144 u64 64) u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R (R Z4176 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4434,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u72 Z1233 72),Z5441,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u106 Z2279 106),(R Z6414 u99 99),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3234 u64 64),Z7590,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4675,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u93 Z1494 93),Z5638,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2480 80),(R Z6596 u99 99),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3506,(R Z7785 u99 99),Z3506,Z3506⟩⟩,⟨⟨Z724,Z5139,Z724,Z724⟩,⟨Z1735,Z5964,Z1735,Z1735⟩,⟨(R Z2626 u99 99),(R Z6847 u64 64),(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3825⟩,⟨⟨Z1025,(R (R Z5309 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1967,Z6178,Z1967,Z1967⟩,⟨(R u124 Z2983 124),(R Z7258 u99 99),(R u124 Z2983 124),(R u124 Z2983 124)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4266 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,(R Z5350 u20 20),Z1108,Z1108⟩,⟨Z2083,(R Z6232 u64 64),Z2083,Z2083⟩,⟨(R u124 Z3033 124),Z7356,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z256,Z4479,Z256,Z256⟩,⟨Z1350,(R (R Z5517 u56 56) u120 120),Z1350,Z1350⟩,⟨(R u109 Z2328 109),(R Z6464 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,(R Z7653 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R Z506 u76 76),Z4730,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1531 93),(R (R Z5698 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),(R Z6652 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3633,Z7846,Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5197 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1824,Z6014,Z1824,Z1824⟩,⟨Z2731,(R Z6970 u64 64),Z2731,Z2731⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4326,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1147,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1147,Z1147⟩,⟨(R u106 Z2187 106),Z6276,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u124 Z3089 124),(R Z7504 u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z291,Z4531,Z291,Z291⟩,⟨Z1406,(R (R Z5547 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u109 Z2364 109),(R Z6540 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3373,(R Z7738 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R Z561 u76 76),(R Z5086 u20 20),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1568 29),(R (R Z5749 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),Z6696,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3719⟩,⟨⟨Z923,Z5233,Z923,Z923⟩,⟨Z1858,Z6064,Z1858,Z1858⟩,⟨(R Z2783 u120 120),(R (R Z7015 u64 64) u104 104),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z4146⟩⟩,⟨⟨⟨Z87,Z4379,Z87,Z87⟩,⟨Z1198,(R Z5417 u20 20),Z1198,Z1198⟩,⟨(R Z2241 u99 99),Z6378,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3181 u64 64),(R Z7543 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z343,Z4583,Z343,Z343⟩,⟨(R u29 Z1476 29),Z5596,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6572 u99 99) u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3467,(R Z7762 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5111 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u80 Z1648 80),Z5856,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2586 49),Z6774,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3767⟩,⟨⟨Z971,Z5267,Z971,Z971⟩,⟨(R u109 Z1917 109),Z6114,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2921 113),(R Z7166 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4190 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4447,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u72 Z1241 72),(R (R Z5450 u56 56) u120 120),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u45 Z2298 45),Z6424,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3246,(R Z7599 u99 99),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z440 65),Z4686,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1498 93),Z5646,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2493 49),(R Z6604 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3546,(R (R Z7795 u64 64) u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u80 Z755 80),Z5147,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1751,Z5978,Z1751,Z1751⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6855 u64 64) u99 99),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3845⟩,⟨⟨Z1034,(R Z5317 u20 20),Z1034,Z1034⟩,⟨(R Z1974 u104 104),Z6186,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u124 Z2987 124),(R (R Z7271 u64 64) u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4280 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1119,(R Z5358 u20 20),Z1119,Z1119⟩,⟨(R u109 Z2121 109),Z6244,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3038,(R (R Z7369 u64 64) u99 99),Z3038,Z3038⟩⟩,⟨⟨(R Z269 u8 8),Z4495,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1356 u92 92),Z5522,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2333 45),Z6472,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3326,(R Z7660 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z522 12),Z5059,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1535 93),Z5711,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2519 113),Z6660,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5208,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,Z6024,Z1828,Z1828⟩,⟨Z2754,(R Z6981 u64 64),Z2754,Z2754⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4350,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1155,(R Z5385 u20 20),Z1155,Z1155⟩,⟨Z2198,Z6288,Z2198,Z2198⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7522 u99 99),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4539 u56 56) u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1410 u92 92),Z5558,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2385 45),Z6546,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3385,(R Z7742 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z567 12),Z5090,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1582 93),Z5778,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2552 113),(R Z6712 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3735⟩,⟨⟨Z930,Z5242,Z930,Z930⟩,⟨(R (R Z1865 u99 99) u104 104),Z6074,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2787,(R Z7030 u64 64),Z2787,Z2787⟩,Z4154⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4402,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1203,(R (R Z5427 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u12 Z2251 12),Z6386,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3199,Z7547,Z3199,Z3199⟩⟩,⟨⟨(R u72 Z380 72),Z4602,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1486 93),Z5607,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6580 u99 99),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3493,(R (R Z7773 u99 99) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5123 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5864 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),(R Z6809 u99 99),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3794⟩,⟨⟨Z982,(R (R Z5281 u56 56) u120 120),Z982,Z982⟩,⟨Z1936,Z6144,Z1936,Z1936⟩,⟨Z2946,(R Z7180 u104 104),Z2946,Z2946⟩,Z4203⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4453 u56 56) u120 120),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u29 Z1255 29),Z5464,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2315 109),Z6432,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3261,(R (R Z7611 u64 64) u104 104),Z3261,Z3261⟩⟩,⟨⟨Z459,Z4692,Z459,Z459⟩,⟨(R u29 Z1503 29),Z5654,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2500 49),(R Z6612 u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3585,(R Z7801 u104 104),Z3585,Z3585⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5161 u56 56) u120 120),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u106 Z1756 106),Z5990,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u124 Z2663 124),(R (R Z6862 u64 64) u104 104),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3850⟩,⟨⟨(R Z1040 u92 92),(R (R (R Z5323 u20 20) u56 56) u120 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u103 Z2023 103),(R Z6200 u99 99),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u106 Z2992 106),Z7285,(R u106 Z2992 106),(R u106 Z2992 106)⟩,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4246,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z6210,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R Z3023 u60 60),Z7325,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u72 Z186 72),Z4463,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u93 Z1293 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2320 109),Z6444,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3296 124),(R Z7643 u99 99),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z491,Z4707,Z491,Z491⟩,⟨(R u29 Z1508 29),(R (R Z5668 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3614,(R (R Z7811 u64 64) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z5183 u56 56) u120 120),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1789,(R Z6000 u104 104),Z1789,Z1789⟩,⟨(R u49 Z2682 49),(R Z6877 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4300 u20 20) u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1139,(R Z5368 u20 20),Z1139,Z1139⟩,⟨(R u106 Z2178 106),(R Z6262 u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3051,(R Z7387 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u72 Z284 72),Z4507,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u28 Z1365 28),Z5531,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u109 Z2357 109),Z6486,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3339,Z7679,Z3339,Z3339⟩⟩,⟨⟨Z554,Z5072,Z554,Z554⟩,⟨(R u29 Z1555 29),Z5723,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),(R Z6672 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3654⟩,⟨⟨(R Z905 u20 20),Z5222,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1833,Z6046,Z1833,Z1833⟩,⟨Z2770,(R Z7002 u99 99),Z2770,Z2770⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4362,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1181,(R Z5406 u20 20),Z1181,Z1181⟩,⟨Z2225,Z6354,Z2225,Z2225⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7531 u99 99) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u72 Z332 72),Z4551,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R (R Z5582 u56 56) u120 120),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 Z2409 109),Z6558,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3454,Z7748,Z3454,Z3454⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5101,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1593 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2557 113),Z6757,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3758⟩,⟨⟨Z936,(R (R Z5254 u56 56) u120 120),Z936,Z936⟩,⟨(R Z1870 u104 104),Z6084,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u103 Z2829 103),(R Z7136 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z4171⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4422,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1229,Z5437,Z1229,Z1229⟩,⟨Z2273,Z6402,Z2273,Z2273⟩,⟨Z3209,(R Z7577 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4616,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1491 93),Z5619,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2471 80),(R Z6590 u99 99),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3501,(R Z7778 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z5134 u56 56) u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5956,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),(R Z6840 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3813⟩,⟨⟨Z1019,(R (R Z5303 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1945,(R Z6168 u64 64),Z1945,Z1945⟩,⟨(R u124 Z2976 124),(R Z7237 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4252,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1095,(R Z5342 u20 20),Z1095,Z1095⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z6222,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u124 Z3030 124),(R Z7342 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4471,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 Z1323 28),Z5509,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2324 109),(R Z6458 u99 99),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3309 124),Z7647,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4718 u56 56) u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1528 93),Z5679,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),Z6644,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3619,(R Z7831 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5192,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1821,Z6008,Z1821,Z1821⟩,⟨(R u113 Z2714 113),(R Z6951 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4318,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1144,(R Z5373 u20 20),Z1144,Z1144⟩,⟨(R u106 Z2184 106),Z6270,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u124 Z3083 124),(R Z7397 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u72 Z288 72),Z4518,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1376,Z5540,Z1376,Z1376⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6534 u99 99),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3353,(R Z7734 u99 99),Z3353,Z3353⟩⟩,⟨⟨Z558,(R Z5082 u20 20),Z558,Z558⟩,⟨(R u29 Z1565 29),Z5742,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),Z6684,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3690⟩,⟨⟨Z920,Z5226,Z920,Z920⟩,⟨Z1837,Z6054,Z1837,Z1837⟩,⟨Z2780,(R Z7009 u104 104),Z2780,Z2780⟩,Z4139⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4374,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1195,(R Z5411 u20 20),Z1195,Z1195⟩,⟨Z2238,(R Z6366 u99 99),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7538 u64 64) u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4568,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1471 29),Z5588,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2420 109),(R Z6567 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3462,(R Z7753 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5105,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5813 u56 56) u120 120),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2577 49),(R Z6770 u99 99),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3763⟩,⟨⟨Z967,Z5262,Z967,Z967⟩,⟨(R u109 Z1906 109),Z6092,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2835 u120 120),(R Z7145 u104 104),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z4183⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4435,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u72 Z1235 72),Z5442,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u124 (R u106 Z2280 106) 124),(R Z6416 u99 99),(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨(R Z3235 u64 64),(R Z7596 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z406,Z4676,Z406,Z406⟩,⟨(R u93 Z1495 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2482 u104 104),(R (R Z6598 u64 64) u99 99),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3531,(R (R Z7786 u64 64) u99 99),Z3531,Z3531⟩⟩,⟨⟨(R Z746 u16 16),Z5142,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1736 u42 42),Z5968,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2628,(R (R Z6848 u99 99) u104 104),Z2628,Z2628⟩,Z3830⟩,⟨⟨Z1027,(R Z5313 u20 20),Z1027,Z1027⟩,⟨Z1969,Z6180,Z1969,Z1969⟩,⟨(R u124 (R u106 Z2984 106) 124),(R (R Z7264 u64 64) u99 99),(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4270 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1111,(R Z5353 u20 20),Z1111,Z1111⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6238,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u124 Z3034 124),(R Z7361 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z265,Z4490,Z265,Z265⟩,⟨Z1353,Z5519,Z1353,Z1353⟩,⟨Z2329,Z6466,Z2329,Z2329⟩,⟨Z3319,(R Z7654 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z512,Z4731,Z512,Z512⟩,⟨(R u93 Z1532 93),(R (R Z5703 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2516 113),Z6654,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3635,(R Z7848 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5199 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1825,Z6016,Z1825,Z1825⟩,⟨Z2734,(R Z6973 u99 99),Z2734,Z2734⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4330,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1148,(R Z5380 u20 20),Z1148,Z1148⟩,⟨(R u106 Z2188 106),Z6278,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u124 Z3090 124),Z7505,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z293,Z4534,Z293,Z293⟩,⟨(R Z1407 u92 92),Z5550,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2365 109),Z6541,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3375,(R Z7739 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R Z562 u76 76),(R Z5087 u20 20),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1569 29),Z5752,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2549 113),(R Z6700 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3722⟩,⟨⟨Z924,Z5234,Z924,Z924⟩,⟨Z1859,(R Z6066 u99 99),Z1859,Z1859⟩,⟨(R Z2784 u120 120),Z7017,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z4147⟩⟩,⟨⟨⟨Z88,Z4380,Z88,Z88⟩,⟨Z1199,Z5418,Z1199,Z1199⟩,⟨Z2242,Z6380,Z2242,Z2242⟩,⟨(R Z3182 u64 64),(R Z7544 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u103 Z344 103),Z4584,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1483 29),Z5597,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2424 109),(R Z6574 u99 99),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3488,(R (R Z7769 u99 99) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5113,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u80 Z1652 80),(R (R Z5858 u56 56) u120 120),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2587 49),(R Z6778 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3771⟩,⟨⟨Z972,Z5268,Z972,Z972⟩,⟨Z1924,Z6116,Z1924,Z1924⟩,⟨(R u113 Z2927 113),(R Z7169 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4448,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u72 Z1244 72),Z5453,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u45 Z2312 45),Z6426,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3258,(R (R Z7604 u64 64) u99 99),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z441 65),Z4687,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1499 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2494 49),(R Z6606 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3547,(R Z7797 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u80 Z757 80),Z5148,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u106 Z1752 106),Z5980,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6856 u104 104),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3847⟩,⟨⟨(R Z1036 u92 92),(R Z5318 u20 20),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1975,Z6194,Z1975,Z1975⟩,⟨(R u124 (R u106 Z2988 106) 124),Z7273,(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4290 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1128,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1128,Z1128⟩,⟨(R u106 Z2164 106),Z6246,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3042,(R Z7370 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4498 u56 56) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1357 u92 92),Z5523,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2337 45),Z6474,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3328,(R Z7662 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z531,Z5062,Z531,Z531⟩,⟨(R u93 Z1536 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2521 113),Z6662,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5211,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1829,(R Z6026 u64 64),Z1829,Z1829⟩,⟨(R Z2757 u56 56),(R Z6992 u99 99),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4352,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1158,(R (R (R Z5386 u20 20) u56 56) u120 120),Z1158,Z1158⟩,⟨Z2199,(R Z6290 u64 64),Z2199,Z2199⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7523 u104 104),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4540 u56 56) u120 120),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1411 u92 92),(R (R Z5573 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2386 45),Z6548,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3430,(R Z7743 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5093,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1583 93),Z5782,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2553 113),(R Z6730 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3737⟩,⟨⟨Z931,(R (R Z5243 u56 56) u120 120),Z931,Z931⟩,⟨(R (R Z1866 u99 99) u104 104),Z6076,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2802,(R Z7087 u104 104),Z2802,Z2802⟩,Z4155⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4406 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5430,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u12 Z2260 12),Z6390,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3205,(R Z7551 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4606 u56 56) u120 120),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1487 93),Z5608,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6582 u99 99),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3495,(R (R Z7774 u99 99) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z671,Z5126,Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5865 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),Z6819,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3795⟩,⟨⟨Z985,Z5283,Z985,Z985⟩,⟨Z1937,Z6146,Z1937,Z1937⟩,⟨Z2964,Z7181,Z2964,Z2964⟩,Z4204⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4454 u56 56) u120 120),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1281 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2316 109),Z6434,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,(R Z7617 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4694 u56 56) u120 120),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1504 29),Z5657,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2502 49),(R Z6616 u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3589,(R (R Z7802 u64 64) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u80 Z806 80),Z5163,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u106 Z1758 106),Z5992,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u124 Z2668 124),Z6863,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3852⟩,⟨⟨(R Z1041 u92 92),(R Z5326 u20 20),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R Z6202 u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2999,Z7307,Z2999,Z2999⟩,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4247,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1077 93),(R Z5338 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6212,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u124 Z3026 124),(R Z7331 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z191 u76 76),Z4466,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1307,(R (R Z5504 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u109 Z2321 109),(R Z6448 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3297 124),(R Z7644 u104 104),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4714 u56 56) u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1509 29),Z5671,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3615,(R (R Z7816 u64 64) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5186,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1818,Z6002,Z1818,Z1818⟩,⟨(R u49 Z2693 49),Z6894,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4306 u20 20),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1140,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1140,Z1140⟩,⟨(R u106 Z2180 106),(R Z6264 u104 104),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u124 Z3079 124),Z7390,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u72 Z285 72),Z4510,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u28 Z1368 28),Z5533,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2358 109),Z6488,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3341,Z7680,Z3341,Z3341⟩⟩,⟨⟨Z555,(R Z5074 u20 20),Z555,Z555⟩,⟨(R u29 Z1556 29),Z5724,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2526 49),Z6676,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3668⟩,⟨⟨(R Z906 u20 20),Z5223,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1834,Z6048,Z1834,Z1834⟩,⟨Z2777,(R Z7003 u99 99),Z2777,Z2777⟩,(R Z4126 u20 20)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4366,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1183,(R Z5407 u20 20),Z1183,Z1183⟩,⟨Z2234,Z6356,Z2234,Z2234⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7532 u99 99),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4555,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R (R Z5583 u56 56) u120 120),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6560,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3456,Z7749,Z3456,Z3456⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5102,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1594 93),Z5805,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),Z6759,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3759⟩,⟨⟨(R Z957 u20 20),Z5256,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1894 u39 39),Z6086,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u103 Z2830 103),(R Z7138 u99 99),(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R (R Z4174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4426,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u72 Z1230 72),Z5438,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u124 Z2274 124),Z6410,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3211,(R Z7588 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4618,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u93 Z1492 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2474 80),(R Z6592 u99 99),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3503,(R (R Z7781 u64 64) u99 99),Z3503,Z3503⟩⟩,⟨⟨Z715,Z5136,Z715,Z715⟩,⟨Z1712,Z5958,Z1712,Z1712⟩,⟨(R u113 Z2614 113),Z6841,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3816⟩,⟨⟨Z1021,Z5305,Z1021,Z1021⟩,⟨Z1956,Z6170,Z1956,Z1956⟩,⟨(R u106 Z2978 106),(R Z7249 u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4254 u20 20),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R Z5343 u20 20),Z1105,Z1105⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z6224,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u124 Z3031 124),(R Z7353 u99 99),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z244,Z4475,Z244,Z244⟩,⟨Z1327,Z5510,Z1327,Z1327⟩,⟨(R u109 Z2325 109),(R Z6460 u99 99),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3314 u120 120),(R Z7651 u64 64),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4719 u56 56) u120 120),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1529 93),(R (R Z5694 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2513 113),Z6648,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3620,Z7835,Z3620,Z3620⟩⟩,⟨⟨Z830,(R Z5194 u20 20),Z830,Z830⟩,⟨Z1822,Z6010,Z1822,Z1822⟩,⟨(R u113 Z2719 113),Z6952,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4319,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1145,(R Z5376 u20 20),Z1145,Z1145⟩,⟨(R u106 Z2185 106),Z6272,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u124 Z3084 124),(R Z7493 u104 104),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u72 Z289 72),Z4519,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1380,Z5541,Z1380,Z1380⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6536 u99 99),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3357,(R Z7735 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R Z559 u76 76),(R Z5083 u20 20),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1566 29),(R (R Z5743 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),(R Z6688 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3691⟩,⟨⟨Z921,Z5229,Z921,Z921⟩,⟨Z1838,Z6056,Z1838,Z1838⟩,⟨(R Z2781 u120 120),(R Z7010 u104 104),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4376,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1196,(R (R (R Z5413 u20 20) u56 56) u120 120),Z1196,Z1196⟩,⟨(R Z2239 u99 99),(R Z6368 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7539 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z340,(R (R Z4575 u56 56) u120 120),Z340,Z340⟩,⟨(R u29 Z1472 29),Z5589,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2421 109),(R Z6568 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3463,(R Z7758 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5106,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u80 Z1640 80),Z5816,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2578 49),(R Z6771 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3764⟩,⟨⟨Z968,(R (R Z5264 u56 56) u120 120),Z968,Z968⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6094,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2893,(R (R Z7151 u64 64) u104 104),Z2893,Z2893⟩,Z4187⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4436,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1238,Z5443,Z1238,Z1238⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z6418 u104 104),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3237,(R (R Z7597 u99 99) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4679 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1496 93),Z5642,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),(R (R Z6600 u64 64) u99 99),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3536,(R Z7789 u99 99),Z3536,Z3536⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5144 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1737 u42 42),Z5974,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6849 u99 99),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3842⟩,⟨⟨Z1028,(R Z5314 u20 20),Z1028,Z1028⟩,⟨(R Z1971 u104 104),Z6182,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u124 Z2985 124),(R Z7265 u104 104),(R u124 Z2985 124),(R u124 Z2985 124)⟩,Z4219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4276 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R Z5354 u20 20),Z1114,Z1114⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6240,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u124 Z3035 124),(R (R Z7362 u99 99) u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z267,Z4492,Z267,Z267⟩,⟨(R Z1354 u92 92),Z5520,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2331 45),Z6468,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3321,(R Z7655 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z518 12),Z4732,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1533 93),(R (R Z5704 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2517 113),Z6656,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5203 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1826,Z6018,Z1826,Z1826⟩,⟨Z2742,(R Z6974 u104 104),Z2742,Z2742⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4334,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1152,(R Z5381 u20 20),Z1152,Z1152⟩,⟨Z2189,Z6284,Z2189,Z2189⟩,⟨(R u124 Z3092 124),Z7507,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z298,Z4535,Z298,Z298⟩,⟨(R Z1408 u92 92),(R (R Z5555 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2382,Z6542,Z2382,Z2382⟩,⟨Z3378,(R (R Z7740 u64 64) u99 99),Z3378,Z3378⟩⟩,⟨⟨(R Z563 u76 76),Z5088,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1580 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),Z6704,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3724⟩,⟨⟨Z926,Z5236,Z926,Z926⟩,⟨Z1860,(R Z6068 u99 99),Z1860,Z1860⟩,⟨Z2785,(R Z7021 u64 64),Z2785,Z2785⟩,Z4151⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4384,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1200,Z5419,Z1200,Z1200⟩,⟨Z2247,Z6382,Z2247,Z2247⟩,⟨Z3183,(R (R Z7545 u64 64) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u103 Z345 103),Z4588,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1484 93),Z5599,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,(R Z6576 u99 99),Z2435,Z2435⟩,⟨Z3489,(R (R Z7770 u99 99) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5114,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1654 u92 92),(R (R Z5859 u56 56) u120 120),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2588 49),(R Z6798 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3773⟩,⟨⟨Z979,(R (R Z5273 u56 56) u120 120),Z979,Z979⟩,⟨Z1927,(R Z6134 u99 99),Z1927,Z1927⟩,⟨(R u113 Z2933 113),Z7175,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4198⟩⟩,⟨⟨⟨Z141,Z4450,Z141,Z141⟩,⟨(R Z1249 u120 120),Z5454,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u109 Z2313 109),Z6428,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3259,(R Z7605 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z446 65),Z4688,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,(R (R Z5649 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u49 Z2496 49),(R Z6608 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3581,(R Z7798 u104 104),Z3581,Z3581⟩⟩,⟨⟨Z768,(R (R Z5153 u56 56) u120 120),Z768,Z768⟩,⟨(R u106 Z1753 106),Z5982,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6857 u104 104),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3848⟩,⟨⟨(R Z1037 u92 92),(R Z5321 u20 20),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1976 u104 104),Z6196,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u106 Z2989 106),(R Z7277 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4294 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1132,(R Z5361 u20 20),Z1132,Z1132⟩,⟨(R u106 Z2171 106),Z6256,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3043,(R (R Z7376 u64 64) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4499 u56 56) u120 120),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1358,Z5526,Z1358,Z1358⟩,⟨(R u45 Z2338 45),Z6476,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3331,(R (R Z7666 u64 64) u104 104),Z3331,Z3331⟩⟩,⟨⟨Z538,Z5064,Z538,Z538⟩,⟨Z1552,Z5716,Z1552,Z1552⟩,⟨Z2522,Z6664,Z2522,Z2522⟩,Z3645⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5213,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1830,(R Z6028 u64 64),Z1830,Z1830⟩,⟨(R Z2758 u56 56),(R Z6993 u104 104),(R Z2758 u56 56),(R Z2758 u56 56)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4353 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1164,(R Z5388 u20 20),Z1164,Z1164⟩,⟨Z2209,(R Z6292 u64 64),Z2209,Z2209⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7524,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u72 Z328 72),Z4546,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1412,Z5575,Z1412,Z1412⟩,⟨(R u45 Z2394 45),Z6550,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3434,(R Z7745 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u12 Z569 12),Z5096,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1590 93),(R (R Z5784 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),Z6748,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3739⟩,⟨⟨Z932,Z5245,Z932,Z932⟩,⟨(R (R Z1867 u99 99) u104 104),Z6078,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2805,(R Z7106 u64 64),Z2805,Z2805⟩,Z4156⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4414,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5432,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u106 Z2269 106),Z6392,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3206,Z7559,Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4608 u56 56) u120 120),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1488 93),Z5611,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6584 u99 99),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3496,(R (R (R Z7775 u64 64) u99 99) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R Z693 u16 16),Z5127,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5868,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),(R Z6820 u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3799⟩,⟨⟨Z986,(R (R Z5299 u56 56) u120 120),Z986,Z986⟩,⟨Z1939,Z6148,Z1939,Z1939⟩,⟨(R (R Z2970 u42 42) u60 60),Z7183,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩,Z4206⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4455 u56 56) u120 120),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u93 Z1286 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2317 109),Z6436,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3291 124),Z7625,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z465,(R (R Z4695 u56 56) u120 120),Z465,Z465⟩,⟨(R u29 Z1505 29),(R (R Z5659 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2504 49),(R Z6618 u104 104),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3591,(R Z7803 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z5179 u56 56) u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1761,(R Z5994 u99 99),Z1761,Z1761⟩,⟨(R u124 Z2669 124),Z6864,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3854⟩,⟨⟨Z1042,(R Z5327 u20 20),Z1042,Z1042⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R Z6204 u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z3011,(R Z7312 u104 104),Z3011,Z3011⟩,(R (R Z4238 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4248,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1082 93),(R Z5339 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2041,Z6214,Z2041,Z2041⟩,⟨(R u124 Z3028 124),Z7338,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4467,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u28 Z1321 28),(R (R Z5505 u56 56) u120 120),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 Z2322 109),Z6454,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3302 124),Z7645,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4715 u56 56) u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1510 29),Z5674,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2509 113),Z6632,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3617,Z7825,Z3617,Z3617⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z5188 u56 56) u120 120),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1819,Z6004,Z1819,Z1819⟩,⟨(R u113 Z2708 113),Z6925,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3868⟩⟩,⟨⟨⟨Z35,(R Z4310 u20 20),Z35,Z35⟩,⟨Z1142,(R Z5371 u20 20),Z1142,Z1142⟩,⟨(R u106 Z2182 106),Z6266,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u124 Z3080 124),(R Z7394 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u72 Z286 72),Z4511,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u28 Z1369 28),Z5536,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2359 109),(R Z6490 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3351,(R Z7684 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z556,(R Z5076 u20 20),Z556,Z556⟩,⟨(R u29 Z1557 29),(R (R Z5739 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2527 49),Z6680,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3672⟩,⟨⟨(R Z907 u20 20),Z5224,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1835,Z6050,Z1835,Z1835⟩,⟨Z2778,(R Z7004 u99 99),Z2778,Z2778⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4369,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1187,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1187,Z1187⟩,⟨(R Z2236 u99 99),Z6362,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7533 u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u72 Z334 72),Z4556,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R u28 (R Z1435 u20 20) 28) u60 60),Z5586,(R (R u28 (R Z1435 u20 20) 28) u60 60),(R (R u28 (R Z1435 u20 20) 28) u60 60)⟩,⟨(R u109 Z2411 109),Z6564,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3458,Z7751,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z580 12),Z5103,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1595 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2575,(R Z6763 u64 64),Z2575,Z2575⟩,Z3760⟩,⟨⟨(R Z959 u20 20),Z5257,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6088,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2832 103),(R Z7139 u99 99),(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4430,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1232,(R (R Z5439 u56 56) u120 120),Z1232,Z1232⟩,⟨(R u124 Z2276 124),Z6412,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3232 u64 64),(R Z7589 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4619,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u93 Z1493 93),Z5623,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2477 80),(R Z6594 u99 99),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3505,(R Z7782 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z722,Z5137,Z722,Z722⟩,⟨(R Z1734 u42 42),Z5962,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2616 113),Z6842,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3823⟩,⟨⟨Z1022,(R (R Z5308 u56 56) u120 120),Z1022,Z1022⟩,⟨Z1957,Z6172,Z1957,Z1957⟩,⟨(R u106 Z2982 106),Z7251,(R u106 Z2982 106),(R u106 Z2982 106)⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4262 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1107,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1107,Z1107⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z6228,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u124 Z3032 124),(R Z7354 u104 104),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z247,Z4476,Z247,Z247⟩,⟨Z1341,Z5512,Z1341,Z1341⟩,⟨(R u109 Z2326 109),(R Z6462 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,(R (R Z7652 u99 99) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4720 u56 56) u120 120),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1530 93),Z5697,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2514 113),(R Z6650 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3632,Z7844,Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5195 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1823,Z6012,Z1823,Z1823⟩,⟨(R u113 Z2720 113),(R Z6958 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4322,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1146,(R Z5377 u20 20),Z1146,Z1146⟩,⟨(R u106 Z2186 106),Z6274,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u124 Z3086 124),(R Z7503 u99 99),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z290,Z4530,Z290,Z290⟩,⟨Z1400,Z5545,Z1400,Z1400⟩,⟨(R u109 Z2363 109),(R Z6538 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3359,(R Z7736 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R Z560 u76 76),(R (R (R Z5084 u20 20) u56 56) u120 120),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1567 29),(R (R Z5748 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),Z6694,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3718⟩,⟨⟨Z922,(R (R Z5231 u56 56) u120 120),Z922,Z922⟩,⟨Z1842,Z6062,Z1842,Z1842⟩,⟨(R Z2782 u120 120),(R Z7011 u104 104),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z4143⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4378,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1197,(R (R (R Z5414 u20 20) u56 56) u120 120),Z1197,Z1197⟩,⟨(R Z2240 u99 99),Z6376,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3158,(R Z7540 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4576 u56 56) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1475 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6570 u99 99) u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3465,Z7761,Z3465,Z3465⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5109,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u80 Z1642 80),(R (R Z5853 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2579 49),Z6772,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3765⟩,⟨⟨Z970,Z5266,Z970,Z970⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6096,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2895 49),Z7165,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4446,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u72 Z1239 72),Z5444,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u45 Z2297 45),(R Z6420 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3242,(R Z7598 u99 99),Z3242,Z3242⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4680 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1497 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2492 49),(R Z6602 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3545,(R (R Z7790 u64 64) u99 99),Z3545,Z3545⟩⟩,⟨⟨(R Z748 u16 16),Z5146,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u106 Z1749 106),Z5976,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6850 u99 99),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3843⟩,⟨⟨Z1031,(R Z5315 u20 20),Z1031,Z1031⟩,⟨(R Z1972 u104 104),Z6184,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u124 (R u106 Z2986 106) 124),(R Z7266 u104 104),(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4278 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1117,(R Z5357 u20 20),Z1117,Z1117⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6242,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3037,(R Z7363 u99 99),Z3037,Z3037⟩⟩,⟨⟨(R Z268 u8 8),Z4494,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1355 u92 92),Z5521,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2332 45),Z6470,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3325,(R (R Z7659 u64 64) u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u12 Z519 12),Z5058,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1534 93),Z5707,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2518 113),Z6658,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5204 u20 20) u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1827,Z6020,Z1827,Z1827⟩,⟨Z2751,Z6975,Z2751,Z2751⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4336,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1154,(R Z5384 u20 20),Z1154,Z1154⟩,⟨Z2197,Z6286,Z2197,Z2197⟩,⟨(R u124 Z3095 124),(R Z7511 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z300,(R (R Z4538 u56 56) u120 120),Z300,Z300⟩,⟨(R Z1409 u92 92),Z5557,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2383 45),Z6544,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3382,(R Z7741 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z564,Z5089,Z564,Z564⟩,⟨(R u93 Z1581 93),(R (R Z5775 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),(R Z6708 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3733⟩,⟨⟨Z927,Z5238,Z927,Z927⟩,⟨Z1864,(R Z6070 u104 104),Z1864,Z1864⟩,⟨(R Z2786 u120 120),Z7029,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z4152⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4385,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1201,Z5425,Z1201,Z1201⟩,⟨(R u12 Z2249 12),Z6384,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3195,Z7546,Z3195,Z3195⟩⟩,⟨⟨(R u103 Z346 103),Z4599,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1485 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2456 u64 64),(R Z6578 u99 99),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3491,(R (R Z7771 u99 99) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5118,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5862,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),(R Z6805 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3793⟩,⟨⟨Z980,Z5279,Z980,Z980⟩,⟨Z1934,(R Z6136 u99 99),Z1934,Z1934⟩,⟨Z2942,Z7176,Z2942,Z2942⟩,Z4202⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4451,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1254,(R (R Z5460 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u109 Z2314 109),Z6430,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3260,(R Z7607 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z455,Z4691,Z455,Z455⟩,⟨(R u29 Z1502 29),Z5652,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2497 49),(R Z6610 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3582,(R Z7800 u104 104),Z3582,Z3582⟩⟩,⟨⟨Z776,Z5159,Z776,Z776⟩,⟨(R u106 Z1755 106),Z5984,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u124 Z2662 124),(R Z6858 u104 104),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3849⟩,⟨⟨(R Z1039 u92 92),(R Z5322 u20 20),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u103 Z2019 103),(R Z6198 u99 99),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u106 Z2991 106),Z7284,(R u106 Z2991 106),(R u106 Z2991 106)⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4296 u20 20),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1133,(R Z5362 u20 20),Z1133,Z1133⟩,⟨(R u106 Z2176 106),(R Z6258 u99 99),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3044,Z7378,Z3044,Z3044⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4500 u56 56) u120 120),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1359 u92 92),(R (R Z5528 u56 56) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2339 45),Z6480,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3333,Z7668,Z3333,Z3333⟩⟩,⟨⟨Z550,(R (R Z5069 u56 56) u120 120),Z550,Z550⟩,⟨Z1553,Z5719,Z1553,Z1553⟩,⟨(R u49 Z2523 49),Z6666,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3649⟩,⟨⟨Z883,(R (R Z5218 u56 56) u120 120),Z883,Z883⟩,⟨Z1831,Z6034,Z1831,Z1831⟩,⟨Z2768,Z6994,Z2768,Z2768⟩,Z3927⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4354 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1167,(R Z5403 u20 20),Z1167,Z1167⟩,⟨Z2211,Z6350,Z2211,Z2211⟩,⟨(R u124 (R Z3103 u92 92) 124),Z7525,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u72 Z329 72),Z4547,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u28 Z1414 28),Z5576,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u45 Z2395 45),Z6552,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3451,(R Z7746 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z5098 u56 56) u120 120),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1591 93),(R (R Z5785 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2555 113),(R Z6755 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3741⟩,⟨⟨Z933,Z5246,Z933,Z933⟩,⟨(R Z1868 u99 99),Z6080,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7117 u64 64),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z4167⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4418,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5433,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u106 Z2270 106),Z6396,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3207,(R Z7560 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u72 Z385 72),Z4614,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u93 Z1489 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6586 u99 99),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3498,(R Z7776 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R Z694 u16 16),Z5129,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5871 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),Z6823,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3800⟩,⟨⟨Z988,Z5301,Z988,Z988⟩,⟨Z1940,Z6150,Z1940,Z1940⟩,⟨(R u124 Z2973 124),(R Z7207 u104 104),(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4207⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4456 u56 56) u120 120),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1287 93),Z5479,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2318 109),Z6440,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3293,(R Z7626 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4696 u56 56) u120 120),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1506 29),Z5661,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),(R Z6620 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3596,(R Z7808 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5181,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1786 u39 39),(R Z5996 u99 99),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u124 Z2674 124),(R Z6868 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3855⟩,⟨⟨(R u29 Z1044 29),(R Z5328 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z6206,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z3016,Z7320,Z3016,Z3016⟩,(R (R Z4239 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27150 ok27150)
