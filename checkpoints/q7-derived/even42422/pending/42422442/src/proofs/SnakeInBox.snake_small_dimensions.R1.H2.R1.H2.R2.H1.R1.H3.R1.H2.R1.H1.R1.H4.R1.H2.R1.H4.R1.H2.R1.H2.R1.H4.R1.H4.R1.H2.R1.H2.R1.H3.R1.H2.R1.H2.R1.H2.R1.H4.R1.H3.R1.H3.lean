import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s39067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 7305649320498383061004) (lf 57349)) (node (lf 1384489) (lf 918829992434565166) (lf 1384489) (lf 1384489)) (node (lf 117111747322053) (lf 9298023791147809767454) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 747682759421771784) (lf 1876163) (lf 1876163))) (node (node (lf 40133315338247) (lf 3506497) (lf 936849887092932622) (lf 40133315338247)) (node (lf 34637770711055) (lf 918844288233209928) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 9298167911833444024360) (lf 15772262603) (lf 15772262603)) (node (lf 15638012073) (lf 1130512368053829652) (lf 15638012073) (lf 15638012073))) (node (node (lf 1225023080250851336) (lf 3391869) (lf 1107986674409717796) (lf 1225023080250851336)) (node (lf 9002857884217955877012) (lf 1134993975837704208) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309199059) (lf 9371765740242601426990) (lf 16309199059) (lf 16309199059)) (node (lf 1941713) (lf 138004682702958) (lf 1941713) (lf 1941713))) (node (node (lf 156134677839884) (lf 810737553727979550) (lf 1108019661100728436) (lf 156134677839884)) (node (lf 532541) (lf 1008918473160097808) (lf 532541) (lf 532541)) (node (lf 1827037) (lf 7527172407557188288576) (lf 1827037) (lf 1827037)) (node (lf 206716105818216) (lf 6124949611188743929864) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 1597579) (lf 3440925) (lf 1044936278015803404) (lf 1597579)) (node (lf 128105521160359) (lf 1008905279020367907) (lf 128105521160359) (lf 128105521160359)) (node (lf 5839052807) (lf 9371900839435329765406) (lf 5839052807) (lf 5839052807)) (node (lf 7047258181) (lf 1107970729612066824) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3457357) (lf 7674584206371291693076) (lf 9597722763)) (node (lf 11745468585) (lf 1008918473160097859) (lf 11745468585) (lf 11745468585)) (node (lf 130305886871749) (lf 7896017206044386557996) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 1062934734277804054) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5704425477) (lf 92369915805712) (lf 882806693175001126) (lf 5704425477)) (node (lf 135802505339063) (lf 864785690750451728) (lf 135802505339063) (lf 135802505339063)) (node (lf 117112149942421) (lf 9371864819434403758126) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566579) (lf 1130537660042870852) (lf 8389566579) (lf 8389566579))) (node (node (lf 1581215) (lf 963857187447791646) (lf 1153051260133146692) (lf 1581215)) (node (lf 4362592303) (lf 6715371534432717832222) (lf 4362592303) (lf 4362592303)) (node (lf 6510321749) (lf 9298122889031309770816) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513899808129212) (lf 8707601867903835865096) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 8560226075896518934540) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 1008906383028650038) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047028807) (lf 9297942731852075089960) (lf 7047028807) (lf 7047028807)) (node (lf 16443547813) (lf 1062934733606715404) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017446539126980612) (lf 3490139) (lf 7231871356900223533078) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 1135023662652096579) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 7896107278036934131756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590573) (lf 1130533259848810532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546515) (lf 109955994902544) (lf 8707908129171172032550) (lf 10671546515)) (node (lf 12953526455) (lf 1135002771930857488) (lf 12953526455) (lf 12953526455)) (node (lf 5839052823) (lf 9371810779537410097204) (lf 5839052823) (lf 5839052823)) (node (lf 134705544077493) (lf 140754334302278) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88255274378863047984037892) (lf 918826693899681832) (lf 1153052360450097232) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 7895981169550786134046) (lf 12819226783) (lf 12819226783)) (node (lf 1135030266232471756) (lf 9371954905720602493000) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 141304359002305) (lf 7674728314962298044424) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2617434119) (lf 3326259) (lf 7674521152677973508110) (lf 2617434119)) (node (lf 11068532865973856059404) (lf 954870336271843392) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035271) (lf 9298023796645367906344) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 1130512367651176462) (lf 15638257831) (lf 15638257831))) (node (node (lf 3154370575) (lf 3309929) (lf 1153035863883120662) (lf 3154370575)) (node (lf 134702591025331) (lf 1144037459110920259) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436448785) (lf 9298167914032467279916) (lf 5436448785) (lf 5436448785)) (node (lf 17114718383) (lf 1130534359494672422) (lf 17114718383) (lf 17114718383))) (node (node (lf 7896026205551422750854) (lf 123151745048592) (lf 1098987173078532166) (lf 7896026205551422750854)) (node (lf 1548443) (lf 1135007169977434128) (lf 1548443) (lf 1548443)) (node (lf 6510272597) (lf 9371954894725486215220) (lf 6510272597) (lf 6510272597)) (node (lf 140204310421687) (lf 1130538761970434152) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 30239724199943) (lf 954857689941966892) (lf 30239724199943) (lf 30239724199943)) (node (lf 2105537) (lf 7822230222052832739358) (lf 2105537) (lf 2105537)) (node (lf 14967038111) (lf 9372081013107238862932) (lf 14967038111) (lf 14967038111)) (node (lf 3318163) (lf 9076861008551869251592) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490065) (lf 9002749775282748817420) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 1008901984982138926) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111478853765) (lf 7896107270340352737310) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 882790748243132424) (lf 1892547) (lf 1892547))) (node (node (lf 9740205152082650513412) (lf 3195205) (lf 140749837549582) (lf 9740205152082650513412)) (node (lf 11142328850567594852366) (lf 1008916278633300040) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679437) (lf 7084333445201925619756) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 1130533258775068692) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 3506557) (lf 8560226089090658467876) (lf 3422724115)) (node (lf 65424633258023) (lf 819747494782369808) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929188018558074372242) (lf 7896071250339426730030) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2105553) (lf 17181376667) (lf 2105553) (lf 2105553))) (node (node (lf 1279072875734794252) (lf 864777994370547742) (lf 8560181070686570725444) (lf 1279072875734794252)) (node (lf 8389107765) (lf 1008922871206674448) (lf 8389107765) (lf 8389107765)) (node (lf 1810587) (lf 9298059838636526469184) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 7674476113383164837896) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1089541) (lf 3359007) (lf 1107986672799105036) (lf 1089541)) (node (lf 101716168319113) (lf 1135006073083625524) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575462789314) (lf 9298167906335885885470) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693605) (lf 698136016963354636) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3440975) (lf 936849887495585812) (lf 13624500363)) (node (lf 1433769) (lf 1135019269370642508) (lf 1433769) (lf 1433769)) (node (lf 130306155323589) (lf 7379517379178834346028) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 747687708499165220) (lf 15906726093) (lf 15906726093))) (node (node (lf 14295408787) (lf 107213926793232) (lf 1062950678270148646) (lf 14295408787)) (node (lf 135801968418983) (lf 963864884028997648) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206549) (lf 9298122879135705120814) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566565) (lf 140750642700356) (lf 8389566565) (lf 8389566565))) (node (node (lf 15033958558) (lf 1134993975838007326) (lf 9002947965552190685254) (lf 15033958558)) (node (lf 4228309023) (lf 7822176178857304195102) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 9372081002112122585152) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902529086) (lf 7674593206973476683784) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13221601413) (lf 3457321) (lf 9003056020057410568204) (lf 13221601413)) (node (lf 11745452171) (lf 1135007169977540662) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 8264952085320225423400) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1107970729880502284) (lf 7449944167) (lf 7449944167))) (node (node (lf 112159649513604) (lf 3408225) (lf 8707610882799672016918) (lf 112159649513604)) (node (lf 16308953267) (lf 1008923975214694486) (lf 16308953267) (lf 16308953267)) (node (lf 7449698375) (lf 7822338316140471222316) (lf 7449698375) (lf 7449698375)) (node (lf 8523735147) (lf 1130538757407031332) (lf 8523735147) (lf 8523735147))) (node (node (lf 12282224791) (lf 112155286593552) (lf 1153056755678101542) (lf 12282224791)) (node (lf 864792845495992488) (lf 918833285130780688) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804116164807) (lf 8265042163909842763828) (lf 135804116164807) (lf 135804116164807)) (node (lf 1103514964915290292) (lf 1130533262801600592) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99517145063557) (lf 1008913530189774888) (lf 9003074085033454960744) (lf 99517145063557)) (node (lf 1581121) (lf 6641611579735509680158) (lf 1581121) (lf 1581121)) (node (lf 8523620447) (lf 9371900864724097204300) (lf 8523620447) (lf 8523620447)) (node (lf 17249050849) (lf 8560181037701221892104) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10134560903) (lf 3522869) (lf 7674584203072756809742) (lf 10134560903)) (node (lf 95119232770189) (lf 1008911876090232867) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 7896107275837910876200) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781959) (lf 1130531059349127182) (lf 16577781959) (lf 16577781959))) (node (node (lf 86871016292486) (lf 3260781) (lf 1153056754604359702) (lf 86871016292486)) (node (lf 103916265447589) (lf 1144052856904466556) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535388905489) (lf 7379508373079091216430) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248936173) (lf 140754334040102) (lf 17248936173) (lf 17248936173))) (node (node (lf 1237129) (lf 138549404860432) (lf 1071971072872398928) (lf 1237129)) (node (lf 1564827) (lf 963875879145439248) (lf 1564827) (lf 1564827)) (node (lf 712777) (lf 8265006136212335362102) (lf 712777) (lf 712777)) (node (lf 140204310192311) (lf 1130537662727225452) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88859811120682653817520134) (lf 1008900885470511148) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614467) (lf 9371756724247253647390) (lf 614467) (lf 614467)) (node (lf 1585320401457348688) (lf 9372081019704308629600) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3449251) (lf 6124958620587021942796) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 7305658327697637818380) (lf 1335429)) (node (lf 1333122667058069512) (lf 1135014320159031342) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 125908377182341) (lf 7822338308443889827870) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925283) (lf 1130517864806744072) (lf 1925283) (lf 1925283))) (node (node (lf 13490004103) (lf 3342661) (lf 8560226076996030562318) (lf 13490004103)) (node (lf 12819226791) (lf 1144024267454660680) (lf 12819226791) (lf 12819226791)) (node (lf 44535388872717) (lf 7895990184446622285868) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 140754333892628) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 3408255) (lf 9076734923155465437220) (lf 12013707411)) (node (lf 11437260579116744491030) (lf 954855485616750608) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 46734814781461) (lf 7527172397661583638574) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896947) (lf 936856485035114564) (lf 7986896947) (lf 7986896947))) (node (node (lf 1288081172555022350) (lf 918821190502735902) (lf 8560226106682844512324) (lf 1288081172555022350)) (node (lf 12953559221) (lf 1135024762163740688) (lf 12953559221) (lf 12953559221)) (node (lf 1826971) (lf 8265060184905422045248) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 6051171642093026263048) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 8560172032700990390284) (lf 4630585349)) (node (lf 15637881001) (lf 1144013269854871604) (lf 15637881001) (lf 15637881001)) (node (lf 1035945575395639430) (lf 7379472340983537303592) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 882790748511567884) (lf 15906709733) (lf 15906709733))) (node (node (lf 3020005387) (lf 3342675) (lf 1098979474081218580) (lf 3020005387)) (node (lf 1581229) (lf 963886874261880867) (lf 1581229) (lf 1581229)) (node (lf 121509793800333) (lf 7379562415175108132908) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 138001058660388) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14295670933) (lf 98966985670672) (lf 140749837746214) (lf 14295670933)) (node (lf 9076653869361651925158) (lf 810743593928343568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364884) (lf 7084369478396991160372) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329300533) (lf 1044943975603830854) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 352291) (lf 1144021518340046878) (lf 1153055658313941062) (lf 352291)) (node (lf 8523341855) (lf 9371702681051725103134) (lf 8523341855) (lf 8523341855)) (node (lf 761933) (lf 9371864833728054919240) (lf 761933) (lf 761933)) (node (lf 141304358953199) (lf 1153012773199069192) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7231862348606289805445) (lf 3391789) (lf 9076861010750892507148) (lf 7231862348606289805445)) (node (lf 1417261) (lf 900825489529700416) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 7527091329569755938856) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 698139315632504846) (lf 7449927751) (lf 7449927751))) (node (node (lf 112161729912964) (lf 3539297) (lf 891813891356016662) (lf 112161729912964)) (node (lf 29140480991253) (lf 1135024766928781398) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920488879407054918) (lf 9371864818334892130348) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 69826438291503) (lf 882796796832153638) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429905047) (lf 116553869975568) (lf 1062957276547874884) (lf 14429905047)) (node (lf 516147) (lf 1135006070465789968) (lf 516147) (lf 516147)) (node (lf 122609976533143) (lf 8265060178308352278580) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986896951) (lf 140754334384208) (lf 7986896951) (lf 7986896951))) (node (node (lf 125906229436549) (lf 878297596391964716) (lf 1153055660595642472) (lf 125906229436549)) (node (lf 175926223028284) (lf 7822203200455068467230) (lf 175926223028284) (lf 175926223028284)) (node (lf 6376054815) (lf 9298167931624653324364) (lf 6376054815) (lf 6376054815)) (node (lf 1157564759124213952) (lf 8781587002582412951560) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11208351879) (lf 3473719) (lf 7231871352502177021966) (lf 11208351879)) (node (lf 12684992653) (lf 1135012670153392192) (lf 12684992653) (lf 12684992653)) (node (lf 936859236700815496) (lf 7822338313941447966760) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1908841) (lf 1130534357884059662) (lf 1908841) (lf 1908841))) (node (node (lf 783713206178758790) (lf 3285391) (lf 9002758795676143108132) (lf 783713206178758790)) (node (lf 134702591025301) (lf 810734797835190288) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432137) (lf 8264952088618760306734) (lf 14027432137) (lf 14027432137)) (node (lf 1958121) (lf 138001998348358) (lf 1958121) (lf 1958121))) (node (node (lf 1515669) (lf 139646432993296) (lf 1071984267011932264) (lf 1515669)) (node (lf 2056371) (lf 918844280247222288) (lf 2056371) (lf 2056371)) (node (lf 794697) (lf 8265042165009354391606) (lf 794697) (lf 794697)) (node (lf 1144050111280234678) (lf 140753327317100) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 100616656707719) (lf 1135014320024813612) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 8264961087021922041886) (lf 1663171) (lf 1663171)) (node (lf 17248821469) (lf 698136016694919176) (lf 17248821469) (lf 17248821469)) (node (lf 3383707) (lf 1152999579327774732) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 9002758782482003574796) (lf 1335431)) (node (lf 12416524455) (lf 918833285130903604) (lf 12416524455) (lf 12416524455)) (node (lf 8412670170696942895236) (lf 9371864810638310735902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 1130533257969762312) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490266249) (lf 3293511) (lf 9076861011850404134926) (lf 13490266249)) (node (lf 16040452239) (lf 954875284275494988) (lf 16040452239) (lf 16040452239)) (node (lf 100344237589254090412032012) (lf 7084360466799689891884) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 101165472858134) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 98966985793588) (lf 9003056033251550101540) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 1144006672784883728) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7852433429) (lf 9371846805035894243374) (lf 7852433429) (lf 7852433429)) (node (lf 16577880243) (lf 1062957274601717828) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546511) (lf 954852741804097566) (lf 1153035866970128452) (lf 10671546511)) (node (lf 16980091053) (lf 1144052852273938448) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 8265096213702441074752) (lf 2056395) (lf 2056395)) (node (lf 141304224719085) (lf 1152999579059339272) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 7674737324360576057356) (lf 2483200005)) (node (lf 1400875) (lf 954863187500105782) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 7084333443002902364200) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 936833944040112140) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217707533) (lf 3342681) (lf 9076861015148939018260) (lf 42334217707533)) (node (lf 3691421747) (lf 1008922875703066708) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 8265006130714777223212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484301) (lf 1130517866685792292) (lf 16980484301) (lf 16980484301))) (node (node (lf 47832446984211) (lf 107214597963792) (lf 8560226090190170095654) (lf 47832446984211)) (node (lf 9076653868811560468630) (lf 918829986595848208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 7822284277342989189172) (lf 1761367) (lf 1761367)) (node (lf 134706483601589) (lf 1130534361642156102) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1400995) (lf 810740302842593320) (lf 9003056057440805912656) (lf 1400995)) (node (lf 17114341567) (lf 7084324430306089467934) (lf 17114341567) (lf 17114341567)) (node (lf 16980386013) (lf 9371900862525073948744) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099197104318) (lf 1062950676256882696) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2617319431) (lf 3408175) (lf 6124994650483552600078) (lf 2617319431)) (node (lf 59926403915789) (lf 918841539252813888) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028745) (lf 7527136365566029725736) (lf 7047028745) (lf 7047028745)) (node (lf 6912794663) (lf 101165472792590) (lf 6912794663) (lf 6912794663))) (node (node (lf 2080514063) (lf 3309923) (lf 140749837615126) (lf 2080514063)) (node (lf 11363716799950764785700) (lf 1135030262339436640) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12322920488879004368910) (lf 9371900847131911159852) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 17114718443) (lf 1044926383417786406) (lf 17114718443) (lf 17114718443))) (node (node (lf 100615985488007) (lf 117653515821072) (lf 140750643200068) (lf 100615985488007)) (node (lf 11585104751533025017898) (lf 918834384642424848) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1108007568553951382) (lf 9371900851529957670964) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986667575) (lf 1130534363923857512) (lf 7986667575) (lf 7986667575))) (node (node (lf 8412526037914533249156) (lf 878307491996762156) (lf 9076897092324469669996) (lf 8412526037914533249156)) (node (lf 1581245) (lf 9371729702649489375262) (lf 1581245) (lf 1581245)) (node (lf 15101321431) (lf 9298122900026426048596) (lf 15101321431) (lf 15101321431)) (node (lf 3219847) (lf 9003056017858387312648) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 8781397854696597929998) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 1144019866924638272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249731208) (lf 9371864816135868874792) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257865) (lf 747682760227078164) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361882121) (lf 3449251) (lf 936849888569327652) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 918821190502694928) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 7379517380278345973806) (lf 1728595) (lf 1728595)) (node (lf 17248919785) (lf 138004280049768) (lf 17248919785) (lf 17248919785))) (node (node (lf 1302683) (lf 878296495940796446) (lf 1108015263054217324) (lf 1302683)) (node (lf 9224227824150015983770) (lf 1135017065582231568) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1007709) (lf 8265096208204882935862) (lf 1007709) (lf 1007709)) (node (lf 7986913385) (lf 140754334629998) (lf 7986913385) (lf 7986913385))) (node (node (lf 8486322024707362447522) (lf 810743601377476654) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115943860034904130) (lf 7527136360068471586846) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106994141370981130044981282) (lf 698140414741495816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 8559964867118130970636) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155655) (lf 3375377) (lf 7674584201973245181964) (lf 155655)) (node (lf 22542605918217) (lf 918829986596020270) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907840344261) (lf 9371810767442782191646) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 1130494775062216712) (lf 1876131) (lf 1876131))) (node (node (lf 40134926016521) (lf 3522881) (lf 1044936278150021134) (lf 40134926016521)) (node (lf 61026049777679) (lf 954873085252239432) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 9371954888128416448552) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 1130517865612050452) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1225023080250834952) (lf 3416479) (lf 140749837729828) (lf 1225023080250834952)) (node (lf 9002857885867424645268) (lf 1144001175226662928) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 7379562416274619760686) (lf 14295916691) (lf 14295916691)) (node (lf 17248886993) (lf 138005085356148) (lf 17248886993) (lf 17248886993))) (node (node (lf 156136825323532) (lf 810734798842003486) (lf 140753864425588) (lf 156136825323532)) (node (lf 8389140541) (lf 1135019264605519888) (lf 8389140541) (lf 8389140541)) (node (lf 1810643) (lf 7822320312737077985344) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 828739306377019400) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335443) (lf 3473693) (lf 1062950676525318156) (lf 1335443)) (node (lf 12416524453) (lf 1008905283517022260) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821732469624815622) (lf 8265105202209998159902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 1130538755527983112) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3539277) (lf 828753600833699860) (lf 13624254603)) (node (lf 12953444525) (lf 1008918479804039244) (lf 12953444525) (lf 12953444525)) (node (lf 112713566560397) (lf 8264952087519248678956) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788191944845590604) (lf 1130537656955863062) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5704687637) (lf 107213658325008) (lf 891813892429758502) (lf 5704687637)) (node (lf 101717107859607) (lf 900814488306286608) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319253) (lf 7896161322331974303790) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852679253) (lf 1107993270875504708) (lf 7852679253) (lf 7852679253))) (node (node (lf 1843359) (lf 1008893184392585246) (lf 1153055658179723332) (lf 1843359)) (node (lf 4362592287) (lf 7084306415907579953182) (lf 4362592287) (lf 4362592287)) (node (lf 6510321741) (lf 9371909865326282195008) (lf 6510321741) (lf 6510321741)) (node (lf 9335178535360133824700) (lf 9002749773083725561864) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 8707800028486463782924) (lf 13221568645)) (node (lf 11745468587) (lf 1008906378532118582) (lf 11745468587) (lf 11745468587)) (node (lf 4899528713) (lf 7084360464600666636328) (lf 4899528713) (lf 4899528713)) (node (lf 15369543845) (lf 1130533258238197772) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835723) (lf 3539291) (lf 7305658333195195957270) (lf 112711552835723)) (node (lf 12148170899) (lf 1135023667417153620) (lf 12148170899) (lf 12148170899)) (node (lf 7449747527) (lf 8265042159511796252716) (lf 7449747527) (lf 7449747527)) (node (lf 139104127393965) (lf 1071946881670430756) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282159251) (lf 109962102112272) (lf 9003056034351061729318) (lf 12282159251)) (node (lf 12416639145) (lf 1144009971319816208) (lf 12416639145) (lf 12416639145)) (node (lf 7986667543) (lf 7527172400960118521908) (lf 7986667543) (lf 7986667543)) (node (lf 1135041812513980628) (lf 1044949473161969744) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 88255274414891845003001860) (lf 918841537642201128) (lf 9076897076931306881104) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 8264916051025648255006) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 9372081006510169096264) (lf 1826911) (lf 1826911)) (node (lf 17249067233) (lf 8560172030501967134728) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 8559964868217642598414) (lf 4764917767)) (node (lf 11068532865973856010252) (lf 963875884313002048) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614601) (lf 9371810772940340330536) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 936833944174329870) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911371) (lf 3342697) (lf 8707908120375079010326) (lf 96217938911371)) (node (lf 99517816152213) (lf 1144037463741677664) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223433) (lf 9371954890327439704108) (lf 6510223433) (lf 6510223433)) (node (lf 140203773485231) (lf 1098969578946330662) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1237141) (lf 123156241842192) (lf 140750777417798) (lf 1237141)) (node (lf 2056381) (lf 900825483422728208) (lf 2056381) (lf 2056381)) (node (lf 712789) (lf 7379562420672666271798) (lf 712789) (lf 712789)) (node (lf 135805995245751) (lf 140754334580840) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 56628540203047) (lf 954857684640227372) (lf 56628540203047) (lf 56628540203047)) (node (lf 1597507) (lf 7896017198347805163550) (lf 1597507) (lf 1597507)) (node (lf 17114587295) (lf 9298167937122211463254) (lf 17114587295) (lf 17114587295)) (node (lf 3326211) (lf 1153055654153191432) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3522833) (lf 9076536751577721241612) (lf 1106053)) (node (lf 1333088032240467976) (lf 1008901980485607470) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 125907571875973) (lf 8265042151815214858270) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892515) (lf 1130511267736879112) (lf 1892515) (lf 1892515))) (node (node (lf 9740205152083120300038) (lf 3227973) (lf 7305793436785970806798) (lf 9740205152083120300038)) (node (lf 11142328850567594819598) (lf 1008916280780783688) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 42336231399437) (lf 7379481350381815316524) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 1130537656821645332) (lf 7449960491) (lf 7449960491))) (node (node (lf 5570207763) (lf 3539325) (lf 8707800041680603316260) (lf 5570207763)) (node (lf 65424633258007) (lf 864783491727163408) (lf 65424633258007) (lf 65424633258007)) (node (lf 1744981) (lf 8265006131814288850990) (lf 1744981) (lf 1744981)) (node (lf 1153052362330144976) (lf 17181925560) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1302559) (lf 878307491057238046) (lf 8707755023276515573828) (lf 1302559)) (node (lf 499757) (lf 1135023662652096528) (lf 499757) (lf 499757)) (node (lf 1827027) (lf 9371846814931498893376) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 8559919828922833928200) (lf 2089211) (lf 2089211)))) (node (node (node (lf 872488965) (lf 3408159) (lf 140749837533196) (lf 872488965)) (node (lf 128105521160357) (lf 1135006070465912884) (lf 128105521160357) (lf 128105521160357)) (node (lf 963880284776317062) (lf 9371954882630858309662) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564549) (lf 1130484879725854732) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 1044936278552674324) (lf 7453250302387237781643)) (node (lf 1581231) (lf 1144026466477916236) (lf 1581231) (lf 1581231)) (node (lf 114912724033677) (lf 7527091331768779194412) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726061) (lf 1130494776941264932) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136283283) (lf 95668450738192) (lf 1071957877524906022) (lf 117110136283283)) (node (lf 135802505322663) (lf 1008900880973791248) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470204565) (lf 9371909855430677545006) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566549) (lf 140754334285892) (lf 8389566549) (lf 8389566549))) (node (node (lf 1335331) (lf 1135014319085289502) (lf 1153035867104346182) (lf 1335331)) (node (lf 8523341879) (lf 7895963155152276619294) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 7822338331533634011208) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902398014) (lf 8560036922513145774088) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 9076842996352382992396) (lf 11074183301)) (node (lf 15772016811) (lf 1135014320695902262) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 9297969753449839362088) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 1130538755796418572) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828891447050372) (lf 3473761) (lf 9076545764274534137878) (lf 918828891447050372)) (node (lf 16308920467) (lf 1008923970718318659) (lf 16308920467) (lf 16308920467)) (node (lf 7449698319) (lf 7896125292435443646508) (lf 7449698319) (lf 7449698319)) (node (lf 69826438324271) (lf 140754334023716) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14429708439) (lf 112161125400592) (lf 891820490707484740) (lf 14429708439)) (node (lf 516157) (lf 954862082686615568) (lf 516157) (lf 516157)) (node (lf 118211661586583) (lf 9298059832039456702516) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298262528114529304756) (lf 1130534362313244752) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 125906229469349) (lf 1144006675268616232) (lf 9076861061328427384936) (lf 125906229469349)) (node (lf 175926223028284) (lf 7084333437505344225310) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510338079) (lf 8265105227498765598796) (lf 6510338079) (lf 6510338079)) (node (lf 17249050817) (lf 1153030365385375752) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 8560027918612425900046) (lf 11208302727)) (node (lf 12684992677) (lf 1008911880586788928) (lf 12684992677) (lf 12684992677)) (node (lf 128106595131529) (lf 8265042157312772997160) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 1062934733740933134) (lf 16577781927) (lf 16577781927))) (node (node (lf 95667109314694) (lf 3309933) (lf 828753601907441700) (lf 95667109314694)) (node (lf 134702859493557) (lf 756691601501437968) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750395921) (lf 7527082325669036064814) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958125) (lf 107764488822852) (lf 1958125) (lf 1958125))) (node (node (lf 1515671) (lf 138546787147792) (lf 1098992670636671056) (lf 1515671)) (node (lf 2056383) (lf 1008911876090232848) (lf 2056383) (lf 2056383)) (node (lf 6510256201) (lf 9298023804341949300790) (lf 6510256201) (lf 6510256201)) (node (lf 135805189939383) (lf 1108015261108060268) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88859811120685952352403462) (lf 1008900880973979692) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 680003) (lf 7084369466302363254814) (lf 680003) (lf 680003)) (node (lf 15101321425) (lf 129752774959212) (lf 15101321425) (lf 15101321425)) (node (lf 3482023) (lf 828740406157099020) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 7674593209172499939340) (lf 1597573)) (node (lf 11342766245) (lf 1144009973803499566) (lf 11342766245) (lf 11342766245)) (node (lf 8412670172896167502018) (lf 7896125284738862252062) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 1044920334828765192) (lf 1990851) (lf 1990851))) (node (node (lf 11342520453) (lf 3162439) (lf 9002947934765865107470) (lf 11342520453)) (node (lf 11745419407) (lf 1144024264971190339) (lf 11745419407) (lf 11745419407)) (node (lf 59928820162573) (lf 8264925065921484406828) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 738675561106538518) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161191059) (lf 3473791) (lf 1153035864822644772) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 963862685005709328) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 64327135158293) (lf 7896107279136445759534) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 1130517868833275972) (lf 16577896691) (lf 16577896691))) (node (node (lf 1288081174635470870) (lf 918823944785068062) (lf 8707800059272789360708) (lf 1288081174635470870)) (node (lf 16980123837) (lf 1144031961552699408) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 9298077853035035983936) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675216444) (lf 6124958618387998687240) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1409392645) (lf 3522847) (lf 8781532961585907662860) (lf 1409392645)) (node (lf 15637749897) (lf 864791194952532022) (lf 15637749897) (lf 15637749897)) (node (lf 1646665) (lf 7527046293573482151976) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 1130511268005314572) (lf 16443580645) (lf 16443580645))) (node (node (lf 5167489035) (lf 3539285) (lf 140749837598740) (lf 5167489035)) (node (lf 1581225) (lf 963886879429279828) (lf 1581225) (lf 1581225)) (node (lf 130305886822541) (lf 7527136367765052981292) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484325) (lf 882795697320525860) (lf 16980484325) (lf 16980484325))) (node (node (lf 117110136283269) (lf 98960543219728) (lf 7674728331454972461094) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 819750793317302288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098995421161226388) (lf 8264961099116549947444) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329169461) (lf 1130531063107223622) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 417827) (lf 774711505823563816) (lf 1153056757825585222) (lf 417827)) (node (lf 12953575607) (lf 6420241643651337650206) (lf 12953575607) (lf 12953575607)) (node (lf 1024093) (lf 7896161336625625464904) (lf 1024093) (lf 1024093)) (node (lf 9445881521099734106334) (lf 891813890416492552) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1105927) (lf 3457325) (lf 9076897039547911536652) (lf 1105927)) (node (lf 24741897609229) (lf 900825483422752832) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047094345) (lf 7896026211044618059816) (lf 7047094345) (lf 7047094345)) (node (lf 7449927719) (lf 738675560569667598) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3162467) (lf 936849887629803542) (lf 1171471)) (node (lf 64324987412501) (lf 1144031961552699427) (lf 64324987412501) (lf 64324987412501)) (node (lf 12322848423588385046542) (lf 7896161321232462676012) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7449927727) (lf 1130511269750145062) (lf 7449927727) (lf 7449927727))) (node (node (lf 100615985488019) (lf 116559171977232) (lf 1071964475802632260) (lf 100615985488019)) (node (lf 516139) (lf 1144013269854748688) (lf 516139) (lf 516139)) (node (lf 135804116066455) (lf 9298077846437966217268) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 1062977065811017832) (lf 8523800663) (lf 8523800663))) (node (node (lf 6641602578041397330052) (lf 810742501865848876) (lf 1153056760107286632) (lf 6641602578041397330052)) (node (lf 21475369022) (lf 7895990176750040891422) (lf 21475369022) (lf 21475369022)) (node (lf 1040479) (lf 9371954907919625748556) (lf 1040479) (lf 1040479)) (node (lf 3162371) (lf 9076734907762302648328) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 7305658328797149446158) (lf 13355835527)) (node (lf 15906218125) (lf 1135012667535679552) (lf 15906218125) (lf 15906218125)) (node (lf 8560226109437932765320) (lf 7896125290236420390952) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047258153) (lf 1098963530759962638) (lf 7047258153) (lf 7047258153))) (node (node (lf 9346855575561) (lf 3482023) (lf 1153012775078117412) (lf 9346855575561)) (node (lf 134702859460773) (lf 819741997224149008) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101206733) (lf 9297969756748374245422) (lf 15101206733) (lf 15101206733)) (node (lf 17248936145) (lf 114361558589520) (lf 17248936145) (lf 17248936145))) (node (node (lf 12416360585) (lf 139651063988240) (lf 1099005864776204392) (lf 12416360585)) (node (lf 1400987) (lf 954873077803057168) (lf 1400987) (lf 1400987)) (node (lf 1549291054145634376) (lf 9371846809433940754486) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1112522164304265398) (lf 140754334613612) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100617059360903) (lf 1144008874291871788) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 9297978755151535980574) (lf 1728707) (lf 1728707)) (node (lf 17248821457) (lf 1130481580922486792) (lf 17248821457) (lf 17248821457)) (node (lf 3178761) (lf 828743704692031500) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3293463) (lf 882806691430170636) (lf 1597575)) (node (lf 11342766217) (lf 954862087988478004) (lf 11342766217) (lf 11342766217)) (node (lf 8412670172895966150788) (lf 7896161313535881281566) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 1130534357481406472) (lf 1876069) (lf 1876069))) (node (node (lf 900812293645844612) (lf 3342663) (lf 1153055654555844622) (lf 900812293645844612)) (node (lf 96218744414351) (lf 963882476215304259) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 7379508371979579588652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478797) (lf 138001058545686) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1220629) (lf 89620801110032) (lf 1153049058962374692) (lf 1220629)) (node (lf 101717107957927) (lf 783720896249823248) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 7822338317239982850094) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 1130533261996294212) (lf 16309182643) (lf 16309182643))) (node (node (lf 12819095695) (lf 954849988058832926) (lf 8707908145663846449220) (lf 12819095695)) (node (lf 1135012671898681516) (lf 6346436652957855711262) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1663131) (lf 9298113881832055013440) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345131228) (lf 828752500516749320) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630683653) (lf 3260709) (lf 8560181039900245147660) (lf 4630683653)) (node (lf 3154485291) (lf 963870386754863158) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 7379481348182792060968) (lf 5436416071) (lf 5436416071)) (node (lf 15906676933) (lf 1130517865075179532) (lf 15906676933) (lf 15906676933))) (node (node (lf 3020005381) (lf 3359067) (lf 6125057705276382412822) (lf 3020005381)) (node (lf 3691405331) (lf 1008922871206674499) (lf 3691405331) (lf 3691405331)) (node (lf 8707800064226900869260) (lf 9298023798844391161900) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484269) (lf 1044925283906158628) (lf 16980484269) (lf 16980484269))) (node (node (lf 47832447049751) (lf 105564055535632) (lf 8781587019075087368230) (lf 47832447049751)) (node (lf 106115288719541) (lf 954858784151683088) (lf 106115288719541) (lf 106115288719541)) (node (lf 5839151127) (lf 7896071253637961613364) (lf 5839151127) (lf 5839151127)) (node (lf 139104664461525) (lf 1130537660177088582) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1466531) (lf 864783498371137576) (lf 9076843033735778336848) (lf 1466531)) (node (lf 12819292335) (lf 7379472335485979164702) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 8265105225299742343240) (lf 14832804045) (lf 14832804045)) (node (lf 9408965512754617893054) (lf 1107986672530669576) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764803079) (lf 3457327) (lf 828744804337893390) (lf 4764803079)) (node (lf 11068316684945203691532) (lf 954868679756480547) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455614661) (lf 7822284270745919422504) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 138001058480142) (lf 16040927463) (lf 16040927463))) (node (node (lf 3154255887) (lf 3342691) (lf 7305793441184017317910) (lf 3154255887)) (node (lf 11363716799950764785684) (lf 1135030259721961539) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1712209) (lf 8265105209906579554348) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 1130531060959739942) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532423) (lf 117658683621392) (lf 936857586492899398) (lf 118208171532423)) (node (lf 1564861) (lf 954863182198259728) (lf 1564861) (lf 1564861)) (node (lf 1108003719927611542) (lf 8265105214304626065460) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69826975260727) (lf 1099005862830047336) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8412526040113556504708) (lf 900827139401121836) (lf 1153056760375722092) (lf 8412526040113556504708)) (node (lf 1581241) (lf 7084360459103108497438) (lf 1581241) (lf 1581241)) (node (lf 17114603743) (lf 9371909876321398472788) (lf 17114603743) (lf 17114603743)) (node (lf 3260675) (lf 9076842994153359736840) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 1153012773601722382) (lf 7305658333200028598407)) (node (lf 1433647) (lf 1144021520621748288) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 8265096200508301541416) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 1130494775867523092) (lf 15638257833) (lf 15638257833))) (node (node (lf 1224988445433233416) (lf 3187075) (lf 1044936279626416164) (lf 1224988445433233416)) (node (lf 9002857885867424759972) (lf 954849988058529808) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 7527091332868290822190) (lf 5839167571) (lf 5839167571)) (node (lf 15906709713) (lf 129754721378412) (lf 15906709713) (lf 15906709713))) (node (node (lf 1269907) (lf 783715955963707422) (lf 140753327554668) (lf 1269907)) (node (lf 1548349) (lf 1144024264971190288) (lf 1548349) (lf 1548349)) (node (lf 778315) (lf 8265105215404137693238) (lf 778315) (lf 778315)) (node (lf 974965) (lf 1130538762775740532) (lf 974965) (lf 974965))) (node (node (lf 8486285992611741450374) (lf 819750800632234030) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926090784102505085681668) (lf 7822284265248361283614) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 1130485978969063432) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 9002686724887965515788) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286727) (lf 3408145) (lf 8560027917512914272268) (lf 286727)) (node (lf 57727112241189) (lf 918841538044854318) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713432342661) (lf 7527172388865490616350) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 101165472743432) (lf 1925351) (lf 1925351))) (node (node (lf 9740205138888510980100) (lf 3547567) (lf 1098979473678565390) (lf 9740205138888510980100)) (node (lf 11142112669538808283150) (lf 963880282359513160) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15772246155) (lf 6641611587432091074604) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 1044920335634071572) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3441021) (lf 7674728330355460833316) (lf 1204243)) (node (lf 1499191) (lf 774711497837576208) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 7527136368864564609070) (lf 16309215443) (lf 16309215443)) (node (lf 2105577) (lf 135252279255158) (lf 2105577) (lf 2105577))) (node (node (lf 156136825651220) (lf 819744752982736926) (lf 140753998643318) (lf 156136825651220)) (node (lf 4094074925) (lf 1144026463994478608) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 7896107289032050409536) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 7231754255613330292744) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597587) (lf 3490077) (lf 1071957875780075532) (lf 1597587)) (node (lf 11342749833) (lf 1008905279020490804) (lf 11342749833) (lf 11342749833)) (node (lf 127008023060679) (lf 9298122870339612098590) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 140747891343368) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3359055) (lf 882806691967041556) (lf 11476787339)) (node (lf 1433773) (lf 1135019267223158860) (lf 1433773) (lf 1433773)) (node (lf 130305886871693) (lf 9297969755648862617644) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429720636300764741676) (lf 1107970730551590934) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10182981059645083369476) (lf 94568939094032) (lf 936849888703545382) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 918828887084204048) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 8265096203806836424750) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329415253) (lf 1130538759554515012) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15101075615) (lf 1008913529518686238) (lf 8560226107782356140102) (lf 15101075615)) (node (lf 8523358271) (lf 7379454321087469649950) (lf 8523358271) (lf 8523358271)) (node (lf 8389402717) (lf 9298167925027583557696) (lf 8389402717) (lf 8389402717)) (node (lf 2089087) (lf 1153011673687425032) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000375941) (lf 3309863) (lf 1153035863212032012) (lf 10000375941)) (node (lf 11611234443) (lf 1008913531129298998) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 7379508369780556333096) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 1130534357749841932) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835717) (lf 3318163) (lf 7674593214670058078230) (lf 112711552835717)) (node (lf 16308936883) (lf 1144030864524427348) (lf 16308936883) (lf 16308936883)) (node (lf 5436399631) (lf 9298059827641410191404) (lf 5436399631) (lf 5436399631)) (node (lf 9298226494919463764140) (lf 1130534359360454692) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429642899) (lf 109955995164688) (lf 1153049059096592422) (lf 14429642899)) (node (lf 12953526453) (lf 864790088797028368) (lf 12953526453) (lf 12953526453)) (node (lf 65426781003799) (lf 7822320306140008218676) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041812513980596) (lf 1130531063778312272) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 88255274414894044026257412) (lf 954870334661230632) (lf 1153055658985029712) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 9297933719155262193694) (lf 17114325151) (lf 17114325151)) (node (lf 6510338135) (lf 8265096220299510841420) (lf 6510338135) (lf 6510338135)) (node (lf 17249067201) (lf 1153029265873731592) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 9076473702282449567758) (lf 4765048839)) (node (lf 11611234469) (lf 963875879145463872) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147913) (lf 7527172394363048755240) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 1130517865209397262) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911367) (lf 3178861) (lf 9003074039953478221846) (lf 96217938911367)) (node (lf 134702322573477) (lf 1144052854756982908) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436416017) (lf 9372080991117006307372) (lf 5436416017) (lf 5436416017)) (node (lf 1144045712696983726) (lf 1130537658029604902) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10134659209) (lf 123151745310736) (lf 1044949475108126800) (lf 10134659209)) (node (lf 1564851) (lf 918839882200645648) (lf 1564851) (lf 1564851)) (node (lf 6510272585) (lf 7527136373262611120182) (lf 6510272585) (lf 6510272585)) (node (lf 140204310323415) (lf 1071986464089030764) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88859811120685952419553314) (lf 963864884028997667) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 565315) (lf 8264952079822667284510) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 9371954913417183887446) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 1153056753664835592) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 1153011673955860492) (lf 1138821)) (node (lf 1333122667058085924) (lf 1008913530592428078) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 125908377247941) (lf 9298059819944828796958) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 1130512367248523272) (lf 1990891) (lf 1990891))) (node (node (lf 9740205152083120300036) (lf 3260741) (lf 7674737325460087685134) (lf 9740205152083120300036)) (node (lf 11745452199) (lf 1135017065582231619) (lf 11745452199) (lf 11745452199)) (node (lf 59928551710733) (lf 7527055302971760164908) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 1107970730417373204) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422740499) (lf 3359103) (lf 8781587017975575740452) (lf 3422740499)) (node (lf 65425170161703) (lf 900812289282998288) (lf 65425170161703) (lf 65425170161703)) (node (lf 5704933445) (lf 9298023799943902789678) (lf 5704933445) (lf 5704933445)) (node (lf 7986913395) (lf 891820488761327684) (lf 7986913395) (lf 7986913395))) (node (node (lf 34636696838159) (lf 900806791725080606) (lf 9002902928456405270596) (lf 34636696838159)) (node (lf 8389107757) (lf 1144030862041055248) (lf 8389107757) (lf 8389107757)) (node (lf 1827019) (lf 7822338327135587500096) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 9002641686692668473352) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409359877) (lf 3440927) (lf 7305793435686459179020) (lf 1409359877)) (node (lf 128104447385737) (lf 1135014320561684532) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035937878814244998) (lf 9372080983420424912926) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564517) (lf 1130494775330652172) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3539279) (lf 1062950677062189076) (lf 1155085)) (node (lf 12953428137) (lf 1144026463994478659) (lf 12953428137) (lf 12953428137)) (node (lf 130306155323533) (lf 8264961094718503436332) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 101166076878884) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12147925125) (lf 95662008287248) (lf 1098979475289178150) (lf 12147925125)) (node (lf 135801968320663) (lf 1135001672419213328) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653364932) (lf 9298167915131978907694) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566517) (lf 936857584546742342) (lf 8389566517) (lf 8389566517))) (node (node (lf 303139) (lf 1144003926154002462) (lf 1153049061244076102) (lf 303139)) (node (lf 4228243487) (lf 8264898036627138740254) (lf 4228243487) (lf 4228243487)) (node (lf 761941) (lf 8265060189303468556360) (lf 761941) (lf 761941)) (node (lf 14093884496544365527102) (lf 8707610875103090622472) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221666949) (lf 3326251) (lf 1153049057351761932) (lf 13221666949)) (node (lf 15771984011) (lf 1144014371850010678) (lf 15771984011) (lf 15771984011)) (node (lf 7047028805) (lf 7084369471799921393704) (lf 7047028805) (lf 7047028805)) (node (lf 7047274535) (lf 140747891376140) (lf 7047274535) (lf 7047274535))) (node (node (lf 112161729912970) (lf 3490145) (lf 1153012774138593302) (lf 112161729912970)) (node (lf 8929043885775664726162) (lf 1135024764781297750) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449862215) (lf 8265060173910305767468) (lf 7449862215) (lf 7449862215)) (node (lf 7449960495) (lf 101166211096614) (lf 7449960495) (lf 7449960495))) (node (node (lf 12282159239) (lf 112155286855696) (lf 936856486981271620) (lf 12282159239)) (node (lf 499755) (lf 963869282075574288) (lf 499755) (lf 499755)) (node (lf 135804116164759) (lf 9371846808334429126708) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041811574325428) (lf 1130537660848177232) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 99517413499013) (lf 1144006672785104936) (lf 1153051262549065832) (lf 99517413499013)) (node (lf 175926223028284) (lf 7379481342685233922078) (lf 175926223028284) (lf 175926223028284)) (node (lf 778327) (lf 9298122895628379537484) (lf 778327) (lf 778327)) (node (lf 141304224555201) (lf 8560226073697495678984) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13355786375) (lf 3408183) (lf 1153011674090078222) (lf 13355786375)) (node (lf 11611185293) (lf 1008911876090257472) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035209) (lf 9298059825442386935848) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 1130533258372415502) (lf 15503777959) (lf 15503777959))) (node (node (lf 95668115988618) (lf 3342701) (lf 7674593222366639472676) (lf 95668115988618)) (node (lf 101716973625493) (lf 774706000279355408) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750363153) (lf 7822230230848925761582) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248936169) (lf 138001864130628) (lf 17248936169) (lf 17248936169))) (node (node (lf 12416376969) (lf 138551552344080) (lf 140751448506448) (lf 12416376969)) (node (lf 1466539) (lf 1135012667535654928) (lf 1466539) (lf 1466539)) (node (lf 794709) (lf 9371810780636921724982) (lf 794709) (lf 794709)) (node (lf 1144050111280365782) (lf 1108015258960576620) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 100617059377319) (lf 1008913530458210348) (lf 100617059377319) (lf 100617059377319)) (node (lf 1614019) (lf 7379517371482252951582) (lf 1614019) (lf 1614019)) (node (lf 17248821471) (lf 698134917183275016) (lf 17248821471) (lf 17248821471)) (node (lf 3514795) (lf 8559928838321111941132) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 8560036924712169029644) (lf 1138823)) (node (lf 101716168335525) (lf 819754099167117364) (lf 101716168335525) (lf 101716168335525)) (node (lf 7822338331541218279556) (lf 8265060166213724373022) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 1130531058946473992) (lf 1990819) (lf 1990819))) (node (node (lf 13490004101) (lf 3211591) (lf 1153035863346249742) (lf 13490004101)) (node (lf 16040452263) (lf 954875276826345507) (lf 16040452263) (lf 16040452263)) (node (lf 59928551661581) (lf 9297942734051098345516) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 747682760361295894) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161207443) (lf 3506559) (lf 8707908128071660404772) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 1008898681950502928) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7852433477) (lf 8265042160611307880494) (lf 7852433477) (lf 7852433477)) (node (lf 16443662547) (lf 1044942876092203076) (lf 16443662547) (lf 16443662547))) (node (node (lf 1288081174635470862) (lf 918821190502998046) (lf 9002947964452679057476) (lf 1288081174635470862)) (node (lf 12685058221) (lf 1135030259721961488) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 9371864829330008408128) (lf 2056403) (lf 2056403)) (node (lf 14020088513050138345532) (lf 828740405888663560) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 9002893890470824935436) (lf 2483134469)) (node (lf 128105521160329) (lf 864791188510081078) (lf 128105521160329) (lf 128105521160329)) (node (lf 4899528773) (lf 8264916056523206393896) (lf 4899528773) (lf 4899528773)) (node (lf 15638241477) (lf 891797947766325260) (lf 15638241477) (lf 15638241477))) (node (node (lf 3020038157) (lf 3211609) (lf 9002947938064399990804) (lf 3020038157)) (node (lf 105564794618024) (lf 963886881576763476) (lf 105564794618024) (lf 105564794618024)) (node (lf 130306960629901) (lf 7822284272944942678060) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676941) (lf 891802896575283236) (lf 15906676941) (lf 15906676941))) (node (node (lf 954862087049461892) (lf 107214463729680) (lf 7674737338654227218470) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 864786790262095888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 7379562419573154644020) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 1062958374113345606) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1351843) (lf 878296496611885096) (lf 8707908152260916215888) (lf 1351843)) (node (lf 12953575599) (lf 6641602572536254922782) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 8265096218100487585864) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099734106302) (lf 936849886690279432) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1006706695) (lf 3506477) (lf 1153055654421626892) (lf 1006706695)) (node (lf 59926403964965) (lf 918839888039215168) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436416009) (lf 8264961092519480180776) (lf 5436416009) (lf 5436416009)) (node (lf 7986798663) (lf 747682759824424974) (lf 7986798663) (lf 7986798663))) (node (node (lf 25839664226311) (lf 3195235) (lf 1044936278686892054) (lf 25839664226311)) (node (lf 64324987297813) (lf 1144031961552699459) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879407054862) (lf 8265096202707324796972) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 8523735087) (lf 1130512369261789222) (lf 8523735087) (lf 8523735087))) (node (node (lf 118208171532435) (lf 116553870237712) (lf 1098986073566904388) (lf 118208171532435)) (node (lf 1007679) (lf 864791188308672528) (lf 1007679) (lf 1007679)) (node (lf 1108007568553951430) (lf 9371864822732938641460) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8523800631) (lf 1130533264412213352) (lf 8523800631) (lf 8523800631))) (node (node (lf 8412526040113757855906) (lf 819749701120606252) (lf 9003083094431732973676) (lf 8412526040113757855906)) (node (lf 21475369020) (lf 8264925058224903012382) (lf 21475369020) (lf 21475369020)) (node (lf 778271) (lf 9372081008709192351820) (lf 778271) (lf 778271)) (node (lf 3187075) (lf 1153035862943596552) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 7674593210272011567118) (lf 11208417415)) (node (lf 103915460010125) (lf 1135014321366990912) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044945627757707400) (lf 8265060171711282511912) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7047028777) (lf 140747891392526) (lf 7047028777) (lf 7047028777))) (node (node (lf 44531361898509) (lf 3252619) (lf 882806693040783396) (lf 44531361898509)) (node (lf 134702859460757) (lf 864777994168942608) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101206729) (lf 9371756733043346669614) (lf 15101206729) (lf 15101206729)) (node (lf 2105583) (lf 138002669437008) (lf 2105583) (lf 2105583))) (node (node (lf 1515657) (lf 774708756708950046) (lf 1108013064030961768) (lf 1515657)) (node (lf 2056363) (lf 963880277192015888) (lf 2056363) (lf 2056363)) (node (lf 778333) (lf 8265060179407863906358) (lf 778333) (lf 778333)) (node (lf 1144050110474928310) (lf 1130537662861443182) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 127005875364007) (lf 1144008871808360492) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 9371765731446508404766) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942032) (lf 698139315229851656) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211529) (lf 8559955859918876213260) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204363) (lf 3375389) (lf 891813890684928012) (lf 1204363)) (node (lf 15637749927) (lf 954870335466537012) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 8265096195010743402526) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 1098963530357309448) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 3375437) (lf 6124994653782087483412) (lf 1138699)) (node (lf 131403384938639) (lf 963882483530252364) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939107644646129676) (lf 7527082324569524437036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792478765) (lf 1044920335768289302) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3556941843) (lf 86865915133968) (lf 9076861023945032040484) (lf 3556941843)) (node (lf 135802102669491) (lf 810742494416699408) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726246480931749908) (lf 7896125293534955274286) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9224480056519836713138) (lf 1130534361507938372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14966579343) (lf 954870333990141982) (lf 1153049061109858372) (lf 14966579343)) (node (lf 1564735) (lf 6420223629252828135454) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 9371900858127027437632) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345131196) (lf 7305649318299359805448) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 9076689873965052117004) (lf 4630814725)) (node (lf 7181017131) (lf 963870381587324982) (lf 7181017131) (lf 7181017131)) (node (lf 57729796874311) (lf 7822203205952626606120) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 1044920335097200652) (lf 15906676901) (lf 15906676901))) (node (node (lf 5167489029) (lf 3391835) (lf 7674584207470803320854) (lf 5167489029)) (node (lf 7717969971) (lf 1008922877850550356) (lf 7717969971) (lf 7717969971)) (node (lf 8707854109071898132620) (lf 9371810775139363586092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 1130531060825522212) (lf 15906480301) (lf 15906480301))) (node (node (lf 10256777031044682629126) (lf 105557613084688) (lf 9076734924254977064998) (lf 10256777031044682629126)) (node (lf 101717107974313) (lf 963865983540641808) (lf 101717107974313) (lf 101717107974313)) (node (lf 6376054807) (lf 8265006135112823734324) (lf 6376054807) (lf 6376054807)) (node (lf 139104664461493) (lf 1130538759688732742) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1351717) (lf 900812295390167080) (lf 9003074071839315427408) (lf 1351717)) (node (lf 12819292319) (lf 7527046288075924013086) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 9371909869724328706120) (lf 16980353237) (lf 16980353237)) (node (lf 17249067261) (lf 140749837500424) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1543626759) (lf 3506479) (lf 7231799294908138962958) (lf 1543626759)) (node (lf 11068532865973856059428) (lf 954868685058244672) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147973) (lf 7896071247040891846696) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 882790748645785614) (lf 16577798375) (lf 16577798375))) (node (node (lf 2080497675) (lf 3178857) (lf 7674737329858134196246) (lf 2080497675)) (node (lf 11363716799950764670996) (lf 1135030264486920288) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 5436448841) (lf 9298122878036193493036) (lf 5436448841) (lf 5436448841)) (node (lf 17114718439) (lf 1062940781927301158) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782210711) (lf 117653516083216) (lf 1044943977549987910) (lf 118209782210711)) (node (lf 1548467) (lf 963870381587218448) (lf 1548467) (lf 1548467)) (node (lf 1108007568553853078) (lf 9371909858729212428340) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69826975031351) (lf 1130537662458789992) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1368103) (lf 918828892922937388) (lf 1153056760912593012) (lf 1368103)) (node (lf 17248559289) (lf 7379508364282998194206) (lf 17248559289) (lf 17248559289)) (node (lf 15101321375) (lf 9298167936022699835476) (lf 15101321375) (lf 15101321375)) (node (lf 3285391) (lf 1153049057083326472) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3440961) (lf 882806691564388366) (lf 1122313)) (node (lf 25841409253391) (lf 918844280247222307) (lf 25841409253391) (lf 25841409253391)) (node (lf 630859) (lf 9298113868637915480104) (lf 630859) (lf 630859)) (node (lf 15638241481) (lf 101165472841748) (lf 15638241481) (lf 15638241481))) (node (node (lf 10035389073414974177288) (lf 3219847) (lf 1062950678135930916) (lf 10035389073414974177288)) (node (lf 9002857885867424759956) (lf 963857187447488528) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102158438002440724053245970) (lf 7896026214343152943150) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1941737) (lf 138004548485228) (lf 1941737) (lf 1941737))) (node (node (lf 1269899) (lf 783713201077731358) (lf 1099009163311087726) (lf 1269899)) (node (lf 4362575925) (lf 954875276826345488) (lf 4362575925) (lf 4362575925)) (node (lf 1007711) (lf 9298167919530025418806) (lf 1007711) (lf 1007711)) (node (lf 974953) (lf 140754334679156) (lf 974953) (lf 974953))) (node (node (lf 8486322021408760414342) (lf 864786796906020910) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 7896071241543333707806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 738675560167014408) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 6125057699778824273932) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 548871) (lf 3457297) (lf 8781388846397831544844) (lf 548871)) (node (lf 57727112241161) (lf 954858784151855150) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 7822320294045380313118) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 138001058430984) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 1107986672933322766) (lf 79791760605864921497911300)) (node (lf 11142328850567594852390) (lf 963880284506996808) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1053954476615417994) (lf 6715398563727063498796) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 1130531059751780372) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 3473789) (lf 7674737337554715590692) (lf 1543675923)) (node (lf 30239992635415) (lf 810740295393411088) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 7822284274044454305838) (lf 14430134419) (lf 14430134419)) (node (lf 1908945) (lf 138005219573878) (lf 1908945) (lf 1908945))) (node (node (lf 156136825651212) (lf 864780749256523806) (lf 7674737355146901635140) (lf 156136825651212)) (node (lf 499765) (lf 963886874261880848) (lf 499765) (lf 499765)) (node (lf 2056413) (lf 8265042170506912530496) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 7305541231908302716936) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 1098979473544347660) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 1008913530995081268) (lf 15637749925) (lf 15637749925)) (node (lf 118210990497927) (lf 9371909846634584522782) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 140754333794312) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3408207) (lf 891813891221798932) (lf 13624270987)) (node (lf 12953444521) (lf 1135019264605519939) (lf 12953444521) (lf 12953444521)) (node (lf 121510062301381) (lf 9371756731943835041836) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484331) (lf 140754333909014) (lf 16980484331) (lf 16980484331))) (node (node (lf 12147925139) (lf 94562496643088) (lf 1044936279760633894) (lf 12147925139)) (node (lf 135802102669463) (lf 954857684640038928) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 8265105211006091182126) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329415221) (lf 140750642962500) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1843393) (lf 1134996726899245086) (lf 8707800060372300988486) (lf 1843393)) (node (lf 4228309039) (lf 7527028273677414498334) (lf 4228309039) (lf 4228309039)) (node (lf 794717) (lf 9371954901322555981888) (lf 794717) (lf 794717)) (node (lf 69826975227967) (lf 828753600028393480) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 8781695091172493295628) (lf 11074117765)) (node (lf 15772000427) (lf 1135007172595253302) (lf 15772000427) (lf 15772000427)) (node (lf 5436416069) (lf 7822230227550390878248) (lf 5436416069) (lf 5436416069)) (node (lf 1892455) (lf 1130537656284774412) (lf 1892455) (lf 1892455))) (node (node (lf 94567463469188) (lf 3375457) (lf 8560036930209727168534) (lf 94567463469188)) (node (lf 12282388627) (lf 1144030862041055299) (lf 12282388627) (lf 12282388627)) (node (lf 7449747471) (lf 9371846803936382615596) (lf 7449747471) (lf 7449747471)) (node (lf 1957999) (lf 1107975678689460260) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 109964249595920) (lf 9076861025044543668262) (lf 10671546503)) (node (lf 12416622761) (lf 900818886352863248) (lf 12416622761) (lf 12416622761)) (node (lf 65426780905495) (lf 7896107282434980642868) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513849524) (lf 1062963871671484496) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 99517413531813) (lf 1008898686447255592) (lf 1153056758496673872) (lf 99517413531813)) (node (lf 9371810785588483047582) (lf 9371720695450234617886) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 794719) (lf 9298113888429124780108) (lf 794719) (lf 794719)) (node (lf 141304358772929) (lf 7674737322161552801800) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9597689991) (lf 3506485) (lf 6125057700878335901710) (lf 9597689991)) (node (lf 11611234445) (lf 963877535526600768) (lf 11611234445) (lf 11611234445)) (node (lf 128107132035269) (lf 7822320299542938452008) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 1044920335231418382) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206178758790) (lf 3244397) (lf 9076861016248450646038) (lf 783713206178758790)) (node (lf 134702322573461) (lf 1144052852273938499) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223377) (lf 7084360467899201519662) (lf 6510223377) (lf 6510223377)) (node (lf 16040960233) (lf 1130538757541249062) (lf 16040960233) (lf 16040960233))) (node (node (lf 12416376981) (lf 123158389325840) (lf 1062963873617641552) (lf 12416376981)) (node (lf 1564843) (lf 954868679756480528) (lf 1564843) (lf 1564843)) (node (lf 794711) (lf 7822284278442500816950) (lf 794711) (lf 794711)) (node (lf 140204310323383) (lf 1130534364192292972) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88859811084653856798556166) (lf 963864889196724268) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581699) (lf 9297969747952281223198) (lf 581699) (lf 581699)) (node (lf 6510338129) (lf 9372081014206750490710) (lf 6510338129) (lf 6510338129)) (node (lf 3416479) (lf 6051171644292049518604) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 828753600296828940) (lf 1204357)) (node (lf 1333122667058085896) (lf 1135002774548742190) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 117111747289221) (lf 9371846796239801221150) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 936833943771676680) (lf 1925315) (lf 1925315))) (node (node (lf 11342520455) (lf 3293509) (lf 8560181040999756775438) (lf 11342520455)) (node (lf 11745452175) (lf 1135017070347386952) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162629) (lf 7822203208151649861676) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 140747421474836) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 3383707) (lf 9002947946860493013028) (lf 10134659219)) (node (lf 65424633159703) (lf 918826688060915728) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704933397) (lf 9371810776238875213870) (lf 5704933397) (lf 5704933397)) (node (lf 7852679219) (lf 1130512371275055172) (lf 7852679219) (lf 7852679219))) (node (node (lf 1288063580368977934) (lf 900827138461597726) (lf 1153030369411907652) (lf 1288063580368977934)) (node (lf 1024061) (lf 1008923970718318608) (lf 1024061) (lf 1024061)) (node (lf 2056415) (lf 7896125303430559924288) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 1152998479547695112) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483101701) (lf 3473695) (lf 7674728317161321299980) (lf 2483101701)) (node (lf 12416524425) (lf 1144013272338382900) (lf 12416524425) (lf 12416524425)) (node (lf 8486466154191170060422) (lf 7084324435803647606824) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 138001058463756) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140957195) (lf 3162451) (lf 1071957876316946452) (lf 1140957195)) (node (lf 1417385) (lf 1144026468625399884) (lf 1417385) (lf 1417385)) (node (lf 130306960629957) (lf 9297978762848117375020) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 101166076616740) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295408773) (lf 107214061027344) (lf 1107986674543935526) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 1144008871808172048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990909030104334484) (lf 9371954891426951331886) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7852433461) (lf 1130517868967493702) (lf 7852433461) (lf 7852433461))) (node (node (lf 319523) (lf 1144001175226966046) (lf 9076861042636729712710) (lf 319523)) (node (lf 8523341871) (lf 9297915704756752678942) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 9298077857433082495048) (lf 8389369933) (lf 8389369933)) (node (lf 115457101795695841518534718) (lf 9002758780282980319240) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221798021) (lf 3375405) (lf 9003074034455920082956) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 1144021519950659638) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4899512329) (lf 7379517376979811090472) (lf 4899512329) (lf 4899512329)) (node (lf 7986864231) (lf 140754333827084) (lf 7986864231) (lf 7986864231))) (node (node (lf 918828891447050372) (lf 3514795) (lf 882806692101259286) (lf 918828891447050372)) (node (lf 1482805) (lf 1135024762163740739) (lf 1482805) (lf 1482805)) (node (lf 7449665551) (lf 9298077842039919706156) (lf 7449665551) (lf 7449665551)) (node (lf 8523735143) (lf 138001058676774) (lf 8523735143) (lf 8523735143))) (node (node (lf 14429642887) (lf 112163272884240) (lf 1044942878038360132) (lf 14429642887)) (node (lf 1007677) (lf 1008905279020367888) (lf 1007677) (lf 1007677)) (node (lf 135804653068487) (lf 7822338320538517733428) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 1130538760359821392) (lf 2023543) (lf 2023543))) (node (node (lf 125906229502117) (lf 783720904101576748) (lf 9003083092232709718120) (lf 125906229502117)) (node (lf 175926223028284) (lf 7527055295275178770462) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523604055) (lf 9371909871923351961676) (lf 8523604055) (lf 8523604055)) (node (lf 17248821441) (lf 8707800026287440527368) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 828753600431046670) (lf 10134610055)) (node (lf 15906218149) (lf 1008913531800387648) (lf 15906218149) (lf 15906218149)) (node (lf 1044949476249747652) (lf 9371846801737359360040) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870068535266164902) (lf 1071941932995690510) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95668115988614) (lf 3162479) (lf 8707610890496253411364) (lf 95668115988614)) (node (lf 134702591025317) (lf 783713199668314128) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 7896017207143898185774) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040927441) (lf 108864000450630) (lf 16040927441) (lf 16040927441))) (node (node (lf 1220745) (lf 139648916504592) (lf 1062977067757174888) (lf 1220745)) (node (lf 1466523) (lf 1144019866924613648) (lf 1466523) (lf 1466523)) (node (lf 696393) (lf 7896107283534492270646) (lf 696393) (lf 696393)) (node (lf 1144050111280365750) (lf 1130538762238869612) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 127005338443943) (lf 1135001675037114412) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630403) (lf 7527091324072197799966) (lf 1630403) (lf 1630403)) (node (lf 15101305041) (lf 1130480481410842632) (lf 15101305041) (lf 15101305041)) (node (lf 3547567) (lf 8781289767206029213708) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3211543) (lf 8781397853597086302220) (lf 1204359)) (node (lf 92919941079177) (lf 864790095440904244) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 9298077834343338311710) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1597603) (lf 1062934733338279944) (lf 1597603) (lf 1597603))) (node (node (lf 110512261111941) (lf 3260743) (lf 1153049057485979662) (lf 110512261111941)) (node (lf 12819226767) (lf 954875276826345539) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114947140) (lf 9371729710346070769708) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 1130494776001740822) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161436819) (lf 3539327) (lf 8781695104366632828964) (lf 14161436819)) (node (lf 11437512780695877238806) (lf 1134999473395925008) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5704818709) (lf 9298059828740921819182) (lf 5704818709) (lf 5704818709)) (node (lf 16577880275) (lf 1130531062973005892) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551960982613777367054) (lf 918841536971112478) (lf 9076734940747651481668) (lf 10551960982613777367054)) (node (lf 16980091061) (lf 1144037459110920208) (lf 16980091061) (lf 16980091061)) (node (lf 1728667) (lf 7896161332227578953792) (lf 1728667) (lf 1728667)) (node (lf 114852565098911132447113276) (lf 8559928836122088685576) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 1153029266142167052) (lf 4630618117)) (node (lf 8560118005452542083208) (lf 900819991971561526) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259987013) (lf 6641611585233067819048) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 1130512367516958732) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167521805) (lf 3277145) (lf 1153035863748902932) (lf 5167521805)) (node (lf 1466419) (lf 1008922871206674467) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 7896071249239915102252) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 1130512369127571492) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237015) (lf 100066497314832) (lf 1153030367398641702) (lf 1237015)) (node (lf 9076653869361651826838) (lf 900815587817930768) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653250196) (lf 7527136372163099492404) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664576181) (lf 1130533262130511942) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1368227) (lf 878297596123529256) (lf 8781695128555888640080) (lf 1368227)) (node (lf 12953575583) (lf 6715389548831227346974) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 9298113886230101524552) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099733975230) (lf 1044936277747367944) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1543577607) (lf 3359023) (lf 828743704826249230) (lf 1543577607)) (node (lf 59926403964941) (lf 918839882200670272) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874249) (lf 7379562412976084877352) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 1130494775464869902) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603766799) (lf 3228003) (lf 1098979474215436310) (lf 25840603766799)) (node (lf 11363464594523139899412) (lf 1144031966183538774) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12322920488879407022094) (lf 9298113870836938735660) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 13503584176538450182190) (lf 1130517866820010022) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 118209782145171) (lf 116561319460880) (lf 1107993272821661764) (lf 118209782145171)) (node (lf 417835) (lf 900819985864507408) (lf 417835) (lf 417835)) (node (lf 999917328870719638) (lf 8265096207105371308084) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986798647) (lf 1071984265065775208) (lf 7986798647) (lf 7986798647))) (node (node (lf 8412490009117514285188) (lf 864785697394393132) (lf 9076870070726705397868) (lf 8412490009117514285188)) (node (lf 1581247) (lf 9297942726354516951070) (lf 1581247) (lf 1581247)) (node (lf 8523603999) (lf 8265105231896812109908) (lf 8523603999) (lf 8523603999)) (node (lf 3195139) (lf 8707908112678497615880) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 8560036925811680657422) (lf 13355901063)) (node (lf 130303739076749) (lf 1144019869408149568) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747592) (lf 9298077839840896450600) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282128667113555558440) (lf 140754333843470) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44531361898505) (lf 3424633) (lf 891813892295540772) (lf 44531361898505)) (node (lf 134702322458773) (lf 900806791724777488) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159329734856) (lf 7084369475098456277038) (lf 123159329734856) (lf 123159329734856)) (node (lf 1958097) (lf 127555698122856) (lf 1958097) (lf 1958097))) (node (node (lf 101165137297544) (lf 774706001822973982) (lf 140753059119208) (lf 101165137297544)) (node (lf 2056347) (lf 1008916274136809488) (lf 2056347) (lf 2056347)) (node (lf 761931) (lf 9371864823832450269238) (lf 761931) (lf 761931)) (node (lf 9372058511608756486326) (lf 1130538762373087342) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6715398561535624495238) (lf 1144021519279570988) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734412161093) (lf 7379562407478526738462) (lf 46734412161093) (lf 46734412161093)) (node (lf 843811) (lf 1130484879457419272) (lf 843811) (lf 843811)) (node (lf 3260681) (lf 9002677717688710758412) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335435) (lf 3391773) (lf 936849886958714892) (lf 1335435)) (node (lf 101716168335497) (lf 963869287243235380) (lf 101716168335497) (lf 101716168335497)) (node (lf 5839069255) (lf 9298113863140357341214) (lf 5839069255) (lf 5839069255)) (node (lf 7852597349) (lf 1130537656016338952) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3391821) (lf 828752501322055700) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 1008918477656555596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082885) (lf 7822230229749414133804) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792429613) (lf 1130531059885998102) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3556941829) (lf 107212987154448) (lf 9003083054849314373668) (lf 3556941829)) (node (lf 105015777091751) (lf 819749693805658128) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470319301) (lf 8265060175009817395246) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 1098986071620747332) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140077751713934) (lf 963857187447529502) (lf 9076861041537218084932) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 6641584558137745408030) (lf 4362592311) (lf 4362592311)) (node (lf 1810525) (lf 8265105220901695832128) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 7674584199774221926408) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9463472261) (lf 3326245) (lf 1153030365653811212) (lf 9463472261)) (node (lf 7181033515) (lf 963877534855512118) (lf 7181033515) (lf 7181033515)) (node (lf 44535120453641) (lf 8264925063722461151272) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 1130531059214909452) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167751181) (lf 3473755) (lf 828753600967917590) (lf 5167751181)) (node (lf 92487031301390908245950482) (lf 1135023665269669972) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854107422429315212) (lf 7527172396562072010796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 1062939682415673380) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10256777044238822162438) (lf 107215269134352) (lf 1153035864956862502) (lf 10256777044238822162438)) (node (lf 12416639157) (lf 1008901980485435408) (lf 12416639157) (lf 12416639157)) (node (lf 7986667591) (lf 9298023803242437673012) (lf 7986667591) (lf 7986667591)) (node (lf 139104664330421) (lf 140750777180230) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 29140078370853) (lf 900827139132686376) (lf 9076861048134287851600) (lf 29140078370853)) (node (lf 17114325175) (lf 7822194193255813709854) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 9298167929425630068808) (lf 16980353229) (lf 16980353229)) (node (lf 141304359002337) (lf 7305793433487435923464) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2617368583) (lf 3522863) (lf 7305586271203111387150) (lf 2617368583)) (node (lf 11068532857727317475340) (lf 954868679756505152) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 110514274869385) (lf 8265006128515753967656) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 1130511268139532302) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603750407) (lf 3211625) (lf 1153030366324899862) (lf 25840603750407)) (node (lf 101716973740197) (lf 1144037461594194016) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 9371909854331165917228) (lf 6510223437) (lf 6510223437)) (node (lf 16040911023) (lf 1130533259983028262) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145159) (lf 117660831105040) (lf 1071965575314260038) (lf 118209782145159)) (node (lf 1548459) (lf 1008906378532012048) (lf 1548459) (lf 1548459)) (node (lf 9076798001593970114710) (lf 9298167918430513791028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421719) (lf 1108013062084804712) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 30239724216359) (lf 918828887084392492) (lf 30239724216359) (lf 30239724216359)) (node (lf 17248559289) (lf 7527082316872943042590) (lf 17248559289) (lf 17248559289)) (node (lf 17114587351) (lf 9371954912317672259668) (lf 17114587351) (lf 17114587351)) (node (lf 3293443) (lf 9003074032256896827400) (lf 3293443) (lf 3293443)))) (node (node (node (lf 22541129293831) (lf 3473729) (lf 891813890819145742) (lf 22541129293831)) (node (lf 61026049810471) (lf 918844286085726280) (lf 61026049810471) (lf 61026049810471)) (node (lf 876619) (lf 8265105207707556298792) (lf 876619) (lf 876619)) (node (lf 15638241449) (lf 138001058529300) (lf 15638241449) (lf 15638241449))) (node (node (lf 1225023080250851340) (lf 3375485) (lf 1098979475154960420) (lf 1225023080250851340)) (node (lf 9002839869819446395028) (lf 1008893184392282128) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 8264961095818015064110) (lf 14430150867) (lf 14430150867)) (node (lf 2105581) (lf 130854233006190) (lf 2105581) (lf 2105581))) (node (node (lf 4093812749) (lf 878297595452440606) (lf 140753461772398) (lf 4093812749)) (node (lf 4362575917) (lf 963882476215304208) (lf 4362575917) (lf 4362575917)) (node (lf 12765696389844770111562) (lf 9371954895824997842998) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 958569) (lf 140754334695542) (lf 958569) (lf 958569))) (node (node (lf 8486322024707295297670) (lf 878307492130979886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 8265006123018195828766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 1130493675550572552) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 828752500785184780) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p39067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45472b8605090e1672948c05300b20c14945855300aa4a36841877d210d4a2e92e829301d2499c00e81610a963ba42ce526b87ea0c1402c807d00a613dc38482a920ba44c245bc8f1116d499e05380e891530fd418280f900ae016402d805500fa014c454926720c206640a5926b211a4a261f7842aa0c3418414990c4a4d706640a581ef20e9499e03f808109e2492615482a5016a30c2906c3f500b2015403e80530332052c0b5906f03df41740f7821d11ea11d2454c0b511512e961f7842c915322a418280f9015a2e949065229843a41725d2c5b707ea01fc040805900b6015403e8053174a12e41f8848301d2423483a81b70cda07f4216821d08f12e9627792290542315c5d28381244548a665883812451483645481a8a0bb06dc82e508b87de4922454c1a100fe03e423f80b500aa015c0d388a8a0bb07f4330866d08e920a6946882891530a8c45482a7186a063c2d385cb0fcd22ae26987ed8fd620ba3f3d26b1051143690688aa88ff03e403f808100ae016402d805500a611fc3f383a9074e0e7c1d5839d060a1fb45d18bcb016a1432412c29320b91fb605680b52116343c68189fd13fe32242f180b71a0a1fb4202882524ce436e3c581ff0cce19ac3dd482582f206640a08027048a4a223f6c82521821fb486d52498cda10b2845c0ad2516178c05b81a32492422a947c66b03f949261f685e302f2492412182a118ae317c4dd8c59080a4a3c5cd8199028211ec0558026a4930fb40bc8cb113ae32e46598405251e2e6c0cc814108f6009c12480aaa11749240cc908b07de2092947c179033e0a4c933d0c508b6430a924c179033e0a4c86048258332052c845882520e122960db81fe8fcf02d41d483a703421f9c5d982ad17391f9e05a81a1249111fe1d483a7073e01fc933847f016a068c5d18bcb0a1b0a845dc447fa4ce11fc1fa83a7073e0d541a580f900b601549478d0b0b8e14342698d07114a229c05b85a70fe21f9c682881d117a16ec948528f816a499c23f839f01f201fc02d8055251d4a460c2857f023613e4297528f9736317c1508cb8a51b243c463528b997a0a846315289890602aa938c129025e009a933c1a700aa016c03f80f908fe499a286c3550b8e168426988a70fce22f4286857ea4cf02d41d483a7034249245cd8bd4a4930ea445452478b7614ba5cdc5c70b4e134c93588a491eb0fbc21848a985460a9c5cd486987de20963368430900306dc3f6c66d03fd1f563de87c51b4915ee47a880089171ae4932447f88fe122c2bd857706aa0d2c07c808100b601543ea924924e21e541d383ab06a20d2c02b805900b60154003800111fe24243f887ed10d62294412831709ae06143ab85170dae0fec92388ee8fab1f54245847b07ea0e7c1d5834b01f20204056805b00aa22a4434924924ce49fe3e187bd1ba1499e9339281097649942788dbea4fb243c4524869a4fa21a2454c08109161f542bd847b07ea0e7c1d580f9015a015c02c805b00aa22a493f5287911a4a16478881091cf23d447352838e261d0a940c6b90d7a338293fd27d1ba6069c6ca527da4fe37a493e9264a4ff16dc27984b8a4fb1ae46f452678be616dc25c48699ba637543e68d948fdf1fbc43448a9875222a42c085db0bc630549338c0aa4f716e493cc39724ef1e243d0527591fa2222939c66d03f91f5602a805b01f21f52938c0070002189c35283fd24df239c47a888aa4db48dc46447d58002122c04080070ada0fec44387d511de49bc2bd857706a2015c02c926ca4df11fc2bd8577074e0eac3ab85e90dae232c26b87eb8fd622aa428c90310a149b618b886b24d71fc446385e8a4d32404464526789e212e2454c78b073a0d443db87b90e9e1b1c18b84d710de23e445452658b7e12fa931c88911fa22d2930c86511f2208240fc7e7103e06123dac78b0f69497e44488fd11bd49760bc817d01d1492605a91e901fe15d42bb880b2492134a8fac7290e421a942fc91f511c9496e39683890f25496643288f91209495e2fd876ea4ab47ac48452538266103c29b5251921a23fa91fc387247d493e19c924d86da0a7a925c1b903760de2924c7ef1159491e47d8886a48b120c2ce52438f120e6436187a2a4331e1490c524180ce026c00680e8a47f1e142d9872d0f2548f61cf921aa4771fac40380fea47321ec91bc903103d48d690e83cca467220407f88098fda2022425c7d510960902918c38306fe3312431c90310c548be1f883f30b3948b606281cd04f148a65918bbb2452488a915c11b0e3e14c2914c0d91775489e1609220a44b0364911c5d524054886121839506f1487e2d98184a43b240443d4cf987420e7c67c521b85720c5290cc5b30f25485e31f8418a42b20d4420c8fb108103b6076801501dd484e43c83cca4230f34441c7ef1105217e3f7885e91a71f5446985f8a41f48243d6520d91e6244a905c2892413244c42dc8f310b5215e4878856a40f13fc298490192062402902c06701d1480e1d1920187a247fe0ca91fd90f247ee4878828a3f306548fbc9151063233c418490d921e24328fac8fb11a547ce1e891f1921a243c43c51ef874247b61c083d1016a22040c391eb8fda20928f4c0b5030e479e07f91e5903e240c40243d58b8e17a21e9c3d506960f4a8f1c5a7070206128f0c5cb0746064a8efc481096d) (ReplayFast.packedGroup 6 0x45920e0c2890f0e483a01ac1ad006a09640e052b38efe45aa958c713254d4abe05080e6a55b028406547758f161e243e847718ee2181c3ba41ff8cd607fa955c0eb048a028413c52a987da16d42db841a90df23e443752a78cc61ec43b752a58ede1db41968556a5470c9c2ab52a18142032294fc17d01914a76280871ca537028407452998372091401352978032186294ac02b006a3e8a8c0c77f23014a4e1f3806508454a461608378a51b06dc3338618a51721043f9526b86c21672924d24916a21cac5a552498e5a1cbc5c54837810e20dc47e87f4a453210446e513d912623ec3f9513788ae10f470651358c321e3438b859ca1bf0d6443c890f10e543761d083cc91ef0e041e747e98fd223da869c3e507f9433647d8892a19706b40e047158f1a1c52224c3e50c4211241fe47158e2a1672864c73f0f3d431e23e85a3093143160a585e1033d03462f183c50f710336066800d01a1430e2dd8401097143063c585df0ed21eda85dc3ad01c20652253c3a1094d427639d87350c3141fe1c686a10f2941ce2f4907187a21f1e46688cf11011e863c583b90bb61f1c3db8663072616e43d0868d20b5418e2ed878b0f8e41861dc87b8a0bf14640c2505d8b7e1e8282dc7890f3e1e8438986390c3108a60da80410c820bbc11481d8a0b3013420a47d980121f643eb443180ee10c2737c5e90f5a395648688c688630fbc2a9866908612e861e1842a911f18d42094825836e0c8c11081fc8f77188c0e04005836e086419181fc8007000c02b800500b603e486e870921bd1ed61df87b4800b000c07c805700b201540298005218a41840db866d03f60864869400580b2001400180570e124332002c66d036e000c02b8053000a07ec10c870921b103be1998559058213fc09a40058006015c02a805305260014383906320b60c943be9064800b19b40db81fd0432416a001c0f900b2016c02a8053000603bc8468005226903be001805900b601540779073033244dc1f085518be606a2292c51f0a4a167223fc5e5035103be00180ef08fd08760db8661043a07ea14bc21304d60ad2077c053000b066414980ee8007001407c805902d6000c892407f8b7612f2001c16b000a016402a906f02d600141f7800301f201fc02b805900aa01f4029819920ba03a4933883f24ba0a5c006801d003e1eec2a884310cd2449c3be912e8aa305442a88ba10b3e17bc2ea8c550fcf1f9c0c847bb907e0fbc11b82a705421eec2a88431104a05822a8c5510aa6152c2ce8edb0efa3b9a412c5fb0cd2076c16083308f7717bc0d444a787060f42002c0050cda129a002c0050cda06dc07c805500a620040fe829304324202253c3ef00a6054421840058cda0fbc0298005086105fe28b87d911120ffa002c553000a19b4029883f00aa05440db805302fe07f2215c78b0f7505fe10c928c800b0a4c82e4003860a03e402b805900b601540298003085605fc82f90c3052600120bfc30500ae016402a805302fe4314830880082ff0c1402b805900a605fc860845b174a19a4865805900ae014c41f877d218d05fe02b805500a619b4400817f104910ae21584a7111d23be1f681b5009e009a447c05900b605ac8914811855606a2179c4ff0b390b9617282f306f1129e215830500b6015402981b7094e07dc82e821920fd129e215829308ff016c02a816b20fd10ae001830501f2016402a805308fe2004215905d20e910ae182880120ba41c472b8e5508b60fbc5d2842b0bf618142a8854b094e167424f8487001a105a253c5ef094e13da23fc47f000603e402c816b1022449241ec63b095e106a408c16b00b20154837816b07de0c14029819901d2499c92e800d003a05842a8854b2242116c5d285fb082e129c767859c88ff03e402a816b08fe0a4c84047f191fa203a3f0c8fb11dd11fe3368003052605ac02a847e8fbb39c4737859c88ff014c5d2845b20f905fe22d8ba4822b190c0278416810323144474003822a0c1407c805700b2016c02980030102437440090c4810303e402d816b22b603e402c805310024492001c115060a015c02c805b00a6432400190c3000b06dc0fb821921a1000e18281152192015c02c805500a6200482c80ed0342000c0b890be8007014c182880100ae016441f90c70c4211fc03f808100fa001c0028003000205dc84e851707fe223444787dd0fc2204441e8125057202d405b817f062207043be886b2176432c3f882230cd221e45d283cb09e23162864c16b2192417489e520d91fa20da89ec05b00aa41fa864c0531002016402a906f20bb066407648a98e261dca41fc4611027197c5d247e58fca20fa148c7e5102502ae0be80aa83df0a441468378822b0c14454905d022a068c27b920d03dd417607c805700b2016c02a906102d64174864908d052644d2864c05307de10ac5d285530cda197c89e877d227141761fa80f900b201f402984792452449208ac8a9060a01fc040805700b2016c02a8053022a41740f78ba50e020aa433690c9092a31920f7c709055207ba82ed05f0526430a0f7c3f500ae016403e805320ba433208ac8a900fe02040b5926b0be617bc2f5924907ea0c1402c805b00aa01f4029811508ea07bc914907283df016402d8293226d04561fa830500b2015403e805307de1184945929102c207bc218801d02f6)) (q (ReplayFast.packedGroup 6 0x1e243cf479d8f121e723cdc7890f3510be1f7842e859b06ec166450987e614220e9c1b503a5067e0bc819e8f471e243d15111871e486220bc3ed082d104e1f6841282cf01d40b3510f8cd24c9a412c07510490876038821ca1830efc86040d18f160342400c079100104561f68114a21b16fc921510b8956105a884c0270c1207ea883cb090eaa2c62882c4ff0aa943e60a08026a1db086c04d50bd80d606dc10d829303f5428622f8ba4a0d3113497150038cd22e927cfc06d174923c601d92e291c719945d248938776489a10fc06b043e0bc2423c877108d222624184bc90330034075432da45219da06ed0f902ea03720b3c1b7065a4a3a06ecf9f02ce080487c80dd00b64cb4883480f88f22e9206ec16704023e7c88490f9040e43b493990f902d603720fec1b7064a19ac0fc40dda17a037497c417f836e07f40fd831b03dd03768848f9f220e059c10390ed036e43e4100880f00e241a406e9111064a19ac0fc829525d103768848f9f02ce081c876807120d2002c22283e725ba151c44a80dd11fa03cc444817f2005203e7cf81072212441c22283e702ce081c87681b721f20804178911125ba151c44b88f1103204fc18281fd03ee199c97842f1836e4c020b3cf9f221211647cf88e321da01647cf816721f2224c47190ed0a7244243be877f2222443c8898553217a203c85082f1220a188401892f691c7224c87c82192665203e3899109005a4cc499a81070fea1fec18288fd10ee4a9c444880f11c6443432492e3220a4bcc885861d0ced4bce31f92f30f32142c95d82cf02494b8e1f2862125c5224e87c81670a723e7c884910707ce192c02d8423112623ec3f9877f221e4cc485091090efa44441789105267b00c404448a9831606a23fcc2192655149e91c83ca82cf43e47cf91090efa1dfc888910f2226149c876864d00b21fe485e816721424cc43fd887711c619dc30e86ff22151fe6884877d22221dfc887852721da01643fc93310112428401882f122091fe6884852721da19343fd87f910ee231444d884525aa0c144548669220e4cbe1f3932e8a4f19ac19288a88227044c2ce45218a4e148299dc1af0506079a99cc51b07ff0f941ff41e9835e07a2975c39706f10ff6079808683ff01d40db832d03fd05fe7cf9109002a4bac1fe817ea66f18e4979533580ae4cc43fb9316a65706dc9955333a21249ce0db9273064a1df48885331805a0222997c54108454cb602c932d036e43b2996c05900ae43b485e932b864649ca178c7130c7e0bc2980c66b26014ca603c8868a61f153c987532787de01dc2a9842ea64b16ec2984e6f8b9239ba439c01d01e12056487887306b11fde40c88f10fed1f5e0838517007604922fbc395060103760168107010a1fcc47d88150ff621dc44d87f511fa1f5c1f38423027a17dc06e8008a6470e5c17c442d87de197c232842c8a6f06dc93945338a66160c29b441987da1062990c5930b1a155298fc5ff0ed94c0e2359302a63b00ec28b810707fe04fc443931b91f6205298cc6870d494c5e083813e843b0a4c10e53158c12182c01352efa5de2262989c88911fa1fd4044531180ae0222258c4b109461672987c5490b394c3602280c8a617016c75c530986520cac1bc48d591fa23542fc5307836e07f2982c65f08ba4c0e31a868285e314ac1788748811b0284075408b811600040465301864a07f2979c7130f321d0a884d2f322114bfe91b882aa5fb092c1bc52fb80621572979c70522254bc6149910d099e41a2961c1af0cb207a2412c66110493ae61f386550a7e108a146c04d02ed05fe0bf92f11f3d05fe0bf807d2586080410390f921da01e433880190016006c75c84770efa1dfc888910f22261c4c33583250c7e4a9c0fc92e5082e0a342408696a587116402992c300f243b432692f3214200b497a52c3a5f6441c32583e700a602243fd87f910ee231444d884508464b0c2a090bca587014c03a806f21da41a40d792c2a5f700b497cd0a125e705c487c417fa5e243e48828f9f08a2014c979807921da081c0bf52f7840e193497ac08904e31fec43b88e30ced05fe01883e502e20224850817f0fe9099e138826706f14bce87c816b220e192c97890f9220a3e7c228803100a642f41f281712142150428b842307fe49d444a52f182ea43e2977c8c510894bb62c684b687fb09cc06584890966441401883fca5d7002c00a861d2216188413991050966032a974c4cf221915761f2862b0a2a0ffa2adc55b0b161572845c07921154b9e27f8558a5cb1c4c31f8618a5c7145c1ff521787da485a970c30f25a94b7e1f38423027a4b4c44b52dd8caa151c21152db91c2022419bc8c50ff10cd619a8365066d4b663198682a5af1d0c1628746a5ab06bc326806103d110a61f78428a5a723c440c430380e610b217fc30306ba0bfa968d1f7032549ce03c9272a59f052c2f08558a59b4b3469f838d19314b361c1837d06fe32925cec1b5008e074a3a6c0d901b62e723a3c74d0bfe1d1a965c36306b61efc3dc52c98f0a16bc05c907f0d420984963c90710a723cc42952c58e5a1cbc6cd52c381b6079a960c64303b51486290859ca57f028406352bd8e261d1295dc7130c7e1d12190c321063a0de2821c0b920854ae61dd832ea56f185401352b5a0421dfc8135083a1061dfc842520fa566) (q (ReplayFast.packedGroup 6 0x432c244825125594e2631a846711b14a9602692a491b3012446c538787fe434c2d484fb09364e1645088aea70718d49c2538185da07629bdc07710254d5e31790d2a3d318bc8f4534f82620bf299cc4810d2d4a2e16083328fff12445874461a69e04921fdc65300b203dc14180872516079a18dc4c323ad05fe8eb934b1fc20c6c014817f23964e0c1fd90510092011c022919f223a42e4101862f228e087484c80550e0e46fc07b80850fea49d49b443fb82fe472c014800b001a08049a58fe10ffe451c101911d22f2013c025919f217211843ff91470c6e0fec8d7865326963f8402c84cf010a42643fa87f324ea21042ae91d905de03ac0ea827b054607ac182834888c34d2c7f080f926ad0fee9a58fe10cbe0fec07c80f3237e4264230830287f74d2c7f08059010a1fd493a883f237e12441fd47ff843a42642679389235d05fe014800b001a4d2c7f082070412451c88e804f0096011c8cf90b920a205fc8d784cf21320a4c075417f8c424d2c7f08451041244748bc8207228e08047b78f6b270219b484c817f00aa03cc13582e9010a07543fa864124ea4ce48ec431b8402475c9a58fe11ede3dac9bd905106361ffc88e93832396081c222914722f24e2c8d75383a6963f8422a93568fff4d2c7f084330412080c8e591470ffe46bc03c88128fff4d2c2218fe086374d2c7f0802b04023dbc7b5831b235e4e0c84c805501e602143fa87ff270e472c1038209228e45e488e938b80f219b40bf826b05d2074a9c3d34b1fc203cc04f9387223a080c8a380792713131c41f91bea70f4d2c7f0802b040218dc0eb8251018212249c2919f09224d5a9c2c45d082d4e0e9a58fe1005608049c091cb0e0e46fc10e80f9228e080c02c911d010a45e431b87f503b249d417791d9260a15748cf538180e608049a58fe1040e451c149937f8cda07ea18dc20126963f847b78f6b098646fc26790990e0e472c1038209228e45e488e8071052607dc0fd831b063e17ec0ec81d705d24df61328378a6f74d2c7f0937b223a08248e591db8e0a476a9bdc20126963f848bc937b228e081c8e5826d26d54dee1008f6f1ed609d613a826d03ae2e742fd85fd05be05fc0f7801503f2093c18f8378a6f344f4042427585d209d29bbc64103b14dd616083bb06654dce2c08558a6e317ec5d2536f8262481a9b6c14502314dae31b81d6a6d3145c1ff427584ea074a9b3c5410876108a9b2d30703f6076444981d6a6c7190c0ec5361808611a404d535f8c86075a9aec26d03ad10b6036842ca6b7237c33b53598082074a9abc707237d4d5601d83e5020e417c3eb53538dea476a9a8c06d08ca026a9a7d28510754d3613680c6a69705d48bc53498c9a081c0f344c180b2081c99844bb8976161426043fb80760fea452c29d0cce2292831c29d20c54d1e013815301cd4d161de8332a6870f840d4532f80c64cba9a0c827030d4cfe16082f8a66b19ac0fd533385924862996c24b0c311126247844887f7145c1fd53278b721e6a985c63b08354c0633288f4a5f321d440e52f78b6a14ba979c5b7096d04ae0958118a18f00dc86352f18c560ffa977c35b06714ba60218635082d4b9632e8682a5c7225c9699316a5bf0b1c08c52dd8a5e4b2e2c984b8a593086c035907ea58720cc2bf52c1813e1f62952c52b242d4a760369288920701b4481528f89c6258a939c7730eda0ef492dc5e3033d494e24180aa9d6b3ad475b859ca49f0eec92751e98922434a885d0db0c4200ec46f927507fd436e3108676a1934bbc92150c78922112283fc29520c7199c0fd505fa50a0022487c66d085d240e32f842e91fb169c82f48fb8cd64a920bfc21902fd23e603192de91e70e2c8f448f1871a4b2246dc1b721b523661f6910a91af01c487648cf87da4b92466c3e725b91eee0d687ba918b1e1483f48c38f1243223d0c7a120c5230626f90c68fab1f0c3ea48bf8b76494a3cbc7850f2d07160d681c4838706b40e143f987ca0fe21fdc3e507f507ae0d781ea88470f9c21141e7835e079a0f2c1af03c91ea63c387a88f5f1e1c3d747ab8f0e1eaa45ec78524b51e4e3c287928f2b1e143ca47ad8f0e1eb2442c44d11e120ce4428832904f2214413480b910a202a430c8cf10c121de46788cc857f21dc15f424190ee09023f1c8770fc51fee43b87fa8fbf23143ef4899918a226240dc8c51035228647988a0909323cc424480791e6201a432c8f910c92136481884c86b3240c1ac489f9206227a43ac90f10e921ae487886a8fff23f43ff47db91f61f6a3e9c8fb0fa517e646d85f8917723642fc48b191ae17e22bfc8c30afd22be45f857e90eb22ec2bf4861918215fa426c8bd0afd13f645884fc8fb722bc27e435990ea0d6215fc861057d0906426824080131f6c00447d38fa600223efc7df00111f8e3f18008a4870194961522988864c2a181c3ef0605489e0da92c0a4331e3494e40358c5200d2889c5db259543160bc90c4a0bb1e2482e50bb8baa42ea82cc3ed20b141863c59060907b0fb441e488f87da223a002c075000904660bd81188e3b1e3438e424f8372093a3d9c78b0f651ede3c587b68f731e2c3dc41fb836e07ea0fcc1b703f1121e1f8848683b706d40ed41d9836a07620eac1b503a9075e0da81d683ef06dc0fb441587da105220dc3ed08351a5e3c786968f3f) (ReplayFast.packedGroup 6 0x21f2a26c78f28971a4c2ce415b89e2101423c415582aa056c01351df89e21ae42df84ff080250bc29691df213951262e487870b4e2132a15c4ff0a5d0bde17b942aa88f0fb41f884b6a88b168c9f554438d661a9c30c54418e6e1cf430c41c18476036c0e0543f8c0e17ec3a4543d88f211c432f88f483830ebc36a81c0a877169ca16535387564d4aa1cc4e70b8e50de2d39435a85a50ce93685e89017202c46854318106040aa17c679084a11ba131c5930b1a156212fc263069a097aa16c38b016a061a877d1911f9a10e48d24fa19f42445410390eea85719040ed54298d7212daa13c4fb10e950963e194238dc25082a02c769280950861e187b8a83f24049c9541d8daa0a22a0dc3cd23e21eaa0cbc2b901b2065aa0cc72d0e5e36da3e6c5b90f99482e36a920b0f5d505e42b8284a82b19ac0fc54138b4a22f2a08c23b11e1503e2838118a81b0e4c93b540b8b061562a04c07103ed501e0ef8286a80b054419954038762175c3d654018bbe41829ffc385037e0b729fec63d03ad217e144885f09a94ed608d93b48f9b1f3493b53fb8e2e142212ec815109e097242ec85d05114fe631e81d490bb20c442e53f783be0a129fac35705b14fce42a91eb03114fc642b8288a7df0754320863d0f454d4e2e49352918b16bc46253ed9106228a92cc73324b14fae23e849aa7d31d3c19c41f383e64ae23efc7df11754f9e35b86ab0c314f961d293bb8b9e4eea9f1c71f22214f861d287aaa7bf242c9c953dd87121ccc3c952f58ba20ec43a992f527254efe1cc93bea7b70fd429653d985820bf29ebc58d09794f5631d8418916748d43c947ef85b61fbc45953d38e9e04dc19a53d18bae4e1a9e7c3cd243a1e529e6c5312797164c25e53c9857249661c492590f25065e1d485d102761d640cb8315278f21bc41653bf8b724efa9e2c63f082d4f0e33381f8a783140c08c53bf8f924eb29dec9010f254eee3a987aaa773071c17d53b789fe155a9dac71f05f94ece0ef8312a7631cac3968d44a75f216c43853ad8d7649da9d5c7ed09a94b1e963825ca7530ec48fc87aaa74f19a421453a5a4ee1a6424d53a38daa1eb292cd25905b54e86488939f920222f29cec7ad0a1a13529cdc4ff0a594e663aa872b0ba60eac3d5925122214e5e2d5872b0f254e562e99386a7271cac8885391a4a21e4a9c7c86112294e363ae87aaa70f0eac9a9c7550f554d2e9788498a627048c0c452f5a4a21eaa42fc85f11594bc64508822a5d719a47cf51db8e9e1eaa8ecc64103a9475e243859ca3971a8446280bf120e228424d51bf8096074a8d7c1370e9e0cca8cfc7eb09a545e631b81d4a28f07540e985fb001607ea89ec807105d447602c84430cb2022489e8422a1cf18dc85cc04103ad240e2328902a1331d243a182c125d5229603888a490e701bc4398160a0c7188c01787f50fe6483442087bb03864d241c2823b20c5000e0018088a0c7193402c934903d20ae41d3835910b20a22828c07311c53f8628d92f085cb003405282e503b10a06038906284fb188c017864d00aa1fd43f9920d10821eec0e1934903d20ae41c2827d05023dbe40a884f04c13db6016844f26d112ae32184aa9ed7190c02793648abb012c32082f703b11336321804f0835118643d83ce84eb192c222802f04e3188c138417f805e0222029d35300a5022e30685fd0e91014e8eb817f23b6472c13a808b223a133413a805320a205fc9a58fe111c20cdc001934b1fc205fc029905104ea1182266c6230c9219da1fec02b00aa0ff2045c08b066e238413a91d723b6472c324817f0aba467c321804f0cee187c2664215842a4caa045c27500a641440bf934b1fc23dac001c00301153dae13a934b1fc2014c828802b02fe02222aec7f524ea09d49a58fe100a6414401591db239618849b4855d2172476402582f722f2190411181d8899b45e48ec84c984460bbc0ec44ab809e1062230c02b25b50c6e015864901f209c6138808684eb476c8e5934b08b23f82029d1db23964d2c7f0845900a5041623081c280a74d2c7f0810500aa426402c914700a60446149808c820b476c8e58105223a188c08891d70c9205fc9a592f51fc10416088817f26963f84082909900aa022408282752131041602381b502220c6c8d783ef23b6472c0bf934b1fc202840398027020a4a6c0c584c901121fcc420931b095614e40aa813d21cd13269a58fe100ae0164873914702aa21a2255c07326963f8407588f504f619b42554275a6963f8402a804723b6472c8eb87f3108209d48a3826985064d22088c31b235e4d2c7f08031233e00bc88e8643099246fc00091db2396475c2639099014201cc075827b0222237442093490526451a088d34b1fc200b485c8031233e00bc88e831b235e190c26491bf23ae131c84c80a100e623bc08880eb25360f048ed91cb005219240bf8f6f1ed619dc30f91d90a560bdc3a381db073209a41bc44c988b6236218dd34b1fc2016c8eb91db239619240bf831b005201248cf862125e912ae9a491468637475c18d84aa84eb3dbc7b5821304ea45e2255c4cf21310c6e9a58fe1063600bc88e826d257d0c6e05084c9233e0c6c8df84ab019113269a58fe100b605fc98991db239618849a58fe100b602b48eb864902fe3db404487f3219a108c26484cd09864e1a9c5c62f21a6)))) (q (q (ReplayFast.packedGroup 6 0xe2c0c6878704b90c8e2568e8d06463922256c4ad0efa3a12256c3230efa38f2191c055013e4d5478a877f1e3d09ce2c885970ab200a47598df51bda37e46f88e2107ca1f5c28b8107013e01742a1880d15621f4a042c08507fa1bfc712408587fa23e4700808500f23cc40388e53099e1bac7314085840237ac1fe88f902c239047008ebb005e015c2c8859705e23d7c2ac827306461fcc04284330886243c7984323a19a48a44348f3084e70ff447c8e01119a394c07980f71c7a3d0c13984ad019905860bd85910b2e05e403a816706464cac2aa81609c030ff46f588f9041208042cd85910b12165c3be8ec705e207f403c8071052a3ad472984cf1cc537ae1fe8deb1c0238126f5c3fd040209f43808deb0402002c83f80f11c2d37ae6f58e049c2f3bfc77984c71cb137f670b8e0491f337f447c8e129cd71da419c4e539cce08247294e419d3a08247494e179d9a080c7564e019dee08247564dfd9bfa3b641018eba9bfb081c1048ea89bd73bdc1038ecc91f338041028dfc919b05f40bc829301cd09de31e827703ad0ff60b4816f0dfa0ff23ffc65d26050ff60ba83fd00821ffc77b88379d5a081476647ff84023bdc74c8e7d00164b2477f864900863bac0149069089a221c866931b265e3bbc9bf853710d20a4c18285391cb21fe602e931687fb05d41fe8ef68aa311bc04d43fd82ea08040bd817d07fa3ab41028ecd036e01aca399475004d13262a088f887fb010413ec26f27f909c632084c8820b18b416a8104800b00147a38efb07b615447b84097807e026a002c3fd1cd61fe43ff80051c82012404b845f00da4c545d240979c2e11543ff83ed000a3904024883710e63b7470b827107fa39ac02a80f7012e3afc0178deb010e0fec13e949b1ec921ce0bd817d036e01e401347ff8ffe20de79a83fd098a39aa138c201012e09c475f47ff89b616242cd84b71e320ff473580971d7e0014720822b253e094401f8e1701ee112c02a87ff040209c610182091dba3d4c1388efa8fff18bc01e883721950ff61fe81790ffe0a6407647ff9e6a130c7b243fd800a390426d822b02fa05e403982a501cd08ae2cd858902fa03340638139809212da04bc0051c82011c0be934c800b00147358873012e03c476e4097812e385c0ee80051cd604e4a47822b00e63cd426186f11ec908ae002925d1cd504e61fe80971c2e03e40028e6b09b6166c2c480ad097a05ec0be88cd1ea604e447782270ffe3c6209cc02b00b2021c3f990cd10821fd40d7859b0b1202b425e817900e601bc79a8ea11df60f9c32c9243084608ac09d8139174e02cc3ec48cd812e385c07c802b00b2021c3fa927507fa001473584db0b36162405684bd02f605f433890c71e3223bc08a857b80e611da1fec0971c2e00ac07c80051bd63afc1fe8f5308ae0824311857b1dba016418d9063010d15ee0028e6b01e30a4c07843fd800a39ac1fe821d1db90ff675f83fd1e3221cc1b980ad06c209e404b8e17040615ea439c09708aa385a2bdc0971c2e016401580f9000a39ac26d859b0b1202b425e80870fe62104866947102f2117479a865924864d9c21181e7060a3a8429c827b10e50ff604b8e17005603e40028e6b089647a4448821d0ff63b7402c8203010d025e0028e6b02fa05e4902400589b6166c2c480ad097a05ec0be809f01ea001470b83fd1dba131c2628f651e6a0fbc332806d119a2e9478c8465006e12447a990c7111615ec0608251012e252c01340978082524c04b48cd80da010ca39845f0c06105a1fec0051c2e4b241fe4005800a3bea3fcc4c51e6909c641286610b22165c03c8ec2800b03d41388219005616442cb80051eca1fe4466549d8ab223d2466c4cf1e69001610c805508aa199c14a8005290e07f47508f35119a014a138c271291e1bc41fec4c71ec909c622a80f500aa3b742638f6507fa1fd493a8270a9371bc47a942718056136c2cd8589015a12f477d86f11ea6431c78c949b04e23afaa4dc5890b2e088c0278643099a526626481d9292f0bb4298549588660212138c20308ae19341385493840a3afaa48c5d70329523e76e82071ea54b5610392d4a91b1874103867681e305f40bc807101e1522e38086ff0b2216240bc85f5035152262d9838f0f29521e03c937ea90b16cc3ca4f578b664f3a3fcc0790cda1fe4761c8f505e21562731cec304123d5a714ce291cc603cc07a8e0e9cc737b407b8e389c5337c471480f91cc5520e0bc81a8a903209c4858794a8ff0e041d1947da17651ee8fd92128aa305e42a8505fa0be049288ec541223951e606d8bd2a8ef180c01354658c76010c2349464a8eb0fbc2c885890b2e05bc0b481750a5e39f42ab8e991dd63bbc28b8541156951ce0bd817d07da010c013547196e202fc5914097812e51be58780bf160951b60a8817685ef012c17b546b817e2c6aa34c60d0d8909d602d8274800700ac001546780b6108a9bcc3ed07de11d2466d37911994ade0bd817d0c264adaa32c4a9082d4c560bd817d2629518e59180b7197d3ace759804f008637f2759ce0900823acaa30c3a3079d230e2de83971185517e33680791ed5517617781d4a8b702fc0c3545982620d1c0bb54578d521ad430c545587e60fbc2ab52f189be168c05f818725e25112a29c63b0c7214b2188c39f062251461e7944f90de) (q (ReplayFast.packedGroup 6 0x2fc2a65c3a3073e2fc2a64c04726d5531e7b294bea98b036c67f54b5874252d2a61c383195a3334a60c39f25d152fe1c18cad19aa0e7c91a8e16a44f0e8c91354bd80e611d2a5dc07105e152e60389306a96f4cac61a54a1a4720f4aa4fc38307a621ec91b92971eca3332a4dd4a129361af46c886eb04de1c0437f86fd054a0abc0688c5f17fe342c06b83ad01da13842ea90911c92082406e549ba942527c0d480d10e0a526aa4fc2a51a16036c1578c5f0d8e527c5ff83ad217620bc42d828b03be0cfc6b4549f8dee1bc4152949ea943528437586ff28e552d61cf8cfea96709cc30c802101d552c60b58deaa95f0b141bc54ad87da0fbc23754ab81ae0652a54c4070e821912a53cdf11b8952962ff85fb0ee5528e7988300a943528415782a529461c1433c870701a203b4a4683d3212a21e40ba91fb067e3e64a5281f901f241ec7f8820304da41b241cc8e71071529661f90bb1759528ea5081a929370a941ca878b02f2178c1e280d126fa1c24a4d54a1854a1bc437b94a0a137425c3bf909aa94306a4a4fc3950f1605e42f183c526fa526e0b594938af6067aa47c3792496091c30c548d81b603645ea54759be231d2a39c0d10351517606d8a0ca88b21ec91b8e008af74aaca22857aa8b711f406d84e10b9a1352a22c06725554df61ca82df26f95016024841aa7eb1c5c30c53eb80ce37aa9eec06b03ed3d1e34c8f46a773100425b53b5814a093a9d4c0d90baa06529c6c2df06f14d9e2f183c508554c0e6af936726053dc67b884a6a6cf34f49b3937f92164da644183d2a6cf1a6469e838329094c6e3b08618a607357c69e838326ce33c4253887b12024e5c6ab9237263634f41c1930326cf0a949958ca2a6bf1744935535d89c24faa9abc0b901fd4d5612393389e8f0e0c7a383d2a69b0e7c91a5349a222046c38f8532a6573dc41e9531b9aa213c420084bb262b02b4700530399e24a7c25352f18ba20652974c3cf253f21ec94bd2371be149ae06c9202a4b71b8c99c522781b20652902c6c701a139766d38de90706481472e48f187062314478890b06a64842902c3d310f648dc480905f0b764e4c6ef51e9877a0de279ac2470d2d1b7e13c82390dbd39766f48da71cba3cd48c0c87b07a53cd634c8da707063cd289ec04726b943b606d82889cbb369c1c183d310f648dc48093971bbe44446f8871f1ba613c42008e5ca1cf04ec2e88192a0d3164c25b5063880204c4299505f9be2374a7f0c3d11ee321ec7b6d2371ec93dae6718f658b6650b27afc14906653d6e20186449ea710042994f4790f63cd648094849e630db413c4f2d85c609e2791c11b243d3c7e0de825e9e330a24786c85710f13bfe16093448dbf036c14246db8db61b7c30c42e582fa0b9218dc457063539be3c38e6e9d3b16fc74e4319886e0c624cfc217133d3bee326948c9de70e2c9784eef877e5012775c4df288907062e981c09dc7175c9d44edd872a4ee2260c45909813b66031936684eb082413a426980b209a2768c03b26d11f6e1f587da89fb0fac27e42bf83660afa120c1b10481212e0d8884a9d9b0e2c7494e7d8bae39f2731c3ab1cc538061c78e00822301c40884ec7807a4d5a761c64128b93afe2d593dc9d7700ec7f04eb38efa4602439c3ef10e53ab6027935e8f9b0e4c3e64ea9845a439a752c46b25d1243e03c890e9d43013c9134e9d8f1212a424f926b24ed3a661d891fb121a175c73e81930e9e04dc2ac4e95a7ea096a749c5b128b53a362d883cf2472516a742c90b1106129a73ec3b10f5539e61c785b3246e24040c293b5222139ce1cb81310e7e0bf2733c1ed2571398e2e7938c9cbb12dc25d8593015a14d408d81809cb316dc27985f49cab0dfc1e54e538b5a50b26f8c5b11be139463e290609c93065489e81009c83027c019905e9c4b39543d54e218bc60f143db4e1d82920ef41974e1787064e5a700c5b3030d37d61e283b90786340c5fb8b631c02361c85d882b246e385c2cf85b70b7237d270bc3b9078a2fdc1e18d03217620bc4038e011b0e176c5b187c31c2e035c2fa84db01fd385e1dc8b631c02361c3e185db0bea0ee42798e05816e3602700c3c5077211fa6fcc6c320b937d66c48d81071e37c605b81869bdb17543db87b3073a1b1c9d581949bd70f1492d4ad3873e0f2a558c06b21d912be020822504f9128625084af0b390c6601886210c9602243fa87f324ea43341ff856328cd0c5e18c8351062d279602c9348933f01ac3358f6a91f3002c5d248cd880211e2196c32d03cd21a64a380d9131d12b62568f2d088e3c32256c43508763c42191c1690ab109de01e862f219509ce00d929684bb16441b487bf0f71075631090d2831b1da42af416188b612a408a4085808e09da002c0050dfa0212078c04f04f9021600283fd040237ac042863d04fa09bc025945d009e075416780f102c2384c3bf8e1c82c305840c6816b1d390636103816b1d2905860b08e851eb63c54315832282c3081c22c8e791dc6097476840f1800a021431e820104de07541678deb28ba09f4027804b0a66002c02381bd07fa16441b4859702c203c4178907f0856156413984ad031a399c7288e731cba116412ec25d25f512b674e877d1d4906360c685431ebe3c8c746862106473db412ed2870fad06360bc8323036206cc4f2899f15a6) (ReplayFast.packedGroup 6 0x1ca42f180d328ba067c86294d929b60504a84839506f20be40e69298aa630f143c58179296a1b7436c86c7070654c486283d1282f0e54925887910f6215c91b828904720de416294b3262a505aa98d4b50706484c1e283950f1605e4a5a86c710ae0a2411c950906f1549e52291691391542616286dd0ee653b637a8e208e531e4416787a505c61ca4a8482c11dde54c4a76838307a221eca9392372a45549e43c887b23f648dca93553185824d9c70e81490ece1d840ee81b71bd653a406981cb2a5f324c68a952d8b66533627288f283970e0c1d0928d094e21e443d85b310ae48dc4808e79252e0a140c287930f2a0d7c666811b0e3e1a6499c82ff03965332a84d5090e5154ae73c887aaa53065427294c7a47620ba394c791059e1e941718729298e06a2a93d52525e23d9466d55259eca2f0aa63d4b507060f4443d9237298e036ca91cf651925547e7b28caca98f52d41c180d107a221fc403887b246e4d9ca6381312a3d54860a093c0aa3f5464272810100fa547c8878176aa3f1c24382915b2a3b11148b2551b89ca107c26955199eca330aa8bc13b0ba254161e59485a3fa064a8b4c86b10ae077ca8247298f220b3c3d282e30e5206a2476c0830cea0842394d36701a21d3ca5a838307a221ec480872901b60904a424729a96a0e0c1e8887b12025214a5a838307a221fc403824122d25452120c87b120248dc1ca8251222238046f895130e5202bc344824111da1a92a8acd7109ca040404182af18a945a61c183d110f254541ab886b2a224ecc157870918d613948b4551587060f441ca951390f621e43c28e79056e2052a88c35704fe0c4aa87c3ad032954364808794aa1705ec1619220a9c716cc1c786d303094c0e07294e29e8f073409682fe8a130b8c2848f4726052e860de82f88a132e849818e5d0a120a94a8452f181ae0eb497854e99c3a0524a7481faaa130b041ca925b835244ae1df878b02f238740a483791bd6091403880ea8a130b8c5d093030a123972894cdf10da74954888450983520a941e285e31ad20abc62f8a6d14d2342c0ef82e5114a1bd489842e581b60f142f1839504a21e2c068936711b641bc89586ff0e121c1436986cd22524494893861d09c2130c352912311ca01cc46992ab01d61c840e782e522590b8e5d093031cba496c28482e30351540e4298822aa031af438554bf81a637aa171c2e3296a0e0c1e8887b246e3d94a5f42e3855e540c37a86ff0e0a1c249b3874f296a0e0c1e8887b120248dc43c886b072a0b8ca7f95010cd211bc2008e79056e541c9d98e171af1541e70b8c7aaa034d9c1e281790f160e549258e7906da0b1499c9500aa0b4ecc1ab8284a9ff385c8888d250e3e418a171c3c50bc64d9c46d947505c619a4a6994eb03be44ac89284c3224553ae6f88d74a9a737c468f42e3a6ce0f140bc878b072a492c2f194d31bd653ac3b994ff048e1a5c2bd83790b261214171855701d601b40bb54d38296051c0b494d2aa070f140bc878b072a492c0688e210db21b7437886eb0dee5404162871306f2099417d55018ee64314a7fc3952966073c2bd54fd8ee652cc86254fb80164aaaa75c395078a05e43c582c50e260de417e82fb048a04c426694eb01d553e604c8476a9ef1004a1554cda9be186411d8a0ca9531bfc13c5417872a1adc0e782788a1314240d4528d8742129c11d941710f114261608e1d077e052419987671bd601c40fd82af0ec206dc2f181791dde03ac47a801d0042029405380a10a124a3447894a909e2515c25d9339299952a62d991ef1a3d4a361c18c93094e21ec48092971c2e333466a84f121851426340878b0db24a340e586eb0dee52a42378509080617042ce54cd88064c6a995c74305f949be93786a49edb08ec7b6525ba4b64cac98154c397e217545f894cd03294cae152932b297f0e0c656839f07a2530ca5f887b20c624049f1515f8862457a92dce5d1742496c98154f587463f82a79c5bb2771496e92d81a8a40303642ea9200a4b74cac92d54f1880212ea92dc6e126ce1d843b382a529e2496c66686b5080613c425d80ad288a0f4aa78c38329e224248f58df0a9e316bc16083831c2e1e4c66a871f1c3a04c40f682ff1d5a14ca913d227178553be3709472a4b70f0c3c589e913da3334a6f945729ca496aa76c3a107462f52a75c091297a536a46dc1ff11b653a60388deaa9cf47ec85d48a5914a236c03a819ea1db08ec876522381ae488a7b6c2891eda2162a72c36d06be0dcc99654e381c6009aa70c2c50e39537e4f489ed0c3153761618026a9b7178c0a3819ea9b3178c0b1819e97434c0c72e949b17423d1aa40c5bb080241a4296485da1760eb442e418f850a0c1c0c749078b5e1a84483438d871a16cca408f64920f02e4462890729af22849ae4f4799720e347498d910b663d94413890b0f264e5c38f90631b313a4e1c685af0d421e5448491eb1d252e867a38ba0a9ab029c05084b8a6371d9c98d54d391ea11da404c80911012e8672e930329362e84a67c3470569527e2408483049d2e86a67870907a621ec91b833f293e531c2dd8401026241a429747178f162e842ce86690e2e15243b954d184920a7a115c5890b3608ac25e54cf8dc20e0ca1080d10b02163419f94cb079621ec91b949f09e24c5425e532da4964cb41bc54cd81b2))) (q (ReplayFast.packedGroup 6 0x5e41e280d11c42492c36c86dd0e9e43b435d879d0e6e1cf4a7e50ed9a5a0e0406d83cb10f245a41578c80862352d40e583111afa35fc1cb87bd0702230c1e88d7910f616b491b942d29d637e46564311a96a072c18883d310f221ec42b923710a220eca4181a921da2294a03c3811be143b678580d1078a1b1c36c86dd0dd623a41cb905d0f3a492c0669441205602dc55148e99a5a43b4670483b90ae0b3c1c08df1114a1ef46968ce1047647bc72980b504b615e40c082610c52205401c82bb024a4a14474883b0d46070c3439406914b37a46718dd3072e1ae472985bf1bbe1cfc3d1431183960c44a4181a9072a0f4c43c887b055e48dc452905f9bd21aec82e838120bd229678594b5078a178c0688e2124961b6436e88a50dd61d3c89894170f3a5104506945d2a4d505e64081df1a590c460e581a9055e0f4c43c8857296a4df46f48c831a5e077c06d828522d20d5c3a787591bca0e046418d2f03be1aec43d92371be2374c88685bf0e7e0c446ef81370b5a061c05687092747098c25e537d90ae1ef46408d2d03be036c14591690d8e1d3c9b34f23874a20261e78879121a4e52183ccff05c7174c9d141cb83960b8c3c887a50fa20c1c1c183a5079e21ec91b8879121a0cfc1529538860f0cfc1a3830707060e941e7887f100e21ec91b8879121a3c8ca5b8809282e4df4a8f54b7a72a53129bec90d1e460e0c40494172a293c8e9ca8c54860f0d1c1c183a5079e21ec91b89011e460cfc9f1830726fa53aca6980db282d4df61a38383074a0f3c43d923712023c8c43c833f27c60c1c27894ff1ea638049be80f301ea05d47ea541783be1b54a84537d874a385c6bc917f8eaa45a2183c38328ea3d4ca8342e38f220b3c17181cb067e0d1c8bf952f07a621ec91b94b72a2654d418380d329613c8e91b83831e4545fe1528791059e0b8c0e5833f068e0e0c8bf937d035145fea5a8d2f1b8235fc3e8917f19054df6a0b80d102e24df2a0bc3c50f1605e41c1833f296a0d1c1e586c70db21b740b58deb01a6505c404537d878a05e419f937c901352d461f88091a294df63c58395070652d41e5887b246e5494480937d27c60c02a92c39506da0b7c98a94a8aa330e8c9d45431829e109c2ad522790f2476e8fd93a8a35f1394a184f6b978617549134307a9960e0ca8c952501b254b20e5c30703960e0c7b583a52a760b041e883bb10f221ec8fd890d246e476ca9285d71cfa46bc0c951db90f224341dd814923b554fe2c18593097d54f61e090c4aa773dac18383a507060f4443d923710f22434a9cd3952a3d54b6a96880989ca2022a9bc131058654827b5c1cb05523daaa98c1bd05fd544e1c18d712a3253d61cf85269ed71e4416782e3060e072ca8994f51b82320c7b58ce30106208c05a880709ca040aa7ad5372a625284a7a952501b254d2a7ac383186a53d45d65537829237ac069952d2a6254d604184e52a670404403887f07a554c6a509518aa5b30d4a968c6aaa27544ca97d4a11ed5544e0d483832a020f4ca5b887b246e5464a8f84e50e12544aa91c1691bd5544e041839f10123ed4069950d82d237ac0d454dd83765372a80c6e101a1536e1d29234a3b70ccc2e991daa9b312548a64e5d8f2a495470047298b024f5a183c2a503950906a41889283971ca41838241070639741d283d110f648dca9183a507060f4443c91fb23ea21ec91b952507060e941e88879121a0b041de8e1d029207740db83330e9e19ac3d587a90b86173c363819f01a601c494681fb19b61d8c0e54e5d9a5e129c43d92371ed5090639483831cba34bc1d282409cbb397418354ab8f1e091c1bc4e5d87420e5416094d8831f47ec42b818f10290c1e72e94b507060f4443d92372a4652d472e838307a221ec91b887923f61ca47b583072a4a47d62eb94aa860f036c72e8729296a0e0c1e8887b246e3daca8f887910d6215c3c887850fa247d43aa90892a22066440a8285060e4362404c08307962024080517f81b6077c04183cb10f221ec43f8857246e201c424828b1be2040410786c71ba6136c33895009cbb06a472e917ea1f3051c87c517fa96a536a72ec4a710f648dc1c18f23094e21ec480917f01a60e5439482af1cba4f8c17e82ff06ca06f486294c5094e21fc424887b246e21e44868e6318fe38040ef80f304153976253887f109221ec48087911cba544c88881bd0e3e0bfa8bfd4b5070645fc120c3d10b6609028bfc383094e21ec91b8f23094e21fc424880710f6240443c890d072a1ca48bf82af27c63d1c17e82ff06ca06f4a89952f2a2a398c63f81df2a1954be862814b02ee54ae033809aaa1b36eca868c7eaa2735fc6e08c8303be5436041820aa2ff0e543948791059e0b8c15784a7296a0e0c3c887d121125024898917f04fe544a8bfc87b120221e448687ad22fe1ea42ba86f10f261de48bb54d987063f86a9583d08e531ca43c882cf0f4a0b8c36394d91fc206a41608e1d029207746f580d32a5e54261d0828b1e1a129a7f0d4b529b20e0ca8480db1fc2324aa84d4d90f220b3c3d282e32a5e1ca4a5a94d90d8e47d61c184a710f221ec42b923712024a5c14582892a3e06bc0f1823b047e27ac2d9911123ea1e52a6cc39529b20b0492d54d9835252d439494d92a62536e2d98383079e090643d82412a1953661e2878b02f2) (q (ReplayFast.packedGroup 6 0x1d3c73e4239872e0b041e8887b246e3a3417c83bb10f247ec35c85bf0f461cf439b878903ae3ab400980470916166c1bc932d047207d45d08e1d1ed519cea2e8e72841703541c081cb06220e941e8887b0416090691b83811d1a236a105c0d507020c441d283d103960e5c2df86b90f461cfc1058241058216fc43d8851246e21e48fd83971d1a23a417c91f5060e052470e821702ed0c1e5e18e53183909061cb86b90b7e1e8c39f8381074a0f4443d8851246e21e448691fb1d1a39cca4988e91cc647bc8fa8bc319aa336c0a5856f114a05da105c2b501ab09040e5831129f60a9435d833f068e0e5c1d2830707a621e443d887f10fa47ec486886b246e21243f4838129d651d4a698e630eaa077c8bf91f527661ea418b80d5056e06cc08682bd0d961b4409e881704160c0438f87810ce623546f88aa084170e5c0de82ef04161e8c07985bd2a2953ee0e586bb04820cfc1cb83111bf216fc88682ef0e7e1cf415283d310f648dc43c890d074a0e04a7d80ad2a2b524c0c354fb8352457e38484bd0b1a12eca54836702d6457c20c94fb033d524e2ba85ad0f561d546bc515f89e252a425e83670b1a1c14a49481f903e21ea120c2a5055e0c440e58241060e1aec08d9515074a0f4c43c887b23f648dc1c082c1072e1e24a6991f52a4a1cdc39e915f1be23052a92c3970f46167c0c255158622072c120830705820e5c3c495152219541e0568180860f04c408d83a507a621e443d890d246e0e0418387550f5615d40c243079af216b40c2424183961e24183824103960e5c18382c105f2071c17e873d0e6e1e24a834307854a0c1aa8fc38129d5544e91c90dcaa2354443d4550987024ba2183c31107a621e448683a5060e53f61e98879121a0e94a2ec75528b945fe43d923710f20e948bf94748d531aa499c54ef82620bfa5d0c0b510f221ec40a923710a20adc7468ba104b5532e1ca8f3105f14d160798fbc8397072c1c08311074a4d1467083d110f221ec4869237277650b47298de30aea37743d584ff0e9e4b3c0d4534586221e943e881cb29060e049a28d2d1e4635f419f8f0b1125531643c94c3921a51729a2c381074a0f4443c91fb121a47d49dd8c291bc6052ca2e874f0eaa35f4160833f268951762e987aaa82f149c0c253b5847602d41c083d123de21ec2cf88510f461a64130457da7520364a63418fa3f6035c0c7857d03294a7e2938e5285370eec0bc81491c3a0de414d8deaa4ff0e041d092e8a4b74bfc6f852038ba2480a895d22f20b5417e97f93a89e3f072417f4a458cd64d9a46dd237148a0e046f88851072e505c666873f016a236a746c11b026206140c085ad016a3352739ccad1ca635e2522c5bf0b7a505a474c397192602d472981811a4a046c39f88db8f460bfc34c8f1e914b0264661483b8e7e3d4a38bc3c50bc64f0c46d93668dbf4a7c1e943118396496c18882c1067e44ac73994ef1bd20e5c0d4817903de3872188c1cb06221b7c15287171afe338c1cf83811d1a395491c88a48e2f0d1c15287172a02532c47b887910f647ec91b94c328ba53f238bc7bd07a60e046be8ce1190221e443d887f073e02d474691fb246e201c93f81870302394c2cf811b1bba53142f1817902d605d46f5871701a636fc04180fa8dbf072ca5a86df11ee21e443d923710a223a4a5a883b1afa1ef46bf46df86220d1ca5a81cb072a1b7c82f81cb06220d1c36f925b276a29140d450ed86ce09e2522c3950d7649dc2c4879d078a0344876924b0db21b745229440a76b52d46be8d2d21da0e04a3e8c28a6fb539c43c46df872a52d41e9838110f221ec42b92371be24df46f48d7f1a5e374c64186bb221a077c39f82ef1bbe16b40c380ad0dbd4df6a5a87bd1afa4df40d4525b8f161e246f44e73a2560c44160925b2a121e241cb8e732a2606a41df8179029203441bc8deb0db24ed2a84d25b03960c4416083812a11496e895831105820e5492d87890d761e7415795158e6e1cf4a83525b872a072c18882c124b637a2895c3110582072c3ba912b0482545473987bd19c6377ca508e52aa2b0e046f49515244a30a2a8ac1491c3a0a4c6f5512b83960e04160912b2a1239cc3de95139a5e338c6ef85ad23dd54266f48d2d19c23bbc1d0823b1bc60f4443c91fb10ae4bc461481491c3a37ac0ee80d3050944ae0e5838105820e548958e730f7a34bc6ef83a10b5a0f4443d92371be206146e9811b221a0be439b873d038e541e0d4915f82f2052470e83bd06f20ccc335824704e607ea895c395058237a46968eef0742378c1e8887923f64bc48958c288623072c188915f1afa35fc1cb83810dc21ef40688f0d299653ac97f94c2a2bf0c440e5839f22be0a94a7e83971e1a53bc6718dd329ff0e0474654fd873e37a467095011caa489c614515f873e0c440e58381079e21e443d887f23f648dc4038df1054a22943de927f19c202d4729942d030237742cf811b22be53169d48c28a2bf1ef437081790bc6457c03e87171b7e020c1548c808e2f1b8420084f1248e11c42c98716a2bf4d9c08180fb01a6131c262915f1bd552de09682f891d323a46f4945d872e230c786941691d306a447b80d10d8e23a41cb88c31e1a21ec91b94178702529c6f88e5319993c3635c905c91d333844748f0d1ca9417e82f83810a4d43b63c58395296a) (ReplayFast.packedGroup 6 0x1a642c094d72a86072c3758e50aa870e2c05a823b23660986a8182608397535c15e8509072e1f2c3cf859f0f3a1a64786807519c60ebcaa1882b0342072aaa1c075199a02dc44f935ca9af0af428483970f961e7c2cf879d0d323c3446180751926347c05a91b329ae208a78fc12d1e3d55060ae93eaaa5b0e941e841e383c607843ef55278716207442781812a4e096a0dec38b05f60bf40de811b2a590b8e1d782e2aa230e9c486886b2a222052a9ac0b52a6308ec12d552da2be0602a93c11b2a61417e2f0819e857b142439f839720be0af43de8f0d0da24a7c1c580b5047646cc411885304c21a6406a87bd072e49dc2cf8f0d1b22036c90446d181aa342a15ec5090e7e417c03a86d1253e02d41c5873f059e03546d38d991ca6036c15e529f80ea035465c46d19a16324c6978d2507020e9494f4509a0be142215ec3af0f0e08ec40e8823246e215c40a880710a621ec1448285036603ec130825b0da21b2c02c82030c5200bc0e18835108207a415e8ad314da234aa66d21d2221142603a82cf01aa36946858cb90b663d9440e88572a4e14246c380db2999549e65c8d0b047650761d780db28392e861608ba0a94f123c763549b8b7612daa46c5e102ba067a9e6c6690edd4e761d383af1afd48861d691fb10ae065414485c32799482627088f2a3cb539c40e51b38716394ca53517fa3d62452369c6d31ec9063e0c7881ca2bf540c12d50e9904e526a82fc1a101da417a837c6390c661c2a82fd48d07c24222354c6d90d5140561d4905e9f2b16042974f818b2a161c2974f6b81f23e527afc5e3245d3b7627087168f531a649ae4075855e01d238bc0db01fd0c7e8f2810280eb0ac406a82a500e9099e101901283e714643c04075856201d435d831f0f120e5419f8175035205e43d4873f0e7a0bbc170871703e6099c05b8d911bf216fc8af47a998be342c6b481df074e1aec1ca87a88e2f05e462f8d0b1ad2077c5358a6f0f120e5417782e103e6099c38b94ab1f023ff4a2080830412361c33c901483e7317c6858d6903be0e9c0f943b58ba64e7218fc2b100ea1e2406a831f076a0b040d481791c3a48847af43b5854a0ac406a8d6900ea317c1ca8d0b0d76077c1d383b50f531e743de9208876b0ac406a8075063e29ac53781a9076a1ef471085e30f72198c36c9440876b35a462f8d0b074e54d218fc1a9077a0f04685839d18be35a40ef81a903e70f146d387550f5105360a681f285cb1e2471080d10bc6198c895428b872a1cf4360879c830702dc0c1407585ca01d41da83c1035107f61c78df080eb0b9403a83b9078a06a203ac2e51ed6549c837828b063e0d1c4008d6903fa07dc03a8da70ab61f446cf875523661504874428b85ca0d948bf83950516071c76e82f927c754e4413890b27c50a2ea938f6b1a1641bc0ee8da705ca45fca9683bd1ad24f74145553b8ea63b8aa9cc11b2a5f0e3c90f506fa0de0d1ca938f6b05ca41bca9783bd1ad2342c1ce8c5f2a6b077c904d2091b4d54be19f83c6a0df0abc7b595271a160b9462f952d077a066c6b481df01b641baa96c1a92a4f0f5c17255258b1e067a172c2a505c9547e3a98d7aaa2b10dc7e353eb85820cba034c06927d55176056945c9cbb0e3c2d98e5ca937242c3cb506591fe24347314f5f8582342c0ee8f5f00e201d46f583331b4e1d3c42c4f5f858207ec3358f5e9f631d0c17d48a58eaa3b8a172cf6b05ca229410c83db067e1c5e68581fd03ee50246b4807511b6367c3ac871717fe035c09d90648e2f342c6b483a703ba1c5c3d48da6914b0b9419f88a48ce719cc7d848a585ca45fc7b582cf2a3e54541ed8d0b1ad20e9c0ef8175114a3ec40418d8724121422452cf6b0e121c143e8949b1b0e020c452551f868e0b92a8ac2e51ed60f6c62f42e585620b929a2d3452055541e32e876ea7bf0e3c90f882727bd53ee033809b001a039aa75c5191c814b462e883b11cc604ec96854e9875e4eeaa69c86b1039524e0b48332a8eb020c6c342e583523dac68582af05ca0b040a48e1d066607743a7866b29d2369c42cc3af0f510b967b582af18be342c6b481df074e0b9438b94091b4e43146cf875d0f510a2e1c783a705161ea442c875d246e367c90f814b023605da172cf6b055e342c17294748f531b543d454759ed6369c6b483a718be077c904c28b24120b8aa2ed1eb1c010b967b58c5f1a1635a40ef8a6d14d245fc16787a50a12361c33a91270de20b923d4c7a91226216c14553cd8d8e1ee28bfcf6b056236927d5c06b26693ea603593069f4b1d5406c8ee29ed70f2406a4e8d8a2a4562739c3c124410a2e36a828a9743057419948f787a221e448682e291d316bc2498794914b22947d548dba82a20040fb80750ab522962298fa88ce73e941028fdc8517036c14543118236541a183c5bb2799090643d84a684730e0c3c9420b8ed210aa0e5cbc323ea324a06ac0d507020c441d2820b067e23dc43c887b121a48dc0e5951f0eaa1eac2ba8df1285a33320e5c1cb01aa0c44105833f0b7e0e9447b887b246e21e448683970d721e8c39f86728417035418881cb041608e41c083a507a2090443d423987020e5c1d285bf0d721e8c39f83d110f221ec48692370ce60eec16083a5072e0f4443d923710f2243435c85bf0f461cfc3c382391cce07b40a48331060e))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec3a14fb1836a06ec7d8561b80de019c0bb56198ada307a459c38311653ec630a86031f6148d670b83832469585e2e583a32c2b17a44148194ac270e842538e551789584627684eb1a21583e2b8856d1b054ece1d393b29627159c589560d8ada3042995c2fd0e26482e905932aac170dfc1c18b2cac13184c3048772ac0f4bfc8735605802e002c09a51f3874a47cc9dd505d878a4172143c23b050d4fe675693f9173a12eaacec4f90abd00162c4959d0009580e2de909d0f3d58068ec9182aaaf048caab9574abff1cbca6155eb8c821d12ae8d5eb2ba2357aaf5c72d2bd5039eaec80e70c314d169a29088a47b0e7c91e5595801a5652afec00d001603a2afdc5df0f714fd691793f50b39039e139802101cd57e685190ab040a427aafbc2cd06f141760bc878b24964172a10c5df284157d638c82cca78f0ea49e355dd8ba6036caee5313870e4c4aaf9c1bf18bd4c4e2d69312abe305ac97355ef874a54228fac3af23e957b68ec93f9173a3a848df9562abd71cac6ab55e9a3b24fe43ce55e78572530aaf2c37d06fe328a16dc11b05b5578e282859ca26b19a489a55e187520ec46bf55df84760e141ac55dd8daa56f2abcc82b05b7218c16d544f870248926fcc3991bf10c4e15c839f15a6513c189525ba4b64ea20f6c1ed0686387290fd579243d530e1c394c2a13318fc84c54c3a98655d2aedd2ff25e1576600f801901cd575e053848685cb0f143c5817924960b9493b55d5803a005c0755015a02a37c2172c6af05c9574e95d8530aba31cbc6ee55cf8c7212faae6c76925cd572e1648330aa930e94aa455c9803a003c06455c786fa54b2ae2d1db11fd1e5e34c871f0f2d570e15c9510ab8305242df81790bc213fc973876b0b3a120484e5591a43e444408d9590ab7f48dcaba5255aaea495475f55bd88fa138426a54c38246530aaddc0eb033d56e601f80c8ab6f19340f455b591fe20741c3921f05a64442a88c7870eaa5442abed57d10f156ce35c879aab631d549f055af8bc24b9aad6c39f074a35faad1d1fb121a5244a0180d32b4556ae04c8176ab5348cc1e954bf829252faad3c257102956961f683f12ada122aad1c6c7053d56860a48deaab3f1c4c3b7535d8b624d72acec6992819566e1c9879e84170efc105559982461cbc16d55978cbe1862466c6811199565600580eaa91b0ef4a4655938e2650fc3b742d185a2096aac8c71f240d563e41590baab1b47ecac1558b8bc20574973558987423952ac3c39f1ca91f8e08e811f0fc556163e29500ab070ec49d455818c6e0762abfc16f08f155f68fd9490a9e313c4a78557baa9e164c8615535904e242c91f5451837e54d291ed451247955e616a9110aaef1bc40685575870e16b40918184a4b316cc0919258a1cf0ea487355738e5a1b4aa0ac5fb0e894f0ea0a93c3085555c62d9956fa7424f429b1c04f26c5555e410886505ad4f1e09d85d1062a4f1c0c9551f8c661d12a6bc383299b53341e550e9816e43a2a61d26105b551d605690e98b660e3c8748e00a367011c9bb51af803e0044064508187e60fb4296483b808e011417c47af8f7a54020f7c1ef2a3e35fa0f7c7550eb237920ded4d710f1035680f8fb501e6420203ac1bd0552555c06a81a918be07bc19f81711ad21ebc06a8075197206f41e09475072e1e4441d88c31e1a54046cc8d912366369c2d6847d09c2209c3c385d311e615fc06984fb218a367a41dc7d5272a369a3d7c07501aa32e405a94751222244c91b8807107646ba0f7d557035251d41cb81bd0f5e0b040f747af81aa01d465c94750f2235a43d787d50dfe369cab487550756366472994c310391ebe06a8d6900ea32e405a81bd078251d41cb88c31e1a54046c880cd2366369c41188070eaa40a43b890c501a61eba0cec19d245e4c0a8c2c771230955b60108013018d52de0e494b6aad7175c1d88192aad30e5c39f85bd0f45559e97f8e52956300fc558549187625242ab2c40f0266491aab1c5bb097e164c29a5561808612ea763c4331d8d549691c8e5483df05e41dd81491c3a0a4ca9281eeaabf20747b2555d8206131c07d5559884a11daa3ac1bd00ea5564aab80d5197236941c686d30d421c7c39582a91b22366462f906328e9556e31b863305fd5566aab80d51b4a01d465c86d3016a3d941c6871f0e56208c3508d99100e3644831810309ca361aaabc2ab037955561e791f1270d554e30686050ee5554627f954f8802491aaa6c1d105fd552e4838d90aa9347cc3d651f9a8060ec42eb91f8a35f46bc6c352fd8f1e4bf20acc4ff0b761004296415382b2054c0135547a3f6550e1d493a8aa4f0eac2eb8e7d0616064aa57c78d295d533e022804705fd0bce2dd82f2907701d406a8cb91ca63b346cc883b1b2141762df905d0d5a0b92a4fc72111a54ed638992570e8506f60de8075068a533a9cec5070b394d5e38a8742a53f2a7c5518026a4170be432082fc857f0afc2fc51e9858247a23d7c4e126ad1b462e9920a8a1302e4350825e857b24543d741cba93e0de20dec509057a072c3689543072e1ef494f838b016a08eca9381bd056e0b049ce93b5102a1e1c6d355458b7e5512aa1c6d1039614241cb82bd11861e743cf86990b7e550c94f46d183961b42aa2c6b90f45535e4868e7c839714241cb82bd0f96230c3ce879f1e1a) (ReplayFast.packedGroup 6 0x5b842c783ef036a161c3c7859906ee190c89a8e232d1e380c21986470006195c70a878b2dee23944208675000e07a43aa89cc82c306d4b798e0b0c865a3c70181af2dc2199470d858f07de161c3c7859906ee44d471186470866013c32b8e1508a638440b096f71c32239c34388b10e1a387c1388e06adef5b843328e1b022a12240018ead04a2058498c8e18ade71134b7956f58e12389ab79c0030cae113c70a84332c79195e0da86370cad5bc60188448ad1f1e3c3c683ef2d1d000e1098002ab2f1e343c5866b0ed94f363c6878b27994cc62298e10a55b1dfc790511d9e761de479e4f078f1a1e2478350c980e603aa783c2ef2bd5000e11180029d371d4c7bf4a4fa1924a4a32bc78f0f1a0fbcacb44c189120bde023826d2559043e3c7859906ee163c2c38f251e1e0fbc89a406f826212aa015c4f108ed000e17b82250402381c76786571dda00ac77896e10cca3c0432f8ef900ee013c1f681b500de23744708841066e09a472d8459098239fc08780270142000a037d6e10cbe3be422c8e9a805700ac1138ef88057195c77696e10c8e08947038ecf00b20bdc1008445149e3bd474d88dd11c2210419b81e7098a09ec72d806f011a38bc01580f9010d3a6e77d8efd0dfe3c2a527c445149e3bec3808efc949f111402c88dd11c2210419b81e704f61bdc78084cf1cb601bc0468003800638ba32bc6571de2089c77c82251c0e080418c46578f1e1e340da83ef0cae3be431b95968caf3b3c17b82251c0e293c78386570402114488e90da949f1e343c585530cd21db217bc2250402089c7038ecf1df23a6c02c864d26623c1cb7882f71dda293c86d511d80b2293e4708337149d0bde1128e07044e3be4100878d0f121dfc78182f7038e57aa17bc58f036a0fb42c3878f0b320ddc32191351de20bdc73f802d22395bc622884451dda3bc433496e0a66308947038ecf00b23a6c1138ef904024b844228337055e11643bc8f0305ee4cc473f56ef892a434a99ec7091ec5293e228933c947f293c3a98a3eaddb5bb470584431e1d5bb621a844f1c195bae2208ef0add31df478356e78882113478756e38f1e1e2cb7156e59dae019479756e38cca1b92b70c78f0f1a06d41f686430c310fe63128515091e0fe230fc6210c3e3c8290ac4ab09de133213bd21504ed085e0358041042e026ab6fc63f240d5b7634382590d494b2e2dd92cb0a695b6e1768b9c865b193419642bd8bae0ebc85d86d510620af2b6cc3a30b9641cab0bc0d909ce585ab6bc87b2dab48dc48088fd22215b46018862707fd18b601c862d038946ce17791b2ad9f5b3cb688fca86df0dbc1b4832eada75b4c221845523555b4e7ea843b1f955b26b6491ab088e463ab68c44f231d5b3e21a84431f895b2620e843b2d91470684a84cf23815b361368eaca527196494956cba2c610d48ac56c9a33210d48d556c78a4e478a746ce8d23055b1691b952ead871724b1093e0ad8316d429656bf8b26161429656bd8bb24edab5dc58b0be9025eb488096ad071724b4156b98b7614b2b5bc5b725da17d2903c5b5240d5ad61ca81c7294555f6abe83d2ad670b0419f934ead631ae43de879aad5f0e4c3e58f0ca8370e94a0d56ad86fa47cab55c6ad26715aa61d893baad4f0df41e753ab81c24eaab52c7c121815a8e1c38184830716c40c1431980b60c62b3bc3812ced3c7e1a38f1eaa4304a4a90538b807a4e2a74ac3851d294d1e0379346a63b0f9498e412b881204ac01356a1875633dab4fc3812d315a7674288c49a030e941d0839f1a014d5e2e09356ad370bec95282f8a8ef0e2c0c35379a6f251dc23c5677871659da2b0d69b150e1584541569b8aca15ac55a5109836e4422b4cc527030d4db6093936cad2f18fc20d564bac962bbaa87c0d72a1d5a56160920aad2723242f45691802a002c063568f8cda1862a02c4b32809059e0b38554ad1b093434b568b8b9241cab44c38120e55a1e2c985850a615a161cb87a2ac43588448a56839c4a17a2b40c5c927c159fe1b2835b05f559f62e483a520e559ee1d28e6eacf304542995677871e32ea095c503025547a60bc91e8aceb1aecab456738b4e23cab38c57118dd59be1c08186acdb0e0ca96566b8c7a1b129b6c50726d91fde3fb813cacd347ac766566782a24faab32c4ed09d615b46d556638c6618dc17d56618c6a1062b2fc5a50b42366a8fed1fd1ca959766ca80b716dd596e1d288b2acb30e5ca2087a2acaf16fc25b54698bfe51a2b2ac6b30d72106ab29c38128c159460da81b7046d593e5768ecd15f11f9e2e587e685870b041df832e82570b0c095536d85864db2b26c043082d592e59990e71679589e1769626ac930d9490c564789d63602a47c395291d5916282875f0ab15366a6c9166a8ef51dc20d5643a46e3b32b20c63b0825501631d9404ac7f0d941ad8300ac7b01b4020809aa71b02d49c6563b874647fa9c6c0bf15f143ae020952a9f4f0ba49c64f9bac763e6c10282091f4d3e6e7cd820721d558ee87d912704063edab1cc19902ed58de31f8742ac6b015c18d563386da0d7c18056318ace15b46cb41198586049c08c562f8296155a038c06f00e24faab16c5a50b46305ab15c37f070627bab14d0e716a9589e08a82ef0a6558962d285a31b25588e2768daeac4321dc2f4561f8ada15c45b9561d8c0e)) (q (ReplayFast.packedGroup 6 0x12547a685870f12165474185350a36332454a8dc70d3a1c8445d46cd84a2112418c861f0c7a3d1431081611e921b347a5868704da270a366c61f063218f47a280850f1e1e2c3338ed7040e38440ba8ef4845318840b080030f1e1e2c320862b227a3d2471d8495006e222c47386cd04a24c647a586671dae081c11446cd80063b0c77a42299c2208a477a463d8632187c36686370c3e112418c841d02c2000c3c7878d036a3d2431e86190cba19847a796e5138a532471d49c58c4e00dc44390cd1d7118f630f83191e9218f47a586870892189c31b81610006004c9b58251227a270e71d84950fbb49bc01b463d8c3e0c643768f508c3f18f4378863d0dea1f7431e808506325be420e80030f1e1e2c3338f63098a270c17b8e2d040e187c6f749c39cae081c6f981751cb51f7631e86f51ec61e2c3c7863d0cce112426290c724ea237c3ee4667852a199c37247dd889218843258319083a05840018e770c3e5bb2373d6f90c5518f618c96f9098618f43158f668c7b130c18c8449010a5be40b08627091e18f470d803121a6221c86686e70e0a3de2373ce1b083a1e2c7ac84730c96081c6d894671e023b843a997011eed18f626185990b1e161c2ca86e70c7a13143ee463d8c7a3d62373c0030f1e1e340da86371d52131473882a5296619e4875463d8ce20c6420e80030c3d18ae3c787890c7a09bc362461f8082019c2a84085810a112618c8f131e561bd42618f1c810b0c64b7c816100061e3c3c681b5010a112431b861f091e31944e186e68c3f112431b861f02360c640b08003036a18ac7c0878d0f121d0a315c11b0f1e1e342c385950a6a3d34745851b138a1b9a224c0850c3e00ec08d83192df2058400185870b2a18ac32085351862192c2248f4d0a36442a224c44924be38aa618cf451eba123c28d8c708c57187c0b0862b010a189c30f803b06325be420e816100063d147b1848f18ca434c239888b0082239c0eb825126321bd47ac40858c3e0c640b080851e921b347a2862b8c96145c8854085911a187c08d8f81063210740b08003010a19c4237851718cd021630f811b1f020c64b7c841d02c2000c3158c310a36319c4e2846f1d0e000c3c7878d036a021431e8e3f0dcf19e430c462b80061244638851b1ed231cc3738f5c8c3f000c2c385950c561574296861e9c57192c86d4c3180063da40428e468c3f000c315804b06325be420e81610c3e38ac6188e3b1d3e11cc632849504fa3d2274fc0030aba3d343c486cd1e92125463b872b18e130c60018319010a30c47a44e8b8a2a319a618c3192df210740b080030f1244f4136863708e631b463286a1186138ae30f862b02e60c6477a4037806e5bba366c6f91ea1187e31586cd091e1244715861e9d0f18dc001913d1c8538ae02580030c6e44f4001827d1c85187e248848f0c3e38bc00180851df9187e001855d063210740b0878927020bb431e861f1ed11b3618c96f900061b346384c7389863dd2366c00306325be44e1816118ca10743c7878d0b1e16540da846f0c6e186432e85550ac631ca315c3192df210740b080031d0618ac6328f811cfe31c4238851504523a2a315c003091e124474480851c55187e23796fc8633223431592ad0b2a161c296862b0c3e1c1c20e816100060c643668e8718ce11d40b9877f0c963a2c4428887219a4cbc0b68ea29d0f145428b8e1f02e63a2a366d6ff0c57187c383841d02c2000c2c385951e2e22342968f5d0a2a319c31584748c3f1c1c74f8f17083a187c23a81610b0e1e242ca888d0a5a3d74a0c85150ef6351477c8f6105da1b347434e9f8c3e10743c6858f0f1616543bf877d111a387c7bd820711f63b926f0c6410aba37661778f810e95187e30f888d8c82525a30fc7070b0e1654296861f1e2e3d74315cef90a2a18ac20e81610b1e1e242ca81731d0e3b44446928502da155c74f85410fae1cb46ec461f82c2192c30f877f1e4237849978ea302da5bfe3bf8f029bc3058444a92751da23a2c0b98f028d9b3c5c31597011db6019432c81af07ce161c3c4878b0b2a046c28d8ebb0a6a221c42090cd2dfe4a4c33185391eb21dc418281eb0daa1b34a4f8de0ae031e343c5866b064a1dbab7fc78d0f161db43b78539064a4a4c76d56edadda19dab7ecc6d18ce1ccc62256fb8eb62352b76ce27040e3ba29c0c04b27015b9e3808f54a92f000c3c687890aba3e043a152fb9e564bec7be416188660584a4b96e7022a5bb2b7cc0030b32161c25c8085096d5b9eb7380032df2532613694c8adf3000c2cc85872df23ab425c86fb097d5be62cc85870d7a1c1c25e56e7adce525c0b08e1508863ccab73d49702c211642208e0ca26f44dc70884451e5d525e0b080030082525cac093632df25b9c79956f982c2000ca4b93630082560421a96e71e2d525e0b08433292e2734b75d6f70229525e0b096eb292e5bce3838f32add71104b79549782c210cc2c385952dce5bac2558229292d5bceb7980670e0e1bdc73484cf1eb15bce00180410866026a4e6c9cd088e10d479749cd9e1e10ec78941618866000c4e6963d02c12736b7986570866116478b8115139a5bde00185990b0e03c4b6684bc939b116432b933c84e31de47768f071e410586b7986570866000c70a8e0b1d5a04540b0861d0d7a38620b0c6571c2a4cc40b096f31c16) (q (ReplayFast.packedGroup 6 0x3c601880f102c312ac27884cc81e3000c018936306c60dc49a74085871e3d5a040c08509b602040184085810a00c400180f11df90206b7b80810999023626284c31ce1021604284db00625b84b75808d08d6195c32d8e0d0986386a046c00300623ab4152808d09b65bdc26696eb2dc20dac1b8808108ee0584335949327b9058626d80312dd6023423b96f7099a02040b0858f06d61e2c1b8859502d20cbc0eac5570ee1058601884db2dee1334040808d2dc219bc37a8f0a811b00c426d96f7099a5bac042864307da1e3c2cc83770b1e161c0da913508be0204b748e14810b136c01896e10006190c75683ed0f1e16641bb858f06d6161c3c58371036a01f4b7596cd2dee0ac433c84cd08ee0204b479135066238bc24980f916b22e14a7e8b64810300c4321804f0006161c2ca9498806f3de42618f40806302040188657006e01f404684db08f2422a018c0850102195c01b807d011a05840ea8f171db600c4313848f035e434c4438ef90e463d741388f5904d2194c11442718dea3d8a134ce69098e3d62114cf170c4e0f9426d807304523d6434388d30e1a3d84334880e84530a64b7141d5810a00dc04684db2df20584001878f0f1618741148ed3040e3bec10a88dd04f621040ea84931c6644f417b85fb1cbe09a43728f1c83ab020432b803700fa023426d96f902c2000c0ea4229811a021401b81612de249d446f8efb1d9e1c8c3bf8ee4810b020432b83ef006e023426d96f902c2000c3c7878d036a02141148f1b1eaa00c42488e43008e09c47b386650c3219047b483191dbe081c02c82f704da39b40e980f7010e1fd493a8ebb1d120bb477e4319845202041388f67000601e483f42718452020432b8f55036a09c476f968f0c821dfc7b44271845202340428f1b0922390c04086571eaa00dc01884db2df2058410383fb05ee39b2114c08d09b61b9a042c03700fa020432b808d09b611e40408657006e023426d96f902c2000c632862b1eaa081c8458ede8103023426d96f9010a02043158f368103021478780811e66188404684db006e01f423983e52df20584001878f0f121e2c24796f11b5e29f46328887040e3bc476a87230cce3cec79c86870c92527a040c037010a3c3c018807d011a136cb7c81610f1e1e340da863701023cdc313848f21a6222c473822904a24c6479c865b0c3211c45404229810a3c3c04680811e6e123c01b803102c2189c86988870c6e0f94001878f0f1a06d48bc936b002618642248f3b05de3bc2040c0850cae1be47a040378102021432b8e0d1d5209447878637011a136cb7c8161000618ac89e8f371c6e189c24780371116239c98c86f11e71020604684db010a000c0408e0d0082154404280671cc2023404284c71e721bd47a0410f898e3982040c081021e0fbc04684db2df21e340da888d0efe1df47b48f7b063219a49f3410f8102023426d96f90c563d52040c081021e08a40ba8ef8845308a40ba8f00845306d43c6878f07de199430c86410efe1bd47be410f81020fbc3c7878d036a385470d8665021e18620eac47918c9020604680030d0e020470a8e0b0c3a192424781d51bde431c443888b11ce1a8c2638df30452380c14994868453382c1f281af11a6381c39087231c3d0756001913d021f19043bf8e1e8103020432081d502ea5bfa040c1d50082000c0eb826d010a06d40408271021d0206020800303ae09442c783ef036a161c3c7859906ee44d430e808d091e4c644758081218e1df472541d580820234343816100063c5c313848f03aa075c89e82510fba38fa0eac6411eba023478b848f0c4e0f9434384db2df205842c385950a5a14541fc8a95110e075446986530c9e3b6c7b0821f1df1075628a87890e42371a046c08d045202140ea96f28893191c32d865d0cc23ce479e8ed50d0e1c340d788d283ab023432b933d04510236046822903aa1c8c37b877f1ee9085610380590659075604682290dee3c02046c229011a187c22485352dea075493a821500063bb478188850aba39fa10ac2290a6a187c04684492dea07540b0871f24ea1c2497d41d582c206d446f8efb1d9e5a3c32096fe811b187c22485350c3a0584001863d11be237493a88410e4608540468e0b1c3e00dc75d8def03aa37da046c72324ea14d430e8161000602341348ed31dca00dc75d8e2d1cf6075613696da811b14d4363927503aa1924343861d02c202340d7820700b207a418286cc811b3b4c72b803700e6023471641d58c3a05841ba836b04f60a7c4f28ed3006e00c471684c103a91c8e001878d0f123782366d2750a6a18740b0877d1e0e4f347928f7b07ca5b4439188d48c7b3c1c29a81610efa1dfc70f8f7b1df65c04772461f889214d430e808502c23c3c7068ef10c3e49d446f8efb1daa5c04783911c8c3f058400180371c6e09b48d98b9d1e760bb475d8e808893021422487091e8111260018448842b000c2c785950cda14dc03c8215064a527229ac0850a6a1c0479b45358cae5b9c380877f111a3da2224c4632c7908a60428f2f0cae3d1411480030f1a1e24320855d1bb23bd218cc78f0f1259aa114c77f1e99021618c96f90c3e021471d82f71cca133c7a586f51ea1021618c96f9010a112430f863d1e8a08a431586cd1e92192c1f38161000614d48df82ed1de914d631080370102) (ReplayFast.packedGroup 6 0x21a20cec3190fb606742f98e75033a17cc73b83f8833b17bc30b80250036004c01080eb24ba03a40ce87890e451f6e18c87db01662a3c9df87c90bea17744c789db003600844a380e92ada036405a8ff08fbf17642aa47dd81662a3a3edc5b90e470f8c547464182f21902381c3ef07da13d423746e787de0fcc366c5d90aad19be1f18a7486330c6436686e70e0a19ba373c70906311b36223844d086a0c641f787050e12469218cc31902ea0fbc1f696ca8d470fb41f992f68d370f8c56e466f87de0fb4337918908a6461a337c44108764642333c5b90caf17642fa46418bba1672256c2a901d50c661f683ef095a18f418c87032d9d18f62218459089e4622256c3190c7a1c0c256463d87da0fbcb67462d8bbe1672256c3ef07da12b42f6c43508823f0a2b5cac30e5e28b2256cfbf089311347e443f987e20fcc22443e386ee0f8c1fc83ef07da17b42b584ad0be610d479f45ed87f20fbc1f689cd0be610d47a0456b87de0fc41f683f30c825b24224c5ef0bd616721fcc3ef07e20fb41f983f909b65b242f885ed139a12b42ce43e387da0fbc1f184490ad60ddc31684470632114c11991888c5b0c641f783ed230e113411991a48ad70ddc18c83ed087610d4220823323210c6618c83ef07da15aa228c4512a2911261bb84330036004c04d83e306ee0fbc1f684490ad714d47df843b1f8114d622384351f8d11261f183770633113c18c43e38a6a15ac31689c907c6004c012802100364a7c1bb83ef07da259c06480b701063e1c7c78f85086e1c0c7c543e38a6a11241f18abc8c5b112429a8abd0c5a0f8c551462d8a6a183c30486010c2618b446282af29bd18b629a890923d607f44b3462b859e191a2b5c4490a6a2af41c780250036004c1f6802112ce05bc1f18533253e1c7c8944551867e599a29ac57106ed13060d881b306b111261bb856b0cad0dde17685350166195c55e43318a2221d2059c331098214d4059837700260084064855108922a644ab80b709ea17c482245518aa2004c01083310982032429a83771532255c05b84f51c72411471d85ed245d154622480b28a6b14d4176855c87c70fb41f9924727c60f8a176c3770b660bb41ea448d87de0fcc4ce962f15690bb624682ed06620fb4464923712023804a4480ad0d32146e27884ba891b02cc24688c9246e24047008495291112361bb85b307a90bb61bb85b30cce02cc1f688c90a360bb2210c0b726950f8e2dd908081670ddc1fc85b30aba18ac1bb83f90aba18f405680b307da0e3c2d985c70bd223244809489272e1a6425d82ed8aa22a62059c37707f215742d983d506ee0fe42ae80b3017e02f405b80ad0c7a0e3c2d98785118e232491b89012a5e4444a449397117a046c38f86250e421a64246869b125224d4b5a83ef07da461c7888f130c1e182430083e30c26171c43a810b084203741769133035e019432c87de8843042c0d6862d106a1f4c21087da8c7b18f41bb83f90aba16cc315ce01246e18aa333c5e90b86199a31ec37707f215741c785b307da18f42e385e9119248dc480952f22224e5c08d871f0a66255a31ec0ad06ee0fe42ae866f016e18f2337c3770b661a64a44890910ee0f5231ec33109e20ddc1fc855d0c7a16042d9879107da170433385511191199e1f783f30bd2159c2e58a9d2c5e265a31ec3f107da12fc31e811b27be54bc54c88271216444438f90808c7b0fb41f9856d0a5e2a62315c8c907a90fe631585f30bde0fe2315c3ed23323c4c78886408abb16cc3c886010c260fb44b3864700ea495445e8745157a242429991eb2a71130627784c086ef0cc426d83ef07da11bc1bb85350aba184c3c886010e860fb439584490e0a468a2aec0130042136c26080c907da255c54c80b70aba40dc71885ed0c790dde26d83ed0c561e4430080250036004c30980210cae2af41bb929f0aba259c32380c9016e01d439687452069195e92a8646898316dc260464792ce01d4513463d87da40dc719863c8c8317b431ec5f1245d18ae31584db0ada18dc1bb8567153a13ac4af46378ace2ad2315c4db07da0fbc2388561098216040b494548c3f0e3c91b890111d238022b0c4e709be253a2a8d23712024d24a9745418bc258ba198c5511516251c2738551151616cc1f785410bd20cc42e185cb0b8a2a0c4c78a8702964eda2a0c38f07da232491b89012a5e444408d871f0a6615022aec491091e397228dd237120254bc28d91108a6b0fb41f985b50a6a4f8c297455187da0fcc2a88a810b6e13042f9855d150614b49f192468abb16dc260844907f115464a3838f1be2209c48591110e3e14d42a0d397150514d61f683f32d8114563c585db245d0cc628585a50662158446485e90b86172ca2a814b131d13061f883ed288e12e434c8473815a3972224c5150a2e538a1fcc3ed1e4e3cac2f5922e86ef0fc41f683f30b7614b4a4d84b90e3e1a64a3a4331920248dc1f691112a5e1c7c08d85190a662a0a18cc3ef07da1154221918685ef188c33b42ed836e1864139801326c909c627f8f95276d09a639f96b281e314bc9e28530810300f41ff40318cd2233a001c08101e200c4b70800326c63bd41778f4d0efe1dec7a7865d1e8903c6001803126c603c417787091e1508a603a8b1482c3150475340f1800600c432185870b2a03c49c0853102c1)))) (q (q (ReplayFast.packedGroup 6 0x6c0d38377034250e44bc401b8342004c26d81a706ee006c0c680248037004c26d81a706ee172c2f488c9246e231c8fd91f50556006a012c9f71362172ca1a40218ada18da00dc92f285a2742009c1a706ee004cab683f10036430cb57856d0dcd006e18c80132d5e1c8a009c1a706ee15844b985610c12180400d8683003608cc1f6856b0026464c1f791a70ac23f3c21c86128027006c2b086f90632004c01080cf0fbe411200dc561004a006c0098021128e0acc155827d0196026c88480dd033a26fc3ef84b8928f15ac2b083ef07da469c8c991b5086e184e54089db002600840659043128d15ae22286990ad6184c3e5870a8c2715ac2b0801b0026259c159809b033915ae2b086090c020acc3414561855615ac3e585610042006c075844507de47048d5456b834e0ddc0c68561132e52b42b5870522d915ae304860107de184c1f6816d06820d140b9876f0e8a14cc2ad856b12fe470a4cbc3ef07da11c24c7cfd5040644fa2b0c1a70ac20dda1dac3af0daa036c1da49679502276c3508a8e901f133c732460fa4a2231225cd013040a4102222c445091b02cc1bb44458d8e203c4b385a72cf61b1c246880f12ce111425c85a714b2172473785e90696183a25cc94f097224fa222c967101e1234363844492e7137c2718a8092cf12342b0480f831a203c53d848d155e1bdc00980210dea0ac44b989f7019613ac05c9044901f06342468aaf09be171c0c6848d155e168c3eec5e90de74da446844458342111225cc5a32cf5123624687db0de6263a246c18d0fba1b1c25c85a707c639bc24683b10342259a3eec4db0fb61f722b5c80f0ad514562dc851493171f046fc497f947e1d543ac8ad6926b50cc766460fa52e232225cc3e315d1123653a967b15d11146a638194888b169c2e48e6f0bd20d2c1d888c9123e4a5c4cb424f849e57da1f9c5a707025b620cec3ef07da06748778437088a3f020cec3ef07da461c22891a4831b262c49a818d0f7a263c0ce85812846281485d860f132d06763de898f033a0fcc93b419d86c206721f9c7bd033a0da42c886eb0f7106763c5922f0bbe159c54e418d926a06741c083e30b4e0fc41f68aa9031a232491b8187015a0fcc25f86bd12da50ec4f843f387c606741c0893515520634468888315a6292c464923723c6046c3c586090c02006c00986130b1216ec3a18ac32aea0f3ca308a2d0742259c160833f1422387417f81ed26c906360ce838107c6169c1f883ed0ace2b440c685df073e2b4cb4f887b015a48dc8f1811b07e6136c25c85bb0ada2b0a1f9c56707da0fcc2f485cb0ada491c2464935833a0e041f185a70ace24d40c68ad3110221dc4bf498f9bf256924c5d1fb10f206741f183810ace2b4c0c689358f7a24d24bfc5c712bf137c2f4418d87de0fcc5688a4b0bbe05440c64935833a0f242f281a90c1f388449a814b029258220ebd39f119106764c7860f12be06744c581d705620aac4bc897f1357036cb3941d78b8e008400d80e90c12180400982b10556075c0fd89c3136e26ac4da49c385560ac406c89c30202392440283ad246e50ec4e849c380fa270c83a83db0e0e3e6a4e1c203040e0374383906a931711fc0cec1a10339257e30782b305520abc4ff89d91356262c0cec179033a257a4d5d0bb134b20ac49cd237287524d600d80211247178c1e287af2b75183e4c7893f05660f8c4b6802100265abc064894f07261f141dc878b12460014491860f0c1218041f7801b0026008415882ab03ae24a4075892f03f6093c05f8379134a077c49c82c1126a06fc06e90011fce1bdc2679006934b40447f49013099e1bdc80b499d840a425a4c7c561131e5abc3eec3e30fb9263e273893e92cf0f8c4d5495f8f163d7a34dc3ef07e615022aec3990d761e72245c39927590dde34d80250036004c010855d14de0e044b38377253e37c491b887b2a5a2b8c4af83a1074628343d789a486ef157453783810d360ddc1f883ed091656940568df903021ef491b8ae310f654b23edc5bf0fb5257e2ae83cb14dd255e43d8e5490bb08ec070885c8c571f2c35d940c8abb157456e82ab141a18ac513838706ee0acc15896af1392259c4f68aa328a202d42d893f291d71f2c46148bba43a51823fac3910fe9191e15c8759278d0dde18c864706ee2b72323c11b111a2af40918646911b0fb41f988698b7a14ba407c72b0e5a28723fac2c106760bf23efca81017e276a3eec4e712d91b9e1f18ac28d471bdc0684641ab7a49f440e43f981ae0eb472442ed89d617a20cec0b314de0c641768a750b7a15b453040b3833a02cc0d383ef07da13d4238816f0d4629840b486e70ac6299a059c19d09ea0fe43e185db1cb2185c18c80b307022aa432085271be225b2320c39d07421ee43708a1087f306741f783ed09ea11c430086130c820fe42dc85b50be21d0c1f18ac302ea3a321fcc3a507de0fcc1f1838107f2174c1e78879121a4f849dd874f0fbe2b42107c87f1092083a1fcc7c9033a0fbc1f684f508e20fe430086130dfa49dc3cd816f072e1a8c3a447db87e20fb4a14464187e20fb41f18ae90b724efc32089f713620e8ca7f9429155d19062dc878907e20fcc32047038e06133c26190748e0744ec26290788c2f16e42ed87bf0be90fe6381819d86321f6c0ce861707f21e243ee461782f2) (q (ReplayFast.packedGroup 6 0x23740e186ff1df63b020e1c64902e707a442088dd05ed000600981750102043c01b808d0dea000c3c18e111c06386c6ff83dd035e1934311820505ee130c46f88dd1c1a49d490688410fc204e46f9807302e602b405081e7000e000403081c30f7637ec1c2910f1c4608740f2827f043e09ec957815d0dfe10bc70c860b294e4d1c0248e0a843f1e0c3c58d731ac61e9c36583cd11aa21e43888814843b0e1400381af03c20c3415c821d2df61b5a10ec68b0d0e3dba0f3c0031bfe081432682f711be48340b9807311ba2104311832d03d209ec18293cd255e388c97081991bf505ce0018dff1bde00d437f8e1882730a0c02f832c810302040b980811e8a00dc04686f51eb2000c75e8edb0406043c01783fb1cd20f742cc85870dfe3d540f382af027238fc25e80f90926096459241398b32161c95f81390199079e3c4878b18ae31b46378b0d2cda03e4a22410f8102043c7a2845502e705d470a410f82ea1164998408d806e1bd4040908b011a3d147ac84c31e650236040908b043205cc001808d01ba3cbc7a5810f041238440f3880e821f1e2c63786d5099e30ec1498e64811b0204845821902e6043c10e821f0222023210fc00309863b1470d8e4501f209d210ec0030b32163c2c3878b0b2a383475a8f39041231bc36a84c718760a4c730410f83ce02340878f3883cf01ac46b8293103105ce8458175226e3d1470a843f1e6505b62d9969e82c32c6c06c8bb281031c1401bc0031d9609cc7a081611ec600dc0b98e9101023cac31784351da2221c866816d1dd201949498eb90a72079c7bf416d9e1609cc7a081611ec600dc0b98e9100063b2c0408f2b0c5e10d47688887219a05b471385170b2a161c29788250c12087c75383ed1b6505b60018ecb040648a477497011efd020600982731e8205847b1803704023c2c31a92e51efe19540b98e9100063b2c3c7878d0b1e16542aa853f0102180454288970c324b4c3308ee904060194713816d1d4e0c3c98b408182c23d8c1398f410876150a01bc03702c23d8c1398f411e16163c3c5859501020874221843b1c4e3d4411a8ea50ffe59c427985550ad2379210ec4351e5502060b08f6304e63c2c2c785950102151c95181e6810309cc2c785950aaa3dfc040803702c23d8c1398f411e1608747538f7f06d60dc4221844b1c4e3ba419c8235061e314a10ec03702c23d8c1398f411e16209477487552486210c9068443043a389a040c1611ec609cc7a085390102079e3c6878b0cba1db201bc1611ec63c2c3c581e70a7200dc77482212b2e3a6c63740379e1605847b18231006d020629f8f7e806f004c0b08f63006e3de432d81e70a7209cc7a080031d961e3c3c687890f1626f46368c6f25b218647be861b0c6a3cac040884324860c143ae87771efd00de0b08f6304e61b1c01b85438e0e3d420f3c1611ec609cc7a08f0b0a8615ac7bc86510c02226c42386091dd201940f382310f161b5463746098b1e165441285568c034a4c2118ee900c62094753456b8026150c0b08f6304e63d0478580031d961e3c3c6858f0f12165432d8231137a31b496c86191efa186c31a8f2b010222549498ee9104a5c042af4081807a49d490680810e66070a2a1c1611ec63c2c1188c6882c315ac78580031d96058410282091dd2087c713416184e63d042208f0b0f165c0477485430ee20c141938161149d150e1398f410882192c29c8543252515ae3be8f7e8a87000c765889911c20bda139c56b1efe163c1b583710b2a09cc79586011d4e15642a1890f1dd20ce41878d6f089a113c7b189031c4d18062b58f7f0efa4dec7b142738ad609cc32f86011efd09ce2b58f7f04e618063be8f6284e71e3c3c6863504e62e922b5cf0b0f1a1e2c334910f1d4e15ac7b197010a8e1db4774853900c218043048343260918261828f0b00063b2c795862f263a05c474846018ad63d8c33490030f1e1e3403682731c4e18d42278f2a8ad719a42b58f9f1c4d15ae8878ea71e16000c765802f0412015c22c80890fe62104b8093cd1dd20c14adb4561855220022a3c78d0f16541a225c013036e1e3c3c68441086a3d8c79586610c6a186210ec0031d9610ec22084351ea23d8c795938928ca393c01a8f7282e73c2c00980031d961e3c3c681731c4e08241018f631dd208740db86610dfa39dc30c86350e0e3cac7b985990b0e3d4425b80f70896123c5b8451589ce0f52246c3a3088b0e042d39698887b1e243e5800506f1097e0df825e87c73ecc7db843d1f6909766c88dd31aa25ab46e540b385c647dc85d4021867e4dd2009c0b30042004c0d4418d899621d2010c48d004217940c6817904ba0e041f18567088a1e242de888d245e046c2f091e323d62204a968ad6888b1a6c56843f18702169c1bbc4e720e500860d183770d3600821f7c3bd02920cfc945425d8026097453d893f07de02cc1bb85a70b920fc42f488c71192243491b943b13b20b8c15289fe87e3004c26d84eb0fb6296212ec18d04ba0fbe009866e831b06341bb43ed8a8e3dfa12ec44504ba145218cc5db0f650bb61c0952c84fb0efc3dc402587660092009c2b1002506762e482ec819f046c0c240cb8f824182012c33b2515006e339820304124512009c1a706ee169c0d0801309b6069c1bb801b123e0f8c2e5896d1252569449a894e8037) (ReplayFast.packedGroup 6 0x25d450e8381149a279c2e886e71249293652585b30f0a0e041e481b5047647bc25388b310f221ec38f8815246e54bc08d82d3056a24c41a382fe92eb28742d9897512f647bc48d4a4b87460e840d1897a948f04c42fbc1bb036a17da421c68b13b6210c0d189a690870e044218a3f954a501c4b44a3b8dca1c2a311c71f10f6188c17f4a2d873e24bea928f6484a721e443d8815246e094ca3b468b8d1628b244dc1bb036a24ba345c89b074a28ec3458acc9477226c1d28381036a16cc50894cd0ca21c7c396811b1476287a508c3a50d15226e57285b3037206d451f89f3113648dc4808e01291222f40568699142228ba44dc38110f6518444d4a3f8b66150c4b74a3b867e0bfa516c381037606d45168ae5149a0e7c1e994cd10f61c7c3969237145e54bc08d8301072a27cc7b2896e945b0e941768879121a4eec9ca8a3a944f25a49c9895293b7176c4ed4a1d8bb65092508c39504f128361c1934d0f25281643d8ad293ff107c81e49f78b9654124f8c171240d27b60db81bb036a0cfc9f5835b125d27962d288bb870622ec45e49db8f8639624ecc8832cd927462d28238935b05e44d6496d92da252a4e6c3bd036e06ec0ae8e6a939316fcb58498587460e7c4c249c59592287c56685a50e5a08e24e1d52f137f046c9034843a46e210a4dbc37d06fe274a4dac0b5030126c62d288b2935b1e2c1e2924a932f55d472989d292ff068c4cc493987a624e443d4979910221dc28a49738aea150a4b6d4ff1249259e43c8e54929f53fc55541bd837a0bb24a3c72d130124fe27893b8925f0be40988fb092531d54523491f88d214ca487c90f14521cbc55f490f8e5a1cac50d490394461cb456c48fb92d21cb449843b7876e0e4c92548dd85c647c486e48d787460f2caa3887891ab16042c685eb2752496c4158a55246e38047b280ad13ae1af425e489b834626b2446c60b003213d45d2488787460e944d6484785724962421c87b28c1210627785f4904b004400f80c71bf246ba40fc3a3244d20662dc8e5909e61ae49eb480faaea2972405c1a313011ffe785924a8fef13cc25d47f3ac760f4a3efc35b065d1f6e35387db0f7216042c6927706be1a5a3edc35b06ce49dc2c286968f6b0a0c3da47bb8eca184a215c6e108551e9e39f936e8f432e5c3aa8b5e8f07040440585e88eef01d45bb45358c7a14d43aec5ed1f7d1d4600a800b01911d2e09d87590752486a399c131240d1c8e160833f05f91c663c285ab10991c461d094fe8dcf0e8ca3d950e8c8319046f8424b84965aaa36dc63325051b2eac188290a291a6e29f87b68d1b1d943af81c28d174eec337d1f105d9196e2e5950e8cab0e0c9e746518702207c1764637a46e2404ac8462382365b1230cc0d92af9184e2ef87b28c1348dc480952f24561e4a300c3970f3d163e2ed85b90f6e14fc3dc4587a75642ea2b5c65d0e32070a2a3c0950122009a2a1d4a1285914fe33192770d1a07a2225c68d0cca070a217c7150a4a1d2a1fdc38328c10fb647f890923f647ac0ca812baa5e39047004013802604aa1efc013291d0f760099658879b004ca6e43338026580a0a9c01302a50cb600995c08637004c87c430d80264c0a184c01326590bde00994e48507004c98d427f80264f9a13ac0130db50556009815484e7004c938423f8026510a11ec01323bd08d600994568443004ca20421f80264a6210ec0132139084e00987a083d3004c82d41c380261862013c013004d04e65d28605090d001e02b81070fee001a046c06d21410206109945e808b011495f40598086105201bd335066607da003c02f2621000601b8007000201643c6858f0f16165447d96e880b3422c01bc0070002070c01b84591c0d00de00380010006070c046803701021bfc38486f51dfa18747588e071d9e3bd478096ff0272016477d831b254a396c46f8e2f1dda49d49068045271502060008007011a19c400181c3046e0dc41b182f9188a05cc04041e5807e4afa09cc62302723c02046c003011a3ac20eac88315a5070e000800702d20dac1b8832f2dd205fe2c7878b0b2a4f340ea41738f1a161c3c485950e8a1d1c31f852e821f1d1c95d852e811b08147674007806e1c14003408180063ac478182d51cfd016e6e18d4d24aa36e2003cef90003000401b83df0be61dd2000c0370006020400086230c3a07a2000c001006e023437a810f0102070c0b9800700b20c14001805b03ca237447090cd066e08740bf8ec8843b0164001878b279a1dc429c929302fe3ada0f2c64d0ced016e0408037011a1bd40878001038605cc003864d26b608740f28081006e023437a810f0002070c0b980070c9a06bc02d88d4843b023408780810002070c0b9878b0eaa2a4a0f3c90d05c5079604680810002070c3a8817280b700dc04686f5021e020400081c302e6001c184830d0f061e243c587551b8631bc1ee8d8b07060f3443c805b198e0a8468c823f1029016e11e8814800f0c140e180031d563b840d6862303ca192417b800700b6237c76a93cd1dce1d4446a86870dfe3b7a0e1c003040e08247554173800202040878037011a1bd400181c31d8a3b84326805902e5070e0008081021e00dc00186490386079a0f4c6ff1d81079e0408001021e02340f2805702d63a5a0f2c0031d5600bc32492db05ed070e02c81e91082))) (q (ReplayFast.packedGroup 6 0x248c80e901b0e0e10dc810492382e214ba446c6030c2a1d22421c4e704ce50e41db84c30702169c00c801f2cfa27cc4d68e21072e1d3c4e98923026e052491e89d484cf099c42144c3876e099c01184c9036e06ec35c87bd098655a442189b7111a27a45118adf0ba60704a9696ad29fa282443c8ac914820f04486815d27d24f82446c2670f7a210c2f588878b920e941f848438992210a261c0230b7e1ae43de84c904ce520c3c481b90376130c03a839706f20e742f585c907e220921bbc38106ed130e26486030c2a1d243d1837b0986210e5358825a872275a261c4c30bd60e941e8887b246e50ec4cb89e08bd750e44f944c394462ae456f84ad8b5a048c32843b78a6a099eb5780238f12130c01183e107260edc1eb924b0b12503438082ab2bb238a2011c019003e099c29a8023078a178c2f5816b095a067a2f5c5350046178c1e28267098659443de86f10f7114d626481a88047099c01182a90a6a277452a8a010b4e47ba29ac4eb0a6a17ac4d589fc8bd72614a7f453593ae2614a8442678046130c26482b503521ebc13389dd13ae57bc4f942679086099c49c8a5484cf0ad41e081b70372168c275853504ce1bdc14f80d311e5099e0db81b51f12099c06e4535937614d41d289ca8047132400880190046007c03a89e9253e288c05c85eb14d606a441289c729fe06ec1cf83a1148207b450448259d9a208c4298385037e096c1a994fe8bd713240dc81bb07260f5c159843d138d130e0b784c302ea01f426485eb108620940818887153e13b404c8a7e910f13ac27480991511209642184c9100a48dc4438825144650ec4e94887953e27742d39476904b201491b881f870e37c2261c17500fa13240b785eb1086130c4e389c11372169c1c384eb12e9130e0ba84c28f530f5c002924a898706dc00881b5201e3ffc10290210e0e4d44378901f203a130c81245eb837606d49914535938e26ec4d989c113960dfc2d1968a8993069c9df87c9104a14d440c88430992180c00880230c2a285c2f58749026a2974091872f1fed17ae3d4836109921f244128535103229549df89d71d9a208c4038a17108616e43c486110c16185400f8487103e223427a85eb0dee29442ce911309fe29dc3b68a630ea627fa40fc4e1036a03740df89bb1dba0aa44fe47a989921f24412881914aa4efc4eb8ecd104622842d888430b721ea493b4535a77e13243e485b90f120e5c93b8f0d034e068c4eb894714aa261c1c5924b073a496a264c7c9104a4efc26482a907a621ec91b81a30a6a26dc40c95d9108637c44f38ff089931f2441283d310f648dc26483811be220644e044c98f920f4c0db8011003206d444391312206080c1028fbd22ee05a40b7809b26a24364859843322c6041c40f86590991221e3e48825277e0f2415a8a1d07a621ec91b8879036e06e40d18535136e0d2444388190776568c6f889928a6b0e5c29a49998dee185a4c2c3a50742284a4a7c5db0f71221e9df87c9104a27cc0d188871032253a29ac5b924ee1c0437e8f0d0c16004400c8023003e230cb2a8985067e05d430b9379174a14d454894fd146d261630581b70022006401181bb036a007c17c816f26f23e6cb288ba50a6a26f24a3c5910e0217d248cca4d2751243e1d19508876f05e43c483b68e63169432a4727870216c40c245f98d162b621f6c7310e4e17e20d5c68b1446243c1c083c90c0618543a283ed142a06ac1cf83d310f221ecb63890d1202046c9a98567145e27142f189ad07362464305814b02ee14cc04693b692330abc1a443ed8d16288c0db81bb03560ef40a483390e9e0fb44c289cd10f228bc486968087db159c50f41ab8d16288c487850b14520fb44a385cb0746169c48c8381035627dcb4f96c70fe6041c4c0c05d29d50fb648c83810356538c4e888ff121647ec441856715a6287c50a898513020e8c2e5819523c2017408383ec930b27341768a2e921f1a2c4878a230ada286a487c68b121e261456c490f921e15b41c08abf13ca53344cc83a5073e2b1451c8567139a2aca4c2d2551571188e1c0839f15a6188ca66497f877a5502494c71f137d226ea0585f4901716b4328468b8d16182c30a889b10160cfc4bf89850e661c7c4d3876f070253344ed8928934f1764af849858d16226c405833f12fe0e0430186150e86261455f85b3079e21ec91b8901030a046c2fb89e123da289a4c2c6030c2a1d0c345889b10160cfc4bf83810b5a0f3c43d9237030a046c2fb898513de47b44b449858d16226c405833f246a25fe0d1898492530e042938a3e9017180c30a874513e2243c1c0880b157e53341d1897e90170e044058a292aea1186aff923706a21182405c381299a49541d1880a9137226c34581bb0346269c49488871dde26124d3c381134e48944b449298b66180c30a874507020f44459887b121e48dc4e1489b8d160e040db889b06b60e54b3381a3130a291c4d389ef079653fc43c8aa5121a276c57289291cf9291e0db868b11360d6cb3381a3130a06d42d9838107a2188c459497b8e0209e24bac843063e061a421c0b5016e2772345c8430d1625d40d18a1d149616cc5268a4712f64ea44954a47a17622cc38f872b128e291c4cc4a4d870251ea4f3ca011326035c4a549758d16210c50e8a4b0b6625d44e791ed125525d634588430346) (q (ReplayFast.packedGroup 6 0x395443d9237287625a2073c97907a502be057878b034a0abc15880230c16180c30a81bb03ce27f44dd80e702f20f141ef85f71466077c50b8a710c0606dc30a874506921cb489645f7834a0ac40f380af01ce273453181a30ace29aa073c1a5055e0ac40f389bb13fa008c538893b015e184430586030c2a06d40738987075a035c2fb81df14660efc0d4838f11aa1f0c3dc906d0de226722fbc2b1036e41ec3e181a883cf02bc0d282b100461a2c0d48381135a0e540f38969141e17e4261c3a107e3169c133c97907a1079e2d981e712560e8413341e78b661a2c0f38a090742240c45941e7870220da057c1a50562008c0578a77142625bc57284a7110221dc345865b15bd02be0d282b1015e27f4158802314e2079c1c785b3127606e40da8a55235e37c405b88271cba242c34c8279072a22f450b41e78562008c538838f055e26ec49d860b002200640da86bd05c6244491b89011c0254bc88880ad02361c7c2fb8a17101e27042dd94f10c6e026c5288ba514c606ae041841f1f3902be011898503ce02bc3458ad90b920fc2057d66d10f6240491b8879121a0e0c01181a5130a079c3c382512a123804a979111291202bc08d871f0c4a17dc0d582d3102a1a2435288e505c6212a0f3c02312d224ac25381e710f10f662da84f50be906960d283db07c23c2426141a5834a008c30a86030c22182c0738011003e06a4063868b130e24ec53889d713fa035c7b280b51fe220743e191fb23ea29da0d2c0110032007c47d891b034a24ec4eb89fd14d6031c05a80eb01b607047f887c314ed06960bc8011003e0f841eb83d9034a492c063896313d202d4727491b91f6246c0d088249237068449d48fb8046004400f962b124224c41d080c70b4e251c32a869911f6008c49889210b4e246c4a3c96923de27ba498c921004624ac48d8a0e9243008c3458a0913d2258c03a83c903822b7c1cd89ac92371694011962b0b8e139c83983a12872273a47dc5a50bca249449583a10b8e195491a90730d42254c9478a15129520de2d2865b0b8e139c464907312020e844e8872d13f11ffe1d087a98e5a22ca32dc5a50a29130e1f083d707b21ffa222d1fb0cb510f69c896a887fb0f0c4a7426792d223ec459402380460ff41eb893b04ce0ef41e281a3126e25bc4b1935323e20f4a133c02307fa0f5c49d839d04ce08040db891b070210f449b8947077e25bc1e8887923f62434ab593d31cf910f601183fd07ae24ec1c0891b073a0f2c43c890d087a4f444b7443d87fa0f5c011891b073a24ec1c083cb10f247ec1e190bb12550ff613382a90566130c01182af124a24ec1c08023127624ac1d08019003e53fc1e5894b10f247ec07590bb123620644b190c50ace256a133c0230f1206dc0da892104ce24c421e85b9088a492c6fe883707fa3bdc3829276888b008c4908931088a24ec21e839d0f924efc786896c888b1e241f087a8887b24c40118921037206ec22283d7087911164988267004624843c49483249611140d4493184ce008c49081b7002206ec0da801f06f60f641cc839712760ad449280c7126206fc7578fff017e252c35c90fd04ae20640d487af1c3a25bc49b83a505da0ae486f4445878226b41de892b126e077c49b896f0c1606dc30a876f0eaa44ba133c02307b624ec008801f04ce2494063802307a621ec91b8ecd1296206435c8963140253c42b6895284cf008c1528267277e24ac05689630742111250ad4f1128528062b8894293ff3ab4025853293f737c4a1d8cce82cf14dc0b349f78b7e1e8a1e6c1cd079927ce083805d0fa527c6163940e820b041c08243118b1a162c86183112a9d279e2d7847d0afd279631986310f3520e63e185f48c53124c314803510725b724e9c5df13a50c4e1be831293c30e9c8b449ab89ce26aa49fc5bb127d20663e488188103000c04049dd82f239ca2f6c4430bd9274e0a895cc933f000c4cf46578b6a195a3edc7bd0fb515ae0dd856a88570f0c21549cb8b6a4e6a134c39704d1271e31992bc85ef0d9c17b49c5836e5a3a358c6b126a9078e0d781e293871e24895432d8f120cb24e0c387243d0a6e3c5829a937f0df491e49bd8b9a546a368c3af0da126e60018fa685cb0e6417249b7868e52da17bc37505ed26ce2ef868d0f6d269e2ef869b87260ee434d499785921c7234dc7c10d36032a4c9c7bd1e1913561d085750aee135442f88ad069a48424c5c2c702864ae22c7c7bf0b1d25d605b8e5c928f24841a1893692271754a82488d8b625a7a421c3810746172c1f983d101ea47fa29ac5a70a3f0e04b3e44c98702048cb6344c38022007c15780c684cf06e40da83990d7609e2011c4c90f12008c1cc826724960ac4a41426787ae0e7429a83c1077a099a1dbc3812d8d099e1db84c300460e640dc81b50d7609e4056851f04ce27f4a7e89fa84cf099c171451f888a29da133c913100e099a1dbc4c909862b7c03a8a2314d60df41e58879121a0eda261c02307321e2426183b913161f04156924b235e001472680b71381130e0118399135a14d2011c011003e031c01143b785c62822133c4e70e2d008e13384c3076e008c2df84c90c160064421807513d2288c35c879b016a2234a788a89174a13944a3851f205605ac4ba8e9d276e40e420f8ac892eb17842f18ac92d5a2b7a4a3c4bb2a7e) (ReplayFast.packedGroup 6 0x24b620b89ca915722ac2ed87c328460ff44a389b312fa247449684dd130d251e4a38944915722ac4e149278f9217d2455c1a30f0e253c1fe93bf0ba622ac49383eb07d226b2455c9b31155253e0d183fd13aa26ec2d7878507d60fa44e685d7129d22ae549898d074a036427088aa93c7273c4d449d98746273a4ebc6690605275654689b312d527364e6898c939f036445549cd936624724e1c3fd13772a4c4d9897092fb0e841d1897c936713a421049a78bfa121a4cec5d710e9261e07088aa92ef0da41b0858e914f0f0c2c743fd89ea0ff241cd37f247d0ff641c83fd07d60fa40d1891d135216e430b89af0f0e229c4ca87c90bea37e42c5858d0b8617644bb89bb1366266a453c947114d254e204942a929705743b495ae928f13842104839928e0ff44a581a3107226ba4a5c8a707fa068c4cd937f1c2d23ee160833f1ddd20e62ed85b5107111ce20088fb0e3e5204b5f869908e6430a4a3c5b30ba6254c4534933874a0e0c3288929299922b6450849c914f069c1fe81a313110ff627a894b115a0ff430b89a687fb252c1f383e91266185c3df84db09de261c06c894d0baa251c49683c307fa163c363839909a2249cb2188a6930f0e8c455442187ca0fa4a0385b1084122ae1f383e90baa22ac0ca4933874622b44b885d5126622b44a580d9275220ac41792370fd6261c55687c91cb23c3435c88190b1a0e5ca7980ad14624c4c5634933915a0f9c1f484db0baa25c406c88ab275122b64a587c9133a175c1f383e91266136c27788ad129926ce2d692f91ca524ce49989b30bae0ec43c393a9105616b448d49b3929626cc6fc89330b7217d42ec858d0b160ec40d389bb13c6297c4e0d1fd275126ee200954f218605bcb48943c9367252c4ce85b90bea176454d8a97034e230c52b96ad143124ce4a585b90bea16344ce85d70f0e0fac1f4894d1e1a1ae41cb94f312662554aba85ad25f126764a5899d0bae1e1c1f583e9277e249c4d6c5b125f23b324cec0d90bae1e1ca48882b0b62246a4c3c3e707d2138426948ad81b2134c4568833292125be9c2849892b70fac1f4857f1066064a4a5c94b12de261c4ad48418b6e21024c3c5ab0f0a0fac1f4939311fe175443a495b92b616d44c3899d09ea17d42ed89a7834e29e24cec1a70f8629e24c3c3b10bae1e141f583e9034e24f42d992c3275126163b4855a929717544a5497987d60fa42bf8833104e065407a818692df16cc1f583e90f0a17542bf888307f525b6241827292d30e8c1c1878507d60fa42d992110afd258e3c283eb07d2299449e85b30afe20ccac1954314f2274c51a48afa33e22ba4adc1a714bd254e3c283eb07d2253e4ec857e9297069c4b58a73070249aa4a3c5d501c20f9c1f484db09a622b441990ba89ab17849db408d8cd202321a6c0db0742139c2e384d520e614541a693f1118d250ea46927292770c340cf493989be2e0a49bc075172924c6b118dd0904b377c6f492551ac10ed64128577076924ae0ce8925a4da207a490c3a727ed246e1f483eb1099240e293818091f716eca71911102362424a2e92dc8d5b1ab40e148e5acfe4faa254c4a92c8123562d293a126a5233e2f485c90b96212e2b68c20906f0d4c12b9698904b0ebc27386d51cdd203e1d09072833b168c0ce47b586fe59f23bbc7771a911a6e02595808d1b0d94926468b8c721a3c0e1401180221a6a344c011134d19ce00889b28c6f00443da45478022151a225c0110895188e008868c8a7f004429f458f8022163a018c0110061004e008801287bb00441ee461580224fd2199c0110665054e0088152865b0044196431b80220c6a186c01106190a0e00882828c2300444e1427f802209fa13ac01104e90556008815484e70044139423f802208fa11ec011047908d6008823484430044110460b8022233a10ec0110439084e008821283d300440f441c38022070a013c011004d180e09885f9927e164caa745f7837e3a522f5c6d510b916462df95b2820b146401c810484cf0e8c32a41e78e0a55da0ddcfa1037645041018fd6837708241028fac83730e5c3a441b7a6fa129a0d2c3690b221ee2057d02b22da124c8bd4023a262440c1018fbc803f45dc89882052205006e46286a1258d006600d867321e6081c88d40118022069405782a50046006400f896f124a59b42e9887b110248dc4808877118a252c1c1868b12c616cca97911111fa17a408d871f12a64a3c7a98942803f006400881a5015e0a94011868b0b66007cb3683a5110247b443b865b13d1007e2f58ade803302bc155801914d6004453b82a513ae24ec0d28f65103a47ecac181a3130d006605782ab054a0062008c0af054a0aac50e801114d60066412893a802302bc50e82ab037206dc37083c3053e007c00c80e90332008c15294830376182c3c586030c2a0c241cd89ed06f606942fb85a50022275449281b5873e099a008c023034a02bc15582a5143a520c0dd860b0f16180c30a83c30612079c0dc81b70dc20a7c00f801901d217dc0cc839b13da00440638709036a3a4ca1c894b126e0e7c311923502e2254cabd8a008bef258c03a839a834b02bc15282ab004625a453889ef034a287449c8ad883cf06e40db86e107860a7c00c801f2a0203a20d2c02315ca02bc155802314e217e405782ab004629c41d282a513de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a9e45686a691af22b44b848af8ace0042456c0110b4e22b23f7c0110b4e1fbc456c4e7115d1fbe008856712b9136600885a707d60fa42e49449122220ac46485e9137622b446b85bd0fde00442d383eb07d213644139449119224f40d087a7130615c4b51898d023653dc4ca819d123924f63f780110ace244e0d089a091af1fbc46b81a1115a00442e485a707d60fa4a2488c90bd21e1c430890909b2209c4d48571071e1274700911111d2263408d871f1ea6265246bc0110b92169c1f583e9289223242f4882b122226ea456c7ef002217242d383eb07d2512446485e9105624440d089bb13351fbe00885a707d60fa4a2488c90fde145449e47ef80220fac1f4944910f60bb2065c0110b4e0f941f486990d76032a3a5c56d158d1a9e008856d12a918ae2de821d0f35136600885a707d60fa43c385c90afd067e47a843100e637aa065c9f5017e3b34456882280230ff40088ae10ba60ff40658a6d00222b841c083a509b254141769549026e21e436391fb121a067ca4893e1277616b42d985b101a61d3c3aa8acb15762b6c5508a430ab642ec505924f047a422a26cc3fd019629b40088ae109b221e417644d987fa268c0658a6d00222b841d2878707d60fa4486887527c24eec2d6874f0eaa2b2c55d958b148512761f583e912d1032e1fe896507fa032c2d98adb0b625abc55040cb87fa0fa41f5801115c21e1c065857f10660684ac189a281970ff400885d315c100461fe80111576032c2b18aca80230ff44ce8adb0b7a136453683930f821e7c4618735144a0ff44ce8adb0022178c4d187c107261e7ca0686390d32032c56583e507d25abc31586a7047e2a844f586dd0b6202fc31b849d14862274435874a89b30ff44ce8adb0b7a032c56584d914861d643de88c3144a0ae49e389a31c420344aa98663043a1bac3cd47ed87022b4a26cc3fd133a2b6c2de83fd01962b2c2e6899d15b60f9c1f487bd0fda47ec93e87ef134605240688deb0d8e034c26c47ef87fa0e8c9d489648fdb21e41c083fd0fda51844d147ed87fa267456d87bd2a020b94505958913d51f6e1c095168c6316c405f83a32d3d147628294e08197032c1fe899d0f7a2b6a065c3fd0196177c3db83b914da38844d183c328fe282a1eec78b0f7206941ad86110b3a033e347927681970ff43b48a430e9e0f7409b80cb144a267456d85df0a3a2aec3f689bf14d9032e1ee854d0bbe0ff44ce8adb0f16032c0678abb0b7a55a4a2988d70c46268c34781790b39032e1fe899d15b6177c1c0838b14da27ac3e080cb05170a2c36c8622819f16b41fe899d15b60e5c1ee85530ed2290c3b287ef0c460884318879d13ee1f045508a6d073e5a7c56994ff015a21ec4f59237019e1f6a3f7c3dd026e0ff43b48a430bbe267456d86d9019629b43f7839f12251fbe0a589a28c630f941f3863b0c6246343bf918887bb0ff43b48a430ebe1d944ce8adb07ca0fa44fe8abb0b5a0f7495386d90c4614745128397051608844f189eb0f3a16fc1c58699154202fc24e9341114514762d6838705721cbc09187ef0a391abe15c95fe87bb0ff44fe8abb0b5a1da452185df133a2b6c0658a6d07020e7c1ee85850b7e2a841e9969f29fe21ec05689eb246e55d40c28a2502361f6c12386af0d2d1f6e1cc87650c46088436081cf29450f761fe85df133a2b6c0658a6d13fa2aec3b48a430eca1f6c311839f07fa0f4c43d92372aea28941ee86bf0d8228223edc3fd133a1f6c56d4a0993d653fc5504a018db21f6a4fec3fd13fa268c46bc3fd0bbe1da4521899d15b61fb453689650702235a4fec3fd133a2b6c2ef87ed14da1da4521839f0b7a13fc3b2878b02f237ac2ce89652a122a8426a848100e62e9410e815893f313fc2f1855893df1da4215499d87fa25941fe899d14da01d441c8a24933b0ff44ce8acb0b661e141f583e90342268c2e8887511fe259403a88bd144927363bd87928a3b0f941f581230a3926761fe899d1576274c52181a113460ea44b28075144a571491f499d87fa49544e68a24833f0fac1f48787133905562f08155033d27b6123824523ad27a631c874893c71ec429f499b8ada266a4ecc567159d27566f584d500e6029c18680ea939f257c4ca49cd80ea25924e1c6dd0f7526b61e28769174125be1e290c492c7171c26948ab89ce278a3f6c5bd002113760ef831687fb069c26e88ab07fa294c2b48a6489a31fb426844dd834e22ac4b18a7909ba068c49e898912de297c2d688af87d60f9c1f489cf01b217541aa88ae92df274c4d68a3489bb069c455896314f213744ed8a5689bb069c45583fd09ba294a4b1c1a71156258c52b878711560ff452981a3127a262427485d70b6225ba4ddd403098e52424b1c8ab034e174c2ec8e590f9229cc1fe8a530a7215bc52f81a312c626224b7c3e507d60fa405b896e935f12040e149ad8752273a4b4d52f0b664be24a7c1a1135d22ae1fe88ab128a0ff445581a3289e2632494c901246e54bc494911092671f2446148ab8346253c455899509e615bc2b489db133626844d786570f9224cc4d4494f929e17544d6856f0ad213cc4aa895d0cae1f244b4896a9367176497349ad9156253c4a6498784e6009c207852e92fb012490b494f89ca27624a3c7c91cb124ce2d98932885310a494485fb0016105a455c1a31155) (ReplayFast.packedGroup 6 0x1364a7f8b7e89b30afc5b483a5165215945c88f0d0d720e5c5a683b70236048c5c385f909b115960868afd0aca2e4c0688e9316fe0e2c2d386e1167a0afc5b483a1094e26c439890732dae1c7c34c84db09c62e1ca408b748acb3a4c5bf85a7057e2da43da84e316ea0b4e1d285a72cb60edc398851902361a642fc8b86857f04340d08afc821b15945b48381074604341698399057e1a7c453947d16791a7e2b288a88d0f0a9459e45658562043229fc87b07f50b4e5c882d3167a0a9408642d3821a0ac416944d98ae22dd2169c1b716d104360868b6916520afc0c58213167a28740d44213874647f485d410d821a2ca415f8213171e172c2d38213171e5abc5bf8ecd24da257a086cb29172213645b485d5002216cc1d1878507160afc4ac81b7167a28745c78e55116619541db887910f620dc8fd923706b206540c98e01021a0b4c4c044d996522e4426c8b4d0a7e0aac59e453f8f0a0eb485d882b23f656d4aef44d9857e062c26c8b3d143a204226cc3910f0a0e2c1d6823b217620ac1ac83db056e39e215fcb93057e02cc59e442187621e1c8fd890d2a4e20521fec391058239e401241d383a647644ff43ed87064e1c8f88ad2857f0afc5a68b930bae0ec44ac838707fa2e3c2108b6907a221e443d91fb121a48dcab594910f561eb4aba805d0c9e2e1c1f68b910bae0ec448687ad0d8e4efc3e48b2929fe2dfc35c8f0d049613cc385835b06be18ac33095a287db00441c383d110f648dc2d988b30caa3804a978687013e1f8c1f6442187fa069c5c743fd857e2d341c38b930bae0ec41558b6907a221e48fd890d29220ff43d642bf972610845c782bf17220e5c1528b2907620aac3e48f0d09b10afe1528b29059e256415f82ab16d10afe00885b30716175c1d887871caa195445988790d3e1a7441b91fb121a2054ab587ab0f5a0434a93870f0c9e0afa26ccb7f29fe2da224ec18b102110860c585e510210ff626383f287d7068c57e43e980221cb402e923f29c62424083811f23d604fc70092c1102d009641589111cfa55ac3a7813700490f9e2d985c906ab15b42f48b870ae2136c2398b74860f1f34ab48b8f0ada2e1a151c7f5169906d63de848a81971014a1e40118022159c18380cb01a60ff44ae40cb860e00442b382a314ca0e041aa80cb0b4e37ac0a4895d036a28f2183c355019600441e283e707d20c1c5cd80d321890c1e00885c708420fac2b884df128a2534183823d12d510861aa80cb12de034c1fec01107ce0fa429f43eb802215b40658355078a0f9c1f490c507d625520cfc669033d0fae069853e86ab1d2c26c80cb02f200441aa87890b7a0fac55688af15aa178427f859d090215c454992cf02b21504334821c87d713641518a790022137c210897086ab0a8c26c8a79070200442d383eb07d22b9c3c28355155a12741fe435589b20d54573453f89ce2e6a24ec5c700210ff643a83dd903a231c47f8e0111d217a21aac0110b8e0c1e1c787850022169c1f583e910ea127440e88c711fe046c70085e922221e5405684db0e3e1a6418340cb819600441aa856713410d5606582a313120f4c06580110b4e0fac1f48881110621dc2e3895f0afe17a44ca878509c626a44c6823d13350a8e1aa80cb034226a415180111336159c2de868913410d563c280cb0022169c1aa81a1133613fc2b8898d0b8e127448d811b1192553c4e74355915e032c48942a3819613644a740cb87ba00442e585a707d60fa415180cb0f0a0e3c2bf8861123620cc41389091192061c88887950bd202b447488fd0d320ff426d8a9714be1ca43e294232176281a065c2a3019600442b68ac08547032c008818b05461e141aa88ab12d50a8e06580110b96169c1f583e910c224242b282a30e3e444429f853913b114fe06583e907d600442d385cb10c224242b282a30e3e444456784ff123623242b88a8d2a9e14fa2b2c0110b96169c1f483eb0afe209c065811b093a5a8c0988a2a854700442d385cb07d20fac2bf883307ba032c29982a306960e041c3838f12b629cc51581370fea29248738acf068a13fc2ef92e702ee02342ab42a38a660fa41f580110b4e172c430890901960a8c34c94890d4e2a9c2009325151a13fc2b28ace8d4f00442d385cb123623244af42a38022169c2e583e907d615fc4138187015a5a1c48d88c90bd2136c4308909019601fc15194890a7f257c55342a38022169c2e583e907d615fc4138187123623242f480cb09262a9c1fe8a570a7e0eb450182a313be3d944a6453f8022169c2e5891b119217a44bc894c87fb0fa41f580110b4e172c2bf888328c10f7606580110b9613642d383eb07d22b9c3c2838f093a15fc430891b0236209c48488c9030e44443ca85e9015a23a438f88fd0d32136c5568307158d032e3f786a709fe16f41fe80cb0bbe0f94a2986310f3e1cd429f86130f760f7229fc53f08961552318c5df06b60d843dc944d0ce50f962ef84ff0b7a1e243cd92770e760d6c1b0867328961ee2065c6a707fa16f43f780110b9613642b88a9307ca046ca7b8aad0196503493b8a79073218c44fa40cb89b2032a1f2c4d9118628c41c385bd0022169c1f283eb07d2061440e923710ea21ec1aa8f291d1e0f3c295959b14f10ff646b818b07fa06a246bc4d90f82235a456c63f08251d2e26c874b0021)) (q (ReplayFast.packedGroup 6 0x1c7c10e8e9503ea06fc19a834318fd1446aa28f5306ba36ec0f6808318fd0fce03a8d5b06fa036c1f98cdb0a22379436a848c8a231ef406886c709190fce1d08399132623dc6f243f1869a367c080810d1b96138405b9407103a208c8fd88070e2e349c1f88de50f5e1e521f8d407246e21ec03a95c71ab50d360d483f10a2204341f9834c899353c449f85f92d2225b21f9c5a709ce14d21a6c3f10a22040408688e90f7a1ebc06886c728720d3464843f182020fcc288810d054a0e644c984c907020fc229ac7a50f6a14d226cc8ab1ca90fce28883f3110e04321f9c5110202043426c83f311d214363d781a887e7043446b80cd02020fcc28687bd01a2139c37b90448a1b373c26494ff19bd1366152810d02020fcc27385a709b20e0428687bd05ca16f446544d98b4e34741c084d8919715b448e47efa46e501a1f9c3f309d6304c3f78d1c8a23040408685111b1e232c49e8da306aa0a94684493d8f7a37e446542d190a20df41d0823b05a2577a3cad5191845144608681010b4e145446388c9246e227c2e385a7016e37c440f81831dd6230423e834f1a761a6443a95690a22365a1f9c79507e65424609491da4fe348a458c37f244904fe09f8009a5a60022453c3a50b4e47b229ac53519bd07561be81d4905345fc3d54101923a069c48e8101105233740868da1127a30944538de70bd622c469448a7820224f448e88a713b6373249ec1a3123b040442cc829021a378ca1c8cdc905320a40d38858914f04046128da10702287469483a124b6043242cc1011b4204040868859289e309242cc1a310530ac44144843870e061a414c1011bc604342898da08fdf172c1c086e68a27169c07341018202069c28947e38d3254fa39dc1df10b1144e080810d0a26287439d83830b66068c40791ed07a221e48fd82a50e951cee0808513143a04346d181a317fa560c41592371eca0a9465b45138202043441487e30992144c43c91fb121a068c48d873b10860b8c5e947e3821a0e0c0d1879513b61fbc93f87e28fdf1fbc68e48299052368c6848101034602cc5fe48298202276c0868d09114e363a080c82907920402414c8290202043403a88391ab523a6a1c8cde905320a42d280e7021913261d284c882030404155882891a71f14a114829821a367c41488cba87232da414c2a50201075e0eb85148c3f23a44af44458a2a20a4aa142d38b4a17a493488c4833b23a40ce410191a604040d082d3021a01d46ad872d05621b4c66d42d3821a0ac41698bd31922172c2b68d230da60e34a1b871f0d3215c426d94811a250b4e2d282d309ce1112169c5cb05a511162f49437118e11145e041019b3e3424469810d123a367c2d286bd09ce036c28a96310d0e232446580ad246e240440394f12a5e22f488881011b0a046c69d871f0106187a48ec9ab196d246e06c947892272694a8748d3821a234c0d089131a4e372c61183ad071e496a489c10d0562235c16980d909ce1a1a474c8c9246e07f246bc0b7016a332a469cd8f021a367c68484eb016e036c34348b1943a18646f3456589c203642b248af87460e0c1e888abab1a21e2453c0db09c2218605b868689df13bca40474b8e962f02421d3a9184d20462e99548901f0e941d18c268d4b1a94473880e802300444f9412b802204aa0f1c01103c5002600880088fa700443e9480f802222c23fac01111a51f6600887d88fdf496c5e947e3836e304a3cac3a307422f4a3a5d58319bd1ceea4890bb1a551a1e8f38e008c3f5ad462e4565a98e5242289c4a72cda34aa286d67d1a5613662e3880e89930e84695448d874208ec78c8e5487fb0ae49d943ebabba143417143e7a9a64eca1aac4e707690c1e421848c85a72f4c4d58bc084830cec1fe410d821a2bf40d182410b8e2e3a120c241171e04341f542bf8daa5522151c3a506fe23da120c24105461ef45c982a30482169c3e58b69074a0afc2b68b870ae22dd44af8b7f0d7253c4056969e857f0e941c0907085470a8c15f8b29172209043e28b6905a62dfc26f873b0d0d0b4e12082a30f8a2da41698b9085472e4c15f8b290b4e0a8c5bf895f118e2434171868685472e4c5c882410bca0a8c3e842bf97220afc12087c516d23a4c5bf82d38b4e1bcc1aa42bf97262e447498b7f057e138c5ba82a305a62da2151c3e7118e0a8c46442bf8b4e17a43da88c711922da4151c90d246e2404a97911102361c7c9ca923f05462d72120c2411722043457e84c9057e2e4c17285bd170e034471086631bf22dfc2d3855d0db208844af8b4d2b7e232215fc4c90d0e09045c884c91bf22dfc26f83af04822e44264848b0b7a2e1c35d85a70bd2232491b9575169a0c1cb448b688483043457e84d91726159415f8b690e76090426f8b7e8483132415f8b690e76136c2d386bd09c62dd41208785246e240430f952f1c02444423d80ad109a53c42898b868e770e841c785a720e5187e91b89011c024444a4480ad0d3201fc3958b8689b30e3c2d382bf16d259f415f8b6909b22dfc30f887b2cd91a9e26f86d52cf51a7e1c7967c89b30afc5b483e70f8e59b2264c10d15fa2ca415f8b6909b22e4c2648b7f0e221596a808b3c8993043457e84d917260afc5b48b290aca2e4482e8397169a034471086630f5e1ae436c8b3d0c560e842648b8689b30afc5b48b29074a) (q (ReplayFast.packedGroup 6 0x257c4ac8df90ada0df415287bd16760afc5c643318b4e25348c04191818215b45a540c180b6144c0c880c10662169c28a88c7119247ec91b881f2d46046caa88bf90d96550c6ca89d31ac90cc602d80c109fe064428981790bc2139c2d38515119248dc480881f2d46046caa88541259e1074334923f1b261e242de859d0a6211ec39a8b9b01a6268a060c1910a260cc42e384e70b4e145446388c923f649f491b957507ce0ed406c95431b3a1f9c6b385df026e0302198c1910a26016c2d383870a2a232491b89012aea22ac0c380ad247e052c3618d9a8323144c02d84e70b8e169c2f488c7119247ec486927d246e1f741a78d3f0f1216f426b8bdb01b2550c0c895831a6204dc1988d4089af13fc0bc85e10b3a11ec3e98d4126a634c4a46815d01a6135c26a47d389fe25bc06987d28fbb144c2b68d388fa7258c20e8540869f047c0fe8d368663177c06041838b4e171c6f880b708fa060c1a7833111811b0e36185bf221a50fc04584f1097a12ec305826281831da4060820a8c230a943f787a2819f033c30846c18ed20cd226bc41d12c5047e0ac93e32aa103062ad86c7083a135a02dc5e500b6169c0608b63168a138c2e385e9119248dc480957516ce504c5b686c10351030602d85a704a21f744eb811f0b8e27641d196a70746030208fc05b0fba0f4c26d85a710f648dcb3791e3015a046c26f84e316e2270435e84bb00fe052c26a95af2d0e120401840c190f221ec8fd923723c20654b3791e300ba027c08f811d09be138c06089410fa61ff24ecc4e315ed275e2718b468fbb169c2e387dc93370a9459848cb8bbe27ba1f3cbfb2aea2f6a02dc5e500b606a21dac6cb17f5016e273805b09fe17840bc80010bca1b040a58931259e13544b7948d218a1d3c33492eb0fa20f04acf83b5055e0f9a360c1790d7616f41cc848b0f461ef40a584ed854a1fba1dac5bb2d721674258849f01e5016e273805a84730ed4465405bac1e0a942f2805b047213dc3848df88473016c11c814b07321aec360948d126256542c185930f46485cb2b84ec8d8313b488685bf2b26098cb2b897d097908e64b787bd0d8224c202dd60f0472016c351c7090d4508e62b882a50702052c2d3805b0d5625bc4cd80d3126208e467c85830b260f3c25e887f015a48ea4cdc76912d91b061cc85830a0a1e7c36092769263052c2f092cf13ae155a3d4c57116c5016e2b8805b074a1ea42b68d448f53169c2b687a91b6d22ae40f96a302463632276c5a72cca15c428f899a84730e0467c83cf10f648dc48089d9276208e21f3c5a7126213b41f385c911550f9e6ca8d411ada343c631881f05720f9a498c5a713c617249f08915122e21dc44189310bd1278e68089e32a1234846bb831318f1278e6aa927f19e90c4e0ef831293bf2d145b3925516d927666d7881f1a9522ae2f488ab1c49273e6ce8d4124aa36a24d2c9a5171924c62f284eb1262129cb084983881211d24a6d237120225344c18b8b2aea2d424e0cb732aea2d1a4d4c3d316cd26965a992551731268e4b7948d0edd26860bd939c933b4c340bb499b9b16346493f8db08e971d2c0618026932b2d9c59d81b71715263685d8b34931309fc0e181cf2995260e9248238930348d45804979a9da4d9a4b8c5cb2c2925b62ad936720a237aa4b5c6932bad25a62b68d0682bf057c0ab802692cb03645eb46e985020ce235bd2c51a7e1cac69c46ab878a1aac35b86230ce61ba49b3495d8db21a5a4adc56d16b525662b68b7c92ab117c0bb494f89be2df24a6cb6716da3afc5a249458ada2e3249fc58326e524f65b78b991c2e2e3249dc56d15f524762b68b6692070db4796433985820ce23a5c74b004d23a6160876b07bd15ee20d84cd0c6a18ec2bd48cba6a633da455c3af2d4120661e0893a901f4d8c9bb852c8fdf1e242f084ff2b5e135439a859d0cd21dbc10e948d090a43223dac1390b3903ce7ea909501e641123cad44d0d611d2e10f925289db13b4b234749858e0cba38ec5050e391c5e2b68dc8804305440104535829e14d2360c6c10e9115f6243860d0c0a1dba2b2c56d17f514d60a280268a2301cc01344d9856203ea230c38724b50d360d080fa849704043e580fb8202092c08693bf0f92118435c84f31e1a0dec1cb834d01f620644ed96b7015a10042b2857d101e144426c85348afb1d2c6508cd3105648dc9894565996e2ff46cb8da32ace560a29acbe307e6306a07dc10104961f2423086b909e65adc40c8049277e5a449448e590b8602b44ed834d1e1a0e5c0868535101e15942be80fb2da6186460440fb815a043403e809b01f60aa448d457d9006201c8fd887f2752571c5f14565984e36f406c95288a6b2ff46d18d8501b20ec4a9445118afa337a230c34d0a6a0434080824b277e235c2b2880f08c21444a8489c1182515966c78bfd0aca368a2becd5d07e6376a29ac1010496185c3e485b90dee1c0488992768a23332c2b28bc088c3373c6138cdf017213842be43f388c2394a1f8c7ef10f50d360d1824b869a367c080810d00ea356c1f8824b18460e8c9d491fb10f20fccae38de487e71ef46fc8e5519b5092e03a8d5b06fa0fcc69382a50f5e336c6f283a50ba602d4ae394fd0a86240caa4887910f621fc6bd85ad02361b1c486885110c6201c6eb814904964f84aae874f0a22) (ReplayFast.packedGroup 6 0x169434f49a989be2d924d1c4852d1925061c392cc8417177c10587691281266e5a180e11605265e021841a93131d8cae549858db2252a4bfc6d9038525b62dd840d0a5d25ae0b4816f281e1d2a3f3c7e70ab5253633f81c292970ee4339401f87b6007a4a0c29d066924763978c1e91b7521c46d8151130918b63c5862c90d313fc4344903884a19742ad48e98b024bb2460c5df041522ae28284a08ffb17fc92b47ef8ed60cd23f3c5050edd1f76334959e81570914055473d9dc63752308c7630385135e28284d683ff07fc2ab407b884e01ea2bdc6db0ab5147e84592eb0669055e0ab89f089af1d8c4cb410f821e14c20aac0d901b62f62007c01d001e57540aa40138562004a1e6c0432d2d0d3e8bb8fbd040e44c215fc0dd22ca0814892423da6f6155211cc40308dd060eb6a882a818330f46208ebf186d01c6500862303861b74309405b88b211347e0403788fa03846f640138bca016c01b82bf08fe03040098b650b4e01c42e3895f16de231c48682e3054a2cd2060c03700b6179415f85e503520a941a7803680e3178401b80c12846135a01bc0370026247201bc5e50352060c35e801300b60a9411e803709ce169c1e685c92c4208e201bc395058205741de948d067e15440388037038e4aaa11ec05b03060304009824712de0f1433982a50d7a15ecb074183854a004c0c180c10026179428f823d2c1d0cc6070897081830a94060419b8bc2052c40c40c180b60304b3a85e50fa2016c06085e5066206a2060c013123a179406087d10d761dd402d87e70b7e443439b873d0fba06a4278936d02f2066c308959f0cd21b0c2a085470b26030c25e47e78182004c0c1c5a70a2a231c4649237113e060c1aa83cd8ada3672060c05b0bca0f343ee81a90d7a25bc0cd857b01810f363ee85e50eea016c28f83cc8fbb004cb0741839a0e060c68247a78b7a1e9a3e9c0d901b62f2a3d8c46f008611da3cac5df28451aae2c190688cdf04c4aa845c1873e0e8459942e78ae22dea137d0bb1675004e152801304de179402d82bf0a260b9c2e04611877a23a22e0c0130bca016c15f81a90a26587c0cdc14b127e098c35e84f1286212f40cd936d072a43143a5836724590b9e3a782e684df179402d8013057e06a4289896f048e1aac137961f0af6188a123c2470d5115ee2788395039e100c33e92ab00d211e2276c56d162109be355814b12da24fc131943109e212f40cdc0c301d5004e2f281a90296016c9b685e1033613fc09892e70aae19a413783c110324314006800b0606151c00981770a663e0417089dc84df17940d4814b0bc2066c27f855725ce016c098839509ae59d43e882a1290e13b4137833f12fd13b60a585e125ce13fc2ab866912624baca4690c502ee567c1b296270601135e2f281a90662016a0cdc2a50bca06a428985a70336136c26b84ed0e9e5b0c4a2851f8d4606a2276c4db1c42169c28f894489af1c240cd42e7928a19bcb40419b8bca06a40a585130b4e016c0cd84d7055e08f4173874f07be5b0c4a242e78ab6521c276833505cd13b619f82e787be438489f91c7061e256a11ec5e5290606a402d83950f1625bc11e80d11c4256542bd85c10db225ac311930f0cfa11ba0cdc5e50352052c2f0948300b61dd426b82af079a1f4435d861109da0b9c0cd46f389be2e12173c2af02961cdc39e82e7012a024420d9335285e25fc3b742e78e6e0e540bb86c305ce1dbc11083bd2955066e0a5936d0bc20e547a396850b0616142ab8427290e109410f802712fe1dbca57819b2cfe09b405544ed82e205d419f86c32b3e13b2361c6690cba11da276c6bb072a5a142c18557084a1dbc1628301099a13b2308c6bb127e098c2ad9685084a088412386f50d2d0f7e26f8958879b06a4a41839512de0f143559595254215eca1789790ebe18441e685fd0cfa55fc4c443cd8ebe1ec41ca862307be091c48194a90d2e586c05383cc8c2305d4276c70508f1135e289961e892f188c30940c18f6203021f3c4ff0aaa01dc97342bf8b7613fc15f81a8869f016cb3a84ff0bca04c40a592cf09aa0a84a4383310fa20d3c13782c1067e3872137c669072a1dbcacf860d058a0c0429986e5039a4e0c22d826f0e150d3e96786690bca13dc2738931174a4bac3a880f2866313fc967814b09aa19a49b6839512de1aac3af959500e64aac10f89d5039e25740e142bf82f217843ca84ff0262052c9679247264a00c426a42a1a8b20264975428b874a0e7c5fa42438e9e25e211ec5e1078a1ef43db828b01a1064639588b281831ac4311405b80b603042d38191168a0e1c2b68b6709fe08f446388c923f649f491b889f12025a8c0c3811b015a55445b2847d09be48fc5b683990b7a14c4a1583f50812125c34c82bf15ea2634121827905424dda15fc5bd02f2052c3e984ec847b171c4af8b65023e08f45b641918bca06a40c882bf066216f41cc81790d76052c30842bf857e064406085a700b61bcc1a743b58b8e11f426f84d2869f171c27f895f069e2e0c35e85bb2aa253c409480c30a82109c4c3434f86fa047c3968a0d299a2d641d2894b17090afe2f281a9018206442d3805b057e2d441988b53047a2d24353899a866306442de87bd05c90afe2e3811f16921bcc4af41918182064419882bf1192234491b88832aea26a215fc5c70b4e)))) (q (q (ReplayFast.packedGroup 6 0x27865eb85670ada2f4c3d38bd093af159c68449d1821611fa336c33f02a21dac19a866d0ab51e5e20094f10f2e4b2a0c8c3971e19042e085819103422cd4a1c8a7f191126b61cb89928fc750e459d471b8c0e5052085ca7f0216064438d81a116891c6e085819103421f8a166c71b05990afe3848705057d1f8e4d58c988e83008c8bc834e8b33067c9809366821706840c8859902161e7226ac7bd1185042e0d0896f01a60a040a5936d0026178c3c581792b2a042c97387310e9e13544ea841d261e0bcc2cf899b0b8e2e6c2f4847d118e31644f08a1e821715b40858b668e7f3804a4480ad0fc51b563c582f30ebe188c241807f0e82533c0634599832206842cc8b6f0b4e1e741d786d50ae22d8c737856d133619bc5b3459994fe0d544d58cbc839716640e546a589d650da261c4f108e50cf631286a485470e5c2614281878a523446089ad0ed2057419c833d05010a5e1c085a7111a195424990728323064414b82a30e2329fc64242a383220a5ca1c8b30852f064414b82a307921e743d3856d1675130e39f954485470a8c009871085470a5c0c88b4105462d0c58d8e930ada2ce459d84c30e23159c08044c392de13fc08f8930852f064414b8a7f0dba139c53c4297832229fc53b83812872139c2e3865b119215b4647890113a21c7c2d283c920e60e7c64382c1067e387473c829729dd06460c884c30b4e1c4453f8b1c8e230e042e383a107921c441db90731692046c2b3856d13ae03ecaa88b4a854716944e641918986064415183c900261e762b380fa85470a8c36ec39714021ef436e80d085470f242b3856d01f61e9c59382a317191b7636e822114d61e7253ec5710ada36e20c8c4c314fe0642398c4ff0296135415092ce832329f41c185a707920e841e889b110f61c7c48089cd03221c842b380fb029624f46f588fb01a60e0c1d083d110f648dc43c89b10e6218943c283c9076e59bc0198a81164e2d6c11d869d01624a3440a81098212078a540c14b0bc24b9c26a82a1056929f653e8b2d14ff159c26c4a7d87420f24a7f83b71706159c2b8856d023603ec5bc9551171527f63e89184927b24f44fe813109fe4c945c24a7b9eca336253cc5a7070259f4a1c8c9694ef50e464a4a7599ca50ec5cc44c38702130a539c7670ec208d403f4a718b661e144b380852b4e5a7a4c3c5bb130d26be103906680ff12ec03f840d135d299e5338fa32232081c8784a6f86ba4bba536c39b06f129ae37586ff01a1299e533820504123eba533d14304063f62515d0fd1f7208248b7405b94ce016c5154a67888e114c22a8fc294cb3f342208fc694c7013420b45798af22f0a491c1712ba6248a530c7711437567c33484d48fbf0d743ef42c7858e04a49e04a078716281a436c35910da4eca331d06f0c6d18ae3de8a011c420344331862a83671ef45008a1b0365297e62482b918a9297639781232aea49849ff4a51944e08722bcc1bf17590b4691b9477030215e41684953804e09cc4a949dd88fa294239ac1bf18a901c650087bd142a01c433986230e6a59220d9ca010f7a18ac10e86b3036608fa4e1c7bd1386277251bc381146d29661c3959889374fb424d4127824e04b40134a1589fe285252bd5132ae906ce1419332836306c40d9881494ab1cb41c4843c94a70734013460f8c1e4eea38cc4fb0e3129462e69426949f16a451c458f872e163a525d2ff2a1d29262da8530948f278443c90dc8c130e3c3044a438d8e09f2520c83313cd037ea7480de947f1cdc11f495784be21444ab4a3d847e49da51cc78709f64e3c9dd4a378a4e55d251ac0bf22be3b32519d1e51d9904f6004813c827f16c4b3740dfaad6524473e810701be1d5409f4a318be64592517c755037928ae8c8844f1f991d7631e875c945303747e88209236d289e23c865f08e104ae083812a944b1cb4a6b4a23826e26ca143d3af050d287e5ac8cfb135632aa50dc5fb0dba18da505cb59016a32aa3e3c33d27d51ba62e387c712bd0d2e1ca91e886630d2c6f842459d9a2c9a0e7c7bd0aba280471080d10cc608820e3c4df0661054e0e3878b072a47a412283bf058205e4a5581cf039a0a0c0a993670dd237aa4bfd36724321b744bf436d8492282a1afc36d06be0bf216bc35705ad20de7668b2088430e944b3838329b6108441b9488939b0e0c1d2966d242621ec4868901139a5a0250cc39f07462fba50bca1717090fa691f88ff23f655ac1f49490942f50e46684a158b7a514c1f24a1387ea11c2507c4eb05a5282e1dd9290941302fc57643dd871e168c1ee48d38bbe234a143c3a703be0a1a503cecd017e0982501c7c5218127f65cc88c5165d1a5634a848682671d04099954c83ff07fc2aa49f5816e51aa4f9c0b7017e2cba34ac69506f1254e2de89529353171c4af499b89ce26a20aac15513351a9e2d186a68fb70ea43ed49e78f0a279a4afc5a312bd26163e2898480e31ef4038428b87460a2a26cc01309b1094e1c58252885f18fc21749f1874654124f7c3990d761e8a4f5c3a1074a0e8c5ec49e387420e945a149dd8f7a28041cb89dd0442160c3ce86b3047e188ca7046f389ce1bca4eec39704421e7a27ec3a109f90cc61d6833093b30c0434c8f3089fb1a84398429181723b72085c9ab196902f688880bd02160494390829109f9270620480508d3f) (q (ReplayFast.packedGroup 6 0x1e741ac81830782052c862936d033602f425b8175038e139cb0f41c7878243149b6819b024a02f42d384db080a289c23c85e705320a3c37e867d267212ec0e180ad0a3a1d3c273895b128a071c1d5882886b3060c1ac9537026222fc99285330b163ab440c816b29dd0d660d0879d024a060c0d085e50fa20b3c0a5936d033604b427e961f14fa583c453869f06b113f6219840509e2471487090b723321f5c9438eba8893169c22485e90a2a17244a244b7825a05dc11090eb05fd112646888831192240491b88c7121a0ed4a1d893d272a2c220c1c1a10892060c09281a1276a58743ce84db078205e42f0814b218a4db40cd812d07be0b84175893f0ab6156413183030b2a141420283090c7212da0c1c1a1030611263ce80bdaa6e02f40cd418383421e74092961d276a06842f287d10782062c29c85e1029643149b680e301ca52e40cd812707be05d4177855b060610cc278818287bf08841818154844302540bb41258f120e5c09282c102920cfc0a691e9257209240fa8127044109161228b7c87bb230c37f9568824b06843ce87a707ba13f409284e707bd04963d385a7078243140d08449024a256c4a283ab0eaa5a0a092c0d3072e04943cf86ff0f4513f61ee83c1218a0394071812726da1e9c0a581a102ee151c27e410989be042227ed61f021229f4af7960e89b320dc5b243b587a630ba092c7a70b4e052c2c1893f0a821d3c20e81252d8656a44f98716824b1e9c2d38515118e49f41da812488930e5c3c483c102f211221eec3c1218a0e5c3c481792a8a0f74224c2e1051e0de21eec6b90782431407280e3024e4db40cd814b07ba05dc01f956087bb1c240c84355816e282a19cc1f5067109861c5826128ed0d3e29b8fa9068b19ac2ad42fd8eba18f42f68448853b160c9e5422b869e4dac0114221878205e497e822105f9071e70094771659067614e8a452971060e06e8007a16e43844c780071fa905563f3855680ef01dc2cc40bd89fe5592009c7c11185004626c80130022042c08087cb2d5e043406688d701da246c7f84013802205540858307017a004a057ce930ada2e2a009c183002602bc0e385c904562bb40ce8bc484573a4c3528b00815f004c24483450bbe39443e286f70dd60334057418391d6270c0098183119248dc7668a0e8307168c46784eb12750556183822b0022042c1aa8155002602cc50b4155875a060c33785a7016605544b884e705cd060eb578013075a02cc2e58155032a20ac91b8a75030629ec5c64355868a1f1407680e121110c5e095819284570044183810b00260c5c11585710ada27843378c0f06aa2bda115c013068a0ee43e285df0f6e57ec37587650db21bdc11586d5127626ac507431795f226ac5de42bb960250e45e24011802203ea0e3cc2d1d262f1a05ec5a3038d004600880bd28fe0c1a0f1c80103fd04262b685711b5502f608480bd0f4e5894008830703c6071c183429780262db47498b2083c7172c0098b65122632ca05ec109060e004405e85cb12d204962b68d8c817b1c444e1870e8023042c1838109017a15941ee801109b213f41c1962d139a2f1c47d86e9176d0046084810b060e02f414b850b0aca0f74b1683a11322273460c88fb17de5a7c00884d9177900461c18ad310f648dca9780330742535c39080850c4a21e44358857047629c434e80b1057604940f1880d050a00443fa8757062d0a5e2b283a10cb60e842e382968cb748d4608456587ba305cb1683a113a10f764e187a72c1a1a9c42540bd821604245fc865b0aca142c600838f0f0a168c2e3847d13520f7443a88c9246e24040c380bd0309196e3d3856483070e3c0c1410981f60c1c32d947f02110d662b68cd6854715b459341098cb60c1c08482a306b21c3a151c2a30e1f15b40598d9c8213196c18389c302120d662d385bb09fe19bc1ac90bb0c1220aa1acc5711b1104264e184d92cbe038485d882b105e48dc480885b11f659dc0c281870e22444447e8d67196a240488894890c4a1e1401983ad047602c41ac869d050a1c3c08447118ada366a32dc307021603ec32d84ff13ae1c44098866f264a1c7c2d383a10702171c4d8907309c6303232dc7110cb6275a507c56d177d196e0099613110221dc49d865b2c31275e3888c010aca047c2b88bf68e23275c2d386b92ad2270c009871106aa24ea4f0cafb06aa30824ebc6b92ad215924e8c4df0b8e5a224b4d4e707b91c4658191ef178d0c1e1838b310e220c1c0858bc90b9625a46798a0f0ada33ac67694370ae2136c2398ce892d30c1c4b48ce702162f242d3856719de274434486cb19e9274618385bd0ada33b24b4c10b060e22c45e447e3825a05da183c9d10562042c18389d112d2172c2d287910fc6275c58d838f0ace15c40808c8b0cde323427594331be1275e3f187911d26159c2b8810113ae2ce43378b3693af04c41a286d30e3e53bc29982b31d591f8e3f1856d191d1f8e2b687e292d325a4577856d17a21b4c74985710e3e2f3c8318bcc8dd31ba4569453fa46e14fa095c05d02560612183c10b060e27844eb8b410562325406c84e72ce5275e2e588eb2d5e159c2b684d91676346c3528c8e92d30ac45d94307821627844b48d0d060e2d024b4c96913ae159c2b68d2309aa09a46958a2f19f925a63d389690b4e15b43d396171675) (ReplayFast.packedGroup 6 0x4af4b26853285cf07d405d85e308560a5c07280b101c609cc10e8007073603341e2878b02f258e40cc82e1058e1d9c3b0831d061a0c2420885332bd60142170c00705bf0aa41a44297817625bc0e3421d8f5e02ea0fac0b10176071c16f896e83ab54fc923413d8b7614c42998503081e2062085c6b90c5503ce2dd859d0906261a05dc1a10162159c07d85e102964b9c05d80f3021604f427385a70e9e17242f496c3119248dca1b81f4827b02ec058856701f6042c00389410bc2052c973874f01e604f449c899b074a5a0448684df164a2d24ada8a70827b02ec058856701f6042c2f0814b25ce1d3c07985a72d860a5c5b2410b8162159c07d80bb000e0b8205dc1a10162159c2dd8179000e179407d85e1029613fc2ab92e703c21f4405d82df20be5234491836b14c20564b5c92eb09624d1205dc0b10ace03ec05d810b0bc2052c973874f01e617242d382df20be523410e839d14c21eac0ac89170f52075409e42df817613fc2f0814b0aae16ec498807301d6100427894d4843b052c82f839d2d0502ee27f85e10296155c1e090c5126201cc07180ba83c313fc2f0814b0aae4b9c33481790f120bcc240821d02b25ae449884a120be0d6c4fb40f381e61bcc0f0943905bd0b862f0814b25ce13fc2ab81790f1216f498782e1291a0b1c4988073014e254a170c5e102964b9c27f85570b7a2984298852d025e04a4750808d10324e0c0f18171046e0ad216fc5c7054503ce0d080b10ace16ec00380fb0bc2052c27f855725ce03cca4682c7126201cc200954f02b2261c022832d257a120cae740f38162159c07d85e102964b9c27f85570b7607840bc85e514c205fc0ac96b9261e24c427392eb0962127c82f80f306b655143e841e1965e0b7c37985c703c10b7e0588567021a13fc2f0814b0aae4b9c33482df291a1d8c498823509910b7e2f0814b25ce29840ac82e685a72cbc2758cd08547169c0038b2f19a2329c144c9250bd10786a1b85a7126a2e1209ec4e316ad04764f98b84817709ccaa740b18ada02c4175856d05be02c6170856d05460b4c289896f01a614e4085818b0b4e2c9c4a88b3b0742562411d969f076e21e405d80b1023a215c14482850d8e4d9c460874f16b626fc0f0813c85c315b417082e905d7068465a42e98ada0b8416fd43905bd0b862b682a305a6144c00385a70f5e232c5c59249141a2d6a169c3c90f390a8e0d0856d05460b4c44382e885470a8c0d0814b0b4e15b40038b27171a2d2c5b383a52b8e289443c8b8b29fe5a7c4868b7d015a587cb4084f10b7e1ae43a793a285470a8c2b682e103420ba6a1c8cb485c30a8c2b682df83422d9a151c3c901f617142d3856d05460b4c1d2837685a750e466c42a38ada001c5c696ad16950a66aba8b531ca6329a149c2f70d2d072ea1c8afa8023166c0e54007859e001c2b38010850321e443d923704e347ec3c28195036204aa0faccbb164207f465941ed97322e1437982d283a3385c5ad41c98b4a168466b40078556001a0e2c12b2ad504262d3810883771ea414b955116c9060e17d8003015d04b658b8b051d262c3a088c0b7016a2ef2084c4e701b225c2073c537260e198423b40bd8a6e0d1498340af85820534020812680d3598c341404182fa0db2003c5e50352001c05781a10bca54343d781a1000e0494057806902ea038c09381c702960a040e482210eca024c01f804300824bac4988fa9096e09c438f85a7250618e4a9f9501017a042415f40bd8ae204b2057c0070f5e001c08894b102220d1c0d080e301ca049c0579537061a039c3ce80bd09fe03344e0893081cf0bbc4ff40af800e079c003878b02220b3c0e381c9034204943af87650306169c07280e3024e0d1ca5d80d3015e587c073960e815f00a409287650ebe1b84a8087a504f6056c06680510816188c94182f70d0a1bfc351869708ee11ec20e80af0376299c312829301ba28a425c8259038a20d43f086d70c92194c89c40af8b4e07444cd83d3110221dc28a80ae83a313b42d381d111e60ed20e8c87924fa258a0c1c3c102f20ba416f81d1061104b66278c6d141a315a057cb05015e2562092c5e30855001e0038125058207b419f816f02924ae40fa83ef025a0bfc02090b903924c7a096c2c1067e052495c81f507de1c4c85e8942824b001c19f8111834204443ce40078552001a088c14b0fc60722003c1a1022204b40b5817502e2060c3ce80cd078243140e482e100a2001c27f84091261001e0e480cd0bca04940d087d1078243141708051000e13dc447964105321c2a003c1c9019a04940d083c1218a0b8402880e508660bac003829389ce256405782a2800f0f048628539024a06842f287d103160374149800685d717943e884db08ce116c224855b05e20062170c3c102f20a3c4dc4183825a05c40ba816b022206841e0817905c20bbc17592fd06b2068409280cd0bca003402884870c7e1e740bc85e126ae2984973412d8342060c1ac812d05fe01040bb814b0f39060e0c181c9038d060e09281a1078204b43ce85e102964314110893109fe58741ef4111830606840888f1f06b31e740e4d36d0335044609281830222071e0d0879c82230d1c1e085e1029643149b6873103364ed4b0e812d0126072411083030abe160c2c985050e8618e431f955b097e044411b41838342))) (q (ReplayFast.packedGroup 6 0xf7e3c6878f03850f56b0381fc876f02d405b8c32876b001c6f48d7f1ac2211c6ef418d8b9e0e943c385b312ce47ec486956b292239f4a01854503190dde91a8281874616cc1c09653050227c21b6c40129e61e6429642e985d230021acc35917c21cac5f343598e5a24721a6c34d1d6645ca1a6c71f0ef63acc8ba4345800e32e46d28d912822342a196c0071972552c6d2431d800e34f43978d988637001c65c95f31a790c2600395e4860f001c6c38b771b82186460542f185e231f43968c4685e31cac3978c4a85df001c6858d691b4e1cec62f42bd800e2cfc5cb82bd15fd0bae79a81c285d32fe44838bb885cf0364a9d42e1a0ca1e4a169c007126d01d60038074811310cc04442cd800e0b320f7c00703dd0b3639a8cac829b5abc0d440afac522bd2020c395067e010405782c1267e0534529426f84de2bea15dcb0101b62f5a143c0d9050d001e53f80068547036c4b242a1816e32ca14bd5432a3235b2143c0e1168109be06d8bd0848b479c42142398966494a10ec28707f907d633e84f1047107b61be8ad2822f53fc0df8353022d075e11d811683970efc50087b90cc618dc2c086b30f3507260cf8e20838f50843718672837719c44c1419d883a284a097c9d31b0904b61be90dc814b02944c340af867e02ba08fc3872aad045e1c58a34822717542c3401b8b1a006a084c19d281103ae1d18296819f0c1c67840bb822e0b32058c38107e5006e2c280ce801f10c41504007800e006c00785a7016202ec07581090b96187c58e923f121221dc4af4109800e2ed40848aec81d7001c5e28b2d043a329205dc01b016202ec2d38007164a333c0eb8c9c816302c42de80bb038e006c00380eb0d12159c6658ca1021a042649289a881d703ac2e581c7003602ec0e5810901660aac58d410987620422075c0bb001e006c0038bb5177a0e1c4d488c9246e37c4b2740bb81d6159c080812d022615c42d380b10036001c05d89d3025e047c0ac9551194a32bc38f811b070e0722097c445195103ce20096a31086046c05681f51ea618e40ea40bb822603ac2b885a70162006c09680f30802169c28a85bb118e23248fd9237120206ec05d412d81d615c4058801b165a130c591411381d615c4058800f00362f142618bba81e71b2c66340ebad5e071a05dcb2d2b06339200fd57107d1006ea1c81c70162006c079812f0176001c2b3810109fe03ac1dc87c511a6280c2ef95fb03c62614159867d03a6007c09640eb8b4e172c0f680eb1d26044c76640eb969225240758b82825f50e4058801b01e6071c2de87cb281a1a642b3810d0d1204bc77980b305562ce2097cef3170903ce00d838b0b4e001c05880bb038e5abc26486b503ea046c0c28129025e13c42398567020213fc0ac92bd0e8a50c43c692b701e6177ca1c81138b96044c5cc41f59ea6553c280874483930ae4abc954283771cfc30440bb803602c40e380070ae250e42d385cb168e07240dd8e93247e1cb42b38b7111fe2424a71810110ee046c27f85e9264a25b43a280bb0c1a2dec3e2894a83931f2cb5785bd281a2dc434c8ef2837750e45bc401b838e0acc00781c9003606fca1c8aea8037003c0e380b103ea006c0dd82bb000e074c3e284c3019a4e3480641bb838e006c0e487c50162003c00396af00e203349c682b303a640340df85671755006e0e382b303ea06ec0e483850162003c2d382450e5a22f447f89051212243443291eb28762bac58181bf27fe0b6408d835706a2006c9dd8af92aa20402122c1bb001e0aea0ddc1c70566071c058800f2d5e4e3406687cb037616f41c9800727de40340df8aeb176224ac5d341f5801e15c4a1c8af68393003c0dd40b1816215b459381f50392335c00381d7193d07d6058800f0ada2efc59385cb000e327c0e396af1992168c0fa41cb85a60a8a058d439000e003c0e3856d03962d2c2d382452d5e2e2c45e856711fe04048fd80b1134a234c13742458b4e172c12292371192253c2f440b18b9623fc48491fb121a21dc05842df885a156a0ddc00703762bc216bc1bf22050b2e31c8744858f0b5c12d42bf837e23b214dc96d257a4c9214bc3b1075a343a144d1b523221254820414382860b1a10ec5cb03eb13ac14441c7801e11fa0ddc00728722ed2089c81d246e02ecb4940eb91aa0fa205dd1fb121a26ea058c9bb0bd102960be80f280e704d40bd8112801f06840dd80bb078a178c3c580b102f2001c0e3896f0296274c27f8557001e56544fc807313aa57d4075862d014a16f453641bb83ea02ec2f180b1000e08744a085a7052e038c07282730376266c0e3814b13a613fc2ab893105c258e422f85330e3e139c49c937f0f2506ee05d85e3052e039405880e304e607d410e829b0296274c27f855712620afc22f85330e3e06ea15fc29b052e02c405d89d301ca038c139800705be58e20ddc5a707aa169c00389411192234491b890111061e4c4fd81bb15a62d8214dc0bb0bc610ac14b80e50162038c139821d000e0a6c15f8175012a151c18d9521058e0b2caa994a50e8a15ac48f920e857f03942cc80e304e658e415f943d08ee1024340831b004e0b1c1a442bf8e12540214dc0bb069a1714a8085e308560a5c07280b101c609cc06981f5043a169c003839b05ce01f40ba82e9294a0aa414d935906520afc3c18b1285d3) (q (ReplayFast.packedGroup 6 0xcb426a848b0b7a1b8c2ae871f0f1e04ccaf385ec865b1cfc1c0878f065a1b8c46185ed05720c3403880fb0eb24f1c32d8a6b0c550cb6196871f0b921e3c39f839f09aa53fcaf3873b135a17b226ac73f081f0e04186432d8b921cfc3c7839f0b2253fc39d430d8e7e137c3d082d18ba6506a054c0a906f10a6606d850283ab02dc48385a483770a6434f413389aa270c371856301f504961be80e3816a0b42062c1a1026601d407280e3024a0afc3b38761037622f42f3832d028609cc3968235061a1b4c20785a3018a07520ddc133057e01d441c85b30a860a9430c413381ca232c2cc81010a261e2c0718179024a1d3c3b387610ac61b8c0a1830d037617b4449833f0266172414182f71d261aa439d41bb8ac61b8c396923f120a15a43f484a10f02151c0dd492580ea207c2f3432d8e7e0a94196491f80ea231a48ec47d09c212622ddc6370e7e246c2dd89170c59246e03a88bc922f0e3c03a8df12a6a179a489c5a30a06070427648c585c653f4398486782462e7a284c619118a182216cd4e30abd0afe0d482bf054a171215fc0750bca18dc1e9887b246e55d43528879121a05242a18575057e138cb5693e1058f03ec3a795ae857f01d431b85430aee09442f2887b246e55d435294070eae21e493e8125119656843b3876101f6034c11a89bd099213f212dc6991092132415f84fc8313062412d85e68313062412dc5b10a85062612880b9063616c40c481230d66074c12d966910a9096e1288489019a0c6c05c85b10312048c3598565070a097c12d85090d320d5c31b85bd070a02e416382d92cd2219a163c71f0efe1e6c382900483130e141638188920f02d405f873a823b094405a811c91fb094405a947091e70abc75048ed91ae24b2475c65326750a8605a82a091af272c0269206907720ec0e694ca91ab19ec4a643af91aa140c1d784ec91ab0e941d084c291a71e1c3c284e28d4f033caba86a690171cfc371880b024617b219cc517067123460c285ad0dad233e1c084c30b96295c34f480b89be202c371422980ea0d1c3c6878f04520e0452348c9a80e139a463c5e70e221abc35948bf8aea47b20c2c381280e061430481230dad1afeadc899c8d5b1afc35648bd8bce1acc92a8636851b010c14648a7a0b2105402181768feb0e043fa41ed8aca159c2c385332aea48e40f648878e4228dc3654655a80e1c72104c3951166195438f89d8840708247cb9077040641aa104c2091f2608147c84209841226ba442c88508aa114c21d8fc8910b299422c8443234922065d18c390166318a43bc43f2a39216e896820522e5212e1ad90ec8fc31334180863b0fc112468a891670922408a41bc33f28d90dce1b989ec904b4f5420a921713ed0d2e494887a84a704dc4f841538f16054cb19834a823f0ae408f85ad04a60f4a1fdc38307f627c4412887a8c0316e430043178ba20c5a2bec54d0afa16723a0c1a315d9060e160818327b115c6155878d056615c4158807507b60f8441b914726b21d0241bc2b10f061e34159857103421d7c06c8075019e06fc07683e120d90b1e411882110a62194163483598c2310c92a8c5a86e30dc400182f890531d5434f48258aea4ef2406c4e7097e241c2714801a46e0e0405a8f6505a217923fac3a1282d1f9e39686d3055e168a3f1d5730b45071648889151dc648dc4808831272607123f0c04d083519962d98a548a7f14fca97446ba176140a1f2c46b0086106219cc44d110a498c2b9433387761dac19c431989fe16e43c485d912ee0f9450a859d0d1e18c43118333063219948824007800e297a2bcc0070af11f5600388248eef001c3bb4229800e08a23d0c0070f410976003825c8f83001cae847a9800e57823d3c0072b591e8e00394b48f3f001c3ea479d800e4a023ccc00712c11e3e0038b5e8f1b001c59f4783800e324a3afc00717a91d760038d2c8eaf001c6e8473f800e2daa39dc007170115ce00385728e6b001c55b4731800e33fa390c0071a651c760038d748e2f001c6b84711800e35a2387c0071af91bce0038d7e8dd3001c6da46e3800e2e2236bc0071b891b560038c1c8d97001c6bc46b3800e3662353c0071a491a960038ddc8d3f001c6ef469d800e36ea344c0071b3d1a160038c0a8ce7001c60a466f800e2fc2331c00717c919860038bfe8cb7001c57f463d800e29a231bc0071b4918b60038d908c4b001c6c3461f800e288230cc007194518260038d508bdb001c5a745e9800e355a2f3c0071a7917960038d5e8b97001c6b045c9800e2caa2e3c007195917160038ce08b4f001c5e145a5800e33322d1c007197116860038cd48b0f001c6244571800e30fa2b6c007186915ae0038bac8acf001c62a4565800e317a2afc007190115160038c828a67001c63d4531800e31d228ec007162914560038c6a8a27001c5ca450b800e347a281c0071a1514060038c2889fb001c6df44ed800e369a275c0071855139e0038dd289c7001c6f444df800e2e5a261c0071a5d12fe0038ce28973001c6e044b7800e36b2250c00716ed11fe0038d1488cf001c661445b871626d2224c3b10bae24a4488882b1cfa064c3a78a22888b48d4140c5d5050110c605b8d9280cf019ca5e44118be611e2205c7470e390ff605095b882db0e940b6433186624ea21f9c7c321810fa62ab90030ab1) (ReplayFast.packedGroup 6 0x196c323878f0376073a0a0c141039f02140d44141810a050432d85ed0f321f143e584df0a26007e332801e828305043c780850cb61f143e584df0482144a0e2c0850cb60b0419d83910a2639e4ac74141810a196c1828799000a1f142d9838f09be1e84ab7813d838a4f42042c085028204f40ccd5a10f5e031209ec085027a068439f838109be174ca0d874f0ea603ec0ae8eff033105060d0873f0f1a0e840a085c9010a0e041e5887910f6243491b81cf05c6137a0e7c1d7039e06cc2f695750dc5075e39f8513144a535ca9785ed0e3e046c0a94141828202140d0873f0702075c26f880b0ba60fbc0f6c74f2835075e0a086e3010a052409e81a10e7e568406981ed03ae1e320f6c0852b4204f4105819683af0e8411d958910f221ec42b9237050a55d40ee82c30bd9050604281a10e7e05042f681990366075a0ccc1f9010905060428149077a04f40d0873f070209a41f793eb0e9e07740a082d109bd0506289808503421cfcad080c501a64a343c64085827a068439f83810f1e0e7c0f683d310f221ec91b80050f0a289491a94d7010a3804a9785ed0dc61c7c34c80ad02360d7c0a085c9120e180c35495630942103410f414183421cfc3c78005073e48d43718a250bda07b42f1838102820a9415780d303321e3428e81f7148d087e12b8815056e25fc3118569021905061ca81a10e7e1e3c1e9887910d607b41e2878b073e04f40bc896f1bd6043409b814702c605043ac8315056e0de417c81cd043d07de3a7875925ce03ea0f6c1a109a904f60d0873f070207b418681ed03421cfc3c7824f02d605c443d92370bc60e7c002923529ae3804371871f03ee04f4152824283ef06840f681f70e7e1e3c1a4839f000a535c0b58deb01a61dec114424f8e7e1fb43c741f7868e07da121c9070b9107de0d0873f03da1e3c1cf85ed144a090a0f6c33f0bda07dc0fc90c1021a07b42b181b30dc507e60a481f883ef0cfc0a481f703f3137c2e985ed03421cfc1c0880b2d5a0b1ca0d41f7867e17b43de81ed83421cfc0ebc8390a2506ee0d996a50dc6065e2b1810c831f09442f6851d2c020b5a085c7c90ccd038e0a8876305924b9c2054005832e0cb412180e3000a0ac41968075021605361c383810bcd047e316837d0c11042e121832d032e038c03a800502161c743168609073e28dc36b85bd036a103a085c32d00ea042c39094c10bcd042e19681970486038c00282a502161c4432a8731246e21ec096410b816e37c44119237100e21ec5698edd0a05001603a80050b0e15b429881890ae215b411d8531070a159c0d083a70ad6063c6f84005800a0ad4286807502161c3c0ea811f03121c7431684e70f4e0f2c43c887b121a48dc42185752b61047e2d185a50f4e4ba2085c60903121862002c0750f121f2c1c982ab0ae257a400283db07ae042c0fb81f9002a005c3038605049d042e0ea80cd02163ff40ef871d03ae171a085c10b03be403a085c2cd0e41038e196819704860534003c5bf000e1ebc0da80e2800f01d4b578349000e0bbc3d3810b0296047c152910d03da564ca1f83d3110e07e443c887b246e1a9c0ef912f217e0c2c1c09511119d047e3d3870f0d4a0f2c43c887b121a48dc0dd87610de5042e3d396af069203ec0f7877102163c1438786a504aa161c299811f0acd0956b57834904aa44048ec93f90e12164212ac1bf23e6172a003c2ef2d5e01d435c862b03c20d243d380fb03de1dc40298f0502161c3c26495ed0796440443c86a50bca096412a9029102a025c00380831f75042e15283d310f224340858e630b96130c189854485df5abc03a86b90e221664315834909da1d540f087710a020a941774599ad5e231a280c31b2bda4402121c197065a090c2cc85008ec3394c41486ca8b330aa42cc470f86120e1c2f346f3917e1eaa352c5a30b8e3c8c25f45e58972189479187168b330abc071410b918a1bca071d6af00ea038c3de810b01a238844c989c9118e50fc363871306f61c7c3d183cb0ee621ec4b7923701a61a9c24685c70c32579c2d0455d8986049425f40e3922601d41e9830910f615742e584c301c612fa2aec3d310f224344624501832e053412142e581b2036c3af424384860acc0d44243865a065c0d0824305ca1c44316891f016e249440e8823121a22849ae86990c564e5427642e585ca1e9c280837d2a123c8c27345018f4e542438e440f8f4e542438e94fd09cd0b963de87af01a21b1c1f8871d0a161abc06d86d7091a16f417285a487e30fc41e94243834201d439086090bce0e7ca844197865a065c121840f05a70b4c2f2440f8c6e0b3c1e9887b055e171440082a90eb9096e27880991199090e1598196843b0684280419785a60cb412182b10e1e17940cb84e30eaa0eac46982b90abe17141c2821d0eba08ec436421d8556090a0cbc70f0572090c2af82b10b8a0e140df821d10b21d6405a825b0eba56140cb850084b74ecca98885310e108761dc87c50bbe1e54a0087b70eba1b1c3a7821c84871c3c31b825b0b8a0b4c2f2837d15a621e420781a90abe0a94387875d04860c4a207c63706fa138cae182a50eb9096e38782d304a2157c31b839f0bca06243ab8a5d016a561c352895704b621fa196c513026704cc15885c90556068432d878d2d5e28cc39d41338e7e04cc3de840e8267))))) (q (q (q (ReplayFast.packedGroup 6 0x129c5b9887b125203ec12181b483af02e40688b37074203145b893bf29fe2c8a068c3f101a1054e37b87b881a303440e28041018a36c42ed83bf0f861ee43638153133236ba0a9c0b91a22036c1d080411b6220e42d98f6d11661fd40db8d43197e1c7c08d8153180903461c0839f079621ec91b940701a236bc91a88390b6628b4700952f29ae36ac6a18cbf015a046c38f9679041103460208381073e0f2c43d9237280e36c406287c30172185c0eb86f701a23012121c3d110f21e140d885b3107221ec91b91fb062e480a0efc0b9008234646e18db9031b0e8491a4185a9fe0d4c50340b9818a28740208185181e513c0208b7b143a0312020c04101722c8c1d2818d298a39520c6c18d0083061402080b9074a16cc8f688af177506360c2874f008202e41d28787018a0f245918af70ba617ac59b85b312ce063421091fb121a03ec0e294912ad61eb42ec80d3099604dc363924f10ea422cace4041808202e491883a5018a0f245bc8cc507a221e443d91fb121a48dc9dd80fb0ba65464a7e93e1181a07143a7815d1366394c6db40b9808202e4152838111ba345a05cc0b9038a0e0c79140b9870602e41d280c50792077c1ca82c12a5a21e443d890d246e24049dd8e012a5e522488880fb015a046c34c871f048624a4180827109561fda0efc1df01720e94062891903462f720efc3a5144a01040ef81851819077e02080b906fa175c37382a51a2d02e605c804116f20e9451240b9818a06d405c8a2f038902e65a3839500822de41c183a505820cfc7f04041870203143e493bf008206142dc83a50792077c1cb88c30c0249dc39b8699047e174c05c8b7115ee2dcc23e8a2f016616a451c81c5166e03ec129833281730e9412b8c051776301c23e84e1017239542d4849a84af0e9490041df818a4efc0208185074a077c14283a52b8e223412b8878850b2f746a1925b168d01060c280c5277e1f240c884f302160f2407d80412d5a2f744588b4684af095c5b8425f912607120dac1a315ed06160d180c58eee12840c281b5018a13f400281b301621ba20dac185094212e41d281b5125e13f20dac4a1030a1ddc25c83a507925ab405895090d3a1ba425b81e1060d06163bb8467030a12e4ae38879121a0b8c12f4185818a13f4233828507321ddc1be84a100ea06d44c9859f0b7a149c0c24285818a13f41d083a308fe1ebc34240c58f220a141cf83a507420e8c0e284b908fe1a1406295a0850b28943bb4141828247443be91dc82831dfc3bd91d2808332c464d96ad1981009615384890f4a00940e2875525a239f407d89150bb213fc418956b026e26cc2ab87fd0cd2567c4764025854e0094156887900820f4c5b1404181ae3b8c3a7875301f605444d94025804a340c4878b36804b009400083bb02820a144878d35008232c2142c30516460a145a34141854e0ab443c81412b8e2d8a0a0c2a702820ab62eb83b123f62434ab587ab2d5204dc3a789b301f50a9e01285d708ce1ddc25082b10c4a0df4373825f854a11fa012c5d72c8620ac43d80250eee1284ae3950f0ae21892012cecd1046214c05f9643105655ac09b89110bae0ec4b5487ab0e9e1d544d981c5020203ec08680250f9a543c6a386991a26097c1538c688537496c5b14285838a0eec0008041aa160102138d407180a501c0d184b684af47ec25b95190346301212ac9dd1039093e25c81a3049e362c6de8c0f0ba20e049358b7a849f069c25c424387060e941e788790bae27c443d9237246a16cc51282708483069c5b142299b020f545fb421f8b065aea10dc5d91135082e0888a0915f107e605b80b5199107de1ad835d043605a419741df91fa518a0ebcd110702488a05dc0bb14d9073e255969a822711f408941c5838a358c0d38716838b2d5c0e2944f17d907160d187168377105cb6f8414832b2d545b38b6d108e2d120c7d2170c7e182c2928481082d05663ba8f0a8283207440f413d80ea004a042c085002604f40d080750e421c443d38a25000904f60098075027a053400281410e5a172c79185e6828304f400980050f221f4403a814d010a05040c7815901f616cc50682e109d905662f0814b02b1063e3c880750faa246c1f685751419056697384ff0ffa248c95e918282831e442cf8a0d0b7504f60d08084826717849738a1b02b102160098075010a198c275866f000a0eac1c3923f144a23fc33095c30ae1021600980750f5202143908133275102160428013114a01d42e587a90baa0654099c82b120248fc002408581b2004e3cc80850cb6063c3c78133059e06ec2d9838f0026137c3d0813c8027073c0e2878d00260504a0086c70bbe021432d818f03ae0ab442e85c883af1e341dc878f0a3a4f0c0ef83db2261071615581ce8377063c0024133810a05040e78013031e0ac42e4878f0bda1abc37184ff0cb604cc289957109be0ee42ef87b70bda144c39685b30d5e1b8c9e48e9302360a6c39d418f8026073c0a080850cb6430426f80b30ae1004e0e78085021a004c26f87530ae209ec15e4013821a073c042865b031e17b4009878f21ce1d6409d882d10de0acc0eb851c8027073c2b880130389063e08681cf0282021432d82cf0c8e1e3c0dd85130e5a48fc47f834123f60ac42e490bb031e0aa43c640138026158c37141d789ba0aac3c641bb810a) (ReplayFast.packedGroup 6 0x10cc2114025889e0092168c44d0049020e0418024859b13a401242c989ca0092163c56f00490b0e22a8024857b15a401242bb8886009215bc44100490a9e21d8024853710e40124297886e0092147c43500490a1622c802484e3114c01242578cea009212ad583052d03564f980d4845f0dfc8f941f7845e07da129c3951075092ea03892484830dd41b9423d88622db211cc7bf0631060e19f818283971ef40e5401b8b36006a02fc05f11d508ae1b18370845318d41f242158c0204f2104c58f027903ce16780f282570e3c09541fd89e21e5a0f7c5cf149d0796100822a83bf0f7c30a41d78c6a298a0e2c5b50bb226cc27f92070cd214bc5d2800b031d06e614382ba8357111c012419ba5ce13fc11e4181a4ee06e43cd4179849603eca06810082bf13fc1f392e7028a02920a5c6950b39051e3c285b304aa3802099c6370cc2380497f846a8103013c4398080823b4aa447a811d038612044d08027049a08e44d1411d89ae1d8c38a82630906057a084caf515e22c041458a2481cb0a7439484bd0ab2120430840d5823a3342065c0d503023dac7f5407789fe4c842ce405b80b611e4012405389265362022c5b9027901062c985070156009a015c8bb0746111200ec41f0049005e395872d1ab1001e05680070d32005c2ee8e5d0009005e0d1801d0342001c25986bd008200942788017287a05d40f2952300ed007600384a5096a010401281790bc2007433c84250055007635a81c50469001e0568041004a0f0400390c50342068c0a58005027a007437082a902120a941a480e5008a088200ec79102661f540b688c6800f001c020802509e209ec994801d0ee2032c2ee88e9000a07bc22f845d0f22014c0d087d11fca45248e9861d0429032e003932900820094278801726020a94072803f019501de03b81aa81cb0f0406392bf29a1005e00b800b028e206200ec5e3033e10aa003c041004a03940cd81a30342004c03a8007069206ac0ac85e3085613c40bc82a503ce132423784050962031c00e93fa8337010401284f103361014355854083371504283819a80570104012802b0bc200fc0b488190a0e15020e2c3df2bc50396020802509e21a04a7c40bb915608d203bc791000901060d18077051e0aa415582a501ca10cc1e081790026001c0008041027a02ec49840418026001c2199289038a29ac35181e703ae01041f1952b03ca5582020c8770082456a0ebc175110901dea9e81a3002600143c882ab055201dc0e2c1ab00ea0d2203bc6a303ce37ac03b950d110906ae0f789fc830303dc07a8f8282a711dc4428024812f04f407d875304a2004c2b186b302a60334b4886b909920aa4012809725122e742b2831b0355054e07d813d00260aa41288189063618b435c94f12bda0094805841f274e4002097c4912036123c80f40c585fa009205cc3f70049029e05385108083115c21f915c804b02e402081d7017201040628d8502a636240128d8b030207140978d8324aa23ec69a412f808202e40c081c5004a362c062812e830302e402081531b1218941c781a317ee550c415890103024e5c6c14181817201040628d8502a636244948624818b02e40208625004a362c2ed818103be1f0c52180c5017201040a98d89071e37c440e927d004a362c3128a1d28b6340a0c0c1c5018a122405c804102a63624120822916c5031602080b9018a36020a9c041017218940128d8b0f7e176c30b8df502a50316312802513b6362a012c0410172009469a82570e3e189410489331b1203140fe8e590b1604c499240c58172010431285f3008202e43128209004a34d44998d8903fa010405c86250412009469a89331b1203140568e01103a0ab412940c5808202e40128d3504ae1c7c10480c50c4a16d425e81312d0d031605c80410c4a08240128d35126636245b18699071a25d465886bd1b01009612080b900822d8c1388d8904ae1c7c1048bf7004a36048868cb1016a0e1c31280c5105648dc0c0811b264a162c4a342718e5a095a0fec5d30b66095c38f80410172189410485b516c61e1c6c08e0503fa11f441188270afe228427c93db1239095e12080410172095c6c486250f92010405c820904ae36245fb80251b020ec45b186251bf232c41c580b5018a20ac4189237122a060408d825f2776361212fc5d909fe195c74e886884af02e40208b63222223fc8fd82410189082605c80410c4a0824129c1a317ed090602080b903461892104c0b90082360c5b186250bae08246c285d90482362439580012726495436988ff1a6a32c48fd890d1d3247d49c3859704be340a120c0b9008208246c286250482093e2ec89468483010405c86250b720ec46c087c9091632c41c5829a841302e40208b630316082441580c4841302e40208d8316c616b491b942d19621d4c77180d7054a340a0efc0410172075e1208624836b58740a040d1816e4d7205cc1a7094202e405a838b01a220ac91b8e011be213f4b5784b681a3069c068851503421a1485d82a908fd03460d380b90eee06fc25080b507160684342857107ae4d0ca98823b01ae213c8fd922123ea12e2062c0412b062fda05cc2b108cd0106062804113b60342020c0d10082031412784f30216010405c8d19049e03146e181df0696129a068c0d103ae2de405c8b37074203141c083c9246a)) (q (ReplayFast.packedGroup 6 0x67c0fa4179aaea57fc40e835123b504ce09e801302661ef43cf86ff0e121bd445e89170b762304316817908e60af2099d4730dee1bc437586d90d8e0efc00983090532430434485cd027a05341bc8641036618b40e487b71c421ca40568132839306cc31b829921820a0c539840d015a04cc34381c908de0b22184c19903510b4e00e84d2856716c48e5421382a617cc1c882bb04250a462e983a510f221ec486923712024f843d6875b0497193c3648245a22252247b2833c84273f2c14291ac8423020c12b821083ab292ca1641d3825a13da08fc11f01620264009824b104622842d880b70d0204b448e83f500b5047e3168013016204f4154850b074218241c083cb10f6049411d40b1843a004c09e81d50162091409e821d0026075417280b1825a18b4304853104760b4c058811f037e1b5c0e980dc83ab04f40a6801303aa084c002829109c218b412e84e7047602c436b815d06010a460ea821309c200143168757047602c40d986d684271384169862c83ab1384304412d843a084c27884f505220f4c27a84f104260c240968291027a004c26d887910f621fc8fd9237100e546446886730782075470080ff000a0afc06981b3218a09720eac2a503a904b614884db025a241c159430989ea13c4109829105cb04f4009814d0dbd0a4609e801309b618b4122c189016e09120c4c5a3031218b2122c2a5025b04f4009812d0c5a179c14c85b1048904b609e814d002604b440380ff01a60b9414883cb10f648dc12580db0a150a463d195a1075d04b6411887f04961824096850a84770acc316421389ea13c4157813d04261e44002801303aa03341a187092055084e15784f5002613c410e82a9068a136c38483d10426142c478875c8427562443f8807047621ec48083090a121cb4109423b85221d5a109d58910f6240443c885704760e8447887930aee15d410980db283a217c339920510190f462d286190b8a1e0c2d787fe879f140c1e7862c85d709fc17543cf87d613b21e2c5252c6d0ef604a809112d50ee67e2828f1f950eae7ee82d11f890e9e5d18c61189a31641c7901482db2ec40b68bae87330e6484882a7211d0e6613882b721190e467ee82b71f950e360a796bc8713421c3bd9084870b0adc168902c86fb40bc168904086f3158c3594183872a060a053c5b509fe4edc053859c86eb1c8492a86ca85e717641794373843e1b32159c2b305a720e409e860885670ac408fc757000a0f2415984e7027a182408f801304ba571c43c887b23f648dc468815d0ce647d4152850a82bb17840ae92e70ba607b2159c7bd0366430407d85630dad0ac659282b1289e2ef2158c1a30b490aae156887884df13d4085421d843a093e0d38012843b069c0fec21d04de15c4127838905560ac40d082b303fa169a159c1a105660ac42b6821d05a615aa127c2b3043a093c158856d04de06842bc82d38ae2035c11d83e107ae0b4caaf424f83420acc158826f0af206fc0fec26f043a15c412782b10baa543c415923712020d2ca9c9315071216ccaba81fd0b410d2e04182c907f10b4e8fd922129221512155c0b52a62540c7b2426f843a15c4158813d0c323d9440e91fb21760684331421d849e5abc16982b1049e5abc2e283850566157c0df8571016a54c442a91eb109e47eca3b85752a1e0872127c1a1034e0ac412780b705560b9407680cd07b63faa127c24f01b60ac40d385a500ea18241c282b30a6206fc11d81d52a62213c42a91fb10ae47ac490941d26261c7427386d7034206cc501867325e20402127c1a70ae108be0c8837517f5064657d8191182208bcaf78c20845f2bec36a81911822501c41188070696307c9df820b04dd064636a834b183e4efc5df824f183608bc0c8434b8daa1e441b9834b18210dce57d94071046201c05b87910daa0dcc610826f943a3b745e8418586f2304457d837d1842138436a8a1d04de06144308c1e86fb06141ba837317f50de636a818506ea2fec1a5c3730323276c610418586ea2fec5d48afb0daa4efc3e48bbf030a30440c884f317c24fe412781bf1836037411782c9069630820c2cba906ea2fec36a93bf177e1f242dc8185022e1a6493c8be086eb069c36a4373983e16cc1c183a515f647b41e88bbf10f2243417182a517a10dc68d3828f23250db634493bb09d907be3ae82e309c504ee09d948521b90296200878906da02942968481012229420cbc19716ce004c2ec810d0bb62dbc2ee8af506e2065c5b380130bb204340f784f30b1a1ae4a7982bc832f004c2ec819683df2d9400985d9021a176c5b7847d0bba2bd41d8837303de2d9a1b9c0130bb204342ed8b6f0bba2bd41b9837196da5aa4928837086e7004c2d8847d07ba4efc59080bf00262d142ec810d0bb62dbc2ee8af507621e1c2e18843103a47ec43a853b03250dc6009858b222248fc38f8b45026229221a5c7bf0bb6210219dc0b717f10cce0be817b0a8d0cb602181ba86334bd45b343178b0624fc97586cc81fb02dc06c84e101fa200c40291fb246e0cc218acb0b037a2c62189c313054e0a3c8ca4313a31a06ac8d440f18b6a03c2186c11925be0d220e2c5d9038a4eda185cb3316862cec9cc8b40860f0afc3ae430187a621e443d91fb246e501ca8c8672810f10cc04342fd886619da177c4330ae50b8621983fe85af) (q (ReplayFast.packedGroup 6 0x2c1c58c9571162d00de01b8a1d093900de096814d006e044e15e80fa806f0384a278036820716e451e403782060fcc0a684f3027e00dc6828cf71a1a0ea44e1846119cd00de06c85d5029a040c27984db075a00dc6c993bf0542114201bd0bb105e1fac415889f01b217540a681030bb613cc3e1812d09b611f4089803709a61b1c3b287b906b605242dc81c0829311f411e85b101fa0a6c24c413f8f22040c1f9814d09e60e3c2d9813f1a0a405467b413f8baa040c1f9814d09e604b41d681d524b632cc2ea818b055e0d2c1d340e1829a040c2ed84f30f8604b426d81490d8e1ee413e835b06ce0e740b081b1277e057409f898d16da20ac41788330baa038423e85b1071e48dc3f589e7030e06fc26984f9015a043420e897b022a155c0b48707018904fe0ae81030bb61f0c0a486c70f6609f43dc835b09e605341ce816103624efc3a7818b027e06e45b08381148e0abc58b413f82ba040c2ed87c302921b1c13e87b906b613cc0a68367073a05840d8812d0f0a16bc0d085d508fa42ec415923712022134393813f09f2046c056897b022a4bdc0e841a1870606820dfc5d101c211f4169415d8206176c3e181490d8e09f43dc835b09e605341ce816103624efc0d2812d166a2ccc5a08381037e1c9c08d815d0baa1e2c0c581932c9604dc0e29235167506fea7a8b328363053408184f30f86136c0df81b113ea2c6c2d8847d2cde0acc4118b41114216e49d241bf931a4bfc26c41b1870228cc58f81a182ba42ea0b0cb651672293485d41498206176c3e181490dee09f20a4c4db020613cc0a6818b01da06840d880cd02921bdc7f785ef0226040c3e185db0f720d6c3d984db025a13cc0d0818b02c2175423e82b3037e2d043dd81c1940207a20d8c10309e606842d893bf03622cd40158b40837f03ecb25801d09a106c608184db09e6044c0d0cb6516722d6485d838102bb47ec43c8ad2829b069c0814149822627d2081c21d115103fe8bb9159052e458a058c8f3046d025e04b81a101fd025e0d0801303de025c276813d07a6172c43d887f107248dc42484e311921ae4058820d09920aa42a281bf042102c6276801303de0f4c43d9237119204f42e5883909c6078407d86b90b7a0e040a189ef09160af409685f90622148c05240978292004c09e85e70162025c31b923f0fc623fc48682e3054a140a058c013079e004c09e85e7070e18b46f88823100e02dc15480b109c2040c2b24097827a179c1c381ef03c203ec3a980130d7216f409e85e7012e168c4f782a50e3e0ebc281829906da1b4415e891106ae0b6c2fc4097802602d40e080970a0505260a481b100260e94a84813d029a07bc0ae825c836304f40a681ef03c247cc07d4149827a0e943c38013029a0bb4a84887910f624340d8923712020524a6b85d31022092ca0d41498292004a148c38111b9040e0418102841b15742e541ef8342033a0a4c2bf03dd033e00980cf000a1e4448d8307002604f406781490f4e08320a4c0050b96187c2f38721074a0524b36420d819e00143c8813d00260c1c1da92552cda1cd43658149aa120a42067c13d002605341838149019e083435984ed0a060c74aba94c3103a0d5c42b941c841b0c1c09e814d02920ebc1e588cf10f221ec486923705c61a9a067c3af0b96179c47b80ce829304f418382dd0292172c34f9575146e20841a8886514b1052616e81a90552052409e8013029a0e9418483cb10f221ec43f890d246e21444318849280e234415286b9067a55d416a85a1041a25cc9f0433d8bd2394c30c42d5aaea14cc2d080b50bed08363a7871f13ee29bc0ee833d1ca6116c2f485330ef20b54106433d8b421cbc30c4309874a1e1c15f85b32cb659b4a84887910f6174c48681b1246e24049f087ad04971c3412542dd855204f42f386b32aea208443286b3027a179c091814d063a0b74152831a860f087409e80ff000a16cc3c880130f82247c50683748603216c87f41ffa90e07fa0a5c0a9029506fe25f8545037e172a172c33701110a8e2db888884b30dc40d582a72315021e12c808683230a8c3e9923501b2064215dc3b9057600948c742b185623f0415d9186856300941478fc6810f0ac4659405580aa021a141ca630a4217ec0cf80151749091e3df90c0843317cc02d41f58ac636720f3c17d004d072e10c81b4839330b44048bf2836b176429b81670d9904be2eb9554815302a42ce40538922014c097419f8bfa103424341998332160c2da8069035106664478133826646641618fc4826706ac0128fd480d324c4a4640458b0605442c0813d0ab216dc19f85b5114e155c33680450bde04cc02d86db02a20cfc160908b0aa223941ad822700d104ce09e8151062d049640981b5174903fe00980db824a036c099811f059203fc12882e50475049606d813303320c0206dc133230204cc009813d0612067c07f84db01b60b2491b9575024a168441c879d0991049691b8013027a04cc0928f650d4e06cc18340db8c32033c06d9589091a21ec36381cb100103fe0998013027a03fc30c80cf016a036c919958881ff04cc1e98133002621e443d887f23f648dc40395192aea03fc2d088390366171207fc013026602d409280ff297e1d7a0cfc30903525684aca81c9055e079c35189792a561da40cf81528393091c4bc87690506) (ReplayFast.packedGroup 6 0x1bc258875080df0444000876900d24d0c2f8859d034e016c00a876b0e9e05443e486f50dfe01fc08e8343046e05dc0378ea0823b016c034801b09ae054415a8ead07760a7c346855105ee0cbc0cf8171023a048635b9249289e0d6208eca67106a040c164944f216a219c117407f834e016c034876b0ed21d3c00d8151055e0a9403f839504d61f7c491812080ff006c26b807f05820cfc08e81ce80ff4d8c13c824100fe04860458a6702061d34164909282070c54575408b8d6e492417889eb0322080a00dc1510036000404585d90be6040c4d9811d276e1d8c3b592eb174a002c09087c92a3d048602d818f022304447a182851c1d044616182711c25040e00d808b0f92006c04585f30bb2068c00081510e8e5874081816f1f3e0484366855b06c20e542c98505266e1b6c1e282590d5607dc920839902220b1c06c822e822300840a486a1058e2e2a081c747067e006c04585f302a205dc952805b022215ea06fc0431049022e04b81a9027a040c1a083b3003605443e580df0a3e422c0bb89890236022a06fc15101be156a081c01b0e8e1f2c067401d812e06a200dc01d012e006c1a081a88037006c00e801303fa033a00dc01d012e054400d908b0ab64edc3b1876b0b02037c51e83930351006e00e81510fbe0cd43b1876b00364edc2c08a3d01bf05449db85810ec613fc09e92bb2a3e040c297401b82a20cd43b5876306de1f7c00e851f02ee046c098852901161e2400d930e81171c7ca8f95eb046e3e6c16c401d82a2176400e808b0b6a195c97393b70ec61dac8458ba5002a002c07f817702621f7c06f87450bfa0dbc000930f09e6121a07fc4ff0bb2054497385b5067e248c0b8825f01e1022e00e815101fe0cfc1a1808b287e4b640b0855b0c1603120b0c7470b7250fc04585d9211605842ac8a6f0a0a27a493b4161974a00542dc87890bb207a41b08161261d03fe00e85d902a205dc95280ff018a016c84585ef066a1dac5d280152c0a0bd49f5836906d64c3c00d92830bfa058672c848681ff03fc08886fb06e5044684588130cbe0cd4b02876302c21b6a07fc5d901fe422c40983352c0a49ec36d40ff8c66156c2ab87630db6160c0c0401d8bb2054418b85f502ea147c2ad96bd0ec603fc00e89e50df6060200ec0ff02a217640ba851f0aae164c2ad876b0ec65af418b801d0d5a49dc0c0835d06b618fc1978ab124c9007607f815102ea147c2ad876b0ec65af42ec83170bea068c45380df277e0d741ad80cd065e06cc7339241036e082c0889089003a052207fc1510bb205d428f85570b2e16542c9855b0ec65af436d83c501fd044608880d9211106de1c2904c836707dc7d54161872e037a0aec33f02de1c8c17f835b042e1542090c33f058204740a88837267e17cc10b833502164caa08ec5d9067e054409893b70a3e20da054c76b0ec60cfc1608151136e02a43e3836906d6043408e81310389047606f932b039e05bc3828218821b05443e3836b06d217640d1833f025a56ac34080990262104411b815301da133432184270dea0472054c7630ed6037c19f82c102a202a409695ab0d020264098841102a60204b1b82fa81534db416089b703e2009c0be832b0ec61dac06f85d9067e000402293090152093427f854911aa4cac0e7810382de031206fc7c902050086010824f16c900860d9815d15f205845a48a2f16b2175c1c083a307922524009941b23e651843f9874f021a21e48fd890d055a2df42d686512d3e048404f802101be2ce20d9c1611692057457c8013170a06cc1df8209170628740db8b3883672e140df8b5882c3057457c824f16ca0e8c0098a25170605845be84ad0ac61abc5c2810d048e2d620b0c15d15f2093c5b283a3144a2e0c0098161170a06fc0d98b58837f057457c8037002606fc30b8b82837f093c5b2815d0026287459c8af9075a00dc3e18013246a2df43ed8657021900ae5cc8013034616cc0158b02806312f414e84bb04c6120401886cc8293004c0a4810d049e2c840c38381037e2c9c0e08b2f0f7e2cb49bf93968383004c0ae8aed145e12b458f8b1d03822c6c3e48b2d1d0a4e5a0e0c15d15da175c0f68020837f061c00987c9029204341278b2100260e040df8b2f165a11243a041bf802608e44e98b2d163e24a450241878026052408681bf164e093c5908187165a582c0d18aed089224a4597887b21822b4c58f41bf849e2c840c38b2d029204340d08b2f21822c7c0d8c39f246906861d29234830f093c0a4810d030e2c9c00985b9164217640d185f515da068401b8b2e8343004c0d18aed095a28bc58e8b1f24f608543368a3e830f2c8400988c3163a068c11c8aed165e058615595c6829305241278b2082930524596960b02ba2bb41d1814d8ac6090a0a4c149163a053458f82690ac62c9a0aec1a3002505360a48b1d0fb62bb436e8a11165d05260098149163e1d6415c93c70e81052600981a315da0e8c51296ad0ac62cb459781b3164d049601b81a30415007609280bf0039049606c81d3025a17cc1548b0f02ea1c1c12b9176803b03640e986f7019a04b4380870705521c24092841d003a05240868059071a4d82092c12526c201b481f4125829a01b404d800b253a4bac7cf85d90c0e17ec2f7816925ce0604092414d870a40ea0a4c4cf20660a5c823413f9612)))) (q (q (ReplayFast.packedGroup 6 0x396400240dba77e0012069d2a90009033e2ec8004819316d400240c58f920012060c7c3000902c62ed800481531f3c00240a783460012052c4f30009025e2fa8004812317cc002408b8be20012042c5ef0009020e2dc8004810316dc002407b858e3632037c0050be601ba03ac0050b6a203a033c067253501ce23a80c48097084c002401d800a176405340138786071a003d3630d36016a002c01303fa01d40d4801d0bce025c00287e7000d00760d48097000a001c1e9887b246e0abc0394007803a001c2c38839000a025ca27856a800f00740d48097000a001c1a4804b04a2033c1e9887b246e2404a038e012a5e444411d80ad02361c7c7a98083059254cc06986a32a1a032a025c097010900760d485e7000e159400e80050096021491f890923d624143f4834902b21cb42d98791019e178c0798257057a1e04080874f02bd012e00285650c5a02dc08f8083059a012a00ec5e70c7a033c04b80db02861984276801f0c6e1aec2de848b00f6007408f407b80360af4344401d8b7a04b420086ab11d20292003c007003a0d22039cf6500e5001e00381a9012e00142d9854300e720e430c4007819e168c18d8189016a57b47ff82b50352025c003406b8b72249a025c31f1c01011611795db1c01010628386cc801f0aa4007403582a2006c3e480730d82069c00781a3006a03b415a804b00d601040bb807b0102011409a884b0e9102069b685510e96133442540418122117c02086cc80d7012c3e481510d82006c0d3800f025a00d415a85f1066a1d8c3ef85d908de104425d854902de090413c96950089012e3e481510d82006c0d3800f00d600d415a81a301da0cd43b5876304da012c35881c308063d6c208874705820ef2025c7c902a21b0400d81a7001e01ac01a82b504da01cc19a876b0ec60dbc06495c91346028c0e180812d2e2394025813512a902062f8812d0f9211bc2088645261e05bc1158746806b054400d803500e702541468218806b054419a93370ec61dac13f8235034e4ff4472930b006901ae0a883350ed61d8c3ef836f07e6006c096807300d60b042a8920b06d61b9434985f102de4c3c0a940738bb213fc2da944d0dc901ae0a8833506de1d1c035804b87e6006c0d3812d0f62012a035c76b07e617642a486e50be25132025c01b0fa217640a8800f00960cd41b7876b0d9a160c2c985072d7a165403981770a8e01a43a780450346030418080ed21061d3408140698cfa1be437689a303bd012e2ec948703fe5af42ad85830b2616547d5807302ed01163e885d901c6003c00d81512bd601140258220808b4d8cac080358346006c20889cb0a7205bc0608011a2aa45cc19c90b0801f1f4400d812d02a21a0404c955904320a34007810d0161003e0a8801b0fa21a0404c8219051a17c409681532b5602044398045001e4aec17a80a8801f054400d87d1025a56ac3408099043217c41468153010221cc022832906561d3c37f86f5055e17640d1800f138a100c06696ff00d1003e340812d0132054c2a482af261e003c1cd80110295003e340812d0132054c3a782af051a109cad58201001e049c24180a30836186c01a877f00d340848b8805581aa082c77184c7241d00d60968069006a473c8dc91190c52412201ac12d006a0bf4324917c806b409c470833711be483406a820b252a00d477192b31f4603dc02a4069a37a475487291c91fbe58d482740458bb2098c4d985590b2a14142838073078a59fc077401b8036011404b9342808b006c2f98044803701ac27f801b00d2022a00dc045003605444d996bd11ae272c3b5908b01fe2e941b7801500fe127c00082f280ff272c90388d70bb2000403f406ba182006c26b815101be068c2ec81a700d605d40ae816f0a3e156c3a7876b1cb204f20a0d1b1056e474209ec07d065a04f400b91b1051e468a00bc3590d6e49240a081bd002d050606c80fd0e7901ae0a8806b0282058410982bb051a59820a0c06b008a006c0a8834302da084c5d2876b028105b641f855b057618d49724161a1161fbc5d2406b808a006c0a8806b02e25814383806f0426485484588e480d7011400d8151106e05dc1a18707001601ac037413d847e4c9a037c3ab050a00948ce406ba42a12a4b3093270426422c00c82f11fc60a148e8404582a201ac10e80df0bb2195c10d83730bea1dac97585b7008a2e940cc800b2c0a06ec02d406b80de01ac382815282430b0c15381ab1f7d01ae0a8806f0036135c0ba806b0126023c06f96bd0d9a141c0138121241e09c415381ab0239048637686f91346235208ed15d0452452a06fc097011708740d4406b843a00740ba807d02a201bc00d81a32d7a1b340ae81a701160774035809b051a0c4c3e482f10d6e0f4c12b820e81171f7c045831301831f24090408ba48208a402c804301be0e6404d93d5053a5a4404582a50e9a06e458392551621022e12b9173249203641ac406f82a201bc0ba851e80df422c0a8806f066a0d0400e8151211601bc19a833f06861c1402d81710682006c0d185d90ab226cc3e187c9011617ec20c841300921bfc14e408b93664d8c8458303174a002c0dd93d5053a02b4b4882a50116299c44083d302da21e443d91fb120242ec060406fa1161dac2a7854906062e94382806e80ff416420b819f0a4101be088805b0002) (q (ReplayFast.packedGroup 6 0x5640b4817500f603740e080b922b202440868495022240aa094d18f056e4672086d1cd05a2468206ec70100bd01ee049805f012205bc04c801b02d205d4053821d0e0206040ac81c100f602e611682ff0db60b7a03dc1c100f60b1c50c8dc729ae1dfc8bb405f82de0264049818102b2006c0ba80a7043a02e402f8129021a023406e914c821b056403d8a1902160432094c16f0132024c0c081590172017c00d80a7043a042c03d81ab04e22864094810d858e0432094c159011a0abc0669031058e07e2086cdc7144a353a05cc16f0132024c0c08175043a008408680b882230abc066410d821600840ac81ab021a1d1c9249154821b004c04682af019a043205cc16f02b205d405c914c821b06ac138919b092640c2077c21d000502e602f80990912016405c8233055e12240668b27017e0df206ec2d122c9017e1198099011e017c2448059059a037447180e281bb02642448059059a017c0479191051e238c8d2405f81320b3424480590026017c1fe80b706f9017e04c82cd09120164100822501ba03bc02f908b01c603fe14791a480bf12241688289236e44e484880cd00be094413b40efa322038c975877d232d038e15b82d1230d02f61d38c7718a206c4638408d803a197c001808d11f25982046c08d0e0a04ca046c42d003b033c00e808d017a17ecaad816b00ea06da05ec08d0006004c067810b017a030404b818f036e16142aa816b0db6188c1af895c817b042c046801d0006033c05e80e30cba1b6c0aa868302d6089c17f40e3819e1554382818e817b042c9b68013019e19e40aa83df02d605a40a78471017a15549908597031e14141e286ed03860d7c34b40bd819e153436d82ff099a0654477408d803a033c0b181b70ab6197403ac0c102a900760a88705036d000e0018705023d000e001815902de016a001c01d09fe043c08f80c1021601d40018169011901d6067816b25ce19a4acf833f2575000e00e863f0a5613fc08780c9019e05dc0a7814502a2154c03a800311de013c0af817d01e21674212848503861ce40d381d880eb13fc087801d0a5605dc2a9814f0c7e032400980cf00ea08ac39c815f017a10242128535038605f4a2689a2817b03240788111001a1ed203ac4ff003a14ac0bb80cf02a2043c0c381671f36053c085871b00ea10245d240758a5605dc0a880cf0192029c08f80c1021604fc31f874502e6053c29a92b7085e499c05180ca803b13fc087811f0182042c05380cf002603fc077810d031205c40b7816325ce19a400e81c7081a006c000811121160c0c0d384b100ea01fe7cd80cb027d0076077816f09fe043c00e8273084e044403f401d823e03bc0b184ff021e033c9738669025205bc0b88189021a03fc060810b0192029c00a817d174a101c1ef801d261e121405181c301c6032c08481a700ea02f409b41a7830e0abc0ed4195810205f492240d18d32034444e88a323f6209c1984191819e4bac191410f835205a40a940d383622bca009c0cf0dfe025c2cf810f02d2058406f84af0dfa05bc06981590216004c053821d0d32064417f81a7036a483c0e7819512ea2f7a0e7c4e11aa506561338194836b2d2c5788b51168a0e8c91a41a7821e05bc25780130216034c0ac81690dfe05840c882ff0dfa14e40d392490021069e085810f02de12bc00980d302b205a437f81610322033c06f86fd014e14e403e82ff034e1cb400841a780220d6439780fd1b8d065669b86b721d1064631c928282b313fc0d340d3821e033c021863b01a61bfc04b408d837602340ac413f827e2baa087c6fd0dfe043a09bcf9b027d043e0a9810f0c76042c00980a7043a033c08f8097031e037c0e79405099a106c0bb95fd026e05440c381b51f36032c5758b11162e2c2c39583fa830f158411b410f8dfa016a05dc1510ec60582009c6fd02ea05ac08781d1019e016c0a9863b084e0f7c009815b046a4adc05d401382ea05ac08781d100b618ec1ef8153021605c4053821d019e004c1a3833f0a6e061ca3486c51d5a522c225868f0d220f14077963f083657f414f82b4830f033c13f83950a0a075416285592b3e03bc3f0401382ea043c0b581d102e2029c10e81e906860abc02d863b02a6042c067946908960b2c077841b2bfa078406080130f720e740c381912135061e0c381950041078608594690ede07820cad4ff032907a60ba816b021e074402d863b07be042c10e80cf0692038c13f81c307361a44a45832103c31bfc0b0410f82d605c40ba801b0dfa04440a9805b0216033c0f080c902b213fc077817f021e19a439c868b0a49078602d80cf2c821bfc06f41d5819e59120e9c28b2a11074648195588207441c08141cf809a20f20e5c0cf0a4901ae334961d069900160358004808301040024035806a001203fc07f000900c60188004838f13bc0024125824a00120e2c2a3000906d60da8004838349ec00241bf87e600120dec1cb000906eeb5e8004836f0dcc00241b384de00120d4c6cd000903c60788004834f4bdc00241a3838a00120cfd2f3000906665248004831f087c002418991ae00120c0c1bb0009042e085800482db23b40024161843600120aeca31000905664d9800482970f640024143943a001209ec9db0009047e32b8004821b1ccc00240ff93960012079c617000903be903800481bf) (ReplayFast.packedGroup 6 0x3c01480110812013c0c381671f36013c024800d069a1d1c96b874304a60be4306803506c2121c38a808b205500a609681530aa6016c31f834c802304b410e80030835003e096800902a6152caac805b019e056c201853507be0652003c12d0012054c02d810b019e001c2c985950b2e14142a483c50699001e004812d00b601340b18153084e5564053810b0026033c0078081027a100c1ef8195004e03a4093817b096203940d3800701ce01fa007c163019e1564004812d00b60874001802d0e9e013408d9559083617f401781bf0052003c14a86e4801f06fc004812d00b6087400184cd02a6109caac80a70216004c385800f03f60a9406680571456483c008804300aa447c3bf911680af04b4066821d0006004401ac3b728dd00a60df8013005200d451d402f801204b402d821d000613340168153014e042c3fe81870286236c0768f9b21061d340dc8aeb0a7e2c2a016c63f025a1b0c305871325062804085876c802304b410e92b502ea054c02d802d1f1a41243be905520a6030403187710026154c2a48427209e3fec02b80650a6e0d2480c8119040e00bc00888ee80cb0804111802f8c3a40240178089066e238417e864d037a4062031c1751f1a0c141938325067e0d0c7fd901926c6015c96a82072012211401782e4805b1dfc09692b502ea054c10e8e3f1c7a3e2c820877b209a412c06280c1014e022c0b581711ff23fd402b8519005a08bc0318539261e109c177926711723fb43fd80f72929018e3b88101067e14f492486b701ee1fca030c5631719017e1aa94fd0541009602f8285004a3c5202fce1305a2382202ec0cf012d010e249808680830bac15a40398852033c01c8181001a002c5d281390bf6104c292816c807f18fc4568417001a002c2148139039500f633493a700722e94005818080730a0c82c4037806e46ec1428fd2806f09c41618fda806704841584031843a03ea014c3bb1316154409a4017838609d414940119d5a133406181c4801305a400b80110052010401b8547013a00cc0d48597037608a42ad83f502ea05bc29c8031023a449c85590d5133e0d3c083806321f60c1498b81ad00720022018c169002e00440148041006e151c01981a90a0a165c2ca855b037605d40189123069e3eac195824921321dfc8b0403182d2005c0088029006e11a40db80130082151c01981a90b2e164c2c1855b037605d40b785390c9600c41a78305007a0f343bf916b21ae42c476c806325c500f633580cf0806077c96489a28063192c2348539217e428c89280631db21dfc44b912d25a60f34018931701420c149588702806f00cc0088169002e00a40dd822902ea006c1a79123056e449a019c169002e004401481bb045205d40198037054e0adc0ae9176806f00cc32c8065035e05a400b8011005206a42c181bb045201042ad817502de14e4234854705ae004c44a8897116e0bbc01b803d21a900de29c865900ca0b5c44c88e108d20774114877f006e0f344cb84cd0602186c17e4037880607140508037241e1314841403d813a08a485581070a321f648b98039079a00c487d80c31d5900ce0b48017002200a42ad81bb00860fd40ba816f214e434408e80330efe458431f803783664a0a019c4ab242e43dc8b08205020900a6021806d08be026a008c01702d205d40b780a70a7200dc008801b0a6e00cc85290cf224200a418792eb22ad00a6030963d21ea06b4083806d013600fc80d8029262e205c40d87d9108a027c83e94fb20a209ec8a9865303d500ee8fd8254806700dc216801105a206ac0b781750a7205740344011806e01b400b816902ea05bc053821d0a72119404a84630026004401d90a9215a123c019905700ba017c12890ab0c42123c136909f1d8e00f4445889111ce1f9498c90cb215e41fcafc405d8a363fcc07a80208067019c076851b00663fca008c03708c6004c2328175014e0874008907d00ce03b428d8053203600ce01082a50542513c105401182ea00dc232914f08c6004c0b790a502d2433c083914d1dda0ccc04a80cf0a720174019877f0efa45640089157011615249878075060a055c3fc8547102e02740ca80a30fb2014c80d80f5129101d68a692b1098e454a019d0a5006600e480d90f504da017e06380cd0146067a01dc517067200ec17788b524ea1fc4170861b0c5e189c8718075222900de01b805f025a11ba03ac7d7059e0762034d17721660ce48ac405f82d2010401b85470352165c2c985830ab6033c32e846d00d2025a01bc1690352160c067801b006e017c383809680bf156c32e80cf00e900de01b809100be09c4071405f80be0a9c0d5918880bf03fc8c8403782520a3c16891ac802f005c04c801b011e024c0b480cf027a02940778037083217ec5d28154806f004c00b809902d2033c35581910aad005e02f80910132006c047809302d2033c00b867f0cf61bec3778ba50082055401389a3092d005e03d805f010a02440b78099012606040ac801b011e05a40ba80170f12036c066902b024a00dc05c8ba5287e0d3201bc55b2b261c043cd401782de0264049818102b201ec3a3805f0122006c0b48175014e087403e834d0e9e05fc05c814106b200dc00b40b9810a02640478093017203740f3930e81bb164c0c840b98a0e064203dc05f012205bc04c80930302))) (q (ReplayFast.packedGroup 6 0xc053813d025a003458183a308e648d45c6400d80160e0c8f9400b827a001c10e8b99001328445b64007800604b410e80db000a03cc0a48197000e1ae4264837f23e60182003c003043a04b4002819701b605240798021000e0f7400482a913c653fa004cecd103a24349f28b53022e2c62003c003043a04b4002819701b6052407980211d9a207448693e500c1000e10e81130003033c003801b002a003404080a5027a037c05380a90012000400184ab0032002c4be80490946030cb3084191342012c0138079055e1ff4085801714ce1dec01b400b802a001c00680a5019e037c05480030012042c009813d0102222414e801d0e0a002c025801f174a05ac0354019802a001c00680a5019e037c0548003001202040858013027a0064444829d003a002c00f816b0046204c0358ba48047001c00680a500260054067800901be02a40018019053a1c14087401f819e0fa200ec01b019e106429a87fd0ab1006602496912cc210649b8804a801b00540038019000e006c011800d043a009400e8001003e017c06a401d8046003408f8015000e0454067878b00e21bdc0d287b9003a184c01c836506b64aec0dd816b2d350096011821d001a047c0538021029200940a1807101c22bbc580969d15e900960118007000200340a48021017e007e0038023001a033427f80150036033c00e801f25ce05ac815402381520244001400d8192047c27f8015000e045400d80cf048200340cc816d02c617ec2ab92e702fe2e9401e875106c225ea006c0cf09fe0324120811f022a4a9431f80f111b200344bd836106c618c401f80770afa068a00fd2a501e20034acf86050cd2197424385251c6a0adc71e401d8012087427f8015000e045400d80cf033205b40eb816302e217fc2fd855725ce061c3b781430569006620985fb082a002c5d28007002a223c02c804a802b001c00c800900de005200cc707002b0054003801b00320024019881326f60874046960502ee08c41a440198012016a00ac1590262032427f852d000e006c06780150336271c389865d00e21dba00ac0c909fe14b40ac80070036033c00c801500121e2403880250b3a058c3ee8262803305640dd816500e500560ac8131019213fc296871b000e006c0678f9f174a009402d8015029e0f9c052817f257a269c9874011971628dc5a8400f980203f46c94007800e05ac096801f00ba16140b0821d000600240538013001e06cc0118019003a050c07687d3005219f43408010805304b402d802d2135008e096801f019e037c10e8003014e003c1178019036630045fc838f1be2209c4859396803f087409680070006029c00781b30182006400e822f1802300c9c985d324aa23fc5ed890d067e4e1c5f5401d803a36746cd8a5b003e036469c88a5067e359a00ec01d0046273c9c9833f007623fa011c38f01b216ac3c283b12b0647e492d882b0d9e1b2491b890109821e4c3928244803b36a40bc80d9114a34fc19f8d6a803304b408580a7000e0874001800f0032050ca27822f003a068491a925505160cfc5f4401d985a0e042d68f230ca22fcc091833f17cd0066004800f043a04b400180a702160064117801d0182008c5eb82911859008e4f59234803b08bc076812d021601742cf83d310f648dc480801d1c2e06e200ed0951f3203e4b374019a89e003e10e812d0006029c085800f028606fc0118995001e087409680030216029c0df8023028604f4010801916da26342ea882b1066279c91b850f2a5d0066007821d025a001c0b581710216029c0df8009028603040c780ed02c21d3c0db842700ba167c2c280cf03c604f401085c129fe05241578349061a0ad41e9969f10f621f4056923712021fa4055872703e6009c70b8671039a006458b400f843a04b40038003014e042c007833f134a277c1d2801d130208ba00ec3b12492535c5c584ad16a1003e0968007014e042c10e800f068e269408480b305520c2a007c007025a042c10e80a706920b3c007801d00522db45aa939916dd00a61459235070200ac0978b60801f08bc5b382811715001e0678007001e1c1406f4023845e007658080d315e9005e081801718c62e8c7d28c4c802f0a2c1c08017045e48d40e44017aca600ec43c400f825a087400380030d02029c0858013002e003c011801d0206074c1d3401d8d0219f4096801c804702f4010400f825a001c340867d00260874007801d818201742c280118286030437882b51e6a125a007c12d000e1a04004801108e2109c00b80e7001e007438282a503c9007609680070d0200240088471084e005c073800f014e08741e387050d0219e433e812d00ba16142c486f1056a0bac011958104ca09aca574017825a087400386810cf219f4009870500ba02ec2c280170de20102007c12d001200440538013001a57f400786bf025a0072007c0a7025a002400895fd08e2109c10e800700061a0433e801302a2058c2a980e7001e00740238028801f57f40078047003b032c0298020801f57f40858051019a003c3a392d704a5003e08582ff001e0a943a683888023001c33e812d043a000c3408009014e117420d84cd003a002c024828d02a2039c08595fd002200a638280228023032c007cb1116122c5c4238b06800f0024096810b0026033c0a9805b000e05dc0a8854b0aa6) (q (ReplayFast.packedGroup 5 0x2600080150006001405880c10296050c09e80a70002001c11780091c2e242448591eb1106129ca038bce8013000405380050162000c060814b045e04f410e80070676051c5fc4005800208740538009001a300c0028bf9000e0cec270801105d20fac1528bca8023000c0968016801b0014004821d0002001c0088001001a004a00bc0c501b60334822400f905620bc91b889f0fd616c40008007016e17440538003043a04b400b800f09c211f448e807d033a134a00bc001000e37c41bd808301a249da009c001000e08746ca8da90b62036c65e80d924110046008965d1b2a380440e882723f6242c97890e71a1e35b47499111247e32f438f81831a8100462d9838f0f0a17443a983b10cca4bd4b548ee31222245491b84c1106204ac0c940058012000c10e8001000a00441d880171b52036c35c8012802f000c10e8005001200441d880eb0002001c1a985b3054a32f405a82610d32004e26481f48023029c001821d000204b40088c0108e6004a008c003043a00040538016800b0024053821d0002001440e890d00224eec601401781b61ae426480138ac62fea008c005103a47ec00093a9000d001600480110012004c0008007043a3d941c58e53000a0b9c6d440058012000c10e8001000e04b4002831105ce3672009c0a7000608740008007025a3d941c58e5318022fec18880048023029c001821d000204b40088c031772036c60093bb08e62444a0f8bfa80230204001821d0002001c09685d1002232f49d480db0d7a20ac6d48e01015a53c425e8d9d08f61c62008c001001b0b9c00340098012000c000800701b60e040968005014e002c0068bc700220aa44f591ed29fe16b460c825b045d00461e9854310f616b42d89237030a0c4460c400d94220002005c001000e0e049af400987020024000935f000d002605380030002001c09683810012284461683d310f648dc4809407272e306423981848013000400380a707020abc15491f3185a2f647b88bc6800300040184007800e000c10e800b16da0e040538b010ba20e8c0048b99016203040a1814b168204ec0088b61067e0a1c07690888013002c003821d0011002e006838323e6003400580210b5e029c00980c1160622ec2e883a306ed004e0068013002b0e8c1c1814c8027029c0018b030162050c0a58aef031a2bea006c00b0042000c10e8197001a2dbc06080a702962bd45b385d109f6290457a81431319003610e8021001a029c57a400d871e16bc0c583b125ea1994b54843d0c1e2d9c5a289150e3e2c840988831072a1c8c057400b800604b410e813d014e002c0068b6f15ea11cc18c400d8016) (ReplayFast.packedGroup 2 0xa7000608740008007025a001409e814301e600240058bd7182e49fc600400b801600042e8800900060014060812d01e6050c09e821d000e34346c980d7001e543a004c0050012000400180b10182052c0a180a7000e087400680b70ac60114683400d800602c4060814b027a000410e85631b19)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39067 : (runProg 6 (evenMask 217) (s39067,get4 s39067 0) p39067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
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
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h39 h44 h60 h64 h72 h76 h80 h88 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,Z6950,(R u1 Z3 1)⟩,⟨Z989,Z4386,Z989,Z989⟩,⟨Z1749,Z5266,Z1749,Z1749⟩,⟨(R u113 Z2509 113),Z5978,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z148,Z3618,(R Z7120 u28 28),Z148⟩,⟨Z1165,Z4556,Z1165,Z1165⟩,⟨(R u109 Z1905 109),Z5410,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2673 120),Z6200,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3874,(R Z7520 u28 28),(R (R Z378 u16 16) u24 24)⟩,⟨Z1358,(R Z4782 u72 72),Z1358,Z1358⟩,⟨(R u109 Z2115 109),Z5531,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 (R u88 Z2882 88) 120),(R Z6520 u28 28),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4202,(R Z7730 u28 28),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z4871 u72 72),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2313 109),Z5708,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),Z6718,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3454,(R Z6986 u28 28),(R u65 Z30 65)⟩,⟨Z1024,Z4449,Z1024,Z1024⟩,⟨(R u39 Z1783 39),Z5297,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2525 49),Z6022,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3675,Z7207,(R u65 Z221 65)⟩,⟨(R u88 Z1228 88),Z4603,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1956,Z5437,Z1956,Z1956⟩,⟨Z2754,Z6274,Z2754,Z2754⟩⟩,⟨⟨(R u14 Z477 14),(R Z3986 u72 72),(R Z7578 u28 28),(R u14 Z477 14)⟩,⟨Z1393,(R Z4802 u72 72),Z1393,Z1393⟩,⟨Z2171,Z5558,Z2171,Z2171⟩,⟨(R u60 Z2947 60),Z6560,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4231,(R Z7762 u64 64),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1555 29),Z5196,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2330 45),Z5741,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3208,Z6801,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,Z7010,(R u65 Z64 65)⟩,⟨Z1065,Z4494,Z1065,Z1065⟩,⟨(R u44 Z1826 44),Z5338,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2557 113),Z6082,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z270,Z3739,Z7322,Z270⟩,⟨(R u93 Z1281 93),Z4667,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,Z5467,Z1976,Z1976⟩,⟨Z2778,Z6384,Z2778,Z2778⟩⟩,⟨⟨(R u76 Z539 76),(R Z4009 u72 72),Z7618,(R u76 Z539 76)⟩,⟨(R u76 Z1445 76),(R Z4824 u72 72),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u44 Z2198 44),Z5607,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2992,(R Z6600 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z906,Z4278,(R Z7814 u64 64),Z906⟩,⟨(R u93 Z1593 93),Z5216,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2381 u78 78),Z5782,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3294,Z6840,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3561,Z7060,(R u1 Z102 1)⟩,⟨(R Z1119 u24 24),Z4528,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1850,Z5371,Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z6136,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3799,(R Z7376 u64 64),(R u39 Z320 39)⟩,⟨Z1337,Z4707,Z1337,Z1337⟩,⟨(R u39 Z2034 39),Z5501,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2822 120),Z6436,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z564,(R Z4029 u72 72),(R Z7702 u28 28),Z564⟩,⟨(R u93 Z1487 93),(R Z4847 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2243 44),Z5646,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3038,Z6668,Z3038,Z3038⟩⟩,⟨⟨Z953,Z4342,Z953,Z953⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5240,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u109 Z2421 109),Z5852,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3326,Z6876,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3397,Z6956,(R u1 Z18 1)⟩,⟨Z1005,Z4402,Z1005,Z1005⟩,⟨Z1753,Z5271,Z1753,Z1753⟩,⟨(R u113 Z2513 113),Z5990,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3633,(R (R Z7127 u28 28) u64 64),(R Z165 u12 12)⟩,⟨(R Z1172 u24 24),Z4570,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1924,Z5420,Z1924,Z1924⟩,⟨(R u49 Z2688 49),Z6216,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3878,Z7540,(R u1 Z414 1)⟩,⟨Z1375,(R Z4787 u72 72),Z1375,Z1375⟩,⟨Z2133,Z5536,Z2133,Z2133⟩,⟨(R u120 (R u88 Z2886 88) 120),(R (R Z6530 u28 28) u64 64),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4211,Z7735,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1507 29),(R Z4884 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2317 109),Z5715,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6723,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3460,(R Z6990 u28 28),Z35⟩,⟨Z1029,Z4462,Z1029,Z1029⟩,⟨(R Z1812 u103 103),Z5305,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2529 49),Z6030,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3683,(R Z7240 u28 28),(R u65 Z239 65)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4616,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1962,Z5444,Z1962,Z1962⟩,⟨(R u120 Z2763 120),Z6350,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u76 Z489 76),(R Z3992 u72 72),(R Z7583 u28 28),(R u76 Z489 76)⟩,⟨Z1401,(R Z4807 u72 72),Z1401,Z1401⟩,⟨Z2181,Z5575,Z2181,Z2181⟩,⟨(R u60 Z2957 60),(R Z6567 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4247,Z7773,(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u29 Z1565 29),Z5201,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2334 45),Z5752,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3233 u64 64),Z6810,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3512,Z7024,(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),Z4507,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,Z5347,Z1830,Z1830⟩,⟨(R u49 Z2576 49),Z6094,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3759,Z7327,(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1293 93),Z4674,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1989 39),Z5474,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u39 Z2801 39),Z6396,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4013 u72 72),(R Z7632 u64 64),(R u76 Z544 76)⟩,⟨(R Z1461 u124 124),(R Z4829 u72 72),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2229,Z5612,Z2229,Z2229⟩,⟨(R Z2996 u124 124),Z6612,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z923,Z4296,Z7834,Z923⟩,⟨Z1606,Z5222,Z1606,Z1606⟩,⟨(R u45 Z2385 45),Z5801,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u120 Z3304 120),Z6850,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3570,Z7087,(R u65 Z116 65)⟩,⟨Z1127,Z4533,Z1127,Z1127⟩,⟨Z1857,Z5376,Z1857,Z1857⟩,⟨(R u113 Z2615 113),Z6148,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3814,(R Z7397 u64 64),(R (R Z348 u72 72) u103 103)⟩,⟨Z1344,Z4732,Z1344,Z1344⟩,⟨Z2043,Z5511,Z2043,Z2043⟩,⟨(R u120 Z2868 120),(R Z6448 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4042 u72 72),(R Z7708 u28 28),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1491 93),(R Z4853 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z5658,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3044,Z6680,Z3044,Z3044⟩⟩,⟨⟨Z960,Z4350,Z960,Z960⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5246,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5868,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3333,Z6888,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,Z6962,(R u65 Z22 65)⟩,⟨(R (R Z1015 u24 24) u28 28),Z4416,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1758,Z5278,Z1758,Z1758⟩,⟨(R u113 Z2517 113),Z6000,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3641,Z7146,(R u76 Z176 76)⟩,⟨(R u88 Z1179 88),Z4586,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1937,Z5425,Z1937,Z1937⟩,⟨(R u113 Z2714 113),(R Z6232 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3882,Z7544,(R u65 Z440 65)⟩,⟨(R Z1381 u28 28),(R Z4792 u72 72),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2145,Z5542,Z2145,Z2145⟩,⟨(R u49 Z2908 49),Z6538,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4217,Z7742,(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),(R Z4892 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2321 109),Z5720,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,Z6734,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,Z6995,(R u1 Z39 1)⟩,⟨(R u88 Z1033 88),Z4467,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1817 u103 103),Z5317,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2549 113),Z6062,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3706,(R Z7245 u28 28),(R u14 Z255 14)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4649,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1968,Z5454,Z1968,Z1968⟩,⟨Z2770,(R Z6360 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u76 Z501 76),(R Z3998 u72 72),(R (R Z7587 u28 28) u64 64),(R u76 Z501 76)⟩,⟨Z1408,(R Z4813 u72 72),Z1408,Z1408⟩,⟨(R Z2185 u108 108),Z5587,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2964,Z6578,Z2964,Z2964⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4252,(R Z7795 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1569 29),Z5207,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5760,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3242,(R Z6817 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z87,Z3528,Z7029,Z87⟩,⟨Z1095,Z4514,Z1095,Z1095⟩,⟨Z1834,Z5354,Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z6102,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3764,(R Z7344 u28 28),(R (R Z299 u72 72) u78 78)⟩,⟨Z1315,Z4688,Z1315,Z1315⟩,⟨(R u39 Z1998 39),Z5480,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2805,Z6410,Z2805,Z2805⟩⟩,⟨⟨(R u76 Z548 76),(R Z4021 u72 72),(R Z7692 u28 28),(R u76 Z548 76)⟩,⟨(R u29 Z1473 29),(R Z4836 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2233,Z5620,Z2233,Z2233⟩,⟨(R u60 Z3003 60),(R Z6628 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z929,Z4316,(R Z7841 u64 64),Z929⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5228,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2395 45),Z5809,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3313 u124 124),Z6859,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,Z7097,(R u65 Z126 65)⟩,⟨(R u88 Z1135 88),Z4546,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1866 u108 108),Z5383,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2628,Z6156,Z2628,Z2628⟩⟩,⟨⟨(R Z352 u103 103),Z3823,Z7498,(R Z352 u103 103)⟩,⟨Z1349,(R Z4771 u72 72),Z1349,Z1349⟩,⟨(R u120 Z2068 120),Z5516,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z6500 u28 28),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4047 u72 72),(R Z7719 u28 28),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1495 93),(R Z4859 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z5667,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R Z3048 u124 124),(R Z6686 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z970,Z4364,Z970,Z970⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5253,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2477 80),Z5958,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3341,(R Z6900 u64 64),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,Z6968,(R u65 Z26 65)⟩,⟨(R u88 Z1020 88),Z4435,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1762,Z5284,Z1762,Z1762⟩,⟨(R u113 Z2521 113),Z6012,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3649,Z7165,(R u76 Z187 76)⟩,⟨(R u88 Z1184 88),Z4596,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1946,Z5432,Z1946,Z1946⟩,⟨Z2734,(R Z6250 u28 28),Z2734,Z2734⟩⟩,⟨⟨Z455,Z3923,Z7554,Z455⟩,⟨(R Z1385 u28 28),(R Z4798 u72 72),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u44 Z2152 44),Z5550,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2934 113),Z6550,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z755 80),Z4226,(R Z7747 u64 64),(R u80 Z755 80)⟩,⟨(R u93 Z1535 93),(R Z4903 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2325 109),Z5733,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3195,(R Z6747 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,Z7001,(R u1 Z43 1)⟩,⟨Z1042,Z4486,Z1042,Z1042⟩,⟨Z1822,Z5329,Z1822,Z1822⟩,⟨(R u113 Z2553 113),Z6070,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z263,Z3732,Z7285,Z263⟩,⟨(R u29 Z1255 29),Z4654,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,Z5459,Z1972,Z1972⟩,⟨(R u120 Z2774 120),Z6372,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z528,(R Z4004 u72 72),Z7606,Z528⟩,⟨Z1412,(R Z4817 u72 72),Z1412,Z1412⟩,⟨Z2189,Z5601,Z2189,Z2189⟩,⟨Z2982,Z6588,Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4262,Z7805,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),Z5211,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2358 109),Z5773,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3261,(R Z6834 u28 28),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3538,Z7055,(R u1 Z91 1)⟩,⟨Z1114,Z4520,Z1114,Z1114⟩,⟨(R u44 Z1838 44),Z5364,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2591 49),(R Z6126 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u39 Z309 39),Z3773,(R (R Z7352 u28 28) u64 64),(R u39 Z309 39)⟩,⟨(R Z1329 u28 28),Z4702,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u39 Z2003 39),Z5493,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2815 120),Z6426,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z555,(R Z4025 u72 72),(R (R Z7696 u28 28) u64 64),Z555⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4840 u72 72),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2238 u108 108),Z5637,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 Z3009 60),Z6660,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z933,Z4328,Z7846,Z933⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5234,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u109 Z2409 109),Z5841,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3320,Z6871,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,Z7103,(R u65 Z130 65)⟩,⟨Z1146,Z4551,Z1146,Z1146⟩,⟨(R Z1870 u108 108),Z5389,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2660 120),Z6182,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z366,Z3861,(R Z7514 u28 28),Z366⟩,⟨Z1354,(R Z4775 u72 72),Z1354,Z1354⟩,⟨Z2083,Z5522,Z2083,Z2083⟩,⟨(R u120 Z2877 120),(R Z6512 u28 28),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4196,(R Z7725 u28 28),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),(R Z4866 u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2300 45),Z5688,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3054 60),(R Z6700 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z984,Z4370,Z984,Z984⟩,⟨Z1733,Z5259,Z1733,Z1733⟩,⟨(R u49 Z2505 49),Z5966,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,Z6926,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3392,Z6951,(R u1 Z9 1)⟩,⟨Z992,Z4387,Z992,Z992⟩,⟨Z1750,Z5267,Z1750,Z1750⟩,⟨(R u113 Z2510 113),Z5980,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z160,Z3619,(R Z7122 u28 28),Z160⟩,⟨Z1167,Z4564,Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z5411,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2678 u124 124),Z6204,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3875,(R (R Z7521 u28 28) u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨Z1359,(R Z4783 u72 72),Z1359,Z1359⟩,⟨(R u109 Z2116 109),Z5532,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2883 120),(R Z6524 u28 28),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4203,(R (R Z7731 u28 28) u64 64),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1504 29),(R Z4874 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2314 109),Z5710,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,(R Z6720 u28 28),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3455,(R Z6987 u28 28),(R u65 Z31 65)⟩,⟨(R u88 Z1026 88),Z4450,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1789,Z5298,Z1789,Z1789⟩,⟨(R u49 Z2526 49),Z6024,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3679,(R Z7216 u28 28),(R u65 Z227 65)⟩,⟨(R u88 Z1229 88),Z4604,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1957,Z5438,Z1957,Z1957⟩,⟨(R Z2755 u56 56),Z6284,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u14 Z478 14),(R Z3988 u72 72),(R Z7579 u28 28),(R u14 Z478 14)⟩,⟨Z1394,(R Z4803 u72 72),Z1394,Z1394⟩,⟨Z2172,Z5566,Z2172,Z2172⟩,⟨(R u60 Z2949 60),Z6562,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4235,(R Z7767 u64 64),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1556 29),Z5197,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2331 45),Z5742,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3209,Z6803,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,Z7011,(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),Z4495,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1827 44),Z5341,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2558 113),Z6084,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z283,Z3741,Z7323,Z283⟩,⟨(R u93 Z1286 93),Z4668,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1983 39),Z5468,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2780,Z6386,Z2780,Z2780⟩⟩,⟨⟨(R u76 Z541 76),(R Z4010 u72 72),Z7620,(R u76 Z541 76)⟩,⟨(R u76 Z1447 76),(R Z4825 u72 72),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u44 Z2199 44),Z5608,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z2993 u124 124),Z6606,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z907,Z4280,Z7815,Z907⟩,⟨(R u93 Z1594 93),Z5217,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2382,Z5788,Z2382,Z2382⟩,⟨(R u120 Z3298 120),Z6842,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,Z7062,(R u1 Z103 1)⟩,⟨(R Z1121 u24 24),Z4530,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1851,Z5372,Z1851,Z1851⟩,⟨(R u113 Z2612 113),Z6138,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z340,Z3800,Z7383,Z340⟩,⟨Z1341,Z4708,Z1341,Z1341⟩,⟨(R u39 Z2035 39),Z5502,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2828,Z6438,Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4030 u72 72),(R (R Z7704 u28 28) u64 64),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1488 93),(R Z4849 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 (R u44 Z2245 44) 60),Z5653,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3041,(R Z6672 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z954,Z4343,Z954,Z954⟩,⟨Z1659,Z5241,Z1659,Z1659⟩,⟨(R u109 Z2424 109),Z5855,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3327,(R Z6882 u64 64),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3399,Z6957,(R u65 Z19 65)⟩,⟨(R (R Z1010 u24 24) u28 28),Z4403,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1754,Z5272,Z1754,Z1754⟩,⟨(R u113 Z2514 113),Z5992,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3635,Z7128,(R Z166 u12 12)⟩,⟨(R Z1173 u24 24),Z4572,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1931,Z5421,Z1931,Z1931⟩,⟨(R u49 Z2694 49),Z6224,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3879,Z7541,(R u1 Z415 1)⟩,⟨Z1376,(R Z4788 u72 72),Z1376,Z1376⟩,⟨Z2136,Z5537,Z2136,Z2136⟩,⟨(R u120 Z2887 120),(R (R Z6532 u28 28) u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z724,Z4212,Z7736,Z724⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z4887 u72 72),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2318 109),Z5716,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6725,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3462,(R (R Z6991 u28 28) u64 64),(R u1 Z36 1)⟩,⟨Z1030,Z4463,Z1030,Z1030⟩,⟨(R Z1813 u103 103),Z5306,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2530 49),Z6036,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3684,(R Z7242 u28 28),Z244⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4618,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1963,Z5445,Z1963,Z1963⟩,⟨(R u120 Z2764 120),Z6352,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z495,(R Z3994 u72 72),(R Z7584 u28 28),Z495⟩,⟨Z1404,(R Z4808 u72 72),Z1404,Z1404⟩,⟨Z2182,Z5576,Z2182,Z2182⟩,⟨(R u60 Z2958 60),(R Z6568 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z830,Z4248,(R Z7775 u64 64),Z830⟩,⟨(R u29 Z1566 29),Z5202,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2335 45),Z5754,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3234 u64 64),Z6812,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,Z7025,(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),Z4508,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,Z5350,Z1831,Z1831⟩,⟨(R u49 Z2578 49),Z6096,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3761,Z7330,(R Z296 u72 72)⟩,⟨(R u93 Z1299 93),Z4675,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1993 39),Z5475,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2802,(R Z6400 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R u76 Z545 76),(R Z4014 u72 72),(R Z7688 u28 28),(R u76 Z545 76)⟩,⟨(R u29 Z1468 29),(R Z4831 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2230,Z5615,Z2230,Z2230⟩,⟨Z2997,Z6616,Z2997,Z2997⟩⟩,⟨⟨Z924,Z4310,Z7835,Z924⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5224,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u45 Z2386 45),Z5802,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u120 Z3305 120),(R Z6855 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,Z7089,(R u65 Z117 65)⟩,⟨(R u88 Z1132 88),Z4534,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1860,Z5377,Z1860,Z1860⟩,⟨(R u113 Z2616 113),Z6150,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3816,(R Z7490 u28 28),(R (R Z349 u72 72) u103 103)⟩,⟨Z1346,(R Z4768 u72 72),Z1346,Z1346⟩,⟨Z2045,Z5512,Z2045,Z2045⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z6494 u28 28),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4043 u72 72),(R Z7709 u28 28),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1492 93),(R Z4854 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u44 Z2253 44),Z5661,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3045,Z6682,Z3045,Z3045⟩⟩,⟨⟨Z962,Z4351,Z962,Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5247,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2470 80),Z5935,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3335,(R Z6890 u28 28),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,Z6963,(R u65 Z23 65)⟩,⟨(R u88 Z1016 88),Z4418,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1759,Z5279,Z1759,Z1759⟩,⟨(R u113 Z2518 113),Z6006,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3642,Z7149,(R u76 Z181 76)⟩,⟨(R u88 Z1180 88),Z4587,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1940,Z5426,Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z6238,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3884,(R Z7545 u64 64),(R u65 Z441 65)⟩,⟨(R Z1382 u28 28),(R Z4793 u72 72),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2146,Z5545,Z2146,Z2146⟩,⟨(R u113 Z2921 113),Z6540,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4218,Z7743,(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1530 93),(R Z4893 u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2322 109),Z5723,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3181 u64 64),Z6735,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3467,Z6997,(R u1 Z40 1)⟩,⟨(R u88 Z1034 88),Z4470,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1818,Z5318,Z1818,Z1818⟩,⟨(R u113 Z2550 113),Z6064,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3715,(R (R Z7247 u28 28) u64 64),(R u14 Z256 14)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4650,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1969,Z5455,Z1969,Z1969⟩,⟨(R u120 Z2771 120),Z6362,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z505,(R Z3999 u72 72),Z7589,Z505⟩,⟨Z1409,(R Z4814 u72 72),Z1409,Z1409⟩,⟨(R Z2186 u108 108),Z5593,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2965,Z6580,Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4254,(R Z7796 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),Z5208,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5768,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3258,(R Z6830 u28 28),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z88,Z3531,Z7034,Z88⟩,⟨Z1101,Z4515,Z1101,Z1101⟩,⟨(R u44 Z1835 44),Z5357,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2588 49),Z6114,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z3765,(R Z7345 u28 28),Z300⟩,⟨Z1317,Z4689,Z1317,Z1317⟩,⟨(R u39 Z1999 39),Z5488,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u39 Z2806 39),Z6412,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z550,(R Z4022 u72 72),(R Z7693 u28 28),Z550⟩,⟨(R u29 Z1474 29),(R Z4837 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2235,Z5623,Z2235,Z2235⟩,⟨(R u60 Z3005 60),Z6654,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z930,Z4318,(R Z7842 u64 64),Z930⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5229,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5810,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3317,Z6861,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,Z7098,(R u65 Z127 65)⟩,⟨(R u88 Z1137 88),Z4547,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1867,Z5384,Z1867,Z1867⟩,⟨(R u60 Z2643 60),Z6158,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z354,Z3830,(R Z7500 u64 64),Z354⟩,⟨Z1351,(R Z4772 u72 72),Z1351,Z1351⟩,⟨(R u120 Z2070 120),Z5519,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2874 120),(R Z6502 u28 28),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4048 u72 72),(R Z7720 u28 28),(R u76 Z605 76)⟩,⟨(R u93 Z1496 93),(R Z4861 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5671,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R Z3049 u124 124),(R Z6688 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z979,Z4366,Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5256,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2481 80),Z5960,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3351,(R Z6906 u28 28),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3428,(R Z6982 u28 28),(R u65 Z27 65)⟩,⟨(R u88 Z1021 88),Z4442,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1763,Z5292,Z1763,Z1763⟩,⟨Z2522,Z6016,Z2522,Z2522⟩⟩,⟨⟨(R Z190 u72 72),Z3651,(R Z7171 u64 64),(R Z190 u72 72)⟩,⟨Z1186,Z4599,Z1186,Z1186⟩,⟨Z1948,Z5433,Z1948,Z1948⟩,⟨Z2742,(R Z6252 u28 28),Z2742,Z2742⟩⟩,⟨⟨Z459,(R Z3982 u72 72),(R Z7556 u64 64),Z459⟩,⟨Z1388,(R Z4799 u72 72),Z1388,Z1388⟩,⟨Z2156,Z5552,Z2156,Z2156⟩,⟨(R u113 Z2939 113),Z6552,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z758 80),Z4227,Z7754,(R u80 Z758 80)⟩,⟨(R Z1552 u78 78),Z5193,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2326 109),Z5736,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3205,(R Z6795 u28 28),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3493,Z7003,(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),Z4490,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1823 44),Z5330,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2554 113),Z6072,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3733,Z7307,(R u14 Z264 14)⟩,⟨(R u29 Z1266 29),Z4655,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1973,Z5462,Z1973,Z1973⟩,⟨(R u120 Z2775 120),Z6378,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z531,(R Z4006 u72 72),Z7608,Z531⟩,⟨Z1440,(R Z4819 u72 72),Z1440,Z1440⟩,⟨(R u44 Z2193 44),Z5602,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2989,Z6592,Z2989,Z2989⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4270,Z7806,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),Z5212,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2360 109),Z5774,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3263,(R Z6837 u28 28),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,(R Z7057 u28 28),(R u1 Z92 1)⟩,⟨(R Z1116 u24 24),Z4525,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1845,Z5366,Z1845,Z1845⟩,⟨(R u113 Z2602 113),(R Z6128 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3774,Z7353,(R u39 Z310 39)⟩,⟨(R Z1330 u28 28),Z4703,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2030,Z5494,Z2030,Z2030⟩,⟨(R u120 Z2817 120),Z6428,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z556,(R Z4026 u72 72),(R Z7697 u28 28),Z556⟩,⟨(R u93 Z1484 93),(R Z4842 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2239 u108 108),Z5638,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3012,Z6662,Z3012,Z3012⟩⟩,⟨⟨Z934,Z4332,(R Z7848 u64 64),Z934⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5236,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u109 Z2411 109),Z5842,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3323,Z6872,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z139,Z3615,(R Z7106 u64 64),Z139⟩,⟨Z1148,Z4552,Z1148,Z1148⟩,⟨Z1871,Z5398,Z1871,Z1871⟩,⟨(R u120 Z2661 120),Z6184,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3866,(R Z7516 u28 28),(R (R Z374 u16 16) u24 24)⟩,⟨Z1355,(R Z4777 u72 72),Z1355,Z1355⟩,⟨(R u45 Z2084 45),Z5523,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2878 120),(R Z6514 u28 28),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4198,(R (R Z7726 u28 28) u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,(R Z4867 u72 72),Z1500,Z1500⟩,⟨(R u45 Z2303 45),Z5693,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6704,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z985,Z4374,Z985,Z985⟩,⟨Z1734,Z5261,Z1734,Z1734⟩,⟨(R u113 Z2506 113),Z5968,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,Z6929,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3393,Z6953,(R u1 Z10 1)⟩,⟨Z993,Z4388,Z993,Z993⟩,⟨Z1751,Z5268,Z1751,Z1751⟩,⟨(R u113 Z2511 113),(R Z5986 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3620,(R Z7125 u28 28),(R Z163 u12 12)⟩,⟨(R Z1169 u24 24),Z4566,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z1917 109),Z5418,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2681,Z6210,Z2681,Z2681⟩⟩,⟨⟨Z406,Z3876,Z7523,Z406⟩,⟨Z1360,(R Z4784 u72 72),Z1360,Z1360⟩,⟨(R u109 Z2121 109),Z5533,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R u88 Z2884 88) 120),(R Z6527 u28 28),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4206,(R (R Z7732 u28 28) u64 64),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1505 29),(R Z4875 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),Z5711,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6721,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,(R Z6988 u28 28),(R u65 Z32 65)⟩,⟨(R u88 Z1027 88),Z4451,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1799,Z5301,Z1799,Z1799⟩,⟨(R u49 Z2527 49),(R Z6026 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,(R Z7238 u28 28),(R u65 Z232 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4614,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1960,Z5441,Z1960,Z1960⟩,⟨(R Z2757 u56 56),Z6286,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z483 u12 12),(R Z3990 u72 72),(R Z7580 u28 28),(R Z483 u12 12)⟩,⟨Z1395,(R Z4804 u72 72),Z1395,Z1395⟩,⟨Z2179,Z5567,Z2179,Z2179⟩,⟨Z2952,Z6564,Z2952,Z2952⟩⟩,⟨⟨(R u80 Z813 80),Z4236,Z7770,(R u80 Z813 80)⟩,⟨(R u29 Z1557 29),Z5198,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2332 45),Z5745,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3211,(R Z6805 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,(R Z7015 u64 64),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z4496,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,Z5342,Z1828,Z1828⟩,⟨Z2574,Z6088,Z2574,Z2574⟩⟩,⟨⟨Z292,Z3756,Z7324,Z292⟩,⟨(R u93 Z1287 93),Z4670,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1984 39),Z5471,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2785,Z6388,Z2785,Z2785⟩⟩,⟨⟨(R u76 Z542 76),(R Z4011 u72 72),(R Z7622 u64 64),(R u76 Z542 76)⟩,⟨(R u76 Z1451 76),(R Z4827 u72 72),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2205,Z5610,Z2205,Z2205⟩,⟨(R Z2994 u124 124),Z6608,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z908,Z4288,(R Z7816 u64 64),Z908⟩,⟨(R u93 Z1595 93),Z5220,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2383 45),Z5797,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u120 Z3299 120),(R Z6847 u64 64),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,Z7066,(R u1 Z104 1)⟩,⟨(R u88 Z1122 88),Z4531,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1854,Z5373,Z1854,Z1854⟩,⟨(R u113 Z2613 113),Z6140,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z343,Z3810,Z7389,Z343⟩,⟨Z1342,Z4730,Z1342,Z1342⟩,⟨(R u39 Z2037 39),Z5508,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z2839 u103 103),Z6440,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4031 u72 72),(R Z7706 u28 28),(R u76 Z593 76)⟩,⟨(R u93 Z1489 93),(R Z4850 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2247 44),Z5654,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3042,Z6674,Z3042,Z3042⟩⟩,⟨⟨Z958,Z4345,Z958,Z958⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5242,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2435,Z5856,Z2435,Z2435⟩,⟨Z3328,(R Z6883 u64 64),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,(R Z6958 u64 64),(R u65 Z20 65)⟩,⟨(R (R Z1011 u24 24) u28 28),Z4404,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1755,Z5275,Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z5996,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3637,Z7137,(R Z167 u12 12)⟩,⟨(R u88 Z1175 88),Z4583,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1934,Z5422,Z1934,Z1934⟩,⟨(R u113 Z2708 113),Z6226,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3880,Z7542,(R u1 Z420 1)⟩,⟨Z1378,(R Z4789 u72 72),Z1378,Z1378⟩,⟨(R u44 Z2138 44),Z5540,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u49 Z2895 49),Z6534,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z741,Z4215,Z7738,Z741⟩,⟨(R u29 Z1509 29),(R Z4888 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2319 109),Z5718,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6728,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,Z6992,(R u1 Z37 1)⟩,⟨Z1031,Z4464,Z1031,Z1031⟩,⟨(R Z1814 u103 103),Z5312,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2531 49),Z6052,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3688,(R Z7243 u28 28),Z247⟩,⟨(R u88 Z1238 88),Z4619,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1966,Z5449,Z1966,Z1966⟩,⟨Z2768,(R Z6358 u28 28),Z2768,Z2768⟩⟩,⟨⟨(R u76 Z499 76),(R Z3995 u72 72),(R Z7585 u28 28),(R u76 Z499 76)⟩,⟨Z1406,(R Z4811 u72 72),Z1406,Z1406⟩,⟨(R Z2183 u108 108),Z5579,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z2959 60),Z6570,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4250,(R Z7786 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),Z5203,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5756,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3235 u64 64),Z6813,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3525,(R Z7026 u64 64),(R u65 Z70 65)⟩,⟨(R u93 Z1088 93),Z4510,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1832 44),Z5352,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2579 49),(R Z6098 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3762,(R Z7331 u64 64),(R (R Z297 u72 72) u78 78)⟩,⟨Z1304,Z4686,Z1304,Z1304⟩,⟨(R u39 Z1994 39),Z5476,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u39 Z2803 39),(R Z6406 u28 28),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4015 u72 72),(R Z7689 u28 28),(R u76 Z546 76)⟩,⟨(R u29 Z1470 29),(R Z4832 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2231,Z5616,Z2231,Z2231⟩,⟨(R Z2998 u124 124),Z6620,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z926,Z4311,(R Z7836 u64 64),Z926⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5225,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5805,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3306,Z6857,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,(R Z7094 u64 64),(R u65 Z118 65)⟩,⟨(R u88 Z1133 88),Z4535,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1863,Z5380,Z1863,Z1863⟩,⟨(R u113 Z2617 113),Z6152,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3817,Z7493,(R (R Z350 u72 72) u103 103)⟩,⟨Z1347,(R Z4769 u72 72),Z1347,Z1347⟩,⟨Z2048,Z5514,Z2048,Z2048⟩,⟨(R u120 Z2871 120),(R Z6496 u28 28),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4044 u72 72),(R (R Z7711 u28 28) u64 64),(R u76 Z599 76)⟩,⟨(R u93 Z1493 93),(R Z4857 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z5662,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R Z3046 u124 124),Z6683,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z967,Z4352,Z967,Z967⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5248,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2471 80),Z5954,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3337,Z6895,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,Z6965,(R u65 Z24 65)⟩,⟨Z1017,Z4422,Z1017,Z1017⟩,⟨Z1760,Z5280,Z1760,Z1760⟩,⟨(R u113 Z2519 113),Z6008,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3644,(R Z7151 u64 64),(R u76 Z182 76)⟩,⟨(R u88 Z1181 88),Z4593,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1943,Z5429,Z1943,Z1943⟩,⟨(R u113 Z2726 113),Z6242,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3885,Z7552,(R u65 Z447 65)⟩,⟨(R Z1383 u28 28),(R Z4794 u72 72),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u44 Z2150 44),Z5546,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2927 113),Z6546,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4219,Z7745,(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),(R Z4896 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),Z5724,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3182 u64 64),(R Z6737 u28 28),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,Z6998,(R u1 Z41 1)⟩,⟨Z1035,Z4471,Z1035,Z1035⟩,⟨(R u44 Z1820 44),Z5322,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2551 113),Z6066,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3726,Z7269,(R u14 Z261 14)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z4652,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1970,Z5457,Z1970,Z1970⟩,⟨(R u120 Z2772 120),Z6366,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4000 u72 72),Z7597,(R Z510 u78 78)⟩,⟨Z1410,(R Z4815 u72 72),Z1410,Z1410⟩,⟨Z2187,Z5598,Z2187,Z2187⟩,⟨Z2978,Z6582,Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4256,Z7803,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z5209,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2356 109),Z5769,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3259,(R Z6831 u28 28),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3533,(R Z7035 u64 64),(R u1 Z89 1)⟩,⟨Z1102,Z4518,Z1102,Z1102⟩,⟨(R u44 Z1836 44),Z5358,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2589 49),Z6118,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z306,Z3767,(R Z7347 u28 28),Z306⟩,⟨Z1327,Z4691,Z1327,Z1327⟩,⟨(R u39 Z2001 39),Z5489,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u39 Z2807 39),Z6416,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z551,(R Z4023 u72 72),(R Z7694 u28 28),Z551⟩,⟨(R u29 Z1476 29),(R Z4838 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2236 u108 108),Z5624,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z3006 60),Z6656,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z931,Z4322,Z7843,Z931⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5230,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5816,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3318,(R Z6862 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,Z7099,(R u65 Z128 65)⟩,⟨Z1138,Z4548,Z1138,Z1138⟩,⟨(R Z1868 u108 108),Z5385,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u60 Z2648 60),(R Z6166 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z357,Z3854,(R Z7512 u28 28),Z357⟩,⟨Z1352,(R Z4773 u72 72),Z1352,Z1352⟩,⟨(R u120 Z2073 120),Z5520,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R u88 Z2875 88) 120),(R Z6504 u28 28),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4194,(R Z7721 u28 28),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1497 93),(R Z4862 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2297 45),Z5675,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3050 u124 124),Z6692,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z980,Z4367,Z980,Z980⟩,⟨Z1712,Z5257,Z1712,Z1712⟩,⟨(R Z2482 u108 108),Z5962,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3352,Z6911,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3451,(R Z6983 u28 28),(R u65 Z28 65)⟩,⟨(R u88 Z1022 88),Z4444,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1765,Z5293,Z1765,Z1765⟩,⟨(R u49 Z2523 49),Z6018,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,Z3671,Z7175,Z194⟩,⟨Z1193,Z4600,Z1193,Z1193⟩,⟨Z1949,Z5434,Z1949,Z1949⟩,⟨Z2743,Z6270,Z2743,Z2743⟩⟩,⟨⟨(R u14 Z465 14),(R Z3983 u72 72),Z7559,(R u14 Z465 14)⟩,⟨Z1390,(R Z4800 u72 72),Z1390,Z1390⟩,⟨Z2161,Z5553,Z2161,Z2161⟩,⟨Z2942,Z6556,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z759 80),Z4228,(R Z7758 u64 64),(R u80 Z759 80)⟩,⟨Z1553,Z5194,Z1553,Z1553⟩,⟨(R u109 Z2328 109),Z5737,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3206,Z6797,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,Z7007,(R u1 Z45 1)⟩,⟨(R u29 Z1051 29),Z4491,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1824,Z5333,Z1824,Z1824⟩,⟨(R u113 Z2555 113),Z6078,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3735,Z7312,(R u14 Z265 14)⟩,⟨(R u29 Z1267 29),Z4656,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1974,Z5463,Z1974,Z1974⟩,⟨(R u120 Z2776 120),Z6380,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4007 u72 72),Z7610,(R Z534 u12 12)⟩,⟨Z1441,(R Z4820 u72 72),Z1441,Z1441⟩,⟨(R u44 Z2196 44),Z5603,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z2990,Z6596,Z2990,Z2990⟩⟩,⟨⟨Z883,Z4274,Z7809,Z883⟩,⟨(R u93 Z1591 93),Z5213,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2361 109),Z5778,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u120 Z3292 120),(R (R Z6838 u28 28) u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3542,Z7058,(R u1 Z99 1)⟩,⟨(R Z1117 u24 24),Z4526,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1847,Z5367,Z1847,Z1847⟩,⟨(R u113 Z2603 113),Z6130,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3793,Z7362,(R u39 Z315 39)⟩,⟨(R Z1333 u28 28),Z4704,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u39 Z2031 39),Z5497,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2818 120),Z6430,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z557,(R Z4027 u72 72),(R Z7699 u28 28),Z557⟩,⟨(R u93 Z1485 93),(R Z4843 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2240 u108 108),Z5642,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3018,Z6664,Z3018,Z3018⟩⟩,⟨⟨Z936,Z4334,(R Z7852 u64 64),Z936⟩,⟨(R u88 Z1650 88),Z5237,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 Z2412 109),Z5845,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3324,(R Z6873 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R Z7118 u28 28),Z141⟩,⟨Z1160,Z4553,Z1160,Z1160⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5401,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2666 120),(R Z6190 u28 28),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z375 u16 16),Z3868,(R Z7517 u28 28),(R Z375 u16 16)⟩,⟨Z1356,(R Z4778 u72 72),Z1356,Z1356⟩,⟨Z2107,Z5526,Z2107,Z2107⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z6516 u28 28),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4199,(R Z7727 u28 28),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),(R Z4869 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2304 45),Z5700,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z6708 u64 64),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z986,Z4378,Z986,Z986⟩,⟨Z1735,Z5262,Z1735,Z1735⟩,⟨(R u113 Z2507 113),Z5974,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3372,Z6946,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3395,Z6955,(R u1 Z11 1)⟩,⟨Z999,Z4395,Z999,Z999⟩,⟨Z1752,Z5270,Z1752,Z1752⟩,⟨(R u113 Z2512 113),(R Z5988 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z164,Z3632,(R Z7126 u28 28),Z164⟩,⟨(R Z1170 u24 24),Z4568,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1920 u103 103),Z5419,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),Z6212,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3877,Z7531,(R u1 Z408 1)⟩,⟨Z1374,(R Z4786 u72 72),Z1374,Z1374⟩,⟨(R u109 Z2122 109),Z5535,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u88 Z2885 88) 120),(R Z6528 u28 28),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4210,Z7733,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z4883 u72 72),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2316 109),Z5712,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6722,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,(R Z6989 u28 28),(R u65 Z34 65)⟩,⟨(R u88 Z1028 88),Z4452,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1800,Z5302,Z1800,Z1800⟩,⟨(R u49 Z2528 49),(R Z6028 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3682,(R Z7239 u28 28),(R u65 Z233 65)⟩,⟨(R u88 Z1232 88),Z4615,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1961,Z5442,Z1961,Z1961⟩,⟨(R u120 Z2762 120),(R Z6292 u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u76 Z488 76),(R Z3991 u72 72),(R Z7582 u28 28),(R u76 Z488 76)⟩,⟨Z1396,(R Z4806 u72 72),Z1396,Z1396⟩,⟨Z2180,Z5572,Z2180,Z2180⟩,⟨Z2953,(R Z6566 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4246,Z7771,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1564 29),Z5199,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5746,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3229,(R Z6807 u28 28),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,Z7023,(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),Z4506,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1829 44),Z5345,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2575,Z6092,Z2575,Z2575⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3758,Z7326,(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1292 93),Z4671,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1987 39),Z5472,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2787,Z6394,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z543 76),(R Z4012 u72 72),Z7625,(R u76 Z543 76)⟩,⟨(R u76 Z1453 76),(R Z4828 u72 72),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2209,Z5611,Z2209,Z2209⟩,⟨(R Z2995 u124 124),Z6610,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z920,Z4294,(R Z7817 u64 64),Z920⟩,⟨Z1604,Z5221,Z1604,Z1604⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5800,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3300,Z6848,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3569,Z7082,(R u65 Z115 65)⟩,⟨(R u88 Z1124 88),Z4532,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1856,Z5375,Z1856,Z1856⟩,⟨(R u113 Z2614 113),Z6146,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3813,Z7390,(R Z347 u72 72)⟩,⟨Z1343,Z4731,Z1343,Z1343⟩,⟨(R u39 Z2039 39),Z5510,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2867 120),Z6444,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4032 u72 72),(R Z7707 u28 28),(R u76 Z594 76)⟩,⟨(R u93 Z1490 93),(R Z4852 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z5656,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3043,Z6676,Z3043,Z3043⟩⟩,⟨⟨Z959,Z4346,Z959,Z959⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5245,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u44 Z2440 44),Z5862,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3331,Z6887,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R Z6960 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z1014 u24 24) u28 28),Z4414,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1756,Z5276,Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z5998,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3639,Z7139,(R u76 Z175 76)⟩,⟨(R u88 Z1177 88),Z4584,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1936,Z5424,Z1936,Z1936⟩,⟨(R u113 Z2713 113),(R Z6231 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,Z7543,(R u65 Z434 65)⟩,⟨Z1380,(R Z4790 u72 72),Z1380,Z1380⟩,⟨(R u44 Z2140 44),Z5541,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u49 Z2902 49),Z6536,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4216,(R Z7740 u64 64),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z4889 u72 72),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2320 109),Z5719,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6730 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3464,Z6993,(R u1 Z38 1)⟩,⟨(R u88 Z1032 88),Z4466,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1815,Z5316,Z1815,Z1815⟩,⟨(R u49 Z2532 49),(R Z6060 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3697,(R Z7244 u28 28),(R u14 Z249 14)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4620,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1967,Z5452,Z1967,Z1967⟩,⟨Z2769,(R Z6359 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u76 Z500 76),(R Z3996 u72 72),(R Z7586 u28 28),(R u76 Z500 76)⟩,⟨Z1407,(R Z4812 u72 72),Z1407,Z1407⟩,⟨(R Z2184 u108 108),Z5580,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z2962 60),Z6572,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4251,Z7789,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),Z5206,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2337 45),Z5759,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3237,Z6815,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3527,Z7028,(R u65 Z71 65)⟩,⟨Z1091,Z4512,Z1091,Z1091⟩,⟨(R u44 Z1833 44),Z5353,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2586 49),(R Z6100 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3763,(R Z7343 u28 28),(R Z298 u78 78)⟩,⟨Z1307,Z4687,Z1307,Z1307⟩,⟨(R u39 Z1996 39),Z5479,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u39 Z2804 39),(R Z6408 u28 28),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4016 u72 72),(R Z7691 u28 28),(R u76 Z547 76)⟩,⟨(R u29 Z1472 29),(R Z4833 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2232,Z5618,Z2232,Z2232⟩,⟨Z2999,Z6624,Z2999,Z2999⟩⟩,⟨⟨Z927,Z4314,Z7837,Z927⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5226,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2394 45),Z5806,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u120 Z3310 120),Z6858,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R Z7096 u28 28),(R u65 Z125 65)⟩,⟨(R u88 Z1134 88),Z4536,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1865 u108 108),Z5381,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2626,Z6154,Z2626,Z2626⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3818,Z7496,(R (R Z351 u72 72) u103 103)⟩,⟨Z1348,(R Z4770 u72 72),Z1348,Z1348⟩,⟨Z2067,Z5515,Z2067,Z2067⟩,⟨(R u120 Z2872 120),(R Z6498 u28 28),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4046 u72 72),(R Z7718 u28 28),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1494 93),(R Z4858 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z5666,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R Z3047 u124 124),Z6684,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z969,Z4362,Z969,Z969⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5249,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2476 80),Z5956,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3339,Z6897,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3424,Z6967,(R u65 Z25 65)⟩,⟨Z1018,Z4426,Z1018,Z1018⟩,⟨Z1761,Z5283,Z1761,Z1761⟩,⟨(R u113 Z2520 113),Z6010,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z183,Z3647,(R Z7162 u64 64),Z183⟩,⟨(R u88 Z1182 88),Z4595,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1945,Z5430,Z1945,Z1945⟩,⟨Z2731,Z6244,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z452 65),Z3886,Z7553,(R u65 Z452 65)⟩,⟨(R Z1384 u28 28),(R Z4797 u72 72),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u44 Z2151 44),Z5549,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2933 113),Z6548,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z750 u13 13),Z4220,Z7746,(R Z750 u13 13)⟩,⟨(R u93 Z1533 93),(R Z4897 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2324 109),Z5732,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3183,Z6742,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,(R Z7000 u64 64),(R u1 Z42 1)⟩,⟨Z1039,Z4474,Z1039,Z1039⟩,⟨Z1821,Z5327,Z1821,Z1821⟩,⟨(R u113 Z2552 113),Z6068,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3729,(R Z7271 u64 64),(R u14 Z262 14)⟩,⟨Z1254,Z4653,Z1254,Z1254⟩,⟨Z1971,Z5458,Z1971,Z1971⟩,⟨(R u120 Z2773 120),Z6368,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z512,(R Z4002 u72 72),(R Z7604 u64 64),Z512⟩,⟨Z1411,(R Z4816 u72 72),Z1411,Z1411⟩,⟨(R Z2188 u108 108),Z5599,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2979,Z6584,Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4260,Z7804,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),Z5210,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2357 109),Z5772,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3260,(R Z6833 u28 28),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,(R Z7042 u28 28),(R u1 Z90 1)⟩,⟨Z1105,Z4519,Z1105,Z1105⟩,⟨Z1837,Z5363,Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z6120,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z308,Z3769,(R Z7350 u28 28),Z308⟩,⟨(R Z1328 u28 28),Z4692,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u39 Z2002 39),Z5492,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2809 u56 56),Z6420,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z554,(R Z4024 u72 72),(R Z7695 u28 28),Z554⟩,⟨(R u29 Z1477 29),(R Z4839 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2237 u108 108),Z5633,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 Z3008 60),Z6658,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z932,Z4326,Z7844,Z932⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5233,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u45 Z2398 45),Z5838,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3319,Z6869,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,Z7101,(R u65 Z129 65)⟩,⟨Z1140,Z4550,Z1140,Z1140⟩,⟨(R Z1869 u108 108),Z5388,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2651 u56 56),(R Z6168 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z360,Z3860,(R Z7513 u28 28),Z360⟩,⟨Z1353,(R Z4774 u72 72),Z1353,Z1353⟩,⟨(R (R Z2078 u72 72) u103 103),Z5521,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 (R u88 Z2876 88) 120),(R Z6510 u28 28),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4195,(R (R Z7722 u28 28) u64 64),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1498 93),(R Z4863 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2299 45),Z5679,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3051,Z6696,Z3051,Z3051⟩⟩,⟨⟨Z983,Z4368,Z983,Z983⟩,⟨Z1723,Z5258,Z1723,Z1723⟩,⟨(R u49 Z2498 49),Z5964,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3355,Z6914,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3452,(R Z6984 u28 28),(R u65 Z29 65)⟩,⟨Z1023,Z4446,Z1023,Z1023⟩,⟨(R u39 Z1770 39),Z5296,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2524 49),Z6020,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3672,(R Z7204 u28 28),(R u1 Z195 1)⟩,⟨Z1200,Z4602,Z1200,Z1200⟩,⟨Z1951,Z5436,Z1951,Z1951⟩,⟨Z2752,Z6272,Z2752,Z2752⟩⟩,⟨⟨(R u14 Z476 14),(R Z3984 u72 72),Z7561,(R u14 Z476 14)⟩,⟨Z1391,(R Z4801 u72 72),Z1391,Z1391⟩,⟨Z2170,Z5554,Z2170,Z2170⟩,⟨Z2946,Z6558,Z2946,Z2946⟩⟩,⟨⟨Z776,Z4229,Z7761,Z776⟩,⟨(R u29 Z1554 29),Z5195,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2329,Z5738,Z2329,Z2329⟩,⟨Z3207,Z6798,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,(R Z7008 u64 64),(R u65 Z62 65)⟩,⟨(R u29 Z1057 29),Z4492,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1825,Z5335,Z1825,Z1825⟩,⟨(R u113 Z2556 113),Z6080,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3738,(R Z7321 u28 28),(R u14 Z267 14)⟩,⟨Z1278,Z4666,Z1278,Z1278⟩,⟨Z1975,Z5464,Z1975,Z1975⟩,⟨Z2777,Z6382,Z2777,Z2777⟩⟩,⟨⟨(R Z536 u12 12),(R Z4008 u72 72),(R Z7611 u64 64),(R Z536 u12 12)⟩,⟨(R u76 Z1442 76),(R Z4821 u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 Z2197 44),Z5606,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2991,(R Z6598 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z894,Z4276,Z7810,Z894⟩,⟨(R u93 Z1592 93),Z5215,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2363 109),Z5781,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3293,Z6839,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3543,Z7059,(R u1 Z100 1)⟩,⟨(R Z1118 u24 24),Z4527,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1848,Z5368,Z1848,Z1848⟩,⟨(R u113 Z2604 113),Z6132,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z317,Z3794,(R Z7369 u64 64),Z317⟩,⟨Z1335,Z4706,Z1335,Z1335⟩,⟨(R u39 Z2032 39),Z5498,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2820 120),Z6432,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z558,(R Z4028 u72 72),(R Z7701 u28 28),Z558⟩,⟨(R u93 Z1486 93),(R Z4844 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2241,Z5645,Z2241,Z2241⟩,⟨Z3037,Z6666,Z3037,Z3037⟩⟩,⟨⟨Z941,Z4335,Z941,Z941⟩,⟨(R u80 Z1651 80),Z5238,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u109 Z2420 109),Z5846,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3325,Z6875,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z147,Z3617,(R Z7119 u28 28),Z147⟩,⟨Z1161,Z4554,Z1161,Z1161⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5403,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u120 Z2667 120),(R Z6192 u28 28),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3873,(R Z7519 u28 28),(R (R Z377 u16 16) u24 24)⟩,⟨Z1357,(R Z4779 u72 72),Z1357,Z1357⟩,⟨(R u109 Z2110 109),Z5527,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R u88 Z2881 88) 120),(R Z6518 u28 28),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u14 Z688 14),Z4200,(R (R Z7729 u28 28) u64 64),(R u14 Z688 14)⟩,⟨(R u29 Z1502 29),(R Z4870 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5701,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z6712 u64 64),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z988,Z4380,Z988,Z988⟩,⟨Z1736,Z5263,Z1736,Z1736⟩,⟨(R u113 Z2508 113),Z5976,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3373,(R Z6948 u28 28),Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39067 ok39067)
