import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s24230 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98959536390168) (lf 57349) (lf 57349)) (node (lf 105015777091735) (lf 1130504670935449612) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338135) (lf 882783597659455502) (lf 6510338135) (lf 6510338135)) (node (lf 3514795) (lf 891820483728162884) (lf 3514795) (lf 3514795))) (node (node (lf 29139004497941) (lf 138546787188760) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362592303) (lf 137999715794980) (lf 4362592303) (lf 4362592303)) (node (lf 7047274567) (lf 8781397859094644441110) (lf 7047274567) (lf 7047274567)) (lf 3473729)) (node (node (lf 10773348927599370608674) (lf 139646433034268) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 59928820162629) (lf 138001863278660) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718383) (lf 9076626836764408348708) (lf 17114718383) (lf 17114718383)) (lf 3383707)) (node (node (lf 91277957943850287122169894) (lf 9297942734051098345516) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215151174) (lf 140754334695542) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986815065) (lf 1062950674377408560) (lf 7986815065) (lf 7986815065)) (lf 107215269134366))) (node (node (node (lf 2617368583) (lf 112155286552600) (lf 2617368583) (lf 2617368583)) (node (lf 4362543129) (lf 1130538755796418572) (lf 4362543129) (lf 4362543129)) (node (lf 141302345474265) (lf 6125057704176870785044) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522845) (lf 9002983993249698086980) (lf 3522845) (lf 3522845))) (node (node (lf 84023517546404981246148614) (lf 1144052852273938456) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543153) (lf 137999850012710) (lf 4362543153) (lf 4362543153)) (node (lf 1908841) (lf 7969876227838769135638) (lf 1908841) (lf 1908841)) (lf 3539277)) (node (node (lf 1368229) (lf 918828887084204062) (lf 1368229) (lf 1368229)) (node (lf 1062970472097464460) (lf 972886381565771846) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13577312605488242360368) (lf 1071946878650286116) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 98966985670680)) (node (node (lf 1369155863667154988) (lf 8855355984270085161004) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 9076770979996205891734) (lf 76971183046668) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 1071965570347876400) (lf 2089211) (lf 2089211)) (lf 783720904101576748))) (node (node (node (lf 42334217674757) (lf 864786790262095896) (lf 42334217674757) (lf 42334217674757)) (node (lf 1548443) (lf 85222083657748) (lf 1548443) (lf 1548443)) (node (lf 1892547) (lf 8707691946493453205524) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 8560262136579375169606) (lf 3309863) (lf 3309863))) (node (node (lf 237595) (lf 94562832187420) (lf 237595) (lf 237595)) (node (lf 1663171) (lf 108862053597232) (lf 1663171) (lf 1663171)) (node (lf 68726792233005) (lf 9076770944255903072278) (lf 68726792233005) (lf 68726792233005)) (lf 3309923)) (node (node (lf 11745452171) (lf 1008906378532012062) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192777) (lf 129752774836304) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852679221) (lf 882796790993518630) (lf 7852679221) (lf 7852679221)) (lf 4496539676)) (node (node (lf 64324987412517) (lf 8265060178308352278580) (lf 64324987412517) (lf 64324987412517)) (node (lf 761931) (lf 1062926485121794060) (lf 761931) (lf 761931)) (node (lf 14093884496544902529118) (lf 1099008059235991600) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 918841538044854318))) (node (node (node (lf 1171595) (lf 100060390408216) (lf 1171595) (lf 1171595)) (node (lf 4362575901) (lf 1130531059885998102) (lf 4362575901) (lf 4362575901)) (node (lf 7852564517) (lf 1153055654958497812) (lf 7852564517) (lf 7852564517)) (node (lf 3408183) (lf 1108015258624950352) (lf 3408183) (lf 3408183))) (node (node (lf 6510092319) (lf 100060390408220) (lf 6510092319) (lf 6510092319)) (node (lf 48933166964805) (lf 17181925424) (lf 48933166964805) (lf 48933166964805)) (node (lf 9298226494919463764140) (lf 891802890870849572) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3252619)) (node (node (lf 130304812884109) (lf 963882476215304222) (lf 130304812884109) (lf 130304812884109)) (node (lf 16443449541) (lf 1071984265065775208) (lf 16443449541) (lf 16443449541)) (node (lf 7986667575) (lf 8707755006783841157158) (lf 7986667575) (lf 7986667575)) (lf 117658683621404)) (node (node (lf 9002857884217955877012) (lf 1008923970718318664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728667) (lf 7231862345302922264590) (lf 1728667) (lf 1728667)) (node (lf 141304358772929) (lf 891813886658396216) (lf 141304358772929) (lf 141304358772929)) (lf 963875879145463872)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155286536216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7010591510958326464662) (lf 1130512367516958732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376054815) (lf 9002893891570336563214) (lf 6376054815) (lf 6376054815)) (node (lf 3162383) (lf 8781541999571487998020) (lf 3162383) (lf 3162383))) (node (node (lf 10182836931262867980292) (lf 1080976068271767576) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4228309023) (lf 1062939682415673380) (lf 4228309023) (lf 4228309023)) (node (lf 7986798631) (lf 891795194289455126) (lf 7986798631) (lf 7986798631)) (lf 3195205)) (node (node (lf 15369347237) (lf 1135019264605519900) (lf 15369347237) (lf 15369347237)) (node (lf 100344827939109294114947140) (lf 1044942876092203076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856946257) (lf 8560172045895129923620) (lf 62129856946257) (lf 62129856946257)) (lf 3506559)) (node (node (lf 1071961176664260774) (lf 8855247897879028072492) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748119) (lf 7231799293808627335180) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852597305) (lf 891820483057057840) (lf 7852597305) (lf 7852597305)) (lf 112155286855710))) (node (node (node (lf 4765048839) (lf 138546786844696) (lf 4765048839) (lf 4765048839)) (node (lf 12953526455) (lf 85221681266702) (lf 12953526455) (lf 12953526455)) (node (lf 140752589668572) (lf 738671708118220820) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178785) (lf 9076843027138708570180) (lf 3178785) (lf 3178785))) (node (node (lf 117659959222418) (lf 100059182252060) (lf 117659959222418) (lf 117659959222418)) (node (lf 106115624304824) (lf 1130531060959739942) (lf 106115624304824) (lf 106115624304824)) (node (lf 16175145191) (lf 9076680872263355498518) (lf 16175145191) (lf 16175145191)) (lf 3293521)) (node (node (lf 1515685) (lf 864786790262095902) (lf 1515685) (lf 1515685)) (node (lf 13624729743) (lf 1062958374113345606) (lf 13624729743) (lf 13624729743)) (node (lf 141303419363561) (lf 8560262117887677497380) (lf 141303419363561) (lf 141303419363561)) (lf 107215269134360)) (node (node (lf 3691405331) (lf 9371954890327439704108) (lf 3691405331) (lf 3691405331)) (node (lf 53332287348809) (lf 8707691942095406694412) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050675347548) (lf 127550328799280) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 878307491996762156))) (node (node (node (lf 11610988683) (lf 1080959575597105176) (lf 11610988683) (lf 11610988683)) (node (lf 1564827) (lf 1130531059751780372) (lf 1564827) (lf 1564827)) (node (lf 1925283) (lf 8560172037099036901396) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 1153049061244076102) (lf 3457325) (lf 3457325))) (node (node (lf 1269907) (lf 1080958476085461020) (lf 1269907) (lf 1269907)) (node (lf 11953940561512800755778) (lf 118757658394672) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 130307900154029) (lf 747687701318516772) (lf 130307900154029) (lf 130307900154029)) (lf 3309929)) (node (node (lf 24741897609229) (lf 918839882200645662) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 138005084799056) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 1107976775717486630) (lf 139104664576181) (lf 139104664576181)) (lf 95668450738204)) (node (node (lf 64324987297813) (lf 9298239976024551850036) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 8707836057283482812428) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 1108019656671526960) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 1144009973803499566))) (node (node (node (lf 1204243) (lf 1144014369366392856) (lf 1204243) (lf 1204243)) (node (lf 8389107765) (lf 1130538756467507222) (lf 8389107765) (lf 8389107765)) (node (lf 15638241477) (lf 7231862349700968775702) (lf 15638241477) (lf 15638241477)) (node (lf 3178809) (lf 1108019656671526992) (lf 3178809) (lf 3178809))) (node (node (lf 6510092313) (lf 105557948629020) (lf 6510092313) (lf 6510092313)) (node (lf 57730333745223) (lf 138001057972280) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826438324271) (lf 1062939679261065252) (lf 69826438324271) (lf 69826438324271)) (lf 3449251)) (node (node (lf 1062952877763674252) (lf 1144026463994478622) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16443285653) (lf 1108013062084804712) (lf 16443285653) (lf 16443285653)) (node (lf 140204310323415) (lf 1062940778772955174) (lf 140204310323415) (lf 140204310323415)) (lf 123158389325852)) (node (node (lf 31339772796951) (lf 9372026965513663807564) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510321741) (lf 8560027918612425900046) (lf 6510321741) (lf 6510321741)) (node (lf 141303419248833) (lf 9076689898154307928120) (lf 141303419248833) (lf 141303419248833)) (lf 138546787188803)))) (node (node (node (node (lf 106663500726410) (lf 138546786828312) (lf 106663500726410) (lf 106663500726410)) (node (lf 9076653869361651826838) (lf 1130522263121756172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114603743) (lf 9002902898769591320590) (lf 17114603743) (lf 17114603743)) (node (lf 3277077) (lf 972885277557784644) (lf 3277077) (lf 3277077))) (node (node (lf 17044108140563) (lf 1080981565829988376) (lf 17044108140563) (lf 17044108140563)) (node (lf 8523341855) (lf 1130537657895387172) (lf 8523341855) (lf 8523341855)) (node (lf 15638257863) (lf 1098960780235505686) (lf 15638257863) (lf 15638257863)) (lf 3211591)) (node (node (lf 30239724199943) (lf 1080987063388209180) (lf 30239724199943) (lf 30239724199943)) (node (lf 100344827939109294114897932) (lf 1071964473856475204) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856716849) (lf 7969885242734605287460) (lf 62129856716849) (lf 62129856716849)) (lf 4496523288)) (node (node (lf 35737416622125) (lf 7527136367765052981292) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311441649815) (lf 6789140486433576091660) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338862825528) (lf 1071964470836232240) (lf 1693418338862825528) (lf 1693418338862825528)) (lf 123156241842206))) (node (node (node (lf 11476770955) (lf 94562832187416) (lf 11476770955) (lf 11476770955)) (node (lf 499763) (lf 1044920335231418382) (lf 499763) (lf 499763)) (node (lf 106994141370981130044981282) (lf 7305658332095684329492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 9076870048736472842308) (lf 3227941) (lf 3227941))) (node (node (lf 48929945346069) (lf 117653515780124) (lf 48929945346069) (lf 48929945346069)) (node (lf 140750441922744) (lf 1130537658029604902) (lf 140750441922744) (lf 140750441922744)) (node (lf 109412288176133265261412394) (lf 9076689879462610255894) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3490135)) (node (node (lf 127555698213028) (lf 1144009971319816222) (lf 127555698213028) (lf 127555698213028)) (node (lf 130856783528134) (lf 1130538759688732742) (lf 130856783528134) (lf 130856783528134)) (node (lf 132507124990184) (lf 8781695104366632828964) (lf 132507124990184) (lf 132507124990184)) (lf 123156241842200)) (node (node (lf 12148170899) (lf 8264961095818015064110) (lf 12148170899) (lf 12148170899)) (node (lf 5973401625) (lf 7969876222341210996748) (lf 5973401625) (lf 5973401625)) (node (lf 114852565098911132447113276) (lf 135247849717808) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 918841537910636588))) (node (node (node (lf 112161729912970) (lf 864790088797028376) (lf 112161729912970) (lf 112161729912970)) (node (lf 2056371) (lf 738675561106538518) (lf 2056371) (lf 2056371)) (node (lf 1876069) (lf 9002902902068126203924) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 1044953867785797712) (lf 3211569) (lf 3211569))) (node (node (lf 85837127663780156267462668) (lf 864786790262095900) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125358017388738) (lf 129752774836272) (lf 125358017388738) (lf 125358017388738)) (node (lf 132507057627309) (lf 747687703466000420) (lf 132507057627309) (lf 132507057627309)) (lf 3244399)) (node (node (lf 59926672416781) (lf 1135012667535654942) (lf 59926672416781) (lf 59926672416781)) (node (lf 16309215443) (lf 1130531064315183192) (lf 16309215443) (lf 16309215443)) (node (lf 16980549813) (lf 7305793449980110340134) (lf 16980549813) (lf 16980549813)) (lf 105564055535644)) (node (node (lf 101716973740197) (lf 7896125297933001785398) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056413) (lf 7305577264003856629774) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106302) (lf 882806687403638840) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 1080962877555081268))) (node (node (node (lf 12013707411) (lf 1008911876090232856) (lf 12013707411) (lf 12013707411)) (node (lf 12953559221) (lf 90170355744804) (lf 12953559221) (lf 12953559221)) (node (lf 15906676901) (lf 8560027923010472411158) (lf 15906676901) (lf 15906676901)) (node (lf 3391803) (lf 9076861061328427384936) (lf 3391803) (lf 3391803))) (node (node (lf 417827) (lf 1080969471201902620) (lf 417827) (lf 417827)) (node (lf 57730333810761) (lf 1130534360702631992) (lf 57730333810761) (lf 57730333810761)) (node (lf 13503584177088541540398) (lf 140748494602276) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3375485)) (node (node (lf 61026184060971) (lf 1080987063388209182) (lf 61026184060971) (lf 61026184060971)) (node (lf 1098999269451923604) (lf 1130534364192292972) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1144050111280365782) (lf 9076843010646034153510) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 139646432993308)) (node (node (lf 65424633258023) (lf 9372081028500401651824) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241755165) (lf 7231871352502177021966) (lf 6241755165) (lf 6241755165)) (node (lf 9482770506746634698944) (lf 1098979471933440056) (lf 9482770506746634698944) (lf 9482770506746634698944)) (lf 1135030262339436640)))) (node (node (node (node (lf 2483200005) (lf 98959536406552) (lf 2483200005) (lf 2483200005)) (node (lf 4362543159) (lf 1130533258238197772) (lf 4362543159) (lf 4362543159)) (node (lf 1843297) (lf 1098956382189256718) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 1098986069003206724) (lf 3490073) (lf 3490073))) (node (node (lf 47830433718279) (lf 1135030259721961496) (lf 47830433718279) (lf 47830433718279)) (node (lf 12819292335) (lf 882796796832153638) (lf 12819292335) (lf 12819292335)) (node (lf 16040911015) (lf 828744800177422358) (lf 16040911015) (lf 16040911015)) (lf 3342663)) (node (node (lf 10847144907794593103878) (lf 783720896249823262) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793800333) (lf 140750642962500) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454063665) (lf 9076689887159191650340) (lf 62129454063665) (lf 62129454063665)) (lf 13086474264)) (node (node (lf 1369129474381430828) (lf 1008900880974020652) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 135804116066455) (lf 7969732107153134878732) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 108857020432432) (lf 1024123) (lf 1024123)) (lf 138549404860446))) (node (node (node (lf 1155085) (lf 1080958476085461016) (lf 1155085) (lf 1155085)) (node (lf 94905178124558540946620442) (lf 1130537656418992142) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876163) (lf 1062930883168043028) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 1071965570347958342) (lf 3162407) (lf 3162407))) (node (node (lf 3825410069) (lf 139646432690204) (lf 3825410069) (lf 3825410069)) (node (lf 614467) (lf 101163324604464) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 1098960780235767830) (lf 1941613) (lf 1941613)) (lf 3318163)) (node (node (lf 7181033515) (lf 1080962874132037662) (lf 7181033515) (lf 7181033515)) (node (lf 130856783495310) (lf 138003205521488) (lf 130856783495310) (lf 130856783495310)) (node (lf 16577896691) (lf 9003074047650059616292) (lf 16577896691) (lf 16577896691)) (lf 138549404860440)) (node (node (lf 1482805) (lf 7084369478396991160372) (lf 1482805) (lf 1482805)) (node (lf 15101272279) (lf 8707754992490189996044) (lf 15101272279) (lf 15101272279)) (node (lf 9445872513900345000124) (lf 1071984262045827120) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 1144008874291871788))) (node (node (node (lf 1215997189164187654) (lf 1008905279020367896) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9224227824150015983770) (lf 1130511268676403222) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258149) (lf 1107966880113098772) (lf 7047258149) (lf 7047258149)) (node (lf 3391797) (lf 1099005860212703312) (lf 3391797) (lf 3391797))) (node (node (lf 4362330141) (lf 864790088797028380) (lf 4362330141) (lf 4362330141)) (node (lf 12027736550504384708614) (lf 135247849455643) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9298240007368016167116) (lf 9002758795676143108132) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408241)) (node (node (lf 90673421238057828838834188) (lf 123151745351710) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564352149) (lf 1130538760896692312) (lf 14564352149) (lf 14564352149)) (node (lf 7986896951) (lf 9002893904764476096550) (lf 7986896951) (lf 7986896951)) (lf 4832387100)) (node (node (lf 6936804533563976614036) (lf 8855401025763917086774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056415) (lf 8781325797102559870990) (lf 2056415) (lf 2056415)) (node (lf 141304359002337) (lf 8781532985775163473976) (lf 141304359002337) (lf 141304359002337)) (lf 1080963977066709046))) (node (node (node (lf 7748434236364146507923) (lf 112155286896664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091061) (lf 1130511269615927332) (lf 16980091061) (lf 16980091061)) (node (lf 9003074085041038983332) (lf 9076536757075279380502) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522875) (lf 1153056760375722092) (lf 3522875) (lf 3522875))) (node (node (lf 1466531) (lf 117653516124188) (lf 1466531) (lf 1466531)) (node (lf 1925323) (lf 140754334187576) (lf 1925323) (lf 1925323)) (node (lf 140203907735727) (lf 7969822192339821985828) (lf 140203907735727) (lf 140203907735727)) (lf 3473789)) (node (node (lf 25841409253391) (lf 783720897994670124) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426915254295) (lf 1130538762373087342) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144050110474928310) (lf 882806686598234160) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 98966985670686)) (node (node (lf 93696104730989123407855638) (lf 738675560435449868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980386013) (lf 7231952417295469838350) (lf 16980386013) (lf 16980386013)) (node (lf 3293443) (lf 9003074058645175894072) (lf 3293443) (lf 3293443)) (lf 1144052854756982908))))) (node (node (node (node (node (lf 90117) (lf 100059182235672) (lf 90117) (lf 90117)) (node (lf 135802102669479) (lf 882790748511567884) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523620447) (lf 8560172033800502018062) (lf 8523620447) (lf 8523620447)) (node (lf 3547567) (lf 7969885260326791331908) (lf 3547567) (lf 3547567))) (node (node (lf 29138736029701) (lf 139646433034264) (lf 29138736029701) (lf 29138736029701)) (node (lf 4362592287) (lf 1130522264732368932) (lf 4362592287) (lf 4362592287)) (node (lf 7047274535) (lf 9076545764274534137878) (lf 7047274535) (lf 7047274535)) (lf 3522881)) (node (node (lf 10773348923200854310916) (lf 963882476215304220) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388872717) (lf 972885282054144068) (lf 44535388872717) (lf 44535388872717)) (node (lf 9372026984762366017710) (lf 7305793448880598712356) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3408255)) (node (node (lf 91277957943850287122169870) (lf 7084360466799689891884) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103367511432038939215151126) (lf 7231790286609372577804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986815033) (lf 1071957873766367280) (lf 7986815033) (lf 7986815033)) (lf 4832124958))) (node (node (node (lf 4764852231) (lf 117653515780120) (lf 4764852231) (lf 4764852231)) (node (lf 11511056563710617616408) (lf 1130504671069667342) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1153045214564942040) (lf 738671705970737172) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359007) (lf 9076770969544670511172) (lf 3359007) (lf 3359007))) (node (node (lf 118209782145171) (lf 94560953024540) (lf 118209782145171) (lf 118209782145171)) (node (lf 11806208975238779568176) (lf 972868789379727398) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7584161893) (lf 8560172038198548529174) (lf 7584161893) (lf 7584161893)) (lf 3178833)) (node (node (lf 1515687) (lf 1008900880973791262) (lf 1515687) (lf 1515687)) (node (lf 8707854107422429315212) (lf 1130522267014070342) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312604388730732592) (lf 1098968476817162276) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 100066497314840)) (node (node (lf 1466419) (lf 9371864818334892130348) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 1098955282677366796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056435) (lf 1098987168514752560) (lf 2056435) (lf 2056435)) (lf 878297596391964716))) (node (node (node (lf 42334217805837) (lf 95662343831576) (lf 42334217805837) (lf 42334217805837)) (node (lf 2056381) (lf 1130511268542185492) (lf 2056381) (lf 2056381)) (node (lf 1892515) (lf 9002839851673342902292) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 8707908146763358076998) (lf 3326247) (lf 3326247))) (node (node (lf 253979) (lf 918828887084204060) (lf 253979) (lf 253979)) (node (lf 1728707) (lf 138001997414448) (lf 1728707) (lf 1728707)) (node (lf 110016382146554406048989228) (lf 9076861016248450646038) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3178857)) (node (node (lf 15772016811) (lf 1080963973643681822) (lf 15772016811) (lf 15772016811)) (node (lf 1513271052884082760) (lf 138004547862608) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 8389566565) (lf 91264834207782) (lf 8389566565) (lf 8389566565)) (lf 13086474268)) (node (node (lf 31339638464533) (lf 8855355988668131672116) (lf 31339638464533) (lf 31339638464533)) (node (lf 778315) (lf 1071933684510752780) (lf 778315) (lf 778315)) (node (lf 14093884496544902529086) (lf 1108015258624950320) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1008901984982138926))) (node (node (node (lf 1433743) (lf 1008906378532012056) (lf 1433743) (lf 1433743)) (node (lf 8389140541) (lf 1130533258909286422) (lf 8389140541) (lf 8389140541)) (node (lf 6778560549) (lf 6125057705276382412822) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 140753326932048) (lf 3424567) (lf 3424567))) (node (node (lf 4362313753) (lf 963870381587218460) (lf 4362313753) (lf 4362313753)) (node (lf 57729259987013) (lf 882806692436803640) (lf 57729259987013) (lf 57729259987013)) (node (lf 9298240007367613317292) (lf 90165322580004) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375481)) (node (node (lf 846771849111306380) (lf 1008918473160097822) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14564237461) (lf 1130534363923857512) (lf 14564237461) (lf 14564237461)) (node (lf 69826975031351) (lf 9002902911963730853926) (lf 69826975031351) (lf 69826975031351)) (lf 117653516083228)) (node (node (lf 9002857885867424645268) (lf 9371909871923351961676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056395) (lf 7305649321597894688782) (lf 2056395) (lf 2056395)) (node (lf 141304224686305) (lf 8560181064089500958776) (lf 141304224686305) (lf 141304224686305)) (lf 112161125400648)))) (node (node (node (node (lf 1204363) (lf 117653515763736) (lf 1204363) (lf 1204363)) (node (lf 9076653869361651925158) (lf 85221547048972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523603999) (lf 891790796914212878) (lf 8523603999) (lf 8523603999)) (node (lf 3244303) (lf 9002902928456405270596) (lf 3244303) (lf 3244303))) (node (node (lf 12147925139) (lf 1135019264605519896) (lf 12147925139) (lf 12147925139)) (node (lf 8523341879) (lf 1130533259848810532) (lf 8523341879) (lf 8523341879)) (node (lf 6912794663) (lf 82468741185558) (lf 6912794663) (lf 6912794663)) (lf 3293509)) (node (node (lf 125906229502117) (lf 1144026463994478620) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827885064449117683724) (lf 1130531062973005892) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856946225) (lf 8707745998485074772004) (lf 62129856946225) (lf 62129856946225)) (lf 3539327)) (node (node (lf 1071952929991475342) (lf 9297969755648862617644) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122610110881991) (lf 7305586270103599759372) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852466233) (lf 107757508788272) (lf 7852466233) (lf 7852466233)) (lf 112163272884254))) (node (node (node (lf 1138699) (lf 139646432690200) (lf 1138699) (lf 1138699)) (node (lf 12953526453) (lf 137998239399950) (lf 12953526453) (lf 12953526453)) (node (lf 140752589668568) (lf 7969732111551181389844) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244321) (lf 9003074065242245660740) (lf 3244321) (lf 3244321))) (node (node (lf 14362787991) (lf 105557411479580) (lf 14362787991) (lf 14362787991)) (node (lf 1153027620231151800) (lf 1062940781927301158) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175145189) (lf 891795194960723990) (lf 16175145189) (lf 16175145189)) (lf 3342673)) (node (node (lf 15637880997) (lf 95662343831582) (lf 15637880997) (lf 15637880997)) (node (lf 16040681615) (lf 1130533262130511942) (lf 16040681615) (lf 16040681615)) (node (lf 141303419347177) (lf 8707836070477622345764) (lf 141303419347177) (lf 141303419347177)) (lf 10939334680)) (node (node (lf 7717969971) (lf 9372026947921477763116) (lf 7717969971) (lf 7717969971)) (node (lf 6510288983) (lf 9076626823570268815372) (lf 6510288983) (lf 6510288983)) (node (lf 14020088513050675347516) (lf 129749620490288) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 94568939323436))) (node (node (node (lf 13758472331) (lf 1135002771930857496) (lf 13758472331) (lf 13758472331)) (node (lf 2056383) (lf 1098963531162615828) (lf 2056383) (lf 2056383)) (node (lf 1990851) (lf 8707745989688981749780) (lf 1990851) (lf 1990851)) (node (lf 3359023) (lf 9003074066341757288518) (lf 3359023) (lf 3359023))) (node (node (lf 1269899) (lf 1135001672419213340) (lf 1269899) (lf 1269899)) (node (lf 97926681079912863791333380) (lf 138003205521456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507057823917) (lf 6789149506826970382372) (lf 132507057823917) (lf 132507057823917)) (lf 3342697)) (node (node (lf 33538393350181) (lf 963875879145439262) (lf 33538393350181) (lf 33538393350181)) (node (lf 1761491) (lf 138005219033168) (lf 1761491) (lf 1761491)) (node (lf 16443662517) (lf 7231952430489609371686) (lf 16443662517) (lf 16443662517)) (lf 107214061027356)) (node (node (lf 93089501971846011145191444) (lf 7896071254737473241142) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827037) (lf 9076861010750892507148) (lf 1827037) (lf 1827037)) (node (lf 141304358953199) (lf 140753863868464) (lf 141304358953199) (lf 141304358953199)) (lf 819754099167117364))) (node (node (node (lf 1543675923) (lf 105557948629016) (lf 1543675923) (lf 1543675923)) (node (lf 4094009373) (lf 140754333909014) (lf 4094009373) (lf 4094009373)) (node (lf 15638241445) (lf 7305649325995941199894) (lf 15638241445) (lf 15638241445)) (node (lf 3211577) (lf 9076843038133824847960) (lf 3211577) (lf 3211577))) (node (node (lf 1297089473536049176) (lf 918839882200645660) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 48933703852101) (lf 1130522266074546232) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438291503) (lf 1071946878650023972) (lf 69826438291503) (lf 69826438291503)) (lf 3539321)) (node (node (lf 1062952877763625100) (lf 1008923970718318622) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098999269854691524) (lf 1130538761970434152) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 140204310323383) (lf 1071947978161913894) (lf 140204310323383) (lf 140204310323383)) (lf 131952334995484)) (node (node (lf 31339772698647) (lf 9372081008709192351820) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389402717) (lf 8781388847497343172622) (lf 8389402717) (lf 8389402717)) (node (lf 1157564759124345056) (lf 1044936275599687736) (lf 1157564759124345056) (lf 1157564759124345056)) (lf 139648916504648)))) (node (node (node (node (lf 1409392645) (lf 139646432673816) (lf 1409392645) (lf 1409392645)) (node (lf 1515577) (lf 1044920335097200652) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 9076689875064563744782) (lf 1827031) (lf 1827031)) (node (lf 3211543) (lf 1044942872669454404) (lf 3211543) (lf 3211543))) (node (node (lf 30238650343447) (lf 1135024762163740696) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953575607) (lf 1130538757407031332) (lf 12953575607) (lf 12953575607)) (node (lf 15638257831) (lf 1107967979624464406) (lf 15638257831) (lf 15638257831)) (lf 3227975)) (node (node (lf 56628540203047) (lf 1135030259721961500) (lf 56628540203047) (lf 56628540203047)) (node (lf 130305886871749) (lf 1130534361507938372) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722695761) (lf 8560181053094384680996) (lf 62129722695761) (lf 62129722695761)) (lf 13086457880)) (node (node (lf 62125695688749) (lf 8855301941074556616748) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415255) (lf 7231862344203410636812) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338862694456) (lf 1098986069003108400) (lf 1693418338862694456) (lf 1693418338862694456)) (lf 123151745310750))) (node (node (node (lf 13624254603) (lf 918828887084204056) (lf 13624254603) (lf 13624254603)) (node (lf 516147) (lf 1130531059349127182) (lf 516147) (lf 516147)) (node (lf 1892581) (lf 882786895388868628) (lf 1892581) (lf 1892581)) (node (lf 3260709) (lf 972886377069412422) (lf 3260709) (lf 3260709))) (node (node (lf 3825410071) (lf 123151745007644) (lf 3825410071) (lf 3825410071)) (node (lf 140750441906360) (lf 1130538757541249062) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040960235) (lf 1044917583902015510) (lf 16040960235) (lf 16040960235)) (lf 3391835)) (node (node (lf 1400875) (lf 864790088797028382) (lf 1400875) (lf 1400875)) (node (lf 122059348295822) (lf 140750777180230) (lf 122059348295822) (lf 122059348295822)) (node (lf 140753663541484) (lf 9003056033251550101540) (lf 140753663541484) (lf 140753663541484)) (lf 123151745310744)) (node (node (lf 12282388627) (lf 864786790799114286) (lf 12282388627) (lf 12282388627)) (node (lf 6510288969) (lf 9002893890470824935436) (lf 6510288969) (lf 6510288969)) (node (lf 141304224719085) (lf 1044953867785797680) (lf 141304224719085) (lf 141304224719085)) (lf 1008900885470511148))) (node (node (node (lf 1171471) (lf 98960878764056) (lf 1171471) (lf 1171471)) (node (lf 1400987) (lf 85222217875478) (lf 1400987) (lf 1400987)) (node (lf 7315726437) (lf 9076689878363098628116) (lf 7315726437) (lf 7315726437)) (node (lf 3244337) (lf 1062968266563715152) (lf 3244337) (lf 3244337))) (node (node (lf 2080563215) (lf 95662343831580) (lf 2080563215) (lf 2080563215)) (node (lf 1630279) (lf 138004682096688) (lf 1630279) (lf 1630279)) (node (lf 139104127590573) (lf 7969741127546529169444) (lf 139104127590573) (lf 139104127590573)) (lf 3285391)) (node (node (lf 59926403915789) (lf 1144019866924613662) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 1130533263338471512) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980596) (lf 882796791798988838) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 105557613084700)) (node (node (lf 101716973740181) (lf 8265060179407863906358) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810587) (lf 6051207674188580175886) (lf 1810587) (lf 1810587)) (node (lf 9445881521099733975230) (lf 7969876246530466807864) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 1135006073083625524))) (node (node (node (lf 14161191059) (lf 1080969471201902616) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 137999715532836) (lf 12953559213) (lf 12953559213)) (node (lf 16443547845) (lf 8707601875600417259542) (lf 16443547845) (lf 16443547845)) (node (lf 3440955) (lf 9076897090125446414440) (lf 3440955) (lf 3440955))) (node (node (lf 1351843) (lf 1135012667535654940) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 1130537659237564472) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 7231952429390097743908) (lf 16175194347) (lf 16175194347)) (lf 3391869)) (node (node (lf 26941189316623) (lf 1135030259721961502) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 1108015261108060268) (lf 1761367) (lf 1761367)) (node (lf 1144050111280365750) (lf 9076861025044543668262) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 94568939094046)) (node (node (lf 65424633159703) (lf 698136016963354636) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369885) (lf 747675608838094862) (lf 8389369885) (lf 8389369885)) (node (lf 1157564758318907584) (lf 1107986671322398776) (lf 1157564758318907584) (lf 1157564758318907584)) (lf 1144037461594194016)))) (node (node (node (node (lf 4630683653) (lf 100059182252056) (lf 4630683653) (lf 4630683653)) (node (lf 3825655833) (lf 1071941932861472780) (lf 3825655833) (lf 3825655833)) (node (lf 6510288977) (lf 1107963581578215438) (lf 6510288977) (lf 6510288977)) (node (lf 3375389) (lf 1107993268392165444) (lf 3375389) (lf 3375389))) (node (node (lf 47832447000599) (lf 1144037459110920216) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325175) (lf 1130511269750145062) (lf 17114325175) (lf 17114325175)) (node (lf 16577781959) (lf 9076626829067826954262) (lf 16577781959) (lf 16577781959)) (lf 3391821)) (node (node (lf 10847144912192639614982) (lf 810742494416699422) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886822541) (lf 140754334285892) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992464) (lf 972867685371740196) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 94568939094040)) (node (node (lf 11216124835161333678124) (lf 1080958476085690412) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9076798002144061571270) (lf 828739301008605196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1040507) (lf 972886377069330480) (lf 1040507) (lf 1040507)) (lf 138546787147806))) (node (node (node (lf 24740957888523) (lf 1135001672419213336) (lf 24740957888523) (lf 24740957888523)) (node (lf 1564861) (lf 1130538755930636302) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 1098959680723877908) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 1098987168514834502) (lf 3211559) (lf 3211559))) (node (node (lf 5972893717) (lf 810742494416699420) (lf 5972893717) (lf 5972893717)) (node (lf 680003) (lf 138001057775664) (lf 680003) (lf 680003)) (node (lf 68727060930637) (lf 1107967979624726550) (lf 68727060930637) (lf 68727060930637)) (lf 3375457)) (node (node (lf 11745468587) (lf 864791188308672542) (lf 11745468587) (lf 11745468587)) (node (lf 53331750395977) (lf 127550328799259) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 9076861023945032040484) (lf 16577880275) (lf 16577880275)) (lf 139648916504600)) (node (node (lf 31339638579237) (lf 8264961099116549947444) (lf 31339638579237) (lf 31339638579237)) (node (lf 15034163414) (lf 9076689873965052117004) (lf 15034163414) (lf 15034163414)) (node (lf 9445872513899808129212) (lf 1099005860212703280) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 810743601377476654))) (node (node (node (lf 1215997190170861578) (lf 1080962874132037656) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 1548349) (lf 1130512368188047382) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 9076843000750429503508) (lf 7315693637) (lf 7315693637)) (node (lf 3424565) (lf 1108013059601662032) (lf 3424565) (lf 3424565))) (node (node (lf 6509813789) (lf 98960878764060) (lf 6509813789) (lf 6509813789)) (node (lf 15503909063) (lf 135250333057072) (lf 15503909063) (lf 15503909063)) (node (lf 9298240007368016167084) (lf 9076545771971115532324) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3441009)) (node (node (lf 130303739125925) (lf 131948912115742) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832836805) (lf 140754334449752) (lf 14832836805) (lf 14832836805)) (node (lf 8523800679) (lf 9076680881059448520742) (lf 8523800679) (lf 8523800679)) (lf 13086818332)) (node (node (lf 9002857885867424759972) (lf 9371954895824997842998) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826971) (lf 6125057700878335901710) (lf 1826971) (lf 1826971)) (node (lf 141304359002305) (lf 9002893914660080746552) (lf 141304359002305) (lf 141304359002305)) (lf 1135007172595253302))) (node (node (node (lf 1220629) (lf 117653516124184) (lf 1220629) (lf 1220629)) (node (lf 16980091053) (lf 891802896575283236) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 747680004737122326) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 9076897093423981297774) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 123151745351708) (lf 1351717) (lf 1351717)) (node (lf 1663115) (lf 891820488761327684) (lf 1663115) (lf 1663115)) (node (lf 16175194287) (lf 8560118002699601379364) (lf 16175194287) (lf 16175194287)) (lf 3506557)) (node (node (lf 61026049810471) (lf 7527055302971760164908) (lf 61026049810471) (lf 61026049810471)) (node (lf 47834326425623) (lf 140754334629998) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372058511608756486326) (lf 891813885987192880) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 100066497314846)) (node (node (lf 93696104703966975552176150) (lf 1130493675819008012) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810637) (lf 828740402130911246) (lf 1810637) (lf 1810637)) (node (lf 3350935) (lf 9076861034940148318264) (lf 3350935) (lf 3350935)) (lf 2013495320))))) (node (node (node (node (node (lf 90119) (lf 105557411463192) (lf 90119) (lf 90119)) (node (lf 135802102669463) (lf 1130511268005314572) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510338079) (lf 8707745986390446866446) (lf 6510338079) (lf 6510338079)) (node (lf 3195149) (lf 8560181070686570725444) (lf 3195149) (lf 3195149))) (node (node (lf 83417800140907063963435012) (lf 963882476215304216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8523358271) (lf 1044925283906158628) (lf 8523358271) (lf 8523358271)) (node (lf 7449927719) (lf 828744798566744086) (lf 7449927719) (lf 7449927719)) (lf 3547567)) (node (node (lf 10773348927598900822020) (lf 1008918473160097820) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928820162573) (lf 1130522266879852612) (lf 59928820162573) (lf 59928820162573)) (node (lf 1974385) (lf 882795692287361060) (lf 1974385) (lf 1974385)) (lf 3441023)) (node (node (lf 131404458746023) (lf 7527082324569524437036) (lf 131404458746023) (lf 131404458746023)) (node (lf 103367511432038939215052822) (lf 7305577262904345001996) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986683961) (lf 1098979471933243440) (lf 7986683961) (lf 7986683961)) (lf 10939334686))) (node (node (node (lf 2617434119) (lf 123151745007640) (lf 2617434119) (lf 2617434119)) (node (lf 106115288719541) (lf 882790748645785614) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709958095064) (lf 6789140490831622602772) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408159) (lf 8707908145663846449220) (lf 3408159) (lf 3408159))) (node (node (lf 12215050386) (lf 95660598870044) (lf 12215050386) (lf 12215050386)) (node (lf 141300197744825) (lf 1130522264866586662) (lf 141300197744825) (lf 141300197744825)) (node (lf 7584161865) (lf 8707745990788493377558) (lf 7584161865) (lf 7584161865)) (lf 3211601)) (node (node (lf 15637880999) (lf 1080958476085461022) (lf 15637880999) (lf 15637880999)) (node (lf 1062970472097415308) (lf 1044943975603830854) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192107241) (lf 1107975676206120996) (lf 132507192107241) (lf 132507192107241)) (lf 105564055535640)) (node (node (lf 3691421747) (lf 8855446056262632734764) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 7231952416195958210572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 1107994367903711280) (lf 2056427) (lf 2056427)) (lf 810742501865848876))) (node (node (node (lf 9887797121270128132100) (lf 963865983540641816) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1564851) (lf 1130512368053829652) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 7305793440084505690132) (lf 1990891) (lf 1990891)) (node (lf 3375405) (lf 9003056051943247773766) (lf 3375405) (lf 3375405))) (node (node (lf 221203) (lf 963864884028997660) (lf 221203) (lf 221203)) (node (lf 1613893) (lf 10402529328) (lf 1613893) (lf 1613893)) (node (lf 132507057873069) (lf 9076897045045469675542) (lf 132507057873069) (lf 132507057873069)) (lf 3211625)) (node (node (lf 1417261) (lf 1144014369366392862) (lf 1417261) (lf 1417261)) (node (lf 1513271053890756684) (lf 130852286480464) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 8389566517) (lf 1044926379994775590) (lf 8389566517) (lf 8389566517)) (lf 94568939094044)) (node (node (lf 64325255864357) (lf 9298077846437966217268) (lf 64325255864357) (lf 64325255864357)) (node (lf 778267) (lf 1098955282677628940) (lf 778267) (lf 778267)) (node (lf 14093884496544902398014) (lf 1108016358136594480) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1080959579020197934))) (node (node (node (lf 1171597) (lf 1080963973643681816) (lf 1171597) (lf 1171597)) (node (lf 4094074925) (lf 1130537656955863062) (lf 4094074925) (lf 4094074925)) (node (lf 15906709733) (lf 738672805482364950) (lf 15906709733) (lf 15906709733)) (node (lf 3506487) (lf 1099009158747635792) (lf 3506487) (lf 3506487))) (node (node (lf 6509797401) (lf 1008906378532012060) (lf 6509797401) (lf 6509797401)) (node (lf 48933703852103) (lf 1130511270958104632) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 972867685371478052) (lf 1957999) (lf 1957999)) (lf 3408249)) (node (node (lf 1062952877763674276) (lf 1080976068271767582) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16443449493) (lf 1099005862830047336) (lf 16443449493) (lf 16443449493)) (node (lf 140204310421719) (lf 9076689888258703278118) (lf 140204310421719) (lf 140204310421719)) (lf 123156241842204)) (node (node (lf 1499191) (lf 8855446073854818779212) (lf 1499191) (lf 1499191)) (node (lf 1663131) (lf 738668409583337486) (lf 1663131) (lf 1663131)) (node (lf 141304224686273) (lf 8707755016679445807160) (lf 141304224686273) (lf 141304224686273)) (lf 112155286896707)))) (node (node (node (node (lf 1335435) (lf 123151744991256) (lf 1335435) (lf 1335435)) (node (lf 9076653869361651925142) (lf 137998105182220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321431) (lf 8560181040999756775438) (lf 15101321431) (lf 15101321431)) (node (lf 3326223) (lf 9076689904751377694788) (lf 3326223) (lf 3326223))) (node (node (lf 12080816274) (lf 1144026463994478616) (lf 12080816274) (lf 12080816274)) (node (lf 4228243487) (lf 1071946881670430756) (lf 4228243487) (lf 4228243487)) (node (lf 16040927463) (lf 972859988790083606) (lf 16040927463) (lf 16040927463)) (lf 3342661)) (node (node (lf 1026919682631049378) (lf 1008923970718318620) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 100344827939109294114947084) (lf 1062957274601717828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856913489) (lf 1153029267752779812) (lf 62129856913489) (lf 62129856913489)) (lf 10939334723)) (node (node (lf 1071961176664260750) (lf 7527091331768779194412) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 122610110881943) (lf 675616915288408076) (lf 122610110881943) (lf 122610110881943)) (node (lf 7047159865) (lf 1044942872669356080) (lf 7047159865) (lf 7047159865)) (lf 117653516083230))) (node (node (node (lf 1006739467) (lf 810742494416699416) (lf 1006739467) (lf 1006739467)) (node (lf 105565532897460) (lf 972862741193359374) (lf 105565532897460) (lf 105565532897460)) (node (lf 140752589652184) (lf 8560027921910960783380) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178789) (lf 9076861041537218084932) (lf 3178789) (lf 3178789))) (node (node (lf 1677910037) (lf 4832083996) (lf 1677910037) (lf 1677910037)) (node (lf 1153027620231151800) (lf 1130533259983028262) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131957033582820) (lf 8560181045397803286550) (lf 131957033582820) (lf 131957033582820)) (lf 3359063)) (node (node (lf 1908901) (lf 1008901980485435422) (lf 1908901) (lf 1908901)) (node (lf 14966907023) (lf 1130534361642156102) (lf 14966907023) (lf 14966907023)) (node (lf 1153054011731837160) (lf 9076770951952484466724) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 112163272884248)) (node (node (lf 92487031301390908245950482) (lf 9372080991117006307372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287348761) (lf 7305793435686459179020) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020088513050675216444) (lf 130849266335792) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 107213927022636))) (node (node (node (lf 112711552835723) (lf 1144009971319816216) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466539) (lf 1130537656821645332) (lf 1466539) (lf 1466539)) (node (lf 1990819) (lf 891794095449096212) (lf 1990819) (lf 1990819)) (node (lf 3457327) (lf 9076861042636729712710) (lf 3457327) (lf 3457327))) (node (node (lf 1946329101) (lf 1144008871808172060) (lf 1946329101) (lf 1946329101)) (node (lf 11953940559313576148996) (lf 127553751547952) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104396091597) (lf 7231871364596804927524) (lf 139104396091597) (lf 139104396091597)) (lf 3457387)) (node (node (lf 26941055082509) (lf 1008911876090232862) (lf 26941055082509) (lf 26941055082509)) (node (lf 1990867) (lf 17181925456) (lf 1990867) (lf 1990867)) (node (lf 16980549861) (lf 828753596270444582) (lf 16980549861) (lf 16980549861)) (lf 98966985670684)) (node (node (lf 93091568025198314593337380) (lf 9298023804341949300790) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810643) (lf 1153055654421626892) (lf 1810643) (lf 1810643)) (node (lf 141304358887615) (lf 140753998102576) (lf 141304358887615) (lf 141304358887615)) (lf 918833290969448500))) (node (node (node (lf 3422740499) (lf 918839882200645656) (lf 3422740499) (lf 3422740499)) (node (lf 8389107757) (lf 747687708499165220) (lf 8389107757) (lf 8389107757)) (node (lf 16443613413) (lf 738672807629848598) (lf 16443613413) (lf 16443613413)) (node (lf 3277113) (lf 9076861052532334362712) (lf 3277113) (lf 3277113))) (node (node (lf 303139) (lf 963875879145439260) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 1130531062167699512) (lf 57729796874309) (lf 57729796874309)) (node (lf 110621361578709332567834670) (lf 1098968476816900132) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3187075)) (node (node (lf 1433647) (lf 1080981565829988382) (lf 1433647) (lf 1433647)) (node (lf 990910679371776148) (lf 140754334580840) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 140204310192311) (lf 1098969576328790054) (lf 140204310192311) (lf 140204310192311)) (lf 138549404860444)) (node (node (lf 65424767508519) (lf 9372026971011221946454) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321693) (lf 9002749776382260445198) (lf 6510321693) (lf 6510321693)) (node (lf 1157564759124345024) (lf 1062950674377605176) (lf 1157564759124345024) (lf 1157564759124345024)) (lf 1080987066810892384)))) (node (node (node (node (lf 2483134469) (lf 94560953024536) (lf 2483134469) (lf 2483134469)) (node (lf 31339772813337) (lf 1130531059214909452) (lf 31339772813337) (lf 31339772813337)) (node (lf 17114587351) (lf 1044913185855504398) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 1062957271447371844) (lf 3277079) (lf 3277079))) (node (node (lf 47830836387863) (lf 1144031961552699416) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953575599) (lf 140754334023716) (lf 12953575599) (lf 12953575599)) (node (lf 16577847527) (lf 140747555078166) (lf 16577847527) (lf 16577847527)) (lf 3260743)) (node (node (lf 10846928735012479320070) (lf 1144037459110920220) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713566560397) (lf 1130537660042870852) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722695729) (lf 8707755005684329529380) (lf 62129722695729) (lf 62129722695729)) (lf 10938990616)) (node (node (lf 62126769446959) (lf 918828887084433452) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804116164807) (lf 7305649320498383061004) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693418338057388088) (lf 1107993268392067120) (lf 1693418338057388088) (lf 1693418338057388088)) (lf 123158389325854))) (node (node (node (lf 13624270987) (lf 963864884028997656) (lf 13624270987) (lf 13624270987)) (node (lf 516139) (lf 1062934733740933134) (lf 516139) (lf 516139)) (node (lf 1925349) (lf 891794094777827348) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 1044943972181082182) (lf 3309861) (lf 3309861))) (node (node (lf 5972893719) (lf 131948911771676) (lf 5972893719) (lf 5972893719)) (node (lf 565315) (lf 140754334040102) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 1062931982679932950) (lf 15906726091) (lf 15906726091)) (lf 3440987)) (node (node (lf 3154485291) (lf 98960878764062) (lf 3154485291) (lf 3154485291)) (node (lf 130855441318030) (lf 140754334302278) (lf 130855441318030) (lf 130855441318030)) (node (lf 140753663541480) (lf 9076843009546522525732) (lf 140753663541480) (lf 140753663541480)) (lf 123158389325848)) (node (node (lf 16308953267) (lf 1080959575597318190) (lf 16308953267) (lf 16308953267)) (node (lf 6510288921) (lf 891789697402585100) (lf 6510288921) (lf 6510288921)) (node (lf 141304224653501) (lf 1108004263508508720) (lf 141304224653501) (lf 141304224653501)) (lf 1080958479508570156))) (node (node (node (lf 25840603750411) (lf 918833285130780696) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056363) (lf 828744803063103510) (lf 2056363) (lf 2056363)) (node (lf 7852597349) (lf 1044916484390387732) (lf 7852597349) (lf 7852597349)) (node (lf 3195187) (lf 1062977062656868432) (lf 3195187) (lf 3195187))) (node (node (lf 86441664369572064459407374) (lf 1008901980485435420) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12027736542807803314182) (lf 134150821412912) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130307497500845) (lf 8560036937906308562980) (lf 130307497500845) (lf 130307497500845)) (lf 3342703)) (node (node (lf 90673421238059478307651620) (lf 112155286896670) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564352197) (lf 1130534362850115672) (lf 14564352197) (lf 14564352197)) (node (lf 2023543) (lf 8560172046994641551398) (lf 2023543) (lf 2023543)) (lf 107215269134364)) (node (node (lf 103916265447589) (lf 9371864823832450269238) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827027) (lf 6124994650483552600078) (lf 1827027) (lf 1827027)) (node (lf 9445881521099197104318) (lf 8560172056890246201400) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 1144013272338382900))) (node (node (node (lf 12013723795) (lf 1135012667535654936) (lf 12013723795) (lf 12013723795)) (node (lf 16980123837) (lf 1130504672546062372) (lf 16980123837) (lf 16980123837)) (node (lf 16443547813) (lf 8781388851895389683734) (lf 16443547813) (lf 16443547813)) (node (lf 3473723) (lf 9076870070726705397868) (lf 3473723) (lf 3473723))) (node (node (lf 1368227) (lf 1144019866924613660) (lf 1368227) (lf 1368227)) (node (lf 1679563) (lf 1107986671322202139) (lf 1679563) (lf 1679563)) (node (lf 16175194343) (lf 7305739405685070168100) (lf 16175194343) (lf 16175194343)) (lf 3416479)) (node (node (lf 61026184060967) (lf 1144037459110920222) (lf 61026184060967) (lf 61026184060967)) (node (lf 65426915254343) (lf 1130538762238869612) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050111280234678) (lf 9076897053841562697766) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 107213926793246)) (node (node (lf 93694038668630720082395158) (lf 1130484879725854732) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843421) (lf 828740400520232974) (lf 1843421) (lf 1843421)) (node (lf 1157563658807279808) (lf 8781695115361749106744) (lf 1157563658807279808) (lf 1157563658807279808)) (lf 1135039058432458864)))) (node (node (node (node (lf 4630814725) (lf 105557411479576) (lf 4630814725) (lf 4630814725)) (node (lf 4362543157) (lf 1130534357749841932) (lf 4362543157) (lf 4362543157)) (node (lf 12986944728738600517712) (lf 9076842997451894620174) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391773) (lf 8560262135479863541828) (lf 3391773) (lf 3391773))) (node (node (lf 47832447049751) (lf 1135039055815114776) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325167) (lf 1130512369261789222) (lf 17114325167) (lf 17114325167)) (node (lf 16577781927) (lf 7305793441184017317910) (lf 16577781927) (lf 16577781927)) (lf 3457357)) (node (node (lf 12282355879) (lf 864785690750451742) (lf 12282355879) (lf 12282355879)) (node (lf 1062970472097464516) (lf 108862053679174) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13577312605488510992432) (lf 1044925280483409956) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 107213926793240)) (node (node (lf 1369155862660497452) (lf 7896125292435443646508) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 8191327264458147414166) (lf 882782497342357516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007723) (lf 1044943972181000240) (lf 1007723) (lf 1007723)) (lf 139648916504606))) (node (node (node (lf 42333143932939) (lf 1144008871808172056) (lf 42333143932939) (lf 42333143932939)) (node (lf 1548467) (lf 738675560972320788) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 7305739396888977145876) (lf 1925351) (lf 1925351)) (node (lf 3227943) (lf 1107994367903793222) (lf 3227943) (lf 3227943))) (node (node (lf 5973155865) (lf 819749693805658140) (lf 5973155865) (lf 5973155865)) (node (lf 1614019) (lf 107762541953072) (lf 1614019) (lf 1614019)) (node (lf 68727060930605) (lf 8707836062781040951318) (lf 68727060930605) (lf 68727060930605)) (lf 3490145)) (node (node (lf 11611234443) (lf 100060390408222) (lf 11611234443) (lf 11611234443)) (node (lf 62127843418185) (lf 127553751547984) (lf 62127843418185) (lf 62127843418185)) (node (lf 9224480056519836713138) (lf 1153055656032239652) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 139646432993304)) (node (node (lf 64325255864371) (lf 8855256909476329340980) (lf 64325255864371) (lf 64325255864371)) (node (lf 778333) (lf 972854491232206860) (lf 778333) (lf 778333)) (node (lf 9335178535360133824700) (lf 1108013059601662000) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 819750800632234030))) (node (node (node (lf 1215997190170861574) (lf 1144013269854748696) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4362575925) (lf 85222218137622) (lf 4362575925) (lf 4362575925)) (node (lf 7315693605) (lf 9003074038853966594068) (lf 7315693605) (lf 7315693605)) (node (lf 3522869) (lf 1071986461069115472) (lf 3522869) (lf 3522869))) (node (node (lf 4362330137) (lf 1008905279020367900) (lf 4362330137) (lf 4362330137)) (node (lf 126458200121538) (lf 138005219033136) (lf 126458200121538) (lf 126458200121538)) (node (lf 8855504637150434525356) (lf 828752495148138532) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3457393)) (node (node (lf 130303739125901) (lf 138546787188766) (lf 130303739125901) (lf 130303739125901)) (node (lf 16443482329) (lf 1062977065811017832) (lf 16443482329) (lf 16443482329)) (node (lf 8523800663) (lf 891803991053746214) (lf 8523800663) (lf 8523800663)) (lf 112161125400604)) (node (node (lf 9002857885867424759956) (lf 9372026953419035902006) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728715) (lf 738668407435853838) (lf 1728715) (lf 1728715)) (node (lf 141304358904033) (lf 9076680890955053170744) (lf 141304358904033) (lf 141304358904033)) (lf 1144014371850010678))) (node (node (node (lf 29138736029715) (lf 123151745351704) (lf 29138736029715) (lf 29138736029715)) (node (lf 1564735) (lf 1130512369127571492) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 6789149499130388987926) (lf 7449944167) (lf 7449944167)) (node (lf 3408193) (lf 1153056760509939822) (lf 3408193) (lf 3408193))) (node (node (lf 29140078338053) (lf 131948912115740) (lf 29140078338053) (lf 29140078338053)) (node (lf 1679437) (lf 1130512371275055172) (lf 1679437) (lf 1679437)) (node (lf 17114718443) (lf 8707691955289546227748) (lf 17114718443) (lf 17114718443)) (lf 3539325)) (node (node (lf 61026049777679) (lf 8264925065921484406828) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232641372183) (lf 1130538762775740532) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986913385) (lf 101160438923312) (lf 7986913385) (lf 7986913385)) (lf 105564055535646)) (node (node (lf 93696104730989123407757334) (lf 747682759690207244) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2072797) (lf 9076626824669780443150) (lf 2072797) (lf 2072797)) (node (lf 3449251) (lf 9076870042139403075640) (lf 3449251) (lf 3449251)) (lf 94560953008152))))) (node (node (node (node (node (lf 155659) (lf 4832067608) (lf 155659) (lf 155659)) (node (lf 135801968320663) (lf 891797947766325260) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604055) (lf 8781532962685419290638) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 8707755023276515573828) (lf 3244301) (lf 3244301))) (node (node (lf 10182728842672787832836) (lf 1008918473160097816) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4228309039) (lf 1130531060825522212) (lf 4228309039) (lf 4228309039)) (node (lf 7986798663) (lf 882787994900496406) (lf 7986798663) (lf 7986798663)) (lf 3178821)) (node (node (lf 12148121765) (lf 1080976068271767580) (lf 12148121765) (lf 12148121765)) (node (lf 59928551661581) (lf 1044942872669356059) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 7969876235535350530084) (lf 62129856946281) (lf 62129856946281)) (lf 3473791)) (node (node (lf 855780147877691534) (lf 8264952087519248678956) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441748167) (lf 666609716033650700) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852597337) (lf 1107986671322202160) (lf 7852597337) (lf 7852597337)) (lf 4832387102))) (node (node (node (lf 4764917767) (lf 131948911771672) (lf 4764917767) (lf 4764917767)) (node (lf 12416639157) (lf 1130511268139532302) (lf 12416639157) (lf 12416639157)) (node (lf 1153045214564942040) (lf 7305649324896429572116) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490079) (lf 9003056050843736145988) (lf 3490079) (lf 3490079))) (node (node (lf 14362534034) (lf 98959536406556) (lf 14362534034) (lf 14362534034)) (node (lf 141300197728441) (lf 1044926383417786406) (lf 141300197728441) (lf 141300197728441)) (node (lf 13282160193960349040712) (lf 9002893895968383074326) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244369)) (node (node (lf 1908903) (lf 1135001672419213342) (lf 1908903) (lf 1908903)) (node (lf 16040681671) (lf 1130531063107223622) (lf 16040681671) (lf 16040681671)) (node (lf 141303419363565) (lf 140748494864420) (lf 141303419363565) (lf 141303419363565)) (lf 105557613084696)) (node (node (lf 3557187603) (lf 9298167914032467279916) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 828739302619283468) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 118753162035248) (lf 2072701) (lf 2072701)) (lf 819749701120606252))) (node (node (node (lf 9887797121271134789636) (lf 1008901980485435416) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1564843) (lf 1044920335634071572) (lf 1564843) (lf 1564843)) (node (lf 1925315) (lf 882786896194338836) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 9076843028238220197958) (lf 3391789) (lf 3391789))) (node (node (lf 221195) (lf 1008900880973791260) (lf 221195) (lf 221195)) (node (lf 42336097181701) (lf 16844980272) (lf 42336097181701) (lf 42336097181701)) (node (lf 139104127639725) (lf 1153056754604359702) (lf 139104127639725) (lf 139104127639725)) (lf 3228009)) (node (node (lf 26941055131685) (lf 105557948629022) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513271053890756680) (lf 138004682096720) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7852564533) (lf 1098969576328527910) (lf 7852564533) (lf 7852564533)) (lf 107213926793244)) (node (node (lf 64325255864341) (lf 9298167918430513791028) (lf 64325255864341) (lf 64325255864341)) (node (lf 614427) (lf 1107962482066587660) (lf 614427) (lf 614427)) (node (lf 14093884496544365527102) (lf 140753461166128) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 1135002774548742190))) (node (node (node (lf 1163404) (lf 1135007169977434136) (lf 1163404) (lf 1163404)) (node (lf 4094074909) (lf 1107970730551590934) (lf 4094074909) (lf 4094074909)) (node (lf 16443580645) (lf 6789140491931134230550) (lf 16443580645) (lf 16443580645)) (node (lf 3522871) (lf 1108016358136594512) (lf 3522871) (lf 3522871))) (node (node (lf 6510092317) (lf 1144014369366392860) (lf 6510092317) (lf 6510092317)) (node (lf 57729796874311) (lf 1130512370469748792) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826572574767) (lf 1044925280483147812) (lf 69826572574767) (lf 69826572574767)) (lf 3424633)) (node (node (lf 1062944631225090188) (lf 1135019264605519902) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16443482309) (lf 1130537662458789992) (lf 16443482309) (lf 16443482309)) (node (lf 140204310421687) (lf 1044926379995037734) (lf 140204310421687) (lf 140204310421687)) (lf 123151745310748)) (node (node (lf 31339772796967) (lf 9298167931624653324364) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956932425629850) (lf 7969732108252646506510) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224555201) (lf 9002902921859335503928) (lf 141304224555201) (lf 141304224555201)) (lf 112163272884296)))) (node (node (node (node (lf 1335443) (lf 131948911755288) (lf 1335443) (lf 1335443)) (node (lf 9076626847213796245654) (lf 972862741059141644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843423) (lf 8707754993589701623822) (lf 1843423) (lf 1843423)) (node (lf 3195157) (lf 1153030369411907652) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 1008923970718318616) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 1098968479434702884) (lf 8523341871) (lf 8523341871)) (node (lf 16577798375) (lf 1071939182068629526) (lf 16577798375) (lf 16577798375)) (lf 3162439)) (node (node (lf 1368103) (lf 1144031961552699420) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 1130533261996294212) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856913457) (lf 891802891542118436) (lf 62129856913457) (lf 62129856913457)) (lf 10938974232)) (node (node (lf 1071961176664227982) (lf 8264961094718503436332) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804250415303) (lf 738667307924226060) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338862825560) (lf 1062957271447273520) (lf 1693418338862825560) (lf 1693418338862825560)) (lf 123151745048606))) (node (node (node (lf 9597722763) (lf 864785690750451736) (lf 9597722763) (lf 9597722763)) (node (lf 516157) (lf 1130522263255973902) (lf 516157) (lf 516157)) (node (lf 876645) (lf 8707601874500905631764) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 1153051260133146692) (lf 3195173) (lf 3195173))) (node (node (lf 31337759301653) (lf 112155286552604) (lf 31337759301653) (lf 31337759301653)) (node (lf 140750441922748) (lf 1071947981182058534) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449976939) (lf 8707754997987748134934) (lf 7449976939) (lf 7449976939)) (lf 3424599)) (node (node (lf 1908921) (lf 1080959575597105182) (lf 1908921) (lf 1908921)) (node (lf 16040648847) (lf 1130537660177088582) (lf 16040648847) (lf 16040648847)) (node (lf 1153054011731837160) (lf 8707908128071660404772) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 117653516083224)) (node (node (lf 12282405043) (lf 7084369475098456277038) (lf 12282405043) (lf 12282405043)) (node (lf 5973401673) (lf 882782498147827724) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050138345532) (lf 134148203872304) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 918828892922937388))) (node (node (node (lf 13758734477) (lf 819754091852234776) (lf 13758734477) (lf 13758734477)) (node (lf 1466523) (lf 140754333892628) (lf 1466523) (lf 1466523)) (node (lf 8929278100447367282850) (lf 8560181044298291658772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178801) (lf 9076897071433748742214) (lf 3178801) (lf 3178801))) (node (node (lf 6241361941) (lf 810743593928343580) (lf 6241361941) (lf 6241361941)) (node (lf 11953940561512599404548) (lf 138004279394352) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 139104396091565) (lf 7305658340891777351716) (lf 139104396091565) (lf 139104396091565)) (lf 3244397)) (node (node (lf 59926672416805) (lf 1080969471201902622) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728659) (lf 1044953871208480856) (lf 1728659) (lf 1728659)) (node (lf 139104664461493) (lf 9076626837863919976486) (lf 139104664461493) (lf 139104664461493)) (lf 100066497314844)) (node (node (lf 93091568025198314593337364) (lf 9371810780636921724982) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810635) (lf 6051198666989325418510) (lf 1810635) (lf 1810635)) (node (lf 9445881521099734106334) (lf 7305793459875714990136) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 1008905283517022260))) (node (node (node (lf 10134659219) (lf 963875879145439256) (lf 10134659219) (lf 10134659219)) (node (lf 8389107741) (lf 1130494776941264932) (lf 8389107741) (lf 8389107741)) (node (lf 15906676933) (lf 7969732112650693017622) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 8781713156148537688168) (lf 3359035) (lf 3359035))) (node (node (lf 319523) (lf 1008911876090232860) (lf 319523) (lf 319523)) (node (lf 57730333745221) (lf 1130533261190987832) (lf 57730333745221) (lf 57730333745221)) (node (lf 13503521126143666995246) (lf 1107975676205858852) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3219847)) (node (node (lf 26941189349415) (lf 1144031961552699422) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098999269854691476) (lf 1071986464089030764) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 135805189939383) (lf 1107976775717748774) (lf 135805189939383) (lf 135805189939383)) (lf 139648916504604)) (node (node (lf 65424767508503) (lf 9298240000213807661152) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369933) (lf 9076536752677232869390) (lf 8389369933) (lf 8389369933)) (node (lf 1157564759124213952) (lf 1071957873766563896) (lf 1157564759124213952) (lf 1157564759124213952)) (lf 1080987068958376032)))) (node (node (node (node (lf 4630618117) (lf 95660598870040) (lf 4630618117) (lf 4630618117)) (node (lf 3825655861) (lf 1062934733606715404) (lf 3825655861) (lf 3825655861)) (node (lf 2089183) (lf 1071934784022380558) (lf 2089183) (lf 2089183)) (node (lf 3424537) (lf 1071964470836330564) (lf 3424537) (lf 3424537))) (node (node (lf 30238247673863) (lf 1080987063388209176) (lf 30238247673863) (lf 30238247673863)) (node (lf 17114341567) (lf 91269867372582) (lf 17114341567) (lf 17114341567)) (node (lf 16040911047) (lf 7231952421693516349462) (lf 16040911047) (lf 16040911047)) (lf 3293511)) (node (node (lf 10847144912193109418018) (lf 1135039055815114780) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 130306960629957) (lf 1130538759554515012) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722499121) (lf 9002902910864219226148) (lf 62129722499121) (lf 62129722499121)) (lf 4496539672)) (node (node (lf 62126769446957) (lf 963864884029227052) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804653068487) (lf 738667310071709708) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693417238545760312) (lf 140750642249776) (lf 1693417238545760312) (lf 1693417238545760312)) (lf 131952334995486))) (node (node (node (lf 7453250302387237781643) (lf 1008900880973791256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 417835) (lf 1130533258372415502) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 81369229557780) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 1062958370958999622) (lf 3326245) (lf 3326245))) (node (node (lf 48932092846103) (lf 138546786844700) (lf 48932092846103) (lf 48932092846103)) (node (lf 581699) (lf 101165472088112) (lf 581699) (lf 581699)) (node (lf 9224444023324234301610) (lf 1071939182068891670) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490139)) (node (node (lf 3154468875) (lf 1008905279020367902) (lf 3154468875) (lf 3154468875)) (node (lf 130856783528078) (lf 118757658394704) (lf 130856783528078) (lf 130856783528078)) (node (lf 140753663525096) (lf 1153049058962374692) (lf 140753663525096) (lf 140753663525096)) (lf 131952334995480)) (node (node (lf 16308920467) (lf 8855355985369596788782) (lf 16308920467) (lf 16308920467)) (node (lf 5973286937) (lf 8560181039900245147660) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345131228) (lf 1062977062656868400) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 1135001675037114412))) (node (node (node (lf 25840603750407) (lf 963869282075574296) (lf 25840603750407) (lf 25840603750407)) (node (lf 2056347) (lf 882790749182656534) (lf 2056347) (lf 2056347)) (node (lf 7047258181) (lf 1062930883168305172) (lf 7047258181) (lf 7047258181)) (node (lf 3375413) (lf 1071984262045827152) (lf 3375413) (lf 3375413))) (node (node (lf 2080612377) (lf 1135002771930857500) (lf 2080612377) (lf 2080612377)) (node (lf 98531217821732469624815622) (lf 138005084799024) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127393965) (lf 8781397866791225835556) (lf 139104127393965) (lf 139104127393965)) (lf 3375473)) (node (node (lf 90673421238059478307651596) (lf 117653516124190) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16443449555) (lf 1130537661385048152) (lf 16443449555) (lf 16443449555)) (node (lf 8523800691) (lf 8707745999584586399782) (lf 8523800691) (lf 8523800691)) (lf 10939334684)) (node (node (lf 134702591025301) (lf 8265105215404137693238) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827019) (lf 675618012652552206) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 8707746009480191049784) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 1008906383028650038))) (node (node (node (lf 14161207443) (lf 1144019866924613656) (lf 14161207443) (lf 14161207443)) (node (lf 12685058221) (lf 882795697320525860) (lf 12685058221) (lf 12685058221)) (node (lf 15369543845) (lf 9002749780780306956310) (lf 15369543845) (lf 15369543845)) (node (lf 3506491) (lf 9076897092324469669996) (lf 3506491) (lf 3506491))) (node (node (lf 1400995) (lf 112155286896668) (lf 1400995) (lf 1400995)) (node (lf 13758980235) (lf 1130538758749208632) (lf 13758980235) (lf 13758980235)) (node (lf 17114734831) (lf 828752496758816804) (lf 17114734831) (lf 17114734831)) (lf 3441021)) (node (node (lf 61026184060943) (lf 1135039055815114782) (lf 61026184060943) (lf 61026184060943)) (node (lf 48934106488855) (lf 1130537662861443182) (lf 48934106488855) (lf 48934106488855)) (node (lf 1112522164304265398) (lf 1153055656166457382) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 95668450738206)) (node (node (lf 93696104730989123407855654) (lf 1130485979237498892) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305037) (lf 78070694674446) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 9076843020541638803512) (lf 3162371) (lf 3162371)) (lf 1144046257687216240)))) (node (node (node (node (lf 1543626759) (lf 4832083992) (lf 1543626759) (lf 1543626759)) (node (lf 3825639449) (lf 1130537656284774412) (lf 3825639449) (lf 3825639449)) (node (lf 141302345490649) (lf 9076861011850404134926) (lf 141302345490649) (lf 141302345490649)) (node (lf 3490077) (lf 8707836088069808390212) (lf 3490077) (lf 3490077))) (node (node (lf 84022336846697872777953286) (lf 1144046255204073496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1581121) (lf 91269867634726) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 882787995705966614) (lf 15503777959) (lf 15503777959)) (lf 3490125)) (node (node (lf 1035927981531652258) (lf 94562832187422) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 990904631520952460) (lf 138001997496390) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577312605488510795824) (lf 1062939679261327396) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 95668450738200)) (node (node (lf 1369155863667154990) (lf 8265060173910305767468) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 9076798002144061571222) (lf 891789696731316236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072827) (lf 1062958370958917680) (lf 2072827) (lf 2072827)) (lf 139646432993310))) (node (node (node (lf 42333143932933) (lf 810743593928343576) (lf 42333143932933) (lf 42333143932933)) (node (lf 1548459) (lf 1130494775867523092) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 828743700665794580) (lf 1990887) (lf 1990887)) (node (lf 3260711) (lf 140750776565830) (lf 3260711) (lf 3260711))) (node (node (lf 10330573028832560988180) (lf 864785690750451740) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1630403) (lf 138001863180336) (lf 1630403) (lf 1630403)) (node (lf 62129722466349) (lf 8781623039076013375510) (lf 62129722466349) (lf 62129722466349)) (lf 3514795)) (node (node (lf 15772000427) (lf 918834384642424862) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192781) (lf 138004279394384) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007157) (lf 828753594659766310) (lf 2007157) (lf 2007157)) (lf 10938990620)) (node (node (lf 29140480991253) (lf 7527136372163099492404) (lf 29140480991253) (lf 29140480991253)) (node (lf 761939) (lf 1044912086343876620) (lf 761939) (lf 761939)) (node (lf 2089087) (lf 1071986461069115440) (lf 2089087) (lf 2089087)) (lf 864786796906020910))) (node (node (node (lf 11745222795) (lf 864791188308672536) (lf 11745222795) (lf 11745222795)) (node (lf 4362575917) (lf 1044920335768289302) (lf 4362575917) (lf 4362575917)) (node (lf 7852564549) (lf 9076861015148939018260) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 1099008059235991632) (lf 3359031) (lf 3359031))) (node (node (lf 6509813785) (lf 1080962874132037660) (lf 6509813785) (lf 6509813785)) (node (lf 44535120453701) (lf 17181138992) (lf 44535120453701) (lf 44535120453701)) (node (lf 9298240007368015970476) (lf 882795691481890852) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3482023)) (node (node (lf 130303739076749) (lf 139646433034270) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832836757) (lf 1130533264412213352) (lf 14832836757) (lf 14832836757)) (node (lf 8523800631) (lf 8560181054193896308774) (lf 8523800631) (lf 8523800631)) (lf 112163272884252)) (node (node (lf 9002839869819446395028) (lf 1080976068271767624) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056403) (lf 6789140487533087719438) (lf 2056403) (lf 2056403)) (node (lf 141304358904001) (lf 1153029269094957112) (lf 141304358904001) (lf 141304358904001)) (lf 105557948653632))) (node (node (node (lf 29139004465171) (lf 131948912115736) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362592311) (lf 90170356006948) (lf 4362592311) (lf 4362592311)) (node (lf 7986815079) (lf 747680006884605974) (lf 7986815079) (lf 7986815079)) (node (lf 3440961) (lf 1153056760912593012) (lf 3440961) (lf 3440961))) (node (node (lf 55528894341157) (lf 138546787188764) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 107762542051396) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718439) (lf 9002839860469435924516) (lf 17114718439) (lf 17114718439)) (lf 3359103)) (node (node (lf 91276186993368266130636814) (lf 8855220876281263800364) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 65426780905495) (lf 140754334679156) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913337) (lf 1044936275599491120) (lf 7986913337) (lf 7986913337)) (lf 105557613084702)) (node (node (lf 135802102669491) (lf 85221546786828) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353229) (lf 7305793436785970806798) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 9076897063737167347768) (lf 3482023) (lf 3482023)) (lf 95660598853656))))))
set_option maxRecDepth 524288 in
private def p24230 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ede0568c289f4730a45cb80cd100d3dee6878f7b1f453ed62928d1e9f6302e46144f7b824e33447bd8ce29f4b02f468d4f7b99ee3dec05c80bd1852117c68d4f7b805202cc6368fa5172e02e405e8c291a3601bc7bd8f959f023c7c0f28f951a493dee15b863b0dde1a247bd8363002e34127d2c48b005203bc15b806517ca02e40b98c290232190c33d869905ae0dcc7a04fa39f4631b40938fa51f613ece2bf8d229f632e5c6718cf7054221ac7d8824504760a4c4308ec7042e07644294fb199ee338c150886b0c3e201c27180cd18513ebe2478f8c9f5b3c0c16b4fab85ae3b743484fa3811e33dc0938cd103d6338c67b88611f460a844354fa98afe34927d3c119033e3c4678886389f4b33dc67182a119a221ac0328be502e6210c14a82a9047e061a7d1c293041208f41544fa18b0a346a7bbcf771a410c6e15e831a88bf0d8c1b2845f1a093e7e1c9820501553e7617a83369e3f03bc78f4f8b83da07ac7c58d24898712bc2614f9b89223d6e15f8f5a9f3311042218010890f0adc0f984871f023dbe7b7869686370c6c168431986320c541f34f9788d212b27cac39301513e4e24582b703ca08147c08c6d0c860ddc33d869905ad3b8e15f848f1dc5117e22f8d229dbb1bbc76e4f91800601627c7c3611a453c7e2448f1e9f1b16146924f8b873231b27c4c0ef0922046c2428d211f0f14a42564f8581de12240f9811a9f070a841114f8181de122c08d4f7f9a423df62e58d269ef70d8c1668d049ef30d8c6824f778a52349a7bac17302313dce33d86991e353dc67b38f6c9d9f3b3c6914f679ece190a7b7c6b90c813db6077811b1ec604640f28d2502da12542e58f2b071b11142814389871a0e241f34f6b8daa13ba7b4c17502313d9e33d869905a90e8e2c58d2287430e841ea83a29ecb14e4239844e9ec707cc7ac469583c61a52243c48706fe0b5a108c49b05b9083e107824504213bce0768ef29ec3125c1c582dc9eb303bc7ac4f098b663c2426c4f5f8c7a3d76370860a8897112c21f8f5b87220b727acc483004a046a7abc0ef00d602bc0f5811b1eab028431f81e38da618520efc1e3047a077a7a9c3f5081a10927a8c40f08513d3e20b84f70b9d3b1614e8ec49e9b0bd419944e380de023226fc4e3086a137a7a5c5e308513d2637c86498dbe19227a3c47702193d16103820502613d0e1fa84249e8301bc0534f3f886610d42814f3d87b20cca744c1830b363a2279dc46f1d693ce620983e68af316842cf85ee8aeb15d421f85788a0f36ac6d685071b51047e24e811e9e6f0fdc77a4f3582460622799c295062110b61e583cf066110ae21683cb08551c2e385867984721a1433c4f3183f23cbe38286638dd2198a796c5610aba21a2795c4950b9615ca794c5730ae2081c1ce4f278b9a3c9614a850283a7074c0464f2381ee04f40084f218c3e023278fc1ed02353c7614a82a88d1f1a3c16a4f1b89160b5615b82d49e3303d424c844e9e2f103c19946538dc2194a78ac4a702323c4e74686c28d531ae43544f118dda193a56ecf030d452b5e56b857d15b93c3e09d81869e1b0adc07786390d1e046c2b082d69e1704a40b14f0986ba3b2a783c28105451b9e37b85930bfb17f43734f05856a0b2a781c6ed0d1d3c0645280df0ffd3bfe06d8816820703b408148e991d222b406e88068b5716642d54efd86ae0f9a2d4c5990b513bee2cc82690b553be624684ac9def0ad422b82ed05953bd620784249de7070c22c801902093bc62a885b89ddf09b426085ae8b77168414b84110bc2174c24a827507f216ec25982b287831044777431182760632185c30b07820c42742c3ef09763a12777c5a10bc23bb614b85d49dd70ffc2dd42b38b3e16e42dd853908da113a158c2b304760ac2774ce830d75185e37486169dcf0a742eb4ee588b2040a771c38f05b93b8624d8539040a15da0dac1b504b13b7e1fd83209dbb1a241664edb80de02a22ebc5a10bad19b6369866c9db30af476bc0f300213b561fd83e69da71bbc3074ed188ee0b42345c6b90d1518be377862e9d9f14e42bb463780e209622fdc5fb0c6d00de06580369d9b0fdc765c2f5063d3b2607a811e9d8f01bc0524ec58b42105c28085d49d8703d424f811e8c0f1b8430346cf84ea0aba308c6d30c21197637086ce8c07180c32e4ec18b3e16ea75fc6ef0d111ab638086ac8c8f1bd432346b18d7e1ac275ec5fd0d5d3aee34586b90c6917462d085d09d731a2437786c49d6f151413485ac9d6b12cc26d451f8dba147a759c65b0dd21bda758c48f09593abe2338553087e12b2756c6010df51bfe24a85728dbb1bfc38086d68bff17fc36e4e9784d63a5a755ce830de13aa638186f31d3d3a9e13982a89d3f099c74f4ea5846207e2751c0f701f20962750c13b02d13a462cc8e909d3f16641f985450b59187637a861c9d3b041c13b81628cb31bd432c42c385820b0c1f34e9b834a073a74cc4bd02ad3a5e1f984bd0b5d3a562cc821d0a8a0a8c2d5867d8de619f2749c1a503f13a461f985ac9d1f18b4746c6ed0c713a2e38582a30d07180c3414e898b8e1c1c326c6df0c99192e380864a9d0f01bc008436f86960dba742c51f0b5e1b64379c6f50de5188e38086228c4f1afc3134e838e021bfa30fc22b04e20aa2300c6010c3d2f0e5e08ba10a162f0a740c2f90661) (q (ReplayFast.packedGroup 6 0x346c24382e31a0a1294671802b06c2348c693857d1a4a0af46148a8114fe3e7c636806b002607940ff8f590c7e1b4c30a80a1013e0dcc1dd835b06aa107c1f3807901a62f9401a8011089a110c39b85dd0ae1004e614806b0056120415b8f7d1eda18ec32186390c7a1bbc33d86ed0dc2183c34c864f0c16004c0ba8d210b963f4c2ba4013985201ac0158481033e0a7c11681b91eaa2f940328b97002603340424f55856e3d5416c420786e6081a7b6c2bd01de00ac08c817502e634845f28f6d1e56149c21b82d100ca0d6c7d1c2f506413df67ac88650c7e1b4c30a80a106e615d42ee83ba890f046c68d8f8f19a230a46878f7d090e31b276ec4951fa9121e0158481056e121c6718d251dba348c22a8f151a4e34842e58fcb0cf6190c7ac8f6d03ca14142ba84a706e63eb43614edd890e3494015848106c214e4682845700363b740f28f151a423cac6934f1581de3c5276ec02b08ae0adc7ac8edd0c753df66148d1b01de00ac2408ce31f46348c22a857d1a4a08141c985751efa348478ac1750a1e3c527d5cf13094d3e8e68d802b09020adc1b08d0508ae006c7d58ce301de00ac24083731f463e0408c81e50ac205d47dd4fe189663a027d1c02b09023d9a7c7c12302353d167ae805c8237046c7f0468f80561204347411b99ee00ac687811b05c63e3c682411b99ee00ac68784811f4631b47a28cd101de160c6928f67023607941c980aa9e8b3e8c6368cf700563b3e7d8802b09420e4c7a2849d1d9d3e8e7d18be51fcf034c40f4fa380ca3e8a7f2c2f506613f8e1b48d049f870adc7e14fe19f7a346a7efc38d0ae13f76077817d02313f6e1b08d04859b0ad41664fd981de046a7ebc36518513f562e58570840f16fc2ba411f81ea081c08f4ecf805616247674fcb8d3200ac7e4c48105a93f1621784a69f7b3ef40154fc386ee0b5a7dec58d19ed3ed624f849719a234847b4c0ef1ed11ad615a845705991abe1c083c90d5e1ba435a4fb389063dd27d8c5831a493ebe22b847d0a1e129a7d4cf9f1a493e3e2c48f8e9f4f11b425985b309b13e362af88829dcf14047734f8b8a2a129a7c4c57d1ed70d946914d1d80d602c4050402b9a3a04bc0154f5786b20f9a196c32d07cd0f5e15f839905b90e8e0128f5680573e9c68d8cf700560e8a003c02501de05cc08a863d0c7e1b84369860b0c2a0284003805880573e9c68d8cf71f1a34742338d271f8633440158d1d09220afc16e839918da009467184ad0a0a33dc7c58f890a520f5c7b54fa79a3a00ac7718d2519ee3ecc7e18cd11a3a00ac7cd8c6d004a3b8c692849119ee119c2568f1f19c618e4376864f1f923ed40b98be49eef18f4370860b1f993d5604e805c87af14a42958fbc86730bd41f34335866a0f5c19c402b9a3a04bc01546098dda1822368c6e10da11a26788819c816f07cc1bf8f551f0100ae687802b19ee346c68e8faf016e347468d82e11a0a11a42568fc319a2122c0148cf719c60a84282866902ea3dda334c0ef1f4d00ae0158d0e8a7713bc321867b0da900ae7e18cd1091600a40778cf7056e34746718fc50a7610e421d84651a3e19a45f28173023218ec31c863d0dde1bb437086890c9e182c7d48fb1185201bc008802b00b13ec62348d0508a2006c1674fa98542066425f819e8cd3347429d84651a3e11a4682843b08723f0c7e28cd119ee338c7d4806f0cd20044032863b00562e5c377801702a20c1c30280449f53347429d84671a4611a47e28cf71f520e4c1dd83f506e23e561a780a68a773f0c7e28cd119ee338c245802901de0adc68e853b17ca05cc08c86430c7219ec37686990c9e3f24256848f05b20dcc05580a700ea082c1498299054221047a08fb08a773f0c7e28cd119ee338c68e8a8114fe14ec03786690c721bb43278fb5095a11042218011006a3d041af83888cd300a47ca453b9f863f146688cf719c600a468e8c291f9614ec69281ed1e3e18e4376864f0cd23ed425682a1017210fc24682231a4215fc0dc81751a4e348c2a9819f0b66142c68f4fd386e60b6229dc48f072612b41dd83f51fa614e429d83709fa715c47e8c5dd1f9f10442144fcb985233dc1b08d2303be01940e38b97017203344004fc59f86334467b8ce300520adc68e8c6d1ef618ec31e86ef0dc21a243058fc508a211a42328d051a3e3f2c5f281731f9b034c02e4fcb80ca2e5c00b8307059d3f167e18cd1005233dc6368f7b0c8619ec34c848b056e3f14692837f05b13f167e18cd1005233dc6718c6d1ef618e4376864f1a3a123c2568fc517ca05cc7e4c5051f8f0a840cf4fc59a3a123c2568fc319a200a467b8ce318da3dec31c86ed0c9e3ed62828065172e0a840cf81a102ea05447da8d208cdf1c0433782389f87049c68e432587f60c927e0c4911f2d3efe14b85df055d3ef669084af1a3d3dd60778f749f7734946908f7d0ae93e8623284b30a4a13727bdc1eb1f013dce14b861e828700a47b98f80816f34747bd80b7025e33da05bc491057e0b7405b83991a4a3e6c7d040b7825e31b424882bf150233dc7dd8d1b016e1cac2c585851a46349469384670a7212b422781270a5614a417c8cd119c6348425b81750286210a7ddcee318da33dc69281ef024e083c05988609ed7190c690867b090a05d47b54f739ee6190a7dcc05f00213dee68e812f1ef5) (ReplayFast.packedGroup 6 0x2e661098be505ce0b7c6738c2d1a52342418d83611a5e077c699851717312f961098d1119c2344c613851905da340c1b081df1a2e2e660e3885a8dc3084c09886cd066a12343708b97095a0eec7cb846707ea0dc25cbc52915030eec53fc3f51ea121c62078f4c8dc3084c37082a119c91c060f280aa8deb21c441280d910191bbe1098007083602f437781310da61bb2377c3a70d9a182c44783af10f91bb61d380070c161b5443e402d99ca04c466986cd02e60084688848b0cd2046428b863d0c8234ac7ae869700b20b5401682df17320c6c68346e98da213ba370cce517ce001c0988cd30d9a05cc01083351a22123424586690a0a145c69586df88ca12b236ac2f105ca344a369c49f05b91b3624882dc8c173bd4207860a8d83127479446bf8b323a1235ec4831e291ae624a8fde816f00a405b46b784da3a6235ac2bd1ec91ace0148f7a83a701c40e946a781da3b9234fc5991ddd16ee2cf8ef08b6316ec1e042c98b3216c2080c0ed02010416076810481a3030406842b5856a0b22167c2b5059d035606180d4822b03bc08a42d7856e0b5a08cc0ef0231045e07781168b87166c2e145c98b3617222e2c59b0b8917062cd85c08d3b166474b46858b323ada2d6c5990b590b6615b82d88b5f16642d745c78b36171a333c6850ccd1886342862087931afc1e4469b8d7e1af233dc6bf0d3d186635f86188c1b19ec30645f98d7217e234bc6b90d2d12c636f84b08d2b1b7c34e465b8dd2196a339c6f50ce517de37a85f68cef1bd434d465f8e02197a33ac6e10d4d18ae370862a835b1bbc0d646058dde1812004c6ed001112c636684b088631b0421843c98d6e0f22339c6b3079108e633b82388ce319cc11c46558cea08e22fbc671047106b632a81ac801317dc00445f98bf20022347c44509b51a1e1dc8f528c8700a47c04211857e084231cc0f31e8d18562d08f4e8bab00a478d45d38b3e3baa2e7c2951d4d16f62d08eec80f3032403c453d8b4614f22dcc5a10b9d16de2d085d289e316842ea410d81e6043225bc5a5096d13b62cf85b887af167c2db42dd857e0b721cbc59f0b790e561378e9085a30af4168435b882e3b9a165c49b07ad081e15e8ed08057008c0148bda80270934123820a800f00ac687801300523344003812309da33da015c00714fe00ac54082bf0596081c68d808507220eec692835b05ba0fd4207847f0afa334424b8d2301de34841ab83e706522f94010817d19c6143c08c86690c7a03747a2435b800e048c67b849f05960afc16e83911f490b2e15f80070056128453f8a81040e346c04283910776349416e83f5081e11fc2be8433087a127c24b8d271a463344690835707ce0ca417a8be5004205f4671850f1f6a190c31c867b0dda1b54327835b033a22440a285310bc61382103c007005616342c0858719ee349469183991dc105ae2368f08800f001c67b8c6d00560b2c01382071a1d059e0b3823f02d50d9e1e783368597004c0038cf70056081e10382cb1a35081e7de8007824631b466884f11a3602d46368cd109e2346c0128013057e00ac24180ef14fe2a0400381f31a4a08441cb839519c6081c5f28329065e0f9c690850f02ea0464321867b0d961b54277842f094e0bbc2c38d0506ce348a103c02b004a120c07781731eee0462003c025002613c468d8207057e00ac7ac8ce30c7e1b4c30a80a100d2001c5f2832f00c2018c690801102ea1c7a278c02b004a004c0428d2509e215f469180ad1fad13c60128013010a34940f9802b19c63d64321863f0cf61b4c36a861506b602840358f8918510d6e01580851a4a0afc241837305ba125c690850f02ea15742784207857e081a165c0851f61081e1b983790422349200dc01b0d6907fe15f84971ec20b741c3832706ba0f9a08dc06300cd021615f838f0421004e0158d0f0236004c17482e31a3634141b08d230b1215f47d48cf68027046c687802b002633dc0ff8d1b0b02161c6928d231a4e048c1028539010a33420ffcce30236004c67b835b185207fc0158d0f09020adc3478d250afa349c69183611a0a006c1038cd11e2a3c3469086ed0d0e1b0c1658f8b094e0bf468f85051f4d081e00982068d1f07fc0098cf7023600ac687848102460e4c1028cd10aea3c547bf40138236004c0158d0f0902086c2768cd11ece3e02276c02b0b1a3b3c68d411b802631b47db8ce31a1e00ac08d82e905c63de468d411b98da00ac08d8cd109da115422b8fe31a4513b6687802b0026120415b8fcb0cf6190c7c0809b05ae1a5c35c86c909da349a08dc2070056163408d8d1a8c1f0f2c305c3cf06650c6e237831a88bf194c0cf41ff8056115422b8fdb1a45004e687802b0026346c174858d0b02161c67b8d251a46349c091853919a23e4c04240138026343c01581ff05c63de20ffc01308be343c0ff8cd1023633dc1ad8c6d1a4e1a3c37686c319c613b601584811e2a129c69085051ee1121e33d864286b700ac1b28d230afa349410283931db507fe0ff8207824633da0ffc013023700ac2c48f6a802700ac6878c2902363e3c668801305d216042c38d251a46349c29c808500560ba424082b703ca081463683771a3a1a5416b408580563cac6908ce301de120415b850f02ea3c5408c842f0c8619ec34c86d505ae081c27640139f1e334408d8d0f0056))) (q (ReplayFast.packedGroup 6 0x8443708d23103e255c4ac83ad19a63494672406b98e2318c63a802102fa143408c863d1d1a1b443618fc509dd00b60038087005a2f6c3698127185900b600d808717a6001c01685b50d9a2f941b18bcf00d62f8c0978bdf015e02dc5f7848f066a2e5c7cb45b5985a2fa4636821106c22fbc2be8bec810f021c0938087005a006c09180070da6347c6848d3300ce02cc06982a119c60eec4138c291039027e23482d0810f001c00d8087184a04bc01680670d56027c6678ccb1a5e0b7c0598ccd06c20d8c66c81df1842071c40c409f984a04bc043801b013e33d466e8d2d0dd9027e003801b010e3094097802d00ce1aac0f5801f01a6027c0f1817319c20b7c66f41e39a3a017204fc0d3016607ac00f846906c60c6c16882fd0b6a122c3598d250c7e308c0f1806b013d1aae6358c6718d2318c632802309160c6c0b982a10dde31ca2dac01f19c216d468a80d30d5530960438007184a006c6998d1f0c52120c2458d12984b333c1738cd480b305cc02c4087800e006c01682110d9a343c16e847b18ee10cc0438c2719aa336c1b0857d19b1021e0168007010e18a4612408785a20bd4043833698ef3adc6388c7906c215f463b46d58d9a04c2016c0070daa00b46958be70d9a0b945f146d58da6049c36a402d805a001c00d8cf91d7d1aae0b9851700ba0d1430686aa99f31b3416e8d311a4e11ec690862981a63492016c007003633e47428d371da618a4172802c8c530a8406980b3003e344466780eb03d605cc3148e8d022933e610886cd041e34c46938cf903d602cc069881a9dd73b6c5ef4ee180463b846314ee788a20b42637cc6f18ce16346384ee598c600846358ee19732319276dc1eb0285348e0698eda862b001c18d82d10a620c54025833700220f5420b80790366034c4ab893d12b6257c691856319dd3b6e6378c710b0231e2769cce505ca338267cccfb05e233e2768c0f500213b3e0d980789d7f04bc36a4c6998d60b7c6344eb798e20bb46344e9998ce33d467c841b06ee278274bc46f1f45344620d8d109d0b33d41728cf89a6f31bc1728c6a94f729ec53e83e69a6731c41738c6a9a6331bc1788c709a5f034c6314d2d81a6319a68bcfd919ef17e43204be597c60b7c5f046ed89163492363ceb91a511aa67898d2888971b14100cebf0599047e6898be3199e33845f28483090e3a3436184a71a52114c681831b1a29006e00d86cd023e001c093812f19962f7c66e8cf500422e6417282df19f233cc23482d11e9a021e20783ba80570eac1da887a8037047c00386ed014e01bc04380670402006c0918bdf19f6337467b8cf48037001c1dd8419003600ac5f48be317b6146456e85d48057112c1a386a31d1a3c0c0158d130baa3352015c487199e00ac7e4448780423eca225cbe50a32335438081428037332467085d500362b72100c0a700ee01bc00382dd0da6112c687847b08660eec20c840f066e0f3c17a842905a20dc41008bdd17d22f846918d29068e1aa43644201883204c42438d23068e19d43638d171a52080466a4d2988ae129a68bc2011999121e6738cc919d60084286817d068e046424386aa9a1f125c16e40878dda029c0378069023e001c0338d0f010e048c684ccfb05ce33d2043c007185a338c68f8087026130b65f482e717c5021e68482e700563354616848b1a4a05cc08c86690c7618f406e80d91da63d747c880869a13344c1768d0306c23e7c68b857d1a31338e68f8be50a32338c16f831b1a11347e67082e719cd343e053807700de001c16e86d3089611ec219849702620eec2078337079e0bd421482d106e230946918c27040231b65f482ed17c1309e66a82ed1999080601081731a4a19a406e80ab0402089c0c785530bc62122612cce705da337a376c11f1a3e1bb256ecadd068d1bb6053806f000e309c636812319f21bb46124c27800e34443768c2698db001c36a8d0f18da1bb620d80bb0dd9347e08f800705ba0b2c369847b092e1b8468f80a700de34b46988d231a6634a45f38d2f179d34ce6698d2f184134c66728c231a5f106c05d887c9a5b34846918d271a5234ae5f382f117d134a601081731a4a19a406e80e10156211c100818e9a4f334c1788cd49a4b00840b981191ebe0172691c5190a2234c2690cce505e2339a68fccf91a02160467d4d1d9ebe045268dc3031ded343e0158be719ca2e646694d0780462e6234cc6990ba9341623782d099ef008c429c4810a32214a671c5190a2e34ba668c3d507ba0cca636c02b18462f3c5cc8c20985705cc3344c298bd20ac2016c21319ca2f9c150802c80b301647af81188dab1b5468882e71a512e662ea848b02e61a6634c848702311bbe28b86688dc33bd42078366823f001c053806f00ee1bbc03386e1024e1b4c08f80b91856308c5e78c2d184e008c28c848105ce214e16a86930cea1a461a385b588320eea08fc6d3066a126409380a700de084c0038b9910f616d427b84fb1106047c348886b056217a41dd855d1a591a461508ce70b0633ba2dac21310fe2f9400d82a10a32145c4358c2d1a6e34bc2598f270552187c13985b510a6136c0e3846d1a65006e6118bdd19ce008c289848105aa33a4348831b1d7e006c66f4be599c214646894b99800e2e6427d811f17ca0b9c16f8d291a6a34241b0857f1a652f9668985831a31) (q (ReplayFast.packedGroup 6 0x24c2af80d503fa05cc64a8dcd1f3e3bd2665c4e509ce234c661c0631e6531e647d8c77984e240228fc51f0b8d31d62f48f5091d309cc435c8e910d6038c06c881e90d721ac06b894692ab256c25d895498e73d240aa4c71851e0a444954c6f84ea2faa636c0fb02c531ae0d282690a8a1a140408c699d66073a631c7030de61a1262fc1e1049a0592616c2a9048e0592613c2970bc20aba612c55f1cf9245e260891698433aac2d64c1f8b262fbe2fe870497d70a541574be98ac617125f3c28b17bf157c2e243d587aa0daa5e7c1a50cdd103620683b9084d1ac635887089797058c09f84d896eb111426c4b73852203542e2808f0aaa08324ccc11d030d265e06b88fc931b118c35146c38916046232ac1830c9a1952355c48308b21464253411f86e6079408f466b8cae073a23ec66f0c8a055a1c5c4590d450d1e22c847d0a1e088c351432d87160e1c1f3411588c21a8a05ac3290659021e2428f68803f071400f405988ce12b200fc4610209000e05a81150cd639340438dfb1cc204bc7388dc317be048c6b98483068e019460f84871d1a1b0c25382ed1c5a0d8473b863d1eba18ec317802102e604a469d8059003e000c6618105072207247a08c5e8cd7021c6fd8be7022a021c6fd8dc3024601946b98e61183e0b9c68342cd8a320b9c25341159796021c6fd8dc3025204bc0918d3b1ce235cc22c814d09061a8c31686310c5e3a3432986c5090e307c7308519094e067417386aa810f39840438dc3025a049c69d8d73022a307c0328bcb02ce0534150866b1c5a0c9416683031322086c10f8985131a24ee149861e8cd702d41b1893a822b398405a8087022a370c01081731a4a0a840698669198619ac7cd84691c9a38b416f8d0692772f2c62f80b9019a1ff2368c0d312751aa67ae801e810f39c40438e6083ff3c1475c84a6810f07fc69d8087024235ca043cdc3016a162473b83611c5a045417685190c1a2f2c0438065183d07fe08a8dc3016a162473b83611c5a0bb428c8d290d8a18bc779836518bd045605a8b7516e60454738858908fa120473b8e7503fe393208ac0b51b861aa40938d73091612147268e751f360cbc6618c1f004a07ac0b981148d5318f47ae8bcf016a370c24584851c9a39d47cd832f1986307c0b9801e8d4700540a681028cd7370c2888e7517a639e222ac37305b10e8601281eb1fb10d1e05a845708aa38b41b08e76816b02d43688d3a844718bc36284a6816b39b41a38e61016a019407d81671b862f2c0a682231c9a0b9420d83a11332330c33580bb18be1a1c7a04223865e088c6e18e611cea1444738853105e2266a1a3ce61183e02d4736841b068e265c73843479cda370c1788519068e1a8c74684870d51265e7368dc316ea2dcc04f83fb05ea1b2c3668e4d05ca341c5e746cb86963ce21d0c08f1cda39341d0837705ca265a335ce6110620bc47388223813e0fec7d140b58446330c7368e61016a38b473682eb0446330c16680651fce307a166ce2d01f6370c5e58167064a05341818832844738b47368dc30d962f2c0328c1f1cc20bac5f48dfb054202f45f5866b059a088c62f42cd803a118c16681c317db1a342fd81048447138c76381b903ca088a5f5c01d08c608025f4ce2d1cda39841758be9024635ca5f4cdc3010e2f9e0978e708d97370c00e8463029a040c31a868b059a1b2c7364be58052122c7b446d18da239b25f1c02102e6120c3344bdf8a323982354cd7302461aa25edc34f00f12f4e2468f868d5705d43558e4c979f049c6b946d1825204b43684b9788c6040c75d82cc90a709cc15486ef848e05a2376c70b0b851ba62098f9c8da31aa473846cb85d63982355c32f1ce91aa62c68dfa8d33007416640878906021a349c48b005205d434c469189323b22306c6c705ad17561af8f568b6b009c7e1453985260aaa02ec3d507ba0cda02dc05d000a016a277c43d09b1007e00f8fcc885f01ac69443d7852e0aba18ac2a11855075e1fc83d6816f075c1b54087890e1464354406b8d8600b678185d48037021c003802d00d6006c5e986d317c6049c0918be917ba14645ee8bdf01660a8443d887f10d60ddc61483bb17cd021e0358127000e006c016806b016e1b4c09180870629050e0458078810f001c00f81431fce021c059885319f5050e0a18cdc862b050c67a42d7802e346a108c5391db902de63886d318d6120401182d50d2619d40918c6f18ca1464348406b816e01ac3668be317b6006c5e9802d025e3baa05bc06b005a006c05b41e38166337205bc12f03c63b84108812f199634bc05b421180462e6476d8cdc83c704bc3668cf518d6050e06980b78166207a035c06b016e2f6a08fcfd91ede0b5a05bcbe917ba001c00d802d0a32120c5e980b717c617543498f030cea1b0c1a18d29094e0bf47738be0816f120c01282111a1e2fbc5f58f6302ea1af431e842f0dd101ae035802d0036001c772801f00ce034c08f881f0262255c04d8143127a33546648229090214644a382d501d22b72043c0070c1602cc74c406b800e006c0168d0f05ba11ec035801f0422021c05b8cd519ae34bc6668cc90a1a05dc02e8d290c1a1b2a05bc629003e33bc67581f302fa034c0f14087800e006c01680871a1e0b7423d806b00ce10cc2218211057e0d8c18a4087803600b468782dd08f6) (ReplayFast.packedGroup 6 0x122c36482cd1681398606480cb01ea00447308a171ce204845444e71829a1eb63d6812716b91eb615f8b29057a2c3417187ac9cc30f4c1f282bd064639847264e6d84461a9a730c3d307ca0af4191814f0f62398450183011415398615e8e609c9b0af472681510f623986183830515fd393609089f888a7286c50b84530482094c0b489ff0192092406589fd031205d43d1814f13f203cc76c801114060afc503802905c61af23d1c0c901961e8c3d080109c5b053c4fc45bb87fa09e42dd486b82820632004c00910d537ee08e818a9b870cb41994d2f86ca3bd2688c25f03223442693c4750219063e280818b831e091c0c54d1d80c613ec0c6469f87d2183c34f4d11826a055a662c4f9198933ee2aa820a99f304740098188998b0a742784c7787f210442ec842898eb0fe467c488387f2220a4cbc4e5021e0a540c4495b87d61a12480c35300f123fe13a8ec091f3010c0ab48f789ce171e148840b0b8d0ab614b85db0559220e2f38ec0871b10fc1c6487b85260aa2421c3ef0b5d20c614a861e88fb04d423e46198b36157c0d2870b0b89180e0c988428013256c30180090c32220c148840b11ee20c44038d3311021a743788e830b8a1574343887a91ef186406b88c111ee34cc47f48f781ae102c30c826d097a23dc38187050de63af42d783bf0d0e23e404a83b10aba0e0a47bc40b052218642e2855d11ed220e30186191106035c4ae890092bf09c41564883910625762f08a7e92b7180c4ad899710fd256e301861907ea180c63a861892b31b9c1ca49578bc23f3a4a3c561198924d61498cf491f719bc32281548c33186406b80df11f51e0e33186708c0731dc4a3878312b6180c1098935103d180e301881e927b06fc06846038f06256c63b89470c0624d66938c2912b1247e6918ead01a1180e63b89471a3a31dc4a3878312b624f4004891f19f6257413689571a2224d42a281a50c05255e2aa85610abe255c4af8415052e177c2db493d876a0ec44ac89570bd210361fa840c8f07002448f8cfb12ba31dc4a387831a22084c25e826d0a8a16ac37b865b0452207c49e8e9b126b0204456492b861a0f0c20e478399f62574004891f18ee251c3c182a9052a0a4c14b893d12be24ac38186f30d3a22b2495c55f12551e0e3c1895f0012247c67d895d115a1a74378864b1d0608fc11d823d126a24f4697820b0aaa24ac638c063133124ae4958c711ae7139c2e14d2f821e04744958c71026a064c6974d3b823a062249ac78312be31dc4a38009123e33ec4ae88ad0d3a1bdc2fe865b0de2197c138893504da06941458545042e157c0e6859103ee03ec250810f02611e0e63b8947056222b42f087829a6f17941584cfb98ee33ec4ac89471a67179c698c3f91ea134be27381809a5b04d40c981569a570ff42764d2781ca22b2691c4c107de0b22690c3ef0d3d347e17a831c9a2708dc0a381cc9a0f13ec031833699f3178c7a84009801231de14f886a8c07073c2c986030dd5255617d8cd2899717e421844c5899613142274853880e31da1e7c2850b8900261e788ad00121e0e67c89588eb7043c68d4009879e341c4af88ad128e09cc429895d0bce1d6c1fc895b09da14fc004893d05260aba004c8d31256139c638859b0f0e1e0c0a2855f0b861c0c38286630bfa002449a807f84560ac2004c6590182099c0d282170bee07340e781f70b2204dc00c807f0222128c004862d0205214e1e78947115a0fcc1378d0712be09cc68985cf055230a44958c710526256c273893d0abe170c38186f30b5e12e44aa804f10a5344e1e789471a263476114893c9a270f3c1098947115a344c40f4d1b80c6061a689cd091a2308ac49a4d0987e631aa683c3cf128e09cc6838c2712b1341e1e78cfb915a33e6072881e99eb08a41544ce588062f9a671c27b0eb5336e1fb842499b304ec0318501053a063266bc4e70b8d3356024801099a7018401b4ccf87921bea636c13318d9332e2058be699871b7428d442b8bba10aa474c26911d11d6e1fc875a97bf102c5ef4c7989f606221e7c3cf10d51d6e2f1875a98ef15742e24b758cde1bc434248e9839e196c37b85ac91c3041c46d85b302c9236e08381da91a709cc5f542db85b6113a43cc10703b1210e273851e8ccb10dc5ba43cf879e18641e7866510fe09cc61388830522102c403884314fd21860b781f6908709cc61388831086179c440826f07e6171c38186f30b5e12e425d887907ea013c7d1484389ca139c66188428ccb0f3c33286188eb7133c760466584e617a4157829310c23efc1fa840d1f1a02ac2ba887b013a331a30cc87d01b6201a307c6fb0d3610721e7c0d701be23a443588d311f631dc2f48c29055e091412382931e1601242f4842b074e30a4109840b05221d6c3ab88e10126236c33286270c320354029840f1ea2183c05f83cd079e01ec19b80111a1e0e4403c48db842608ac46d855f1d2523f6268804f02d1234e469804f11fa23ec63b82910816332c03380530b8e1c2431380d5012a23de34388f891a723dc63c88fb11fa0fd4665840b0522171c38187050e121bcc331862711a60ac415485e7052623fc47083ef0976024c10d855f1d4a16ba469c2910426234c2f388ff07de12ec34285af11b608c449d88e1012632562af81f891a7084c2058291055e2fac14988d311c2)))) (q (q (ReplayFast.packedGroup 6 0xec0938b3c807701ac07a842f002e2bfc22b8a0b058a1cb425983e507a60c7c01d825301920904065812102c6001c351862f0d8a004415f8439163a137417184810a0a34a200bc06b01ea10bc01d80c901960b3409381210e3a088c5848a85164a0c0c00b814d08c6040c16f82d79d763c12111c3e507b60f4c1f085190896088c16b860d0d1a12042fd838b14f5088e57d8a7709020e2c22c822288970b9c1768afa859b01ac07a842f140600ec0938121142627e400e845705da03240658011057e281c240844b05991cb603583e507b60cc407a80c901961c7615f80108d930afc19846ab85a60cc2035c25304921cb4035818906da0afc06480cb00221a4e3bb874901ae1c7a035c067058a00ec364871d0482094c0b1806b0d261aaa396c06700d60904129871d02c61b2401d82c50e8e1a4c01d86c90e3a090412981630e6a0f941e9875f02ea29b40a6872d063e1d5454c475f87ca0f4c546814d0e5a0c7c588875586061ec23a3c6ab0e6a1d1c536817515191d1e0a6872d0e8e2a9c54c8aaf05da0d1a3a3c17516222d8417685190906183239ac9fd02ea286a396c70d085d1aae1f283db07a60f841978a0714f62c940a6838b0a3218d434582d715f62ccc21785270f6910be06480cb057a0042035c42f05a60904129871d02c61b2401d82c500d60db434986ab00120b9c394c2df16111aae06480cb00220024120824f05ce0b945428b4f06c20d8c0a68b65148e07840e487a48d270b1423287a90a4a12b2035c2d307ca0f6c4fe89f900d6284c35e833080d70b9c03586aa885f0904129871d02c61b2401d82c507ca0f4c15e8439088e0c7c26e85050e52280c4fe82df09161a4c50d8fa1085e284a394c24104a61c740b182c507ca0f4c15e831f0d92111c21c84dd057a0b4c1f283db0662149c3e08b188e3b1b2406580c91db20f941e9831f01e6004438e803b0e521e8c501472b8e6a1da406b87948e53032c06480f300223b643e08129048209241548ae305421e04048c75501ae024238ec2bf140e2bec181875f0f16035c39646c98192032c3648b1d057e3b5c38e46c98192032c38e8ed90d922bfa38eca0b0076094c06482410196058c003814d0e1a00443ba874701ae1c72386c7730e8a035c38d46c9825a2cf4302c2e30011011630280448d7b11942928ef8894f058c26f42d585aa18d21b6c3e507b60cc2102c0290d7902de2598f1880771b2456684a70076163455b40918e261c6406c87288077129c3648acd019200ec05282050fcd00ee25380c90196024415e803b002203d454b4091874e0f4c1f0836d01920f4c1f080b7011900ee52986c9159a120c25389f313fe094c064824101960af476c801102c629c400a802501de1cac38687570f561e1401d80910126345a4f9c2f115891f9e2c08ada894f2b243648acd13fe0b1412980c90482032c56287e7002203cc07a843b0892058c5388a97002a116424189f315be2b0425386c50c5e04141b183611482072456a4ac185ce2b041b0808515aa15f456d4adf8d922b34544c4a5001127ce56289ff07ca0f4c55e831f05da183428284dc8fcf2b143648acd13fe0f941e982bd157a0c7c17683030fcd1f061818b0c8d931eb416284650d911eb606480cb1f311ea61f283db091a124419847a385be00223a5c43d09c11b26256852b15bd114e3178650864705dc0ce42d58d160b3a162c24104a605a41f280c907a6032c16282d501e603ec76c86c900220c8c3d1874b02a239342298e708e970f4c1f2832304a6092450b8b6f0242062455581750f82010c3a547a38482094c0b482d50196032407980110872043412487750e8e187c06c87a885ab0b14120825302d2032412480cb13e62ca454487b10f46062407a8011057a0b5454487ac8f472a243d880c901961e8c5a08b4516de05d455580f50f5a00425a2c7a30f620f9406483db01960c145a2833102ea0afc7688a9e96831e8c06480cb142e286c0ba89fd01ea004415e82d495132a247168a16951305340a88a8893e70904129816907ca0f4c56889f313fd0b16120825302d20f941e982c515a227fc36489f3864229c40a987b1060a2b12364c9ff15a20f9406483d3019603cc76c801106462af415f830715821f9c171812d15990b16120825302d20f94064824907a6032c73082c51682061c36480f31db2004419182bf16ba27f44f98a03140e00845cc82e31ce304b45094b5d82a239c43d146c98492090412981691cc22d040c382c507ca03241e980cb16ba054436487a300220af41918e718f620c1c54c817314492d764fe89f313f205cc0a787a28d930b140a8824104a605a4162843b07ca0f4c19087b10d920b525a0c2c50482094c0b483e507a60c8406480cb168205445ae4b418192032c5a089f9029e2d763d882d5057a004421d82d096830cbc5038a0b0192032c0798ed90022280c16a8b0d85be1f9a3d8c0c901961ebc3d8801085ab0b54182830114050b56505830715fd0b1606480cb05aa00441628b0d08761b22594c3e507a60c82364c3e507a60c8416842c58482094c0b480f31512285c0a683e507a60b1419186c90f5d0b56120825302d2398450b83e507a60af41918b0d05aa2a240a687b10d930c0c5a042d585aa04b45ae42d595560afc594802909160af458682e308ae1b2434b82d48d93) (q (ReplayFast.packedGroup 6 0x1b2c79789e496cb3aac2d74999834a27ba3f7c9990fdd2a7e14b895e88eb11d42a94999953e2662586c29716192d8606080c311652b361e58d208cfb19f47834ac997de16524ffc09d1599257e115895e829309940a481c503762b224f3c4bd13cd08de741859b13fe08da5aec2630b5d2c267418b09078a2f9a164cc690591282e331855f13c9276e144829113b527be09a82650bed279e2a285aa93cb069410a8a0a859309a416449a7842a073a0e0c6470bee07040aa49a59d6a12cc58e48db91b6279c4d384bf13dd236e4d284bb11b526964f289a4969f09ec12c4b45842a07e25a0c59d06112cf61438bce8acf105c227856709fe175a59bce9f11310f2e7558cca86cf0f2c1b34a1b8abe286a599c30d07861712594c5eb11a523fe26785e511fd2c260d28b08964b09a427a4b2181e603d40984b1d8866140a58cc09b15992c461398cf4957b00e407d8703157a058a586c273055d2c262cd855f046d2c0e6e38a111b992b7e15b8ade8adb15b41ad4a038536280a57dce830f292b8e29f8d2a91ff0ff447f4adf805233dc3614adb89f637ea568c22905612b3614585631e621af2564c6790dfa16aa562c1b304b12b0674f8eab10a52af609985f68163069438187050cb2198c2fe81cf03f202c42c94ab78866154a557c3f318c6332a555c4670aa523a61f988e8954f0a5428f415784be055a551c4fb1f39279626089e487070efc1c14a9f8136024c4b54445888a10f42bb46678cce1baa54cc0f701ea062254bcf490b552a3620a85d6950b360466e8153173505667a4815894ef10f426d4a6d91ca157c48a4a6786960c6c1b846b18d620e021a9c35307cd0b6e19b833505f20b6a52fceab0dd9132e13681571e920b22089cec9026104460898111099508de1438e830cbe08dc3374a31852e28c252ec28f0307139c0c1484385ea210a291c4a50a45295e24d8572948f0a1c14789da946b0a3414789749463177c4cf41e7891a079a516c13b02c928a62af859283a30a1c4fc415b84ee07440ad44998932140a512c5e50b7512de26284b7089d286e2ae89d6942f1bf4164415b82b609620f3c48f0bad05e60f381789427123c2b946ed851e214a0bcc28703da05e43764a11892a0e342b94a0f8cc607ea505c09303f1281e1f783050b5d280e2b685d693ff0f142e249fd87fa0e5a4fcc55f1ae508de11b85c293e70ff413c89f2933f13dc4cf44cd899a174a4f9c551072d15ae07c856a93c30c1c6e8499f882e13c211bc23702f607da392c49901ea113c09f872504b12666447809d10492636126823f03b51fbe43189d7012a25023f6c7ed0fde113a46dc4bd133d12de17c84b68ad706c400845678ad6159a441c3490705210e1fd831c8fcf10dc21985768f830964751813f089d1b2616086c88f6b074412c45678ace113a3d8c6491a211eb613b810718bd1eae1ee831c89eb12ec42144f389e613d42274603851e180a1d0c48b07411ea61328d128f2b0a3c66b45d185ea17421e9c46107a51df613b88da8b3b00745cb402b876600aa258c0211ee906b62ce84b081e303c40d646cb88161b2a35ec28b0d791d562078f9c8847103c211474787ee3e8a361c0290d850ab613a82ac8e5b09b4691472984c63a5238ec27511051b2e14885c48d7b101c5f445d19d2e0c7a2daca11141e0f9a211c3f708451496123823b02c9147e2f286ce862f0a644cc4313850a139c0ca851e853b093411e810702c900be0c6802f002108ce14e84f90ba107f6189831707cd07ee0fe823303f50ce63668413013e0fec1a5833888970fec17a86ca874316d47b783a088370edc1da83b113c10f4e0e481048403007410041199f5604621b6c7350e3a0db400483e504a603241ed824907a6032c00b831b084a112c15f872d0022061c19b86bd0a4a2af45818a251532106c0b987c28a4b0924129818705da0bac5a78ac9145a2a8c29281730f860d043e246bd8492094c0c387550f861ddc06d87488897112c5908b1d05d62bea225c44b16060b9457f444b85c20b7c59b436d86da0afc39680cb0192004400b871d06361eb416e83910492112c39283e504a60f6c0328187066e1af451887470e511d7e02784d88e531c741e9873f0e2a039407187910efa3d444ab875e8897005c129824900ca061c3948abd144a2a6452b817308951ca6394878b85da0022394c24904a6061c3aa8a5d1452112e069877686db0db438e8017063600242258b1d05c62bfa1b6c36d0e3a005c18d872900111dd603283328eab1d54562436d8e3a1af41b64769803a118c08140e781ce03843fd453d81b62012127c3db0492093c1f0853d0b6616da3afc5270a051d5654f817314511d1e0698a5e8e531ca459e473580ca005a394c729164901ae06480cb00d51c9606480cb088e1124008471d87ca0f6c39283330e3a0af43928a3504a6032412480cb0e5a2aac00887ad05ba2b440c381730e921ddc34380d701b6211a396c0c901963b4238ec72d07a60f9418e871d142e094c12080cb02ca0142396c0f307ca03241ed80cb00220afc19987258e3a019450b471d8072005a346c3f304de16ba306c09d0ac6299a2fdc72501ae1df222bc38b0873114c0ce43238a160b5e0ba8689010d0b3600e846305ae2632111c2ef001101ae21c843b002100ee243850f1e220c8a00bc06b002e) (ReplayFast.packedGroup 6 0x944125820915ce2a7452d845506e60e8c522858906ca2cba026c2bd001204a40268697129a26bc47e858315cd23f617188fc935f2cc41718b16929b0d844a68af70b122df24a6c5831d6504362c48b2e809b0484094857b057a00241ec83df009a0e7c687810c88ef0bbc1788b00821b090c12582a904aa092c0c48251041227341788aa515962bac5ac8b55054207b40ba89ae809b0afc2bd82bd001204a412a83e3048609441ef80f3139a0bb447e847705a20d841b181dd00f20434008804d19a523f658b858315c923be07386f58dea19b633680dd01ae23ba336c94d01c622ca320caf90b062e022bdc1290242092c128857b0596082c75f86408c7f3ad431f4641825215ec16582bd0c7e15ec09482cb1d6a0af22bdc2bd001204a4090857b0c82272a2bdc57b0cda0e4c1b188fc8cdb090c12582510cda0e4c10582a91d8e2c8c1718ae715862a7459889cf14892c8e121824b055209441058b1715362b9455f8a43139f07b475d457b849609442bd820b015526f64de82e705da2bf24decb1f05c62c0247ec2550486094423b82d106c2077408688fd137a0b9c4e6cb4b0b062ba24dec24304a20774125820b15ce2b0c54e8b31148a2cbc58f81ed038e14644de46978d2e272e59182f1163d1a5e174863f9d5a2baa2bdc57b0c7d19b633682e305d22c12336cb2305de2bf231fc63f0c830ba41738b388c7f3b44573457b9d6e16842bd8ae715862a7431f8495165a143c0ba857503ca045c31e86531f8d18fe2d185a10ae115ee2d185a105c60b9c2b8824304a210cc24a8ac71d922a845a38b010a1e0d841b182d703ba0514086447585422f8a22ac5a10ae90af60048129024204b42d08aed15522b3c75c8b270052122c23a863f03ca07b45b582bd092a2d8c04386410d2e11542ba42bd8b46168415e866d0af518fe5678aed0b46090c1ec824b07a2167c2d0863f05520a844e78b6d0bde273437f8b6b084a15741dc89ca939b2b3c5548255049606245b181751da918fe5548b27091600a412582510416273424a8b63159e2bb4121824b05520a8431f49cd8b46168415e85710cdb2c2c1c982e116a118fe2cf85a102ea19a428285ed16d911d6096812115523ae4593812915da092c128820914c21acc0f5863f0cda2b3c57685a30486092c2cf82a905423a2c4e681b90a8a11d45b34eb9825a2b3c0908aa902523b4c75c8aa915da29840f582510496082412a8ed7065e062476a4ed795522bb453081eb04a2092c10482551db13b4e0968121155204a45768255049609441658b6b041607b47698ed71db3061c76acacf15da090c1258ed49daf3b4c0968121155204a457682cb16d607b4128824b04162b3c12a8243065e062476ac2a9054226ba769c12d159e04845548eb982ea3ae45b14ed18b1a2c8a764caa100522c7a2d4c53f097216a2762c4250af13afe1c880aa9d770a8405c885e857b16942d180f3057a11dc2274eb982e60cbc5194eb78902120c54e4eb58b1a160457b4eb38afa2bca756c58316b13a9624584b11d1e1da273ac2751ce9046601481189d37053c0814e99804205cc08c4e97829e1da4229c45303410dbe239836e8233120c08c4e9585ea3b52745c0b31f05066e0148175010e3c440cd4e85838a053c0804e79838a386261fc1c9187d39de1388cf5055539d62f384ec86df0fd41dc836e9633069458c4e7185620a5c2f54e61832e0a8a266c2750bca13325ccc21d1731393614888528e17166c09a870b0f2938b614880d4870b15741c24bef85122fba1e9c01907a52dce129836d097209040b4416b86c205aa54cc40b16e500be54c802e9b87104c6e1461985161862470c27711c137ee6fd874301ca1c626fdc0db01be1c4a6e6c8b901ca20aa6e3c81b01ca22a26b9c26d0b59348e17d805092df100c202840112dd345e36983349a270f641f183369a1314a419a4cf7893e113a25bc44f027e12da13cc279072d33d6122823b03b531a60798c6899af0f641f1833082870d3c0a14c6981ee059262fc4b906d92f060a7814d178127862b08cc091c7157c47141438362050a455c43b089213823a5c4330e950d761ae8efc8f8309dc3e0453d93c237b2074c27718bd039e073853d01ce207407288aa81cf03a4073453d81be14f23dac26104be098c46541d583aa1ed25f7c409013a03525cdc2f5009e3b7a291c33d0a452e661428e8b10a5276e4ed8d2c87070e0c3424afb8e0607424f7c92301ae20da4edcafb0c89195632a8213056119565e789db082e0a5c2db85bd09ca3b1456886cf1732195448980d7113119565cc855517d22d841eb82730caa26c446a8d09108d19562cc828d0caa203447288c713ca06944f786608cab035c5cd8655106d2fa6488897101ae225a32ac193026a099c0618287034a166433886550cc6034c0fc49db93b62f3e49b885916df035c46e49db8562084c11489da966f1e5475584f493b7276c581c89b14db25d406b891493b72d844ed8275055e2fac13e8b3708162e6c0d28a6d101a225c42382670abe139c0e886190e0a198c0fb816f160529b606b8a6d16dd2cde4598971104a250449682670abe074457180b093b72e645cd89db101a0f2c59b49db93b6035c53689130d9609a42a280b09737239406b8862973322cc41289411a1225ca474c54511d12e5e33181f696df))) (q (ReplayFast.packedGroup 6 0x48c54d42b59616013453c8b0f029e117458085190b46167c2d0839f137a0e7415a8b150aa606e408086310ca6068414f85790bda0ee46878530873f0244585804d14f22c3c0a7845d160214641e883e3063a095412181650b4a168c4ca899b060a14c45028f190597019454d8e99144d0ad64de839d0d2e15f458b42ab87a20f8c18e812f009a0aac15a8479073e0e84261800716920b2c2c389bc898702441d08515009a16942d1830105da277c16587e30a622a4422784950afa2a4a1d0c091009a095412181650b4a168c5438b3f029e0c0428b899513421ebc16f85310af6113a1cfc09107a20f8c18e804d04aa090c0b285a50b4611ec227839f150e2cfc0a783010f5d0e7e07a847f09060e8455083010fc50ad609782ab07a20f8c18e804d04aa090c0b2839f056a11fc24183a109860c044ca814f1526295c53744c39696295c55043a185da26f41ce869716950e7e29f804d04aa090c0b2812f042616845438b3f029e0c0428b89951342268c17585310b2e13943718e830b8e248215ac45b009a145415a82e305da001c5b2801d0d4e18b43188e8d0cba0e7c1838a0d00ca28ac258812315410e7e5b284c30246160c2588aa0856b145422d804d0596001c18082b48597145422d801d029e39b2155c04d16862a2c5af851908c60bb4155847f0906000c52b8aac855734a4100c2010d8908160a889fa821b04341cf8b6c821b0aac1658b35021a0b9c5a6411f82ea25fa086c10d0742295c55a804d152a11641658b35023e12545bd820515c10e865c0800905962cd425082e307422c6a247c2e700110b2e08682cb1b350e861b08a4c85970e845ad848f05962e041b08a44891f002458d839f16da0bb45a6447782ea115a1d0c2cb17020e7c2c08b6c873f04bc08642cb821a366c34b82ab96b600241788b4c821b0aac165810d024e168c12585a104a2082c104848f08ed043616582ab009a090c2d1859f04a2043438c8aaa821b04345c08af90afe2dfa165caf905560b2c0268a95038a070c5bf8365149d0b2e5b682ab0c82021459a804d152a1164165836116360074171869885972db457c858916fd0aae1558ab5024e2b4c5ad42ab96b62be41558a6b05962cd470f83a08597092c128810f041223f4087804d07b20f7c1cf86d485572d6c57c82ab05961612155caf915c22d6c087824304960aac12a8b351da23b245bd818902ea387c15089b29da32d6c57c85858b0a2e02764c495023e387e1728b4c86d710cc2b8434b86960ee41b54a8d852e2a3248fc26f0086247a22bc14d08ad2f262cf85a10bd92ef6048804b002102de0488471016d2ec65e48e1f177a0c045d84e1f860a0c1c7084bc99ca62f241818e1e9d8f3b1c45180e510293b1e06d80df0ff93b1613780d09cf7100c3ca4d759cf635d40ba8dc89d7f35240be8dc49d771c4c67245bd8bb616f275cc21f0b2d1c2e147870a9d6f1a141d5860e8e57018c0c5409181221caa6d5c153029a36aa613c29505552d960268007029e2b1a364c2551d6d024604886c8857f3aac6904091857e1cac04887438bd229fa38cc36503b11b3e6f58dd105c63782363cda91b160b8c6cc422584e20892223c4030b810ad636382b487af2d942e342c38bb61b3a15fc091057e0b0c2f0872a85870b0c1fa872a8587111c15f85a1058609041eb4447882e0afa048c0910e321d0a220c273184d0b060278ecc857f11042238503057e0b040318333081e1caa75bc04d02c93ad62f58bea9d67157c0014ead8a8a3612754c5db0ca914e675585c6844b089429c478184e21e0274dc4f509761be434a830a97db157475486ca853b0a743be4781835e08940ee471981221e0407187188d332fb434c4d9b825e2db2389cee90839024604880dd01b21c4a1bfc37f1b353a2e6cf8ce102a62e7a73ac273185937ee14a8f0e859f0bf41674db588ba3a6a67bc14f0ed11cae6fd872a99a7114c1c54c8d84e63efa5bec41507cd1b2620786c890f306bc13b887896f3041c0b34b778a1e0b5a1bfcdb506fe32325b3c0df01b6203a5acc433087a1372598c4651d612c8e13684bd07d616ba166c30305991186230814d08721a8a58ec461038a0a84229810095ef0ac415482750bd52b7e2598b1d09b11ad61fc8e748937126c35a4ad395f216345b64ab187b20f4476246418c822db2532c4b904aa090c0b48a05060a05444d045878afa161c5a586971671296e1f18f3c8047008c7e44a578b46168424e82030ae529365b68a458afa2dfa521cb2716160b7c59f4a1381de2b7a4e7c2f105ca2c9a4e6c36116f215f45bb445588aa2bcc2c38aea939716942d182bf19ed26be28c850d15a51a5e2d185a10d2d25362be8ab091fb168c2d08a568d2f126c1c785708b072d1c58f832f145515ee24b8b2688ef0e4c2b8411f891600a42d185a10ae2047c2b944558b1a16245ab42bd8486092c2cf85a1055217b2086c5a30b42284a026c5a30496168412881210252002415e857b0412013452b810c873b11dc58282ed167104360868251049608241ec85a107be0e742ba43a395d60ba4573410d810a11541b083a3021a2b9a1d1c08508aa0d8c1b08eb704a2092c10485a105ce15d41b98ae90b122ac452683a314c9115675b82510496082422a82e314b22a6c57285a10b1215d458a837307460d9452144559d6e) (q (ReplayFast.packedGroup 6 0x16841ef86c10c7d090e01d8005009a090c2c68a7484870b2c177803b000a04342d285a1065e2b9455d82ab04861414287849915e1090e55d82cd04862bc416783471401090e55d8ae5009a09541f1824307a2149c5748aef02ca0c740a7830113290b362d285a1093226d45788177068e288c0328a0085572aec121824b07a2167c2d08ae9059a280416784fb05550cbe2c6803a85df001401d82cb05de14fc22a42ef81ea0cbc57583a315e60bbc4e5847315c90cbe2c68b57073a024407a85a50b4611cc227849d0c7d0c7e75586ca85970014026803b056b128409842ab85523bd42f8420595d607145ab4201840208144c284bb1311081626084bd138508064e2898b097e272201dc03b021a0014125824305522f242cf85a10bde080434386cc840314a466b41198a56136a01dc005040200ec524804d04a2090c0ec8acf15da092c15482a10172214201dc201009a04c401d81188337035c48e411996162b3c57682a10496090c154804d150e09541f183d1167e04640328a1502c60c7c0a683031321046659f8b0b15da092c1288a33001200b417586d316a20e3c1c88b6b041a29840f786d080772b3c57682a10496090c154804d150e094401d836903b6260c0cd814f02310806576824304960aa456782a1009a2a1c0e18a490372066c0328a33011a01bc53080b301a620720cdcacf054201345438255048628540b1814d09c620bc0598a6082330c6c5af40479d8e27bc4634045809a29ca002c009025e00145678005025e011456382f115950116563801505da2afc34b836115ad00b64de8a42802b2b3c56382e715850016097810d0b4a167c016803b023211bc18d8d0509b60bf428285270012048c1f183d907a20f7c0028a15141a047c17885b50d2e0d84510857d143d001602683e307b20f441ef819b000a001c54382f105ce2a0c1558a7a800b00540a68047155205d416b819d000a01143284047829a00541c586310c0e11dc1658363008e033451f419b96c62d1c17882e716aa2cb434b89cc823f285450682e714110466004810d025e00b4102803b07c60f6408f812304020cbc0cd82b516be117408c42b5821a04bc016803b040a047c0918201065e066c1f183d908b204661998361009a0f8c12183d104a20194190811905a210cc1b181e1056a18b43188e8d0ca619d403181190b4a1684281850503420a7c2bc822d083207943218b2b163e28241828344856b1a8c0808a1f039227d20cdc2550496167c2d08531031217b414f819b056a344a0cdcb3f16be2c9c5b1814f0a2e066a197caa9153a0b9c5504201840a047c10085a307b20f442cf85a107be1094558829f045217ac28285310dfe0e6c0d086510c5e02ac1e883d9084a080401d83e3065e0c841688ec708a21fbc35189f6865f0f641f18774840308040a789cf16a50b2e55082f11549047e102803b04aa092c09182cb167e2d7c554814f0a2e0e7c197853116c6062408f439f967e2d7c28b845d029e2aa4519817300420674328864f0c5e18247c881028597048c1658aa105e22a9434b8361129a2aca165c205024600ec2d282550496168416581871a26125c68785030a0a0e7c1d0817314560bc4517869706c228ec2be8a38874302442d285a30f42113c23983a1145628e41788a2f0d2e15f451d43a18d12121a1cfc201029e0bc451b8b5302e6121c1c8863d0d52298a165c25504960cbc2988189056b019415a89af0a2a2d0a15ac3e307a20c8408c89a112fe05d45b88b47060a2872102c04d07c60f641e883df000e2a1c1028a7b00120bc454182ab8d2e0d84549857d15210816026848f000d08065b28b428233013408c8205151504660a7814d143100ee02682550486058c18d86c8805b04bc01d8b3f1616046412a8243009a058c0a28a8708c600740918aa9020618b4746802d04022c9a016c2df005908060328a33001212c4175848916a21a5c5b54119825e00ec5858b3f009a2a1c155810d07c60f442cf85a100120b7c59381190402344c0328a15063e053418189211186035c41942018a4e269208cc25504960464100818c82330954125832f1e6900ee155810d009a00ec0038b0108c608045a38119009a001c1008b47056a2c044de82cb07162834167c0651a250b2e026800708c600742d2859f0c6a1a2c2c38b4908da0b3c27042b58a1e01340038b01003a051435386310ca6048c5508175033908062938201009a09541f1824307a2167c18f84a684030954125820100ca0e7a100c59f0b420b2c4d2403b821a0aac3c5803a823308047d7403b8a32013453c803b029a28140918a9b00ca289c5f1829f1792149c689403b84aa090c02682b502c6146408c8b1302462a6c032803b144d046612a8243009a058c29382cb02460462165c59f0b42013c56f41199536013453c845904aa092c0b68187065e2bf44de8118856b14642d282550496168415a89bd0596125c293832f0a060e7e09181868597048c589804d14f22a6c0ba803b08ae289c0328a04856b0954125899b0a4e048c5898a9b031205d44bc42ab825e0434026825507c6090c1e88165063a0aac5808a7916162c3c28c845d029e0ad44ca8305140a048c16542b5856a10cc5858b0f160214641e883e3063a26f41ce86971eb62c5c52c847f073e289c19780650a6229921cfc0d31a4a) (ReplayFast.packedGroup 6 0x1ef410a81a504ca19640e780810e91051e0df859b01860034149827d028e07fc699818283ff34cc3e94147828e07fc3e741478b360034149827d028d060e3db89990fb5051e06181471332060a0dfc00d052609f40df81c18e46035c3a741bf8e062f7a0c1c7b301be1c6a0a3c7d701be1c8a067c1a50e1502a629f800d05260a5c13e80a90d6a033c3dc87a50ee61e9c3d9855f19ca1c1433189e50e35033e29f80a9001a08ec4fe80a9089a003414b8293088615cc25c853f047634ac14b8293052a14fc35a80cf04fa112422180f50bca0a9479381470faa1f743fb879d0f9209940d282170326030c20281351b0e34fc6c18ab9047205f40f9862701a9051e2cd8403028e1f643e5877b0f7a064c3ca8265018604d40e08702828f100c079855f19ca1c1c3268183042e2bd40a3418381ea1eec3e8813503263afc0c141478abe099410b86191b0e051c68040cf8fe61e443eb87c3019e1f3a054c00d052a0a4c14b839b037e02a425c829705260d141a385450faa102c5f387030de61a343a640a9889a0a5c14984430ae60a5405483d9049612f4153424b8ff21f4c3cc87db0f8e102c13281a501861c2a054c29705260a54054824b04920b240df834506320c6c1e843478a8a1f2a18cc5e908461d1c68f840f06aa0c621a2c5450ef10c6e2a281ff81b61d32054c3fb07ea0f440ff87f90fa61e643ed87c70806099406180a883ff1134221857303fd0b2622684430ae606fc0ffc1ff09820a9e00185450faa157c3e541ff8a8a1f320dfc7f90fa61e643ed87c7019f0994061840b015304d430c400d800a003200bc22b164100562218058801b005400680f701f209d412c801700a20db413a84b90ba6176c266801707ca0f6c224844301ea03dc03281870a060cda00ac43b089a0054054870d019e09c41538553037e07fc09784b90a6e0d14630839d01020e843b541ff89720da416484bd03fe0f62164c76d01ae1e62067c70d0152005407b80f904b208ac079843b089a154c0df800f019e08a405283690592053c51e80ad14a10b2652080ad14a507fe0978536837f003c04640a9888610ec15480a9164212b413887a50f6e1d1459080f501ee03e41588c290bbe14a43d98e9f0f72062437884030f423a0c1478ce50b8a33ec3d340a98552096c13882b103fe2c840df844d16422aac25080f501ee30a42ef8529031202a43a687650eae0f8c1d983eb1ae61bdc2fe8eb90e1d02a616480a90f9d0b26007808d05920f44398821f0102310a164c0e50e76100c06080f501f20da438f8395026a0a3c37886191d061c8c67d85c483ff1db459081bf18521fc40728738837f110c21d84ac8233372c0a78d3c819f003c04680f315aa292c547814f068d02a6054874c802b0db47518271023204bc00a40a981ca1c8200ac36d1d4609c408c82a70426003c1148f2108aa10ec226855306da3a8c12d80cf002a02a40798d3c819f1d143db83470f4e0fcc0d285450591005600a80a986d20f8c06b85450f31005607e80ff087611342a9836d1d46096c224844301ea02a461d8dc11a8e36ec26d88ab0906141417e8daf019e364c00a831b1b462e8c17380cd0ead033e17681fe815310ec226855301ea03dc0068147029a2f340328051030e31840df80a90e1e1ce4391871f0182033c2cc82870cf2285a054c443001e113404080ad0e9e1d240c983fb0ed614dc53380a90ec215dc4a3444f99fa36040a68ba882330ac4224843b001e1134079844f16420464555808d1bf233f462081c908ab1d3439080d70ef1113e59082b1089210ec22681191556110c21d800f01e6023422784250e9a1c8407284ad18521f3a227c0f301721c840e181c71a7110966208c5d038a30ba1f1c5450ed90f7e07b80f904e631a462f825887b31f442a287f487a31f3c2a287f087470fdc7a842358df21bf4324868302ae08d415143a18eda12f43a2439f82ea17221cec7d3097a1f421cdc7a50a8a1eda1b4c7210a8a1ce21a3c7a50e3602043a243458e6e12f439c4343834a2d1212ac56903dd00be02682550d92058c293802e865f027410b856105123a4a12ec25d173100ee01d85b6863b15a42b2802c816f04ec18881871d4202dc0b141ef882a16e20f6c41107f216dc01d84f083d713fc27e802c83d307bc0f58d4881e3324c0f68c7a8077125476084b3007502862598497005901b603681e901e2184c05042ef87ee10a216dc41705f213f419b409181223a1a167c0910f810b3604884b6859702442b542bd8122159a15ac09105b50ace04884f2855702447dc424381221c92017c091005d083604884c4840b024466a411f81223c8a086c0911e31041604885b080770244159402d8122113a008c0910021008e1738add0045005616e844b05a10016002803b002a013415a401580120434002803b020a1284102802d06c2005415e8505009a296c032811f04860b9c5738a7d041a2cba121c04d15d2001c5a4820d829a2c72102c205093e1b4c128824b1eb60e3c1068ec304aa018c0c6420584a21b4c1c7824b093e3d6c1068ec309f60af2082c03b000a169416580f5020a18fc22a849b0555041617782cb01ea00ec0028243160a0aac4e581050d4a2b2c59c851906861154180846d16a504160268a83003a11643178769020a08142368b53029e2b2a155c5a307b2))))) (q (q (q (ReplayFast.packedGroup 6 0x10bc22480c1056e0aec1d7842705720ef43c442b9885e0ae422b844c857710bc15c84490fca115c3f442b9880e03042cd82bb05720fcc22144578bce0e8a22ac4a50b1d113621780c1056e1fa43cd83af077a109a217c6870f1a1a1c217444981821a1c1f88449085e1e32224c59b05760ae42038443884e19cc1d787031c9a1e1a21dc68707c61f7c3f083af084d10e61d78008885f035c39744278b360aec15b82b9080e1574357442387f2179c21343df875e0f7a1f2c3f51fa10f8e1f280d907c50f9638880dd07c71d04071871687bf0aec15b855d10a6101c35843bf89761a321dec3bd1d7a1c1472643bd877e0ef42ae838087b7148436e85c687b3086410d821710a10f561fc8396854f2f0415343d184be39821e2c3eb18c6339214cc299045233e205bc40f1fc9003600680b6836b00340da403b801a00ea07bc00d01ed028600680a083d700340f5431d801a0c72017c00d005d0e860068bbc81230034048415b801a056a0a3c00d028d060e00681828567003415942ab801a0aaa106c00d04190e7e006842e840b00341024105801a0412016c00d005900460068010873b00947c2439b9a1e0cca0f8c28f1d11003e27b8534801b07c40068145001d0e561fc8f4a870b04d452e436984da34842608c728697308472643478aba214c1d88ac8868b06cc480431b88660b42166cdb5029e10e215ec40f1d290ad61a68e94855f0fac2a286e70d0906d6064820516e502de14c813b0b3e09ec05b820501922b1205bc27b0b3e0a6409d8b73036a02da153cdab1741092e2038384846f0fc448f41ff842a2c620f9c29918e107b61fa834a82f3102c716414982a60522058c217016104460be817881df03bc08841d5850e08da0c1c4130569056e15982cc829709944f3414785360af2026c04d02b5046602681d481f30a244f240f78896032c064801081eb0a4c28f403b84ea0a5c2ed803b0b7903ce2098aa2805f17640f6400f8e1a003c08c82a6801f03e438680f501ee03cc007823b04e631e40a3400f83e2003c3498beb052a00bc0f940f381f21c3407980f501ee08ec1398d1b028f051c3df411984f607fa07cc70d03e209cc63484b906da052c08c852b01ee03e4002834704b104661398c690296133c26884b906da0c6c157839506d20a4c08c807f072a10ec22685530306332c1a2824a872b1e643b680d70e710da638186f30d1a1d741f785af04d201fc3a64347854a2c820a5c273029603ca18dc0f701f2168414b82588633167c5a742c9852e3c92079c449087603dc07981630ebe31a2153c14b03e108e60d289fe83e3051c2fd87508297052c221843b03e20a942568b2083e3167c1ef800c829709d4157829718de0a4c22484430a0608e40c1827d089a01fc15885730426052c0f880e501ae1e443bb877b0ef21ad44fc855f04ce14fc05841f1889a110c2b984490a0607c4612874e82971c7c0a584e71cf9060e0c1879c84731e5c3b58449088610ec22680db1a621fb20ffc4cf18d107ce14a83de83e31d243b584e70edd07a61aa81fc837f0cf40044147828e038c06c87148297157c39141478e1e037439f40a99e860fd41ea40a5876215842c9401782fa05dc6a1401587260eea006c1470152003414a8293052e09f411d8443001e11342b980150f721f2400b80a501ea08ac07840178f3a030c09a80f501f203cc11581d9002e1cec3f5807b0126086c1db8c7d18ce326c52a80bf03e2052c30b8670802b02a4115801481e306fc0e080f1190907060f981e91a7d06fe6c381e91925005e00780a4802b03cc006823b015203e40ed853f028e09f400b84a1002a06fc3cc87150e7e1e142af821b076e25620dfc40b0abe171438187050de617f42c8821b0e721c6c387826d1d2100560548017001a08ec07c80f303b634dc00a4147801a0a4c08cc1c10ef502a60068293052a07fc3de87cb052e1f743d381bf028e169c0548443087611342a98119054a2c842568b21023203cc2958239043e1c8a11cccff1b0a053c6fc411984da03d40798dcb1aee04640ba85390b5507fe0a385a70152003414a8293052e110c21d844d0ae6154c11c81ff0f76085c2af8dff054a39fa0ffc239087611340a385a703fe154c054800d0497113414b8293088615cc07a855f1cfe35d41528529164108e60df80c3028e1664054800d052a0a5c13e87d50f721f2413481a5026a085c338865b039e1cec040876e83ff07fc0a385a70152003414a8293052e1124221843b089a140c2b9855304721ee43e481930fed08e6224843b0b4e136c11c87a10f8a12f4759423981ea157c6ba41ff828e169c054800d05260a5c221843b089a15cc2a98dc901ea351c00781f3014a32420dfc1470b4e02a4006829505260a5c13e87730ef21e743bd8777037e1dec3ce8443087611342b985530abe37220dfc1a5026a09b438a8215037e157c0ff41bf84da08e20a3c0a9001a0a54149829704fa003c0a387730ef21e743bd8777026a069413280a50e2a08540df855f03fe08e632b81cf01021cfa0ffc59b1d06197c33781f7078a0e7a0dfc2930ef6085414b879d0b36069413e8443089a15cc2af8ad9192619bc056866a828f051c006829703071cec06b876e828f02a40068295028e1e8414982950f7a1eec0d2827d0e3e024c10a81830cc232520c1c293052a) (q (ReplayFast.packedGroup 6 0x111c27f464180761324073463f86760cfc43f463d99b200ea31bc22b184d18d649284c112ed063e0c780e68c27341c290cd2300cd111e2b6803a824b049429a418f831e00ec2fd80df01ca22d445b811d057622e208ec3b5067e0fa42018521083a22a435d8e8300c6047411483170316111c009460781ca037c45c444d882a11322b6c06315b5063e2d3803b0832181c20a844d19b2137c1da80e501be011c45a85ab1a420cfc37d84cf00c6063c2b6803911520484091821b089d181e2d3803b083217ec2f588d3076a039406f8047117222d4201833f0d3d17ee01d85b789920a5403184fb0b6b21ac297c05100cd132614a813b1a3900ee01d84958b6a17ea01dc5b9092a1054073803b0a5e039c26484948b1b148c00444c9852e28c4264858d103620a43fd8827050e1664060826f067e0efc25d86f10dee1bec32d861f1032069410b8545039a23a433780cd026a133c74d83b30b3916362648a3107d20a5c20c80db16ce20442db8047026a09b430f858c8b6f036c40884bb067e0a5c13982a90c3e084c0a280db1006204420283e9100209a40d286850a8a163437b86f90df604cc32d86950d36073420e80fb0766058c2ce8039061513265188297083213242728607105216dc41346078832036c5b388110b6f0cfc2db458d8186036c1468811100620042cc81a516e914be24a80e70576039c24a80df01ca106445b8a31116a0cfc30388a91ee6086c45b88b509760cfc1da83e9114e12cc2c681a50a8a0abc37b86f90df6155432d85fd0d2a1a6c54681cd0b2e107427284a5078614bc5a04607852e132427285b78a5e2c4402344958b6e12542fdc82101b620222dbc4950b6b039406f88ae892b12542db84950b6917be20c85eb1cc5133e1f4869b0cf624aa24ac4cf092a174c20183e90bde203c3fd833f11ee1c2434d841d0bf30ecc00445ef892a174c20183e901b6209c19f8e7b0e121a6c2f745f184de2cda24ac0e501be0fa445a88b9067e39ec2018494899f133c2dcc5b50b6f3bfc3ff45b581ca037c45245b19002036c40c44cf8b6a039c2d885e50562147c123812b0832011c2e981350a3e0a4c2f28403099e206c3fd80c104d6186403f8818899f030c06d880319ca1c0c2c8807f100104ae2f28275099e059409585368b6b039c2d880e501be1794158851f0526084c13a88a9117233942af83b50e0a17f457185928b6316d42d885b90b6d174e40980db105516c606f80e50832011c45c88b708060ed42d8869e8b6b174c2da85b78b6e20ac40d85b119ca1c2434d840307d217be2c3841c8b6f0fa406d84051026200c5f385b70e11174e2da85b981ce24ec1f485b9103220a4415868508061bec34d8587103e0cec20e45b987d2036c202881110021a1437d85b78d36201c19d83b3083916d607384ef01be03941f488b911520ed428385b1867600222d5c4bf122d169626089f08b4709d47df4591851e166c4cc458d8b0a12cc27a858981ca22d22c3c3b3076a207a259c26f0b0d005e259801717ee05d45f9458784d2229a253c107040a2de425383d88b0b039445b4583897612fc41d4581897612fc493457b894a148c0bb851a8af33cfc5e94577851e205a259cdad1ad605cc60b438d8bb62c320e0c555038102861c680a0870b145c25942cf84ce0b3a15ac19307090a0e2d182b484ff0a0c13f41198b9e04ec14a8b7304e604620a4c599029104462cd8110846b097c11a40a5843602922b7c5151d2d15ae1408285050624c22b4c9f31031159e25d8b5c8acb041c2924539832220e21dec263077914be13681930d7d14861da850788063aea27fc55f10bd13f64d584bb135913ce71c8e5705c6385a050cf3f014113c61b3837089df09cc49a44e398a2313c2c48c3c89b7301c0ba8bf0805b12ac01642d989160b6226ac1c5187d046608c816289a316845be44478aaa1394223411f849a01e408f44c9882a280a1a2c8d70d0a233a051c0a3068905ae0b58370894f11b425344c5886613ba261c507096f12cc72a850f1cb912ce28585151cad12c60648636894f2f2c0b343d9820e263474e43cd87d60fa444542cf834a02044d3413f879a1eaa086c24704a604fc167810d002507be18e81ee84ff0a1413f8944864f0c9c196435381920d4a12ac11f02d106de0db8900841b129c1ec84b082b713dc30a82550aca08340ad84ab0a5d12c6110821d109d129e1ec885f043e26e224ec4d5099200b2167c1af0ade0b3a24dca111b05125e2728555151912561da871288931c140878b9681ff041c74e81670b66263207ec0fd01fe1122244c9ed0abe276223cc5dd09ee3d4429a86cd085911de507870488b310dc34744578d3a3d2435b444d8bbe3312224c43b0861110e471890e856f12ec25e899c81df0adc0774431856e10c221dc2b70bf10a662aa84e5053110be1aa8e94884f17841d143e38bba267a1a1c28706850f7e10f82ae8587014c6fd402f84f600ba15dc29705850ade15d82b701b6039438b42b7856e0aec3c980d70e650ae607c866305710ef669081910cf90aee38882bb01be1d0201dc3fd00750aee3b382b787c60adc3a983e3056e1c9c1f182b701ae1dfa15bc2b712ba1dc439e80d70f3d0ade15b86870eb21d8c3a0829107bd0ae638286ca856f03041f1842f057210ec3bf82b707c61f7c1d783bc8573) (ReplayFast.packedGroup 6 0x87440d8819035e041c2a4854f11c236fc2928243021a3b7400941db846a0364130825f0426087440c83d9020e076c02482ca84bf06542998f06846b1fec409840b037e0c4a119c81701b21ffa0cbc81b01b2200a0c6c5a70bda29fa0abc5a9073604ac119818d02ae2074420882f04da169c2c183ef00c6065c1b384e50a020f5c43b419780c63bd47a885ed06b61404042833482af08cc2d38583031a0fbc2b386f90bfe192412f8815102e1fec0cb804302ae08d4099821903e6206a12fc0d90ffa065c2c6418d8a720e6c2d3858304be20bc0c68d2084bf169c2c183ef0ace06360c686f8846716a4119825f07371594413425f8256133c12f8841105e12fc09583f90b3e103c77a806306da019c29780331b860e6c19b425f87b6133c12f8815102e018c1e882190b0e206a1e8c4bf032e0a1429983d084bf132c06c83db099e097c0cb84bf0ffe018c2da82191006161e2c381f28b6b0a1429982a2899f133c2d4c86d0b3b208406c8808899f0f6c29c84cf104e207440a825f097e172229cc59d0a7221ca2cec195032620ba267c4cf0b3a1592267c4cf0b6a20e2267c40b0b52133a2e4c7fb008634b432386d90b1916d62b2840b0b5306fc301459d897e133a2b2c87301b2203a299c18d0d01133e41784cb81b21ff21edc3db18ee08ca1edc877061720ac144c0d9102508ce43a81cd90520364408418d8bfe1632095c82511de0734095818d191a226c44383ef09de218c66587030de61a1442c8203820e08ac30f85250b5233d20c6c88711de073441b826d09820fbc2cc80c3046621642a282030e5a1bc437b86fd0c463a0c32d818d10c60a2410b81a50f5219e20c6c26d05260c2c49a8229113608f411f8a9907ae014c0bb84e5031a211a185c5df15a108ce138893b1f7e18fc431420384da166406185450e5a1bc437e8e830cbe080c431828919960694197889b0cf2223c09a844d108d080e2a2872d0de23a0c13684c107de0c2c09a88470406226c1eb82990d95080e14985df09f2080c119430b89820fbc2658043101904ae47781cd1132179428f82b1048e04ac44c8837104a23bc0e682bb1136102c28f829310c61794158821304fa2a9c42380c30abe0c2c03f88590b22069438186610b9205d40fb430b91de073441b863d11de073415d889b0a3e0a4c431855f154e211c09a88250816166c2f2827d0186221c1328591034a1c0c33785c90c8a1394299880d097223e20e6c8ef0892221c0e6880d0b9e084c09d8295112e3364031882511363ccc6fd829109ca043c2e387030e0a1bcc33183bf11320034431855f03ee068c0da8318839b23bc224880d104a211c0e6889b0816225c273828d018609cc47b87050e0e198c2ff84cf126a218c18583db0a3612e42ce88590aca187a2cec55f042e17ec0d288608617129443e41cd91de209414680c3089209cc0a28897110e0a5c58685db0552226410985990976203413783bf0de21bdc37c865b0d2a17fc26789350c3e17bc4318859007206942a281cd061619bc2ce84a50a4605c428d44cf910e225c19e887c889320dc443880d04d60fc42da889b0cba23bc14a8897097e018c412844911320f5c27284cf031911262da889b11de2094148840b0cba018c41b880d04d6030414a82751e3a084c418893510b2218c0d286190abe04cc3658449030d16d632e88ef052a140403185b48cbb20dc44b8847110e12fc477880d04d6010c69686450c923a0c37c88250cba23dc44d465d912e1a7415d88988cb3157442246418aba202a23cc55d1125056e2ee815b08f118fe566889a8c7b289442c45fb84ce18621cbc27b09a6119c1cb45ef84e60aa410985990c3e08a442c88630a8a06940e68c6d0cdd16f60308010892b158415743df8136025449f43ad875a0f7a070c0e10929080e5f582b1047e080c0c44587828214ba1a1c92f032e246208ec09b06850386073811d1ee600ec070811c888f0cfc30740e1857628c406f80e507d2038445a88b708020eb419f860f0b0d0476303803b12de111c07080e707d2037c1d680e5116a0cfc20e86bb1d0639ec08e88a48b0f12cc27a44cf847e3ad21efc55d07bd111e22380e683ff07fc454444781be039401d844711620eb455380df01ca22e445b855d07be20c4453444787d2038406f80e51172229437687030de6111c453868503fe22dc07a88a8888f039406f88b90aba24ec2ba80ab1152063e04d821b0456326a070c0df01ca22c201dc49501ce03840c7803b088e105426788290a0216f2267c0e1031e00ec223844d104e17bc40a84bf067e2c8c26780430ff5133e37d8587099d17be01d8cd9088f063c070882b088e17bc070818f104e09d401d8f1d031e03842c3833f07d2141c2fcc229103517be070818f088e17e426f8829104e0cfc25d85ee8bf300ec20c8b28888f00ec553803b031e0384414882b0992205469086f11d06100c5f3856d1035038601d844701c2039c13a85db17d503860c7844701c218fc06d84050832204431e80470bf21a7a223c0e7088e00ec13a80e101b6063c1f485d3101e0cfc2fd88030bf2141a2fdc2291e39111e073803b01c2063c06d88110ba60a5420c8af70bd62fac1388801078a08a440140e18076038422680e681c300ec0708aa701cd0386070818f0bf621dc320882f10ea34843788e830d96))) (q (ReplayFast.packedGroup 6 0x8d62cf882510c606944ff8242819f033c023421d842a08d2067c6f500820aec5e781ad07fe167c17a80cf08260d4c2de821c819f2d8458180cf01561fbc2ba8a1b1976324c0c9851104be24b2067c265104a211c431840b019d091646a80d71259010637a8449057601044c389a9035a263c2af82b91245010637a804104ea3c7410982bb089206b453680b1048a139403181230315091625f824484bf035c14885c711ca282c38242458012065c25283b70dae1b6c74185fd0b8e16542af8940835b1bd4063c275126903165b789368163258c06b89048083097c22486f5048a248c49b892d12c625d451a84e7097e04d41328275126a250410a81a503a2157c58487030e0a1c1c05886450b22198c2a085471a5a0f1c06280c703ee01040d680ee848b112412f86f504ea24d4122898712fa26a44c781d10abe1c1433180f8848b1bd413a89350892035c061825f11aa237448a824511c9097e75486f484ab064c23e424f87620732122c59115f5090e07b888e846b087c4dd423385ea0d4c10ec4130dd23d34050821883d710541ff859f05ea3e741a982db07420c842e881eb063a0d4412784d083b7105c03181da84330e847d141db8a023e720e6c55d183e1bb209ec13d12a906361cb8bd282570a442bb410b8a8a09a41a540138ff60274401400d801a004c3a1812a80db0fe42f384288027004c343812a80270034095801300da34cc085888510422024445829110a609bc1f9870306961bcc2a2820310a9042e0bf8d3302162244413889d101e0a4442983ef04de1c0c1a586f30a8a080c42d417f8b9e05c603181231bf5042e699827302e205fc25d818d00120cf472e81cd09ce042c40b418d89760fbc2df84e50d72000c320865904de0f5c59b8407104505fe2df8479112620a4004833d126a02ac2ba821d10cd05c669984b900120cf40c683ef039a05c42d786f11d06042c41186ed102d042e205817f0215073649d80ab028609cc11584a6831b11e4414884b0d9612942738cc282ff102c1f78171166e20fc2a2834a82e309a413788008217202c2f8884480db004c006812b1a6601b44448885106620844458e4d0e061bcc34e880880db04ac0068d33081e004c0858f4300120e9c0368171112220d415b8823067a102c3018831108905c60b8881502b609f430f4171852239340ad870310721ff437983be80db137c03686f10dee3a0c2fe817111220adc42b833d094a151472f8eaf1ca905c62ae8e4d104e20642a284548217137c2df8479113a2044449883b0b0609ac20380430006276c2ba884b00c6161a009c00d0256004c2208813113e22341398895081e34cc41588a1077e1bc437b865f0bfa3d0c00483a7094a0cf4085885d127602ac4348575013a158465d410b8a8a0cbc2cb8869042621ea009c12b001a004c4ae888c802734cc207801312ba227c409883d0b06010c137869d0df21924696884d052a018c033852f006200cc0c386d30665004e699895d114100360958687002604ac085800c82b70afc429410b90de31d440e8409100a21d4137886d07e20f9443b82910696214c2ae853f0a8a1c0c38288510c3a1bcc75e8d210d1a20bc25c817101d2042c1fa840f1dea0e9c0ad834907ba0d341c082b30d5505c613b807b0116034401c825482b70dc410380e882af281c17f8cce80db0fbc69086851059004e2ce812b001a01b40ad830b050a338c0e683ef04c61a1c0ab88530e061bcc2d785ad0d0a12e429f80130f5a2de4045820480db0034036812a82af208c06c880a80db103c036823300c6184a036c15718ea0c2c3da81cd00da036440a84c11a42010c3d886f880db166c14087fb0ffa030c20584c1026a06441de8d210e521bc437c86231d06192c33786491c9a0f3c68885570072019c029817902fe0094036415798ea17747e8842b07c613dc30a829b085a0e3c77184450fce1384296400d825600340ab40799c9a15741d787050bfa1152006c39b001a0634436881d100a0fbc25d826f02e221dc20583d70d1a2cdc27286fb1082180403180670622017419a818b0dc200e40248245093e03440088f5b00f601e20b8c18d100a003443684bb0d1a1be42ff86f70bfa1bc4311841104de2074061859919b221041468009067a12940cb85230af613940b8866f034608645f783af10be0a6c2eb85550b2a163c109853f0a8a1df4428418d801a16740c6826309ea1be42ff84bb19b208cc0ca858c8027206406c8800801b004c4368875103a31dc43b81db1082018c006885f09fe002419e868710de02ac2ba821d813a32ea0edc3f91dea0e9c40e8c7710ee09ec47b87050bfa076c25c83d50a7e002422a855d04331a1c43741db90ee207447b87070bfe139c0048197867a129428d4013839a167463b8013046609ec1fc80631dea003403383a704fe065c01c821903b60fc406c82611056157c10e84b907aa14fc2c986e30dd63a0c34185c30a160a8a10ec009067a12942ca86e30dca3a0c33b8b3283b71fec409855f0d961c142fe81af95121652009c013097209ec1fc83d50a7e3bd41d381af01b209840ed821d0ad1076e0ca8f070cfe17f408641af87f23bd41d3827b07aa14fc3fd881311ee1c142fe810d043a27cc400410d9512165a009c1950b3e09ec69881db0b6608d406c82611056097c27382130432) (q (ReplayFast.packedGroup 6 0x20444058e7b01ea07ac38387fd00a6193415a402b8056039a0e5c0f5002500ae01581db002503fe0e585b080570aec015818f01fe072e07280df114d03fe07f803b005628c40e580df076a087c4ad85450dee17f42cb84a51159072e06f88b481ff0394015c02b04fe08142d080ff0216004c0278b730396097c2258012839710041418eb681ff28c4119402b840a28c414b889d0026013c5b98013082e10640d680ff005622041dd81e70395081615185b11d8e00ec2a28009146208cc59186f90bfe1bdc2fe84bd040a0b6c12f41d18926083a0dec2b3088503ce03180f282b7036c6e3403b82b600ea095c4fb0486018c68b404b809604ac06f80e503231064477821d114d04ae0c8804b01be04ac1d68dcc82b7037c122412b8096037c00980e7099a0912025c04b01ce08742d8410b831e0c4c06d88008097004c073804b099a177c01d82b1055a08a46e380db1005012e00980e7099a09fc025812b0ba60a5420083ab12b60ab4085855d055e1bc440d82131d063c7417b85c08257012c00980e7099a09fc2e9812b1582042c3fd404b81ce004c266803b9022036c41440138076097c0ad80e70096036c070801305fe10145b38809067e0c7410e880082b70644088c03b04be04440de804b01b6038400982ff01ce204440988090522042c0ad88011d8e13240c7401381ce0aec00981bd8076097a009c0130223012c06d80e116ce092c40981d11011004e01d825f009600ec073851f052602ac15d80db0bca038479685750026331a025c0e10076044407388230802209c41087fb037a0aec02541bd8222039c07087fb0076208c200882710420c84025c829009606f2190c0e110562084413833f07d209d40258507126a206a18eceb71021044608885b701cd044608881919462039a088c0e102220c74004411183220c84070831304961fec4108815102e20ac09580c1026a0444414851f00960a4c2838dc683230c84070803b0626207440a8823102e0644415432181c20c4c01d80e711fe097c3fd8829105604ac560431d86762082189c18f103106f61f681bc861704f400842858ac60a12119cb670465092e070824a85ff0f34006413d809204f20e8c33f03a10a9e153800685ef139411f8d3a840b100410242db87660b6a0e8c4050756074216dc4a50682163c24b851a859f11b42a942cb897a27aa050ce551c260c1c5df405d80ba028466842bf832a0d0a0acc1591b010ade6f6814f1af908161d4820484bb297c4ad419183220972156c3ab05590ace2ae856111cd0ab610b849485470874073428588ee1af2140c05317dd0876418818e80bf13f44d1404b80760eac10e40378282017c17b804b006d092e1f683e9101109261388636831f09242dc8373031e0a04073828501b6204c1d58e4d0aba1c143848ebd0c4e24ec05585751006004c5f7824b1926014c0b982d3066a1a446414285831e0a1413f828101ce0dcc41588290ff60a3c429826f0e061bcc2d784b9127602ac0a182191042056c101881484330fec10c4285831e0a0414280e704e224d406d83ab08320dcc055857510060eec04e89e0850b063c14080e7144a20ac14788530e121a6c20083ab0ff60fb420e882705070d04004418f8502039c138893501be039c0728373015615d445c88a90aba063a140c0e7052e187c073427f87d60fb4408426589ee0cd2124c24904bf097c06f80db1015098e25c8ede84bf22c4072882284ab0184048424981ce00ec0d682490c3d09162c2882884671624413421d81c2208a0f5c4130b3e0ffc0f58232832b08740ca8191124908764a78193123908161f58b230682183a0e8c7131c99072e1a084a51ca106f622383be837710fc55b41b1843628a20d6c005089505c64f1856113a9056661c81c3038e33a46938dc082ab099414680c482230fcc2cc82650086044469086f10df619bc300893c829315142c986e30dca1ab437983828223130402181591a4103fe5cd82830939033e17a83fb1dbe3cec76540c5826a12f42cc80c50376052412a40c58b3223ec0de8a9702a902c602e84f08083010407a80b10b76098c05880410456033c0d880c4819f08ac47082470c3d031610280fe8163098c058804104f60a540b882a88163010413188ff0222031413f81ad0082044413d8281043a097c1228a470102099c5b0859b019e02c406b81a516120fc44b8861b0cae07440688abd03950a06088827f14d9097e48888d51166139c12f427f80820e34131427789220cd2131c66d022109867238e290f46396a088c041001a03d602784d70221010607a88ef144a0102121c4fb0e5506061a983a081eb011c07a804111de133413a85e507fa13b429f85a3179e2d840068265034a2c0c2cd828b17d6157c12281350cde060432b82cf116503d602088ef099a0034067804101ea23ba0f8c639064901060208be883030694061878301f104461ff8fa28083010437a8831008e1bd4020861f04fa08ac15681ad16c22c0c1218825108e2034431840b11ee064c09a84e704d6157c0f887070c9a060408882348487033c10d855f048a064c27382358936361a067c94101ae2392020c0470dea033c13a8f1d04260a5415d8041179e2c0c1328935046a166c5b0821300c6002409184a5076e061c0c5813309ca097c4a081a50516157c2fb86e50b29) (ReplayFast.packedGroup 6 0x4c43698335002212640c284b083a73d040e9831904fa084c009800901ea00346998397067a12941de8c151966034c1a343e980260f447a883d105ce16cc1f2427797a609dc25643e586160f7e1a78370876734c400943a9802634cc07a8ce3071b03cc006438183da16cc206436f8a1a360a173c27b002603d4682838d05a10b8e74582e3172a053c5dc42e3829a054468a42df87520b9c16f82e31cb10b9e70c82e71c4d0bde5da8bbf05c62eba011c0231af907f60fe8d0485db0ebc5d28301174d04fe1aa813e855734cc00942759afa35ec3d18d7884970bb412542519296035c476424b9966327c1718caa83ef0c1c1828c4683d70dbc168417f87020552025c55f0516166c10b81a51d06197c025866f0b8607dc17b8133132d0506157855f031d044600981cb0026042c00980d7056902360f5824b01ae044201bc27513f9002e0bf868700161b4c687872a8017002c0a0806310e214ba005c037011a002c031852e811b1a1c14a82ab0022061c03380330da63c5a01bc0370d0e07cc0464037806e0042046c0ab011a03245ed834f04a20af2046c08d006e00440648073000a0af20a4c0030292142c2848db0811b046c028800b106202321d6c0790102035c48d42ed87660bb41738c9c83130eb41ef89d0824b04940c4436b886e0daa1e6c0d7001909161e6824483e708a414a82a9047e07ca1f1c1cb07b7035c08543d99b6e14246dc43d187f2004a1e7c0db1509008e6bf8d7b00462fd21e6c239097a01021e3c25701ae056a1e2c4851fb90f066be80b9186d076611581d8877f1b1c279850f1ace2f9471a402d895200b21d4ce451c760bb47054243825e049c6a641ad835a090a089c22d0225089e1138878805f09f4017856a872f0ea445780e31291093e1fc8396839b093c06b894b12a60734494424f91da234412788f4868f252c1a38952877b037407188b1076b0d1c45c43b3996632b416f8ca28763002419e80f381e6038c06b894e875f375c6f6830317510ea606e83a8875b0f7c0498960875737cc5d583031bb90ea606b88ea871b11cc1ea40e781ce23c21c2c907001a035c4b240e781ce203a082c21f02090a4616d819305fd065e1ad86de832317ac4af41499b8a145c7334105880e15741d8814880f3228c3fe80dd117e0e1403c88cd119223040c8810511960f0427285e108220bbc46183ef0976065c36c86f3153e1a1445d407981ba22fc1c288c90522230425283a911960e344628079068e151410d88bb127622f21d4c0dd117e34cc0c8438d871a0ee40c8438d81ba22fc1c288c107520edc1c643a9881e06421c6c8c9118206442118cdb1196137c46184bb067a394a1c2c74303210e0e79886ca87030b6c1b3c0d705ed0d6e2198a7686a70fdc68f42cb859625fc26089b6859712f425d897a815f32cc6f580af18a9017e02f8353097e0b2a1a9c5a513d10d4646184bd12110d362c08921097a259a1a5c63512c90d2646485ab120d0d0e04a809b12850d0600985f4867f11a4237853686770e1426185110a3239ba11ec00506a5047e08f823d02c9010649c88df01ae216a009c01300810036009800c8047004c011433380261fba196c01316c10ca600988da8643004c51a431d8026275a189c01310490bfe009883685ef004c49642db8026211a15ac01312250ace00989b0855f004c47242ad802626ea151c01313a50a66009896a8507004c48640eb802603aa13fc0130f1d099e00988b284bf004c4b1425d8026250212bc013126d092e0098970848b004c4c342438026270211dc01310b108e600989c68467004c447421d8026218a0ffc013113507ae009889683cf004c40641cb802622620d7c0131245064600988c6831f004c48a4181802624120adc01311b9055600988d48223004c488410b802625ca07fc01312e903ce47880e781ba22d2072c0e101ba038c45b40e192a221d406b88f281bf08ec37740db889e053c0a88b90818f0ca419640c381860552060c4bf1291012e10b8b08807712f425d899080571954009c0c10056004c02580f304bd00ae06380db01ca030407382a3103200ac41582950076106457b83c50bf103060c080c1018e0394085803b01b6097440b40c1818e039401585d28077004c060841911de133401d40c1818e037c06d80e5018200ac20c88ef007620ac14a82a304ea100c15480ff0426099c49a815b05160694672855f0c321c1409986630eb607da06fc0c701ca042c06d80c100561064477803b102e20ac11982751cf61c0c0e58ec70b2224d46e340c7818e039c06f82a301fd037e08880df005622e407083c51b8e15b414a802b083208a457b41118056204c3fd8291080603841e2895b10061bc474185c50532171a070c11101be064408880df005622e407083ad01ee097a088c7ff02161fec0888b67009606060f5825e822300ac409840307d6318c3ca40c78076031c01580e7099a0442063c03b043a039c0638013054609d478e821307fe167c07f8935031e097c031841305ea0604033418f83fe200c11c87fa818f0874063818f046603fc7808e7b0e0a17f40f380df115208542af83b5035d079e78080c703ce063c07f801303fe200c3fd87ff0d7a030c07a87030b223b1a0ffc0df03fd087601586071025081610f824e83d7004c07bc1ad04ae03da0f3c013101e)))) (q (q (ReplayFast.packedGroup 6 0x33e067810f031d033e02a82af04ce20c40ad81a501aa03b406786f70bfa196c378865f042e151419781cf0506113404681e701760432087c0ed00aa0abc06a80cf0796099a076c0d5052a0154157822f0462096c13682a90426079c13380c319b2071c0c740d580260ad2067c0cf00f2173c10981e700aa0abc0768c8d031e050414582670186332c20587050e12198c31381fb01aa043c16140ed819e01e446985a719b217aa067c5a7052a033c04684f50302052c0ad81db0321033e0f382951062033c7df84f90bbe08fc09282b0819f015402540c581ee0602052cdeb1ba218146f040578ac2047433380a480ab004c02a81f302a90156149822900aa3a9c03c404f897212ec0b4804f0301015611482b500aa0a4c02b861f02b5015e0468193056a12f40a28267051a0cb40dc80c51b0211641678eac80ab07cc0aa84ef00f224ec02a815b030208a415885df031e151407b8283040a079a02ac2671462063c00982b51a420c7c49d815b0526099c19681551462063c147813500260ad426083ef028a09b42cc85571a42156c37883d70c463a0c33784e90346069c1148a9900ae01540bb80ed06d1030e157809304cd01c607b829880bb01740388233001a079c13982f50026013c0e583130186189437982630d19030e033805317de24d410e407180ba0bfc0ff82db026a004c0e58599001a079c1358313065a08cc10c81e3146204ec148869d04121bc401c8623050208ec0618b3d043a08a4067819700e10a0649d80670502087210cc05d0026072c0f38313046616fc2ae8bed047624ec19980ab0aea0eec21c8cc083ff01741898013039600340f3829503e6076c10e81ff155e187c11d405d801a001402e80c906da12e410c405d8016103c74a805d04f70d3c2de413b801a023409d81e3084e0e6a09dc08d081e0e6c046800d0b7e336c1d38289008224ec432868704f622442ba87051d7a209c055860d02750a26046839b00da22744078e9f0de23a0c13dc39b011a1a1c00588910dda21220f1c82b03c60a2443b41e383c621340ff840f102600341fb82ab05de336c45085e9113e001413d883d097a08241b68039085e3b2a13dc40f009e0b045b9842e841304d40c9845683c7002c0ff41c782820e0a0e0c5610aba277202cc4af041212140be853a808b3cdc0064015802a339c003878b091e337c6708361010a33b42be8cee802b01146708015000e1e8c66f836306c2308c1dc8ced003601945c7812f019a33740ef80b9038e200200ac12f008a338400387a319be0d8467683631846005466e81df038e08ea00ac12f19ba02e461180150166319200ac36519da00542bf8cee808b01643668a71008a0e1c15e800d1f36319409781e280b33e6c04281c117ba016413d82b280b30214677849100b204bc676857f19b907063668a71008a112c0228a710672337c0428cef000e3e6c632812f024e070410782a3060601945c742b399d633bc6328053025e049c0e0820f1992062c0be82b284f714a46784279801a0374490413f827e09e40bb8173190109e65ea817517b104fe63d8c8f02fa2f5a02ec42707ee3bd41d182bd0bd2017409f4275883610e4119426d84de09b403c424d891e181470c4009876e0022125c2c70011091e174800884870b94004421185c20022051c2f1001101c60518070841b14a42bc41d984e20762104c021078907de1ca801282b30f4413c40c584da03120abc3ef02ad03f60dc815881db03b407e41f185d60022061c0c3011906560ca82bf1251074e020829d1325065e0e98505028a065a0e9c14503e20f3a025c32d03a609bc1f980d704ba03fc12b868500961bc20e9c2af04ce056c0a082b9031d06361bf837706ea324a0b1cc8906fe0de46d2413b8ac6102c04e8a6911060af208ac34d069503d619d84c307b2130c28685131b7d031e24880c705b901c66fa8deb0a2235fa017c02f00e2019a051c0a306de35f2051c5190a1e37ba038c3d100260b9c0518d310b660f940098d31014616cc01783d106162dcc173840f1a6604f407a8ce304f6167c048807300e20f9c05a800d065603cc1cb8009067a0454094812d0d9e02cc125411582c6091c004833d000e04ec097812716622634104820d04ea2e9c6f8824319320eac08a8e8f073904ee00482df04960bdc36380b3022a1b3c31681231d1a0efa051c0131a6200bc1e88ef505ce34cc07a8ce304f6167c1ea8169049a0d9405180e7872e0032051c167025204b400480df06162dcc07383af16f20484106800d0146082c0798211067a130a073cef5031a028409d81f7060e03346c5851501cd04ee09d82f6831b0cf41c64185860a14f2017c065005d04ee1ab80b4805f0c6407a800d03a6004c13d81851a6604f46718011001200bc0798397145a04ec18b833d025208340c641cd8a2e0c041c2402f801203d4006801307a209ec76083d51a66338c0798397067a00bc10980b90782315c28a854d04ee3152017c0090026338c07a800d1a6603cc1cb833d07a23bd41d3827b1d8217641ea853f031a08b405181cd005e12941de418d87a209ec7608ded078214542858deb031a37ba18cc01304f606142a883d483a7004c1e8827b030a34bc1ea418585ce004c25c84c709a6057c0ae836d07520fa41d980650702004c2ec813d19c609ec2cf827703a6) (q (ReplayFast.packedGroup 6 0x53c31686311d1a3c0c3048653007602a47cd80c70d9a3b8c1938139002e016c0cc8221019d00ee006803b1a9a190c07c81e501360dcc0558c9880770a8410f80e103a612ec01d829d137d02a6003814f001a378471d82a1038a03840e984bb072d017e0998101029e362a01bc46708d202a400fc12f09560d040188297003e008c234846508ce3a9c02f8013006d017e6f68e5f0b16394a00fc4ab068211ac011800709560234018812f08d21194233801f024e017c6f88e191b5e35b4099850b0c5a399474685cb1cd23c7c1ce802919723e6c71d405f803e00c42ed846b0046001c255808d025e1194233805f03be1354122823904e6059425d83bb04a606b202fc12f08d611a423284ab06be347c73a8328806f210c194401f88d6008c003812f08d211942338ded1c2a397c00e801f0c5a3c0c0938d69006e0dcc1dd403781f215fc05e8e36806305a42328023006204bc6f684691c2a11ac00384671cbe007400f862d1e063a340938d69006e1acc07c8643196a0dcc380403781aa38da018c46908ca12ac0a0803706a600c42f6824f01820032018c03109561194235812f0292008c01b846908ce0d4c35a805f04e205541208421000e050400280670236049c063820d026e142c0b640318956119401b846906a6017c139803080bf1194235812f095600dc23383d50bda30b4255846508ce008c01b83d50bda11a41a9812f08d6017c018810e80bf119423384ab004600dc1ea846906a6017c2f6846b000e050409784350866054c09d82a902aa0a54164816d09ce0b2c4c0416d9cca07146f7410f8bda001c5e28ba7038a043c0aa403788ce119401b4149829205a62328467095600de2f580370be5056e183815982a604320aac5ed1cea08020a0c14109560234097802308d611a4232800706a637441c2824b013a049c0328d7d1a9a2fec0a5c17305990526234846701510506255846708ca11a42358023025e001c09d8041038a38646d78133029e0a84229413b82b233d430f85ec82732fec60c857f183504de2358023000e04bc234846508ce04dc31d862f0266362a09bc12f004611a409acd7d1b16350c6cc821100521acc3218da71e3e322c0f28db107261f9a080c133020239e46e84133803a1da415b801f1b5e053c72f4125803a0b5467b40f980520b62029c4bb01c900962ec81d6804711ac234846508ce12ac01180f9070a009404683010f460c0c125805301ab07b436640bd810a000a029cd9f1a2a392c5dc812f024e01946f28d61181e0a8400f817308be18c2012c023095604ec0978025004612ac07c838500a602f404680650c1502f6234846501a9014e0938023095603e41c2846b08ce1194234802500a611440998065024a02f41588e2f1b2e343410f82a1029e074a05ec08d084202f2099c46908ca019c04e80b9016611a42328133060a2e2412a8b828267312c12a8ca4817b019409280bd1c0e30146c78d57091600a418a41259b9e35e46a58bf9023b122c01480ef82e6349406e8668817b02f46a08ccd0542053c0e281d3021e010205ec065011a02e405980bd190e30cc03781ed014d02f615080bd033e1944327862f1d1a1b0c7428d02817b02340b6817317c2136c0a781c5041a255c0e940539c56364c7058305025e049c5d98ddb1ab20194150848b005230ac6044025804612ac046800508d611a42328467025e049c09d806b001202f436680251ba6014c2bf83991c4500967cd838f01de375c6bc8ddf1a9633cc64b8421029e009419382d71bb103be059857f195102f66ed80bd016638847cd8ca6804711a423288430045039e28b850901dd008e01180e6821b09e44c84023837e11a4233810d03da008a087ccf50c3d008e12f83cd004504360df810d030204340df8465086610dc4ae857114fe043c485855d120504360df810d079a2582086c1bf021a0f3412f410d88ca10cc21b895d0ae225740df800d14fe0434087c14900160832086c55d01ae25a2018c40f095610d4219812f024e019402882b1006200cc2f083370a060b240c340f988d2119442140e7837e039a077cd910f463682076c25101ba038c45840d580122ec2060c397097e01e407180d70181033e0698c9881832474060894e818b11742318e1481870704244409d875e06141764083869201e425f835080ff0d8c0f582dc80fb173412c40579ca638dc7ad8cb480ab23d406b895280a732840598dd2809f23bc011c02314620154157805302b6079c10a802305760ad413481a5019e0554143808d04ce030c03f807904e6151402b8133027204dc0278efb0de21bdc37c865f0cb617fc0fa80f9039e05bc0bd8559010601f428e84a301dd015e02a82af00a6056c0f38023011a033c0aa82bb056a151402b8283065a09a40d28599050e19e437e8b25018901fe196802305760ad4029815b04d2015415781a50b32033c0aa8287026a19e437e814a80a73dcc011c055055e008c10d81e68047099c02a80d5013a015415780cf02aa063c20580ed034a056c5f387090c4e1c14331814103f605e4029817302fa08ac03f8d83190a361c11a852907321414011409d80aa0abc0c7840b01da06940ad8be70e12189c0a080cf02aa0a0c2ba809d050a2fbc0b9822b1b0d03b60c7840b00aa0abc0678155050e05045f387050cc607e406ac0c303cd) (ReplayFast.packedGroup 6 0x1be434a830f061a1e8c3c58bb680732e245c687a31715005e03380170e960b7419a4017872e345c0c580e507de057c00d80ed02ba05840248145007212e4002801102620d3c0a18213066a0cdc11682dd010a0bcc0f28ecf08f606ec03d84b104fa018c09f8017012a12cc2d786f90df61a54300830f1d8a1e2c1da406387de018c3b4830f0d421a5431086f91d8a0d12031c62d0c623a343298117033a35146a4857d1a8d012e6828111019e031c7f0808d028a00bc26c847100c6021c03280a3053e01cc025848f0f162eb4681811b19a63622025c0070282012c0d086510c5e0e2c3b48bae8097050408c850f0095028e0068a8901e5021e08880cf018e3f84046802f09b211b409e805d000a019c19a8cd102c2057403985ed0b9a0044258837080e700bc043406382220234017807300c60cd4006810f010f02040058ade80c7003408880cf0146018c03980c7011a00bc3328057021e02041398adf06620f7408789350ae609841d280c3037a06fc06b81710aba2582039c111019e031c7f0808d005e1364238813d028a028c25c836d00ba00140038cb31c6a384c6d4802701a6003405980ad1bd631540918d6700221da4039862d07ce3a3419580871cad034e6d48e13000e305409980d3024637ac3b480b3054218c431580ea811b044406780a3018e3f8426f84dd011a11c409d852101f105066cc86051b1504ee0318065001a03cc0878a89000e2efc6d4814d032a0f3403c41399cb2093471d41379c7a396c3028e1a826b35743028d528267384c71a8da91ace3a9460a41279892123c622411180ae044208dc50d0a32364208cce170a1e362a088c0cf004a0b72087c3b1072d042e6268605188d028e295805700e101fe051807e819f02f406741018aba078a051c10b01460402085c10b048607c4702410b9c26084471a410180fe091c1118e0080ff01fc7088e03091e387203fc07f1c661814728407f8f461e2c720401380fe004a07fc1eb002503e678b801281ef0af4009400b8016004a036c06d002502de05b801281e329fc00940e18746004a06cc71d002503567e8801281a31a1c00940cf9dea004a063c41f002502fe2078012817b0fd400940bb8bc6004a04dc5dd0025025e2f48012811b179c00940818bc2004a035c42900250176210801280af2d6401784c4809f084c05983c11e82322a026c013000a3cdc0228ecd0086019468787548097181471c404380260fdc765806510e100c600680430062011e00280458026103c1cf842e8087004c00683f70086103c76582f500ca0cdc6878f4c8087003400983f700d63b2a01dc05d101621bc06c882280630114009402b993e32ac3028cb2804b0ee4009c02511de13bc0094025809e0204012809b00860132012c8ef0456012c009c025008e00ec00985eb11de09240154025808e00c401d80130a02076c26f8024808f0204027836700760234023819300ae00ec046808100622a240048db301ee0eea02bc04f0102004c1ed803b011a011c02780810412035c02b408191de017407b800c806300c401d849300e3007c2564031825e00c402588ee806300ec046801300e2007c09784ad00b610f4246849106b600c404b8081066602ac1dd8275197a142c65f40978076004c04b40318076004c0188081012f17ac15888ee810300ec0f78a8d068100c605583bb006101c6038803b003e04bc02f40718076004c04085eb06820a6c00f812f17a6016c5468070810323bc01d8225005500c60788031063901c610581b3014d013600983e2809700ec0098e711d4d010e02783f301ae0f1c635825c807723bc518804f0076035c00680f70076013c06b805d11dd00ee01d804301fe097412f855f01ee15d414c8439066602ac1dd8cc080870bf401d8111009e0fcc13788ef01021bc437b86fb1d06197c30b85fd0c02010c006804b01ae03fc12e855f0516086c2e184e5036a01340688039007e00f408c836703aa13ac27481ab035201c400481b080e300ec02780d704ba086c13f81110a8601c421880bf012e10ea026c21b04e601ec05d80ad0b2616540fc853f0942068c012853503ba0784152804c808700ec04086fb0c021be434a86f70bfa1bc4741804f05fa04441f9800d008e035c02184c101fe09747628be70436157c05d83c30b2a0c3c3c5830c81030bf40888d21008e04440278e9f07e623bc0068203078d01c60048312807723bc49d8013017a013c06a807100760f34085403b801a020406b803a80e3013c063807101fe035c0f1407181aa013c063801311de07cc0bf8321019e042c5608070819f013c06788ee81ab23bc12b804f079a095c067c0f701ae0172063ca3111dd02f627788ee81530cfc168409b843e086c156406b87ee0bd4207823d0741017e02d81d10959016e00f8eb080af06bc021825e8077097c0d78545046d00de00f8bd2806306340b140258a6203d404640238046009472187a31ca900963c586051c6d008e7128e07091e385200fc023003e29fa011c46b003e04bc23384ab11de39dc015401f825e008c235846908ca119c255843308a20014018801f0bc200dc1d38421000e0d4c093800d00d600ec02f80250c5a35f474680b3026a3e6c645403b9bda38546b48133017202cc3168c57196a015c7818f4106e603e2012c353001a049c003802500be))) (q (ReplayFast.packedGroup 6 0x12402581230252006c22e8083011e38141808124811f1e2c6a884830117008407740839c02357400e814a80f72a0403f4077800a00b404880430e6a01fc06380bd001a005c298832b0baa0234042404b981a302c3c58bfe80772ed45db878b175900b601680cf00760d8c1b08355009e0b4c1328f4d01f20034682820701520bec04b80bb00ce028c041808f009603b201dc2d30a0a010c006803b012600d40208049024600b403b87a3091e355408e8c0280ef0b4c021803b012600d40788527004600340208049025200b400d814f024604cc16980430076024c0068041009204a4003812301e2025c01a8605090204d403b802b005a03b404a8d25180101de57f809301e2149c0118005006a033c05e804f0a0a3d040468009065600640a58c00808302cc03d802a80770b4c19a802d815a03c404b8005019e013c39a806503ee02f406a803b00820184006839700ee00441a783e706560be4298812f025a00b404e80b30096152c04581de815b03c400280cf009e1cd405e835507ce0104052c077013e0cac29840a380ee027c16882070a6210cc1958067006604ac00880831d9e044a01dc0ed0075026e01c80b6806f3f0401b407382ce01ca049c52901e101ce1e78072806f038401b80b6812338fc724878b1c1d021601580ad001101ee7a0808480c70d0c4ec809312d900ae015807b00c63272042c0b9001101ee3c587a31959018e03d802a80bf02fc19840098012018a024c05f014900d601a804880ab021402a80ec810b040443740418b7a0324020408381d20142005c43508660204005850280ab157402a407d860a054408640759a161e8c68a4073813a043201ac0350f461e2c6ce405b80e6016c182815880e72e743d18b9e80bf01d43d1878b1bc501360268d0f00e6017a007c09b001d01d66ea848f1b9d01ce00b853080bf1b34687853480b7367c3d18d8e80b30c9c6874053805e14ba004c009091e1e2c6224009989e1e8c62440038006002409b878b091e3832004c0cf00060d8c004802506c202b405c8053091e393c6588de9024604a40538d651a32369403481c900320f4c31686331d1a18442438089182603340328bba80a70d846f98e691976048c0948d6f000e029c6d881c900320f4c034862d0c663a3430884870112306c0668065178d0026629848f18b1000e7238b6b16d2002473580031cb61e8c7148d0503d2013e06380f08007391c0048e6b1cb61e8c71483611ce6000c6de851706c6316c6de8003017237dc09181291ae234d40a7801907a60b3431881730ca630740d0806501c6059c03c4049828236a2020c34f01ed00e62468070803f0e5c02980f2800300e419a80130002007c13b40138636004a000c039018e0cdc0338033002e01440068335018e0cdc0338033002202140008041020e04240248391036e060a024c33505ba06ec0584041818e149403e85d7072202ac27785ec8003019c19a814501ea031c19b80330022021403780410a4a0c442eb85ed053e13bc76180250036030c0018049034219443178db519ee00047148d5b16ee38c2020c1290242041c1078041004a087c07980810186000c5fe8dfd00b2353a01cc06100e6016c01c804f00a200fe01f800c809f027c02d806100e600e4063833107ba3a0400b8065025a004401e807500e210fc00f805d004a0dc40558eaf028e07642f6403f802e03d4027820705a203fc1b08437086600fc07980810ae2000c06187810452010421280fd0172036c1d6404f802e013a01cc05d000a00e439a80b48073017400283e10071016e1ac836300e60184063805d002e001439a80650022024405a800d007a013e011803f822a035c041403d80d20034038805b025a124c097801f074a017c0a180a3007a062401f80071932013c65a8c9f018a049201fc0e7195e1e8c652403d837e0274153804f178602cc03c803f007a31fc6558cb702ea284a051c3850082087c04e4099869e02d203ec34f023e2f6a039c01700ca00340b380df025a04a407a8ea701e5005e00284b9019e0174063801700ee0db404682fb002201d404c82fb09720db4195852f00ce00bc039815d02c201f42f64099802e01dc68280cf00ae3d6c002805d018e12e41b6808d05f612d41ee833500ca02440b5408d87ce0e247ca408798aa02e46f54077819e009425c836d0176026c04b8017019e031c02e80051a0a3d0404380a700ee0f7c1f3846d096a138411380aa810f0034076800d011e012e07280870096035c4a981051265021e06e80e3114e041445c404b91ea041446c4017802e0032024cd951b621e2c6de4017819e009400b40359b1636342478d88802f0014067805d0096025c295809b0176149c25c836d0a0a031c00b8035007309ec05a4035819e031c25c804b0a0a025c295809b0176149c682801700ca0e5c07680e5006a012401c80ad170a2e1c3d18b828093021c056804900c7042c62a40498606049a01ac36d000a17541b282f3006a00440a1804900c6021e0158303193a01ee2478ca280c70fbc2cc80b3012a026425985af0df21bec34a806302720c2403d8de11c6a38e46cc8129024604d4003817508c101ee302837d06f62cec1e440638b320c0c031848f06fa0dec583815680c7373c7028e091b1204a40918d031aa205345bb404987de00e404a84b30b5e) (q (ReplayFast.packedGroup 5 0xf405c801f021e01bc62b400d8016033c0038009007202fc216800100d5002e003809b0013033c0018008800f000c00380cf001300940044007800603c4295809701a200b4007800b064a04bc0968007001a008c0b382e300b601e4150819a8017002c078400f81a200b4078852b0a52141471b8e39001e001c0018e011b320074166817700ca302a007c0f10a5603440168e370006380404b8325176a04b4003816702b5001e09680f1012e14ac00180cf002a001c03a8d0900ca003c1928167021a01f41808b92801f01d40a882e30f462e4a005c0651a11000e005801b001e033c0148363001a009c07f82d106d6004c001400b8032033c0148363004e341407f82d101e203d4219800b05ba005a00dc019001e033c0148363004e02fc07880ff0026017416880c306aa0e7c00283e7002e002c03684ef1a4600fa00cc00f0052081c067836106c6003401380bf0a0a03c407f8d0500260174168802d06aa00141b58003073e0f9c052801b0032048c0154019804200646ce857d1b45006600c80331c8630340a58d5e806711fc2be8d6301163042010cbd1189e30d4618802108fe03ba015c0cf004e03c4014836301fe0d841aa809700ba001405f839f07ce028c0538069014a019c01982070036004c006800f05a20dac0018451005a0034028814509c600ac07180548057006408186330c2202240e481c31bcd003e013800f019e0094014802701e2004c04080168053011c0674027804e03c429480cf013e009436680b6804f00dc04f4023864a01ca00bc04f000a00241aa802306da07f401880f31512005c72a4023801200c40028045003f03cc060802f003d005e0188005008a043a004c07b000a01fc06380bd006a010c00b8023008201240918129004e3d04053800907be03241ae802b000e053c01d80191c02384c6a9851500520c8c1668e1702e60cac600402b80f6009c02080490086005c0118077006200d428b804b0155009e020804900f6010c00b802300ee00d401580270a2e00c4031804b845203ca013c07f006201ec042802b0082012409481230086005c0118035000a031c003814f00762bfc7008e131aa61754013848116ee385c1958629180101060208030807701fc03d80350086005c01180c7000a01dc01d8065039a012c302803101f6053c09980d3024600ac7a080868097012c71a8515011a001c2b780830542048c024408d825204840248475026900ee011803500fe023401d8307070a145428b8e34811b0b14033845b006202f430287a301420e1409284b7000e0cac09485d5011a02ba03bc04300f6005c011800d005a141401a804100ee) (ReplayFast.packedGroup 2 0x67800301e201740028007002203241a78059013203dc06886cd009a014c000400781e20014067805d000602fc065806105f6016419b4003800e0024038800b00ae003406c802f007200c400180bf066a017c03083dd025e04b403280110046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24230 : (runProg 6 (evenMask 217) (s24230,get4 s24230 0) p24230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h64 h68 h72 h78 h79 h80 h84 h88 h103 h104 h106 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u72 (R u68 Z173 68) 72) 84)
  have u66 := (R u84 (R u72 (R u68 Z179 68) 72) 84)
  have u76 := (R u84 (R u72 (R u68 Z184 68) 72) 84)
  have u100 := (R u84 (R u72 (R u68 Z186 68) 72) 84)
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24230 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4908 u76 76) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1392,Z6060,Z1392,Z1392⟩,⟨(R u45 Z2383 45),(R Z7129 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3337,(R Z7733 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z471,(R (R Z5019 u76 76) u100 100),Z471,Z471⟩,⟨(R u29 Z1555 29),(R Z6372 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2578 49),Z7328,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3617⟩,⟨⟨(R Z905 u20 20),(R (R Z5156 u78 78) u100 100),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1936,(R Z6540 u104 104),Z1936,Z1936⟩,⟨(R u103 Z2833 103),Z7520,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3881⟩,⟨⟨Z1170,Z5429,Z1170,Z1170⟩,⟨Z2210,(R Z6712 u64 64),Z2210,Z2210⟩,⟨(R u60 Z3060 60),(R Z7638 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩,(R Z4212 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4928 u76 76) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u60 Z1432 60),Z6096,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2473,Z7202,Z2473,Z2473⟩,⟨Z3458,Z7751,Z3458,Z3458⟩⟩,⟨⟨Z536,(R Z5056 u76 76),Z536,Z536⟩,⟨(R u16 Z1623 16),(R Z6420 u104 104),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2628,Z7355,Z2628,Z2628⟩,Z3679⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R Z5213 u79 79),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R Z1974 u104 104),Z6574,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2865 u64 64),(R Z7542 u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R Z4070 u76 76)⟩,⟨⟨(R (R Z1227 u8 8) u20 20),Z5477,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2239,(R (R Z6974 u88 88) u104 104),Z2239,Z2239⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7656 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4314⟩⟩,⟨⟨⟨Z266,(R Z4968 u76 76),Z266,Z266⟩,⟨(R u93 Z1487 93),(R Z6186 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2513 113),Z7243,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,Z7776,Z3505,Z3505⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5092 u78 78) u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6458 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2754,Z7381,Z2754,Z2754⟩,Z3773⟩,⟨⟨(R u93 Z1082 93),(R Z5253 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2047,(R Z6610 u104 104),Z2047,Z2047⟩,⟨(R u60 Z2950 60),(R Z7568 u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩,(R (R Z4123 u78 78) u79 79)⟩,⟨⟨Z1316,Z5620,Z1316,Z1316⟩,⟨(R u45 Z2299 45),(R Z7011 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3232 u64 64),(R Z7679 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4388⟩⟩,⟨⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4992 u76 76) u100 100),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 Z1503 29),Z6272,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2531 49),(R Z7291 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3574,(R Z7810 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z5128 u78 78) u100 100),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1820,(R (R Z6492 u64 64) u88 88),Z1820,Z1820⟩,⟨Z2785,(R Z7503 u88 88),Z2785,Z2785⟩,Z3854⟩,⟨⟨Z1141,(R Z5279 u79 79),Z1141,Z1141⟩,⟨(R u106 Z2176 106),Z6658,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z3009 60),Z7600,(R u60 Z3009 60),(R u60 Z3009 60)⟩,(R Z4166 u78 78)⟩,⟨⟨Z1358,(R Z5774 u100 100),Z1358,Z1358⟩,⟨(R u109 Z2324 109),Z7085,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3300,(R Z7697 u104 104),Z3300,Z3300⟩,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4912 u76 76) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1407,Z6068,Z1407,Z1407⟩,⟨(R u45 Z2395 45),Z7134,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3382,Z7737,Z3382,Z3382⟩⟩,⟨⟨(R Z484 u42 42),(R Z5025 u76 76),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u29 Z1565 29),Z6382,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2590 49),(R Z7334 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3633⟩,⟨⟨(R u84 Z922 84),(R Z5163 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1945,Z6546,Z1945,Z1945⟩,⟨Z2843,Z7525,Z2843,Z2843⟩,Z3885⟩,⟨⟨(R Z1196 u88 88),Z5439,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2219,Z6922,Z2219,Z2219⟩,⟨(R u60 Z3067 60),(R Z7643 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩,(R Z4219 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4935 u76 76) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1444 84),(R Z6138 u104 104),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7207 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3469,Z7757,Z3469,Z3469⟩⟩,⟨⟨(R (R Z562 u67 67) u76 76),(R (R Z5061 u78 78) u79 79),(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6428,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u84 Z2661 84),Z7360,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3694⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),(R Z5224 u79 79),(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u103 Z2016 103),Z6582,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2871,Z7546,Z2871,Z2871⟩,(R Z4080 u76 76)⟩,⟨⟨(R u29 Z1266 29),Z5502,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2247,Z6987,Z2247,Z2247⟩,⟨(R Z3179 u64 64),(R (R Z7661 u88 88) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩,Z4328⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z4975 u76 76),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1491 93),Z6212,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2517 113),Z7251,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3531,(R Z7786 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5098 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1733 u42 42),(R Z6466 u88 88),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2770,(R Z7489 u88 88),Z2770,Z2770⟩,Z3799⟩,⟨⟨Z1101,(R Z5259 u79 79),Z1101,Z1101⟩,⟨Z2083,(R Z6620 u104 104),Z2083,Z2083⟩,⟨Z2979,(R Z7576 u88 88),Z2979,Z2979⟩,(R Z4134 u78 78)⟩,⟨⟨Z1327,Z5648,Z1327,Z1327⟩,⟨(R u45 Z2312 45),Z7017,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,(R Z7685 u88 88),Z3237,Z3237⟩,Z4418⟩⟩,⟨⟨⟨Z406,(R Z5001 u76 76),Z406,Z406⟩,⟨(R u29 Z1507 29),Z6288,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2551 113),Z7310,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3581,(R Z7815 u104 104),Z3581,Z3581⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z5138 u78 78) u100 100),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1826,(R Z6504 u104 104),Z1826,Z1826⟩,⟨Z2802,(R Z7507 u88 88),Z2802,Z2802⟩,Z3861⟩,⟨⟨(R Z1145 u88 88),(R Z5284 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 Z2182 106),Z6666,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3042,(R Z7607 u104 104),Z3042,Z3042⟩,(R Z4172 u78 78)⟩,⟨⟨Z1363,Z5813,Z1363,Z1363⟩,⟨(R u45 Z2331 45),Z7089,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3310,Z7703,Z3310,Z3310⟩,(R Z4583 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z4919 u76 76) u78 78),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1411,Z6076,Z1411,Z1411⟩,⟨(R u109 Z2411 109),Z7142,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3417,(R Z7741 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z513,(R Z5043 u76 76),Z513,Z513⟩,⟨(R u29 Z1569 29),Z6392,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2604 113),(R Z7340 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3644⟩,⟨⟨Z953,(R Z5183 u78 78),Z953,Z953⟩,⟨Z1950,Z6554,Z1950,Z1950⟩,⟨Z2850,Z7532,Z2850,Z2850⟩,(R (R Z4051 u76 76) u78 78)⟩,⟨⟨Z1203,Z5455,Z1203,Z1203⟩,⟨Z2224,Z6948,Z2224,Z2224⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7648 u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩,(R Z4234 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4956 u76 76) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1469 29),Z6146,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2505 49),Z7218,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3491,Z7764,Z3491,Z3491⟩⟩,⟨⟨Z569,(R (R Z5067 u78 78) u79 79),Z569,Z569⟩,⟨(R (R Z1657 u80 80) u88 88),Z6440,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2705,Z7368,Z2705,Z2705⟩,Z3722⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z5234 u79 79),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6596,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7553,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,(R Z4102 u76 76)⟩,⟨⟨(R u93 Z1286 93),Z5527,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 Z2252 60),Z6994,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3183,(R (R Z7665 u88 88) u104 104),Z3183,Z3183⟩,Z4336⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),(R Z4980 u76 76),(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,⟨(R u93 Z1495 93),Z6238,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2522,Z7262,Z2522,Z2522⟩,⟨Z3546,(R Z7797 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z696,(R Z5104 u78 78),Z696,Z696⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z6474 u88 88),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2776,(R Z7493 u104 104),Z2776,Z2776⟩,Z3821⟩,⟨⟨Z1111,(R Z5266 u79 79),Z1111,Z1111⟩,⟨(R u109 Z2121 109),Z6632,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u106 Z2991 106),Z7588,(R u106 Z2991 106),(R u106 Z2991 106)⟩,(R Z4146 u78 78)⟩,⟨⟨Z1335,Z5674,Z1335,Z1335⟩,⟨(R u109 Z2316 109),Z7044,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3259,(R Z7689 u104 104),Z3259,Z3259⟩,Z4454⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z5007 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1527 93),(R Z6354 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2555 113),Z7314,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3591,Z7835,Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5144 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1835,Z6520,Z1835,Z1835⟩,⟨(R Z2812 u39 39),(R (R Z7511 u64 64) u88 88),(R Z2812 u39 39),(R Z2812 u39 39)⟩,Z3873⟩,⟨⟨Z1152,(R Z5303 u79 79),Z1152,Z1152⟩,⟨(R u106 Z2187 106),Z6676,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3046 u124 124),Z7621,(R Z3046 u124 124),(R Z3046 u124 124)⟩,(R Z4187 u78 78)⟩,⟨⟨Z1375,Z5871,Z1375,Z1375⟩,⟨(R u45 Z2338 45),Z7097,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3314,(R Z7709 u104 104),Z3314,Z3314⟩,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4924 u76 76) u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u60 Z1420 60),Z6084,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2435,(R Z7149 u104 104),Z2435,Z2435⟩,⟨Z3437,(R Z7745 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z521,(R Z5049 u76 76),Z521,Z521⟩,⟨(R u93 Z1590 93),Z6410,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2614 113),(R Z7345 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3651⟩,⟨⟨(R Z959 u20 20),(R Z5208 u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1968,(R Z6566 u64 64),Z1968,Z1968⟩,⟨Z2859,Z7537,Z2859,Z2859⟩,(R (R Z4056 u76 76) u79 79)⟩,⟨⟨(R (R Z1222 u8 8) u20 20),(R Z5468 u100 100),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2235,Z6952,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7652 u88 88) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,(R Z4246 u79 79)⟩⟩,⟨⟨⟨Z247,(R Z4962 u76 76),Z247,Z247⟩,⟨(R u29 Z1483 29),Z6160,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2509 113),(R Z7233 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3498,(R Z7772 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z5072 u78 78) u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6451 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2734,(R Z7374 u104 104),Z2734,Z2734⟩,Z3756⟩,⟨⟨(R u29 Z1057 29),(R Z5243 u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6604 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u113 Z2921 113),Z7558,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4114 u76 76)⟩,⟨⟨Z1307,Z5587,Z1307,Z1307⟩,⟨(R u106 Z2269 106),Z7004,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3207,(R Z7674 u88 88),Z3207,Z3207⟩,Z4366⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),(R Z4986 u76 76),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1499 93),Z6256,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2526 49),(R Z7270 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3564,(R Z7805 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u16 Z780 16),(R Z5116 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1791 u39 39),(R Z6485 u88 88),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2781,Z7498,Z2781,Z2781⟩,Z3827⟩,⟨⟨Z1120,(R (R Z5272 u79 79) u100 100),Z1120,Z1120⟩,⟨(R u106 Z2166 106),Z6648,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 Z3003 60),Z7594,(R u60 Z3003 60),(R u60 Z3003 60)⟩,(R (R Z4151 u78 78) u100 100)⟩,⟨⟨Z1354,Z5694,Z1354,Z1354⟩,⟨(R u109 Z2320 109),Z7064,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3293,Z7693,Z3293,Z3293⟩,Z4498⟩⟩,⟨⟨⟨Z455,(R (R Z5012 u76 76) u100 100),Z455,Z455⟩,⟨(R u93 Z1533 93),Z6364,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2574,Z7318,Z2574,Z2574⟩,⟨Z3596,(R Z7848 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5151 u78 78) u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6532 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2822,Z7515,Z2822,Z2822⟩,Z3877⟩,⟨⟨Z1160,(R Z5421 u100 100),Z1160,Z1160⟩,⟨Z2199,Z6696,Z2199,Z2199⟩,⟨(R Z3050 u124 124),(R Z7633 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩,(R Z4202 u79 79)⟩,⟨⟨Z1383,Z6046,Z1383,Z1383⟩,⟨(R u109 Z2358 109),Z7118,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3325,Z7724,Z3325,Z3325⟩,Z4730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4909 u76 76) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1395,Z6062,Z1395,Z1395⟩,⟨(R u45 Z2385 45),Z7131,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3339,Z7734,Z3339,Z3339⟩⟩,⟨⟨Z473,(R (R Z5020 u76 76) u100 100),Z473,Z473⟩,⟨(R u29 Z1556 29),Z6376,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2579 49),Z7330,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3619⟩,⟨⟨(R Z906 u20 20),(R Z5159 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1937,Z6542,Z1937,Z1937⟩,⟨Z2835,Z7522,Z2835,Z2835⟩,Z3882⟩,⟨⟨Z1172,Z5432,Z1172,Z1172⟩,⟨Z2212,Z6907,Z2212,Z2212⟩,⟨(R u60 Z3061 60),(R Z7639 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩,(R (R Z4213 u79 79) u100 100)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4931 u76 76) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1434 u20 20),Z6128,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R Z2482 u104 104),(R Z7203 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3460,Z7752,Z3460,Z3460⟩⟩,⟨⟨Z554,(R (R Z5058 u78 78) u79 79),Z554,Z554⟩,⟨(R Z1628 u64 64),Z6422,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u60 Z2639 60),Z7356,(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3689⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),(R Z5217 u79 79),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨Z1975,Z6576,Z1975,Z1975⟩,⟨(R Z2866 u64 64),(R Z7543 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R Z4074 u76 76)⟩,⟨⟨Z1254,Z5480,Z1254,Z1254⟩,⟨Z2240,(R Z6979 u88 88),Z2240,Z2240⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7657 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4316⟩⟩,⟨⟨⟨Z267,(R (R Z4969 u76 76) u100 100),Z267,Z267⟩,⟨(R u93 Z1488 93),Z6196,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2514 113),Z7245,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,Z7782,Z3506,Z3506⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5093 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6460 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2757,Z7390,Z2757,Z2757⟩,Z3793⟩,⟨⟨(R u93 Z1083 93),(R Z5254 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6612 u104 104),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u60 Z2957 60),(R (R Z7570 u88 88) u104 104),(R u60 Z2957 60),(R u60 Z2957 60)⟩,(R (R Z4124 u78 78) u79 79)⟩,⟨⟨Z1321,Z5621,Z1321,Z1321⟩,⟨(R u45 Z2303 45),(R Z7012 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3233 u64 64),(R Z7680 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4402⟩⟩,⟨⟨⟨(R u103 (R u72 Z336 72) 103),(R Z4997 u76 76),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1504 29),Z6276,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2532 49),Z7307,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3575,(R (R Z7811 u64 64) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u16 Z789 16),(R Z5132 u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1821,Z6494,Z1821,Z1821⟩,⟨Z2786,(R (R Z7504 u88 88) u104 104),Z2786,Z2786⟩,Z3858⟩,⟨⟨(R Z1142 u88 88),(R Z5280 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u106 Z2177 106),Z6660,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3018,Z7602,Z3018,Z3018⟩,(R Z4167 u78 78)⟩,⟨⟨Z1359,Z5806,Z1359,Z1359⟩,⟨(R u109 Z2325 109),Z7086,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3304,Z7699,Z3304,Z3304⟩,(R Z4554 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4915 u76 76) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1408,(R Z6070 u104 104),Z1408,Z1408⟩,⟨(R u45 Z2398 45),(R Z7137 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3385,Z7738,Z3385,Z3385⟩⟩,⟨⟨(R u106 Z495 106),(R Z5027 u76 76),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1566 29),Z6384,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2591 49),(R (R Z7335 u88 88) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3639⟩,⟨⟨Z927,(R Z5164 u78 78),Z927,Z927⟩,⟨Z1947,Z6548,Z1947,Z1947⟩,⟨Z2844,Z7526,Z2844,Z2844⟩,Z3886⟩,⟨⟨(R Z1197 u88 88),Z5441,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2220,Z6923,Z2220,Z2220⟩,⟨(R u60 Z3068 60),(R (R Z7644 u88 88) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩,(R Z4220 u79 79)⟩⟩,⟨⟨⟨Z194,(R (R Z4936 u76 76) u79 79),Z194,Z194⟩,⟨(R u84 Z1450 84),(R Z6140 u104 104),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7208,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3471,Z7760,Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z563 u67 67) u76 76) u79 79),(R (R Z5062 u78 78) u79 79),(R (R (R Z563 u67 67) u76 76) u79 79),(R (R (R Z563 u67 67) u76 76) u79 79)⟩,⟨(R Z1654 u88 88),Z6430,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u84 Z2667 84),(R Z7362 u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3696⟩,⟨⟨(R u84 Z1030 84),(R (R Z5225 u79 79) u100 100),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u103 Z2019 103),Z6584,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2877,Z7547,Z2877,Z2877⟩,(R (R Z4082 u76 76) u100 100)⟩,⟨⟨(R u29 Z1267 29),Z5505,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u60 Z2248 60),Z6990,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3180 u64 64),(R (R Z7662 u88 88) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R Z4330 u100 100)⟩⟩,⟨⟨⟨(R u72 Z277 72),(R Z4977 u76 76),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1492 93),Z6222,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2518 113),Z7252,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3536,Z7788,Z3536,Z3536⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5100 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1735,(R Z6468 u88 88),Z1735,Z1735⟩,⟨Z2773,Z7490,Z2773,Z2773⟩,Z3800⟩,⟨⟨Z1106,(R Z5262 u79 79),Z1106,Z1106⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6624 u104 104),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u106 Z2982 106),Z7578,(R u106 Z2982 106),(R u106 Z2982 106)⟩,(R Z4136 u78 78)⟩,⟨⟨Z1328,Z5657,Z1328,Z1328⟩,⟨(R u109 Z2313 109),Z7029,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3242,(R (R Z7686 u64 64) u88 88),Z3242,Z3242⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z5002 u76 76) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1508 29),(R Z6292 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2552 113),Z7311,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3582,Z7821,Z3582,Z3582⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z5139 u78 78),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1829,Z6508,Z1829,Z1829⟩,⟨Z2805,(R Z7508 u88 88),Z2805,Z2805⟩,Z3864⟩,⟨⟨(R Z1147 u88 88),(R Z5298 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2183 106),Z6668,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3043,(R Z7608 u104 104),Z3043,Z3043⟩,(R Z4174 u78 78)⟩,⟨⟨Z1368,Z5816,Z1368,Z1368⟩,⟨(R u45 Z2332 45),Z7091,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3311 u124 124),(R Z7706 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩,(R Z4586 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4920 u76 76) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1413,Z6078,Z1413,Z1413⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7143,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3424,(R Z7742 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z518,(R Z5045 u76 76),Z518,Z518⟩,⟨(R u93 Z1580 93),Z6396,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2605 113),(R Z7341 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3645⟩,⟨⟨Z954,(R Z5185 u78 78),Z954,Z954⟩,⟨Z1956,Z6556,Z1956,Z1956⟩,⟨Z2852,Z7533,Z2852,Z2852⟩,(R (R Z4052 u76 76) u78 78)⟩,⟨⟨Z1205,Z5460,Z1205,Z1205⟩,⟨Z2225,Z6949,Z2225,Z2225⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7649 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩,(R Z4235 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4957 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1473 29),Z6148,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2506 113),(R Z7228 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3493,(R Z7769 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z5068 u78 78) u79 79),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6444,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2708 113),(R Z7371 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3735⟩,⟨⟨Z1042,(R Z5236 u79 79),Z1042,Z1042⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6598 u64 64),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R Z2890 u88 88) u104 104),Z7554,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,(R Z4103 u76 76)⟩,⟨⟨(R u93 Z1292 93),(R Z5532 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 Z2259 60),Z6998,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3195,(R Z7667 u88 88),Z3195,Z3195⟩,Z4350⟩⟩,⟨⟨⟨Z300,(R (R Z4981 u76 76) u100 100),Z300,Z300⟩,⟨(R u93 Z1496 93),(R Z6246 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2523 49),Z7263,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3547,(R Z7798 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z5105 u78 78) u100 100),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1765,(R Z6480 u88 88),Z1765,Z1765⟩,⟨Z2778,Z7494,Z2778,Z2778⟩,Z3823⟩,⟨⟨Z1114,(R Z5267 u79 79),Z1114,Z1114⟩,⟨(R u109 Z2122 109),Z6636,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2994 u124 124),(R Z7589 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R Z4147 u78 78)⟩,⟨⟨Z1336,Z5675,Z1336,Z1336⟩,⟨(R u109 Z2317 109),Z7054,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3260,Z7690,Z3260,Z3260⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z5008 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1528 93),(R Z6356 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2556 113),Z7315,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3593,Z7840,Z3593,Z3593⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5146 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1871,Z6524,Z1871,Z1871⟩,⟨(R u103 Z2816 103),Z7512,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3874⟩,⟨⟨Z1154,(R Z5305 u79 79),Z1154,Z1154⟩,⟨Z2189,Z6682,Z2189,Z2189⟩,⟨(R Z3047 u124 124),Z7625,(R Z3047 u124 124),(R Z3047 u124 124)⟩,(R Z4194 u79 79)⟩,⟨⟨Z1380,Z6030,Z1380,Z1380⟩,⟨(R u45 Z2339 45),(R Z7099 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3315 u124 124),(R Z7710 u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩,Z4706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4925 u76 76) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u60 Z1423 60),Z6086,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u16 Z2453 16),(R Z7150 u104 104),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3451,(R Z7746 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z522,(R Z5050 u76 76),Z522,Z522⟩,⟨(R u93 Z1592 93),Z6412,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2615 113),Z7351,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3672⟩,⟨⟨(R Z960 u20 20),(R Z5209 u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1969,(R Z6568 u64 64),Z1969,Z1969⟩,⟨(R Z2861 u64 64),(R Z7539 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R Z4062 u76 76)⟩,⟨⟨(R Z1223 u20 20),(R Z5469 u100 100),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2236,(R Z6971 u88 88),Z2236,Z2236⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7653 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R Z4247 u79 79)⟩⟩,⟨⟨⟨Z255,(R Z4964 u76 76),Z255,Z255⟩,⟨(R u93 Z1484 93),Z6164,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),(R Z7235 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3500,(R Z7773 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u16 Z578 16),(R Z5089 u78 78),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6452 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2748,(R Z7375 u104 104),Z2748,Z2748⟩,Z3758⟩,⟨⟨(R u93 Z1070 93),(R Z5247 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2041,(R Z6605 u104 104),Z2041,Z2041⟩,⟨(R u113 Z2933 113),Z7559,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4118 u76 76)⟩,⟨⟨Z1309,Z5593,Z1309,Z1309⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z7007,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3208,(R Z7675 u88 88),Z3208,Z3208⟩,Z4370⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u39 39),(R Z4987 u76 76),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1500,Z6260,Z1500,Z1500⟩,⟨(R u49 Z2528 49),Z7281,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3566,(R Z7806 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z5117 u78 78) u100 100),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u103 Z1808 103),(R Z6486 u88 88),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2782,Z7499,Z2782,Z2782⟩,Z3828⟩,⟨⟨Z1128,(R (R Z5273 u79 79) u100 100),Z1128,Z1128⟩,⟨(R u106 Z2173 106),(R Z6652 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u60 Z3004 60),Z7595,(R u60 Z3004 60),(R u60 Z3004 60)⟩,(R (R Z4152 u78 78) u100 100)⟩,⟨⟨Z1355,Z5701,Z1355,Z1355⟩,⟨(R u109 Z2321 109),Z7082,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3294,Z7694,Z3294,Z3294⟩,Z4506⟩⟩,⟨⟨⟨Z459,(R (R Z5015 u76 76) u100 100),Z459,Z459⟩,⟨(R u93 Z1535 93),Z6366,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2575,(R Z7320 u88 88),Z2575,Z2575⟩,⟨Z3613,Z7849,Z3613,Z3613⟩⟩,⟨⟨Z883,(R (R Z5152 u78 78) u100 100),Z883,Z883⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6534,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2823 103),Z7516,(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3878⟩,⟨⟨Z1161,Z5422,Z1161,Z1161⟩,⟨Z2204,(R Z6700 u64 64),Z2204,Z2204⟩,⟨Z3051,(R Z7634 u88 88),Z3051,Z3051⟩,(R Z4206 u79 79)⟩,⟨⟨Z1384,Z6048,Z1384,Z1384⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7120 u104 104),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3328,Z7725,Z3328,Z3328⟩,(R (R (R Z4904 u76 76) u78 78) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4910 u76 76) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1396,Z6064,Z1396,Z1396⟩,⟨(R u45 Z2386 45),Z7132,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3373,Z7735,Z3373,Z3373⟩⟩,⟨⟨Z480,(R Z5023 u76 76),Z480,Z480⟩,⟨(R u29 Z1557 29),Z6378,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2588 49),(R Z7332 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3620⟩,⟨⟨(R Z907 u20 20),(R Z5160 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1940,Z6544,Z1940,Z1940⟩,⟨Z2840,(R Z7523 u104 104),Z2840,Z2840⟩,Z3883⟩,⟨⟨Z1192,Z5434,Z1192,Z1192⟩,⟨Z2214,Z6908,Z2214,Z2214⟩,⟨(R u60 Z3062 60),(R Z7640 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩,(R (R Z4214 u79 79) u100 100)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4932 u76 76) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1440,Z6130,Z1440,Z1440⟩,⟨(R (R Z2483 u80 80) u104 104),Z7204,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3462,Z7754,Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z559 u67 67) u76 76) u79 79),(R (R Z5059 u78 78) u79 79),(R (R (R Z559 u67 67) u76 76) u79 79),(R (R (R Z559 u67 67) u76 76) u79 79)⟩,⟨Z1639,Z6424,Z1639,Z1639⟩,⟨(R u60 Z2645 60),Z7357,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3690⟩,⟨⟨(R u84 Z1024 84),(R Z5218 u79 79),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1976 u104 104),Z6578,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2867,(R Z7544 u104 104),Z2867,Z2867⟩,(R Z4078 u76 76)⟩,⟨⟨(R u29 Z1255 29),Z5499,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2241,Z6982,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7658 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4318⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4973 u76 76),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1489 93),Z6200,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),Z7248,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3527,Z7784,Z3527,Z3527⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5096 u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1712,(R (R Z6462 u88 88) u104 104),Z1712,Z1712⟩,⟨Z2764,Z7395,Z2764,Z2764⟩,Z3794⟩,⟨⟨Z1095,(R Z5257 u79 79),Z1095,Z1095⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z6614 u104 104),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u60 Z2959 60),(R Z7572 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R Z4130 u78 78)⟩,⟨⟨Z1322,Z5623,Z1322,Z1322⟩,⟨(R u45 Z2305 45),(R Z7013 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3234 u64 64),(R Z7683 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4406⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),(R Z4998 u76 76),(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u29 Z1505 29),Z6284,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2549 113),(R Z7308 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3578,(R Z7812 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u16 Z790 16),(R Z5133 u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1823,Z6496,Z1823,Z1823⟩,⟨Z2787,(R Z7505 u88 88),Z2787,Z2787⟩,Z3859⟩,⟨⟨(R Z1143 u88 88),(R Z5281 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 Z2178 106),Z6662,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3037,Z7603,Z3037,Z3037⟩,(R Z4170 u78 78)⟩,⟨⟨Z1360,Z5807,Z1360,Z1360⟩,⟨(R u109 Z2326 109),(R Z7087 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3305,Z7700,Z3305,Z3305⟩,(R Z4555 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4916 u76 76) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1409,(R Z6072 u104 104),Z1409,Z1409⟩,⟨(R u109 Z2409 109),Z7139,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3390,Z7739,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R Z5028 u76 76),(R (R (R Z506 u66 66) u76 76) u78 78),(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨(R u29 Z1567 29),Z6386,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2602 113),(R Z7336 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3641⟩,⟨⟨(R Z934 u66 66),(R Z5178 u78 78),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1948,Z6550,Z1948,Z1948⟩,⟨Z2846,(R Z7530 u64 64),Z2846,Z2846⟩,(R Z3935 u100 100)⟩,⟨⟨(R Z1198 u88 88),Z5445,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2222,(R Z6924 u104 104),Z2222,Z2222⟩,⟨(R u60 Z3072 60),(R Z7646 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩,(R Z4231 u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4953 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6142,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7209,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3488,Z7761,Z3488,Z3488⟩⟩,⟨⟨(R u16 Z566 16),(R (R (R Z5063 u78 78) u79 79) u100 100),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R Z1655 u80 80),Z6432,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2675 u100 100) u124 124),Z7364,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,Z3716⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R Z5230 u79 79),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u103 Z2021 103),Z6588,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2887 u104 104),Z7550,(R Z2887 u104 104),(R Z2887 u104 104)⟩,(R Z4088 u76 76)⟩,⟨⟨Z1278,Z5508,Z1278,Z1278⟩,⟨Z2249,Z6992,Z2249,Z2249⟩,⟨(R Z3181 u64 64),(R (R Z7663 u88 88) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩,(R Z4332 u100 100)⟩⟩,⟨⟨⟨Z283,(R Z4978 u76 76),Z283,Z283⟩,⟨(R u93 Z1493 93),Z6224,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2519 113),(R Z7257 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3540,Z7789,Z3540,Z3540⟩⟩,⟨⟨(R u16 Z682 16),(R Z5101 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1736 u42 42),(R Z6470 u88 88),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2774,Z7491,Z2774,Z2774⟩,Z3806⟩,⟨⟨Z1107,(R Z5263 u79 79),Z1107,Z1107⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6628 u64 64) u104 104),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u106 Z2989 106),(R Z7580 u104 104),(R u106 Z2989 106),(R u106 Z2989 106)⟩,(R Z4138 u78 78)⟩,⟨⟨Z1329,Z5661,Z1329,Z1329⟩,⟨(R u109 Z2314 109),(R Z7035 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3246,(R (R Z7687 u64 64) u88 88),Z3246,Z3246⟩,Z4434⟩⟩,⟨⟨⟨(R u1 Z420 1),(R Z5003 u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1509 29),Z6350,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2553 113),(R Z7312 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3585,Z7825,Z3585,Z3585⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5142 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1830,Z6512,Z1830,Z1830⟩,⟨Z2809,(R Z7509 u88 88),Z2809,Z2809⟩,Z3866⟩,⟨⟨Z1148,(R Z5299 u79 79),Z1148,Z1148⟩,⟨(R u106 Z2184 106),(R Z6672 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3044,(R Z7609 u104 104),Z3044,Z3044⟩,(R Z4182 u78 78)⟩,⟨⟨Z1369,Z5859,Z1369,Z1369⟩,⟨(R u45 Z2333 45),Z7092,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3312 u124 124),(R Z7707 u104 104),(R Z3312 u124 124),(R Z3312 u124 124)⟩,Z4694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4922 u76 76) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1416,Z6080,Z1416,Z1416⟩,⟨(R u109 Z2420 109),(R Z7146 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3427,(R Z7743 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z519,(R Z5046 u76 76),Z519,Z519⟩,⟨(R u93 Z1581 93),(R Z6400 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2612 113),(R (R Z7342 u64 64) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3647⟩,⟨⟨(R Z957 u20 20),(R Z5186 u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1957,Z6560,Z1957,Z1957⟩,⟨Z2853,Z7534,Z2853,Z2853⟩,(R (R Z4054 u76 76) u79 79)⟩,⟨⟨Z1210,(R Z5464 u100 100),Z1210,Z1210⟩,⟨Z2229,Z6950,Z2229,Z2229⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7650 u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩,(R Z4236 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4960 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1474 29),Z6150,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2507 113),(R Z7229 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3495,(R Z7770 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z5069 u78 78) u79 79),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6448 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2713 113),(R Z7372 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3737⟩,⟨⟨(R u29 Z1044 29),(R (R Z5237 u79 79) u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6600 u64 64),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7555,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,(R Z4104 u76 76)⟩,⟨⟨(R u93 Z1293 93),(R Z5547 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u60 Z2261 60),(R Z7001 u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3199,(R Z7671 u88 88),Z3199,Z3199⟩,Z4354⟩⟩,⟨⟨⟨Z314,(R Z4982 u76 76),Z314,Z314⟩,⟨(R u93 Z1497 93),Z6251,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2524 49),(R Z7266 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3555,(R Z7803 u104 104),Z3555,Z3555⟩⟩,⟨⟨Z750,(R Z5110 u78 78),Z750,Z750⟩,⟨(R Z1788 u39 39),(R Z6482 u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2779,Z7495,Z2779,Z2779⟩,Z3825⟩,⟨⟨Z1117,(R (R Z5268 u79 79) u100 100),Z1117,Z1117⟩,⟨(R u106 Z2164 106),Z6640,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2999,Z7591,Z2999,Z2999⟩,(R Z4148 u78 78)⟩,⟨⟨Z1344,Z5679,Z1344,Z1344⟩,⟨(R u109 Z2318 109),Z7055,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3261,Z7691,Z3261,Z3261⟩,Z4466⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z5010 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1530 93),Z6360,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2557 113),Z7316,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3594,Z7844,Z3594,Z3594⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5147 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6525,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2819 103),Z7513,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3875⟩,⟨⟨Z1155,(R Z5306 u79 79),Z1155,Z1155⟩,⟨Z2197,Z6684,Z2197,Z2197⟩,⟨(R Z3048 u124 124),Z7630,(R Z3048 u124 124),(R Z3048 u124 124)⟩,(R Z4196 u79 79)⟩,⟨⟨Z1381,Z6036,Z1381,Z1381⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z7107 u88 88),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3316 u124 124),Z7719,(R Z3316 u124 124),(R Z3316 u124 124)⟩,Z4714⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4926 u76 76) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u60 Z1426 60),Z6088,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2456 u64 64),Z7161,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3452,Z7748,Z3452,Z3452⟩⟩,⟨⟨Z531,(R Z5052 u76 76),Z531,Z531⟩,⟨(R u93 Z1594 93),Z6416,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2616 113),Z7353,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3675⟩,⟨⟨(R u84 Z967 84),(R Z5211 u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1971 u104 104),(R Z6570 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2862 u64 64),(R Z7540 u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩,(R Z4064 u76 76)⟩,⟨⟨(R (R Z1224 u8 8) u20 20),Z5475,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2237,(R Z6972 u88 88),Z2237,Z2237⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7654 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩,(R Z4250 u79 79)⟩⟩,⟨⟨⟨Z256,(R Z4965 u76 76),Z256,Z256⟩,⟨(R u93 Z1485 93),Z6178,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),Z7239,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3501,(R Z7774 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u16 Z584 16),(R Z5090 u78 78),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6454 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2749,Z7378,Z2749,Z2749⟩,Z3762⟩,⟨⟨(R u93 Z1076 93),(R (R Z5248 u79 79) u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2042,(R Z6606 u104 104),Z2042,Z2042⟩,⟨Z2942,(R Z7565 u64 64),Z2942,Z2942⟩,(R Z4119 u76 76)⟩,⟨⟨Z1311,Z5594,Z1311,Z1311⟩,⟨(R u45 Z2297 45),(R Z7009 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3209,(R Z7676 u88 88),Z3209,Z3209⟩,Z4374⟩⟩,⟨⟨⟨(R (R Z325 u8 8) u39 39),(R Z4990 u76 76),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1501 29),(R Z6262 u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2529 49),Z7284,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3570,(R Z7808 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u16 Z783 16),(R Z5122 u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z6488 u88 88),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2783,(R Z7501 u88 88),Z2783,Z2783⟩,Z3829⟩,⟨⟨Z1131,(R (R Z5275 u79 79) u100 100),Z1131,Z1131⟩,⟨(R u106 Z2174 106),Z6654,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u60 Z3005 60),(R Z7597 u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩,(R Z4154 u78 78)⟩,⟨⟨Z1356,Z5704,Z1356,Z1356⟩,⟨(R u109 Z2322 109),(R Z7083 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3298,Z7695,Z3298,Z3298⟩,Z4510⟩⟩,⟨⟨⟨Z462,(R (R Z5016 u76 76) u100 100),Z462,Z462⟩,⟨Z1553,Z6368,Z1553,Z1553⟩,⟨(R u49 Z2576 49),Z7321,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3615,(R Z7851 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z900,(R (R Z5153 u78 78) u100 100),Z900,Z900⟩,⟨Z1924,Z6536,Z1924,Z1924⟩,⟨(R u103 Z2827 103),Z7517,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3879⟩,⟨⟨Z1167,Z5426,Z1167,Z1167⟩,⟨Z2207,Z6704,Z2207,Z2207⟩,⟨(R u60 Z3054 60),(R (R Z7635 u88 88) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩,(R Z4210 u79 79)⟩,⟨⟨Z1385,Z6050,Z1385,Z1385⟩,⟨(R u109 (R u106 Z2361 106) 109),Z7126,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3333,Z7728,Z3333,Z3333⟩,(R (R Z4906 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4911 u76 76) u78 78) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1406,Z6066,Z1406,Z1406⟩,⟨(R u45 Z2394 45),Z7133,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3375,Z7736,Z3375,Z3375⟩⟩,⟨⟨(R Z481 u42 42),(R Z5024 u76 76),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u29 Z1564 29),Z6380,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2589 49),(R Z7333 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3632⟩,⟨⟨(R u84 Z920 84),(R Z5161 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1943,Z6545,Z1943,Z1943⟩,⟨Z2841,Z7524,Z2841,Z2841⟩,Z3884⟩,⟨⟨(R Z1195 u88 88),Z5438,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2217,(R Z6909 u104 104),Z2217,Z2217⟩,⟨(R u60 Z3066 60),(R Z7641 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩,(R (R Z4215 u79 79) u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4933 u76 76) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1441 84),Z6132,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2484 u80 80),Z7206,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3465,Z7756,Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z560 u67 67) u76 76) u79 79),(R (R Z5060 u78 78) u79 79),(R (R (R Z560 u67 67) u76 76) u79 79),(R (R (R Z560 u67 67) u76 76) u79 79)⟩,⟨Z1645,Z6426,Z1645,Z1645⟩,⟨(R Z2651 u20 20),Z7359,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3691⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),(R Z5220 u79 79),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R u103 Z2015 103),Z6580,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2868,(R (R Z7545 u64 64) u104 104),Z2868,Z2868⟩,(R Z4079 u76 76)⟩,⟨⟨(R u29 Z1260 29),Z5501,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2242,(R Z6984 u104 104),Z2242,Z2242⟩,⟨Z3158,(R (R Z7660 u88 88) u104 104),Z3158,Z3158⟩,Z4322⟩⟩,⟨⟨⟨(R Z273 u8 8),(R Z4974 u76 76),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u93 Z1490 93),Z6210,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2516 113),(R Z7249 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3528,Z7785,Z3528,Z3528⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5097 u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1725,(R (R Z6464 u88 88) u104 104),Z1725,Z1725⟩,⟨Z2769,(R Z7397 u64 64),Z2769,Z2769⟩,Z3795⟩,⟨⟨Z1096,(R (R Z5258 u79 79) u100 100),Z1096,Z1096⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6616 u104 104),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u60 Z2961 60),(R Z7575 u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩,(R Z4132 u78 78)⟩,⟨⟨Z1323,Z5645,Z1323,Z1323⟩,⟨(R u45 Z2310 45),(R Z7014 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3235 u64 64),(R (R Z7684 u64 64) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4414⟩⟩,⟨⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R Z5000 u76 76),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1506 29),Z6286,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2550 113),Z7309,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3579,(R Z7813 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u16 Z793 16),(R Z5137 u78 78),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1824,Z6500,Z1824,Z1824⟩,⟨Z2796,(R Z7506 u88 88),Z2796,Z2796⟩,Z3860⟩,⟨⟨(R Z1144 u88 88),(R Z5283 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 Z2179 106),Z6664,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3038,(R Z7606 u104 104),Z3038,Z3038⟩,(R Z4171 u78 78)⟩,⟨⟨Z1362,Z5809,Z1362,Z1362⟩,⟨(R u109 Z2328 109),Z7088,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3306,Z7702,Z3306,Z3306⟩,(R Z4556 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4917 u76 76) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1410,Z6074,Z1410,Z1410⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7140,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3413,(R Z7740 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z512,(R Z5042 u76 76),Z512,Z512⟩,⟨(R u29 Z1568 29),Z6390,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2603 113),(R Z7339 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3642⟩,⟨⟨Z936,(R Z5182 u78 78),Z936,Z936⟩,⟨Z1949,Z6552,Z1949,Z1949⟩,⟨Z2847,(R Z7531 u104 104),Z2847,Z2847⟩,(R (R Z4050 u76 76) u78 78)⟩,⟨⟨(R Z1199 u88 88),Z5449,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2223,(R Z6947 u88 88),Z2223,Z2223⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7647 u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩,(R Z4233 u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4955 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1468 29),Z6144,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2491 49),Z7210,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3489,(R Z7762 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z568,(R (R Z5064 u78 78) u79 79),Z568,Z568⟩,⟨(R (R Z1656 u80 80) u88 88),Z6434,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2682 49),Z7365,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3719⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R Z5231 u79 79),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u103 Z2022 103),Z6592,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2888 u88 88),Z7552,(R Z2888 u88 88),(R Z2888 u88 88)⟩,(R Z4099 u76 76)⟩,⟨⟨(R u93 Z1281 93),Z5521,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u60 Z2250 60),(R Z6993 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3182 u64 64),(R (R Z7664 u88 88) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩,Z4334⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z4979 u76 76),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1494 93),(R Z6232 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2521 113),Z7259,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3545,Z7794,Z3545,Z3545⟩⟩,⟨⟨(R u16 Z684 16),(R Z5102 u78 78),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R Z1737 u42 42),(R Z6472 u88 88),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2775,Z7492,Z2775,Z2775⟩,Z3813⟩,⟨⟨Z1108,(R Z5264 u79 79),Z1108,Z1108⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6630,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2990,Z7586,Z2990,Z2990⟩,(R Z4142 u78 78)⟩,⟨⟨Z1330,Z5662,Z1330,Z1330⟩,⟨(R u109 Z2315 109),Z7039,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3258,Z7688,Z3258,Z3258⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5006 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1510 29),Z6352,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2554 113),Z7313,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3589,Z7833,Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5143 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1832,Z6516,Z1832,Z1832⟩,⟨(R Z2810 u39 39),(R Z7510 u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3868⟩,⟨⟨Z1149,(R Z5302 u79 79),Z1149,Z1149⟩,⟨(R u106 Z2185 106),Z6674,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3045,(R Z7610 u104 104),Z3045,Z3045⟩,(R Z4186 u78 78)⟩,⟨⟨Z1370,Z5864,Z1370,Z1370⟩,⟨(R u45 Z2337 45),Z7093,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3313 u124 124),(R Z7708 u104 104),(R Z3313 u124 124),(R Z3313 u124 124)⟩,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4923 u76 76) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u60 Z1417 60),Z6082,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7148 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3434,(R Z7744 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z520,(R Z5047 u76 76),Z520,Z520⟩,⟨(R u93 Z1583 93),(R Z6402 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2613 113),Z7343,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3649⟩,⟨⟨(R Z958 u20 20),(R Z5188 u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1967,Z6564,Z1967,Z1967⟩,⟨Z2856,Z7536,Z2856,Z2856⟩,(R (R Z4055 u76 76) u79 79)⟩,⟨⟨Z1216,(R Z5467 u100 100),Z1216,Z1216⟩,⟨Z2232,(R Z6951 u104 104),Z2232,Z2232⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7651 u64 64) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩,(R Z4238 u79 79)⟩⟩,⟨⟨⟨Z244,(R Z4961 u76 76),Z244,Z244⟩,⟨(R u29 Z1477 29),Z6152,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),(R (R Z7230 u88 88) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3496,(R Z7771 u104 104),Z3496,Z3496⟩⟩,⟨⟨Z575,(R (R Z5071 u78 78) u79 79),Z575,Z575⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6450 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2731,(R Z7373 u104 104),Z2731,Z2731⟩,Z3739⟩,⟨⟨(R u29 Z1056 29),(R Z5242 u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6602 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7556 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,(R Z4106 u76 76)⟩,⟨⟨(R u93 Z1299 93),Z5555,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 Z2262 60),Z7003,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3205,(R Z7673 u88 88),Z3205,Z3205⟩,Z4362⟩⟩,⟨⟨⟨Z317,(R Z4985 u76 76),Z317,Z317⟩,⟨(R u93 Z1498 93),Z6254,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2525 49),(R Z7267 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3563,(R Z7804 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u16 Z778 16),(R Z5113 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1789,(R Z6484 u88 88),Z1789,Z1789⟩,⟨Z2780,Z7497,Z2780,Z2780⟩,Z3826⟩,⟨⟨Z1119,(R (R Z5271 u79 79) u100 100),Z1119,Z1119⟩,⟨(R u106 Z2165 106),Z6644,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u60 Z3000 60),Z7592,(R u60 Z3000 60),(R u60 Z3000 60)⟩,(R (R Z4150 u78 78) u100 100)⟩,⟨⟨Z1349,Z5693,Z1349,Z1349⟩,⟨(R u109 Z2319 109),(R Z7056 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,Z7692,Z3263,Z3263⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z5011 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1531 93),Z6362,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2558 113),Z7317,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3595,Z7846,Z3595,Z3595⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5148 u78 78) u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1906 109),Z6528,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2821 103),(R Z7514 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3876⟩,⟨⟨Z1158,(R Z5308 u79 79),Z1158,Z1158⟩,⟨Z2198,Z6692,Z2198,Z2198⟩,⟨(R Z3049 u124 124),(R Z7631 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R Z4198 u79 79)⟩,⟨⟨Z1382,Z6040,Z1382,Z1382⟩,⟨(R u109 Z2357 109),(R (R Z7110 u88 88) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3317,Z7721,Z3317,Z3317⟩,Z4718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R (R Z4927 u76 76) u79 79) u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u60 Z1429 60),Z6092,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2467,Z7165,Z2467,Z2467⟩,⟨Z3456,Z7749,Z3456,Z3456⟩⟩,⟨⟨Z533,(R Z5053 u76 76),Z533,Z533⟩,⟨Z1606,(R Z6418 u104 104),Z1606,Z1606⟩,⟨(R u113 Z2617 113),(R Z7354 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3677⟩,⟨⟨(R Z988 u67 67),(R (R Z5212 u79 79) u100 100),(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R Z1972 u104 104),(R Z6572 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2864 u64 64),(R Z7541 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R Z4066 u76 76)⟩,⟨⟨(R (R Z1226 u8 8) u20 20),Z5476,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2238,(R Z6973 u88 88),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7655 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R Z4251 u79 79)⟩⟩,⟨⟨⟨Z265,(R Z4966 u76 76),Z265,Z265⟩,⟨(R u93 Z1486 93),Z6184,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),(R Z7240 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3503,(R (R Z7775 u64 64) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R Z589 u4 4),(R Z5091 u78 78),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6456 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,Z7379,Z2750,Z2750⟩,Z3763⟩,⟨⟨(R u93 Z1077 93),(R Z5249 u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2044,(R Z6608 u104 104),Z2044,Z2044⟩,⟨Z2946,(R Z7567 u88 88),Z2946,Z2946⟩,(R (R Z4122 u78 78) u79 79)⟩,⟨⟨Z1315,Z5599,Z1315,Z1315⟩,⟨(R u45 Z2298 45),(R Z7010 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3211,(R Z7678 u88 88),Z3211,Z3211⟩,Z4378⟩⟩,⟨⟨⟨(R u72 Z329 72),(R Z4991 u76 76),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1502 29),Z6270,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2530 49),Z7285,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3572,(R Z7809 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u16 Z784 16),(R Z5123 u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1819,(R (R Z6490 u64 64) u88 88),Z1819,Z1819⟩,⟨Z2784,(R Z7502 u88 88),Z2784,Z2784⟩,Z3830⟩,⟨⟨Z1140,(R (R Z5276 u79 79) u100 100),Z1140,Z1140⟩,⟨(R u106 Z2175 106),Z6656,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u60 Z3006 60),Z7599,(R u60 Z3006 60),(R u60 Z3006 60)⟩,(R Z4156 u78 78)⟩,⟨⟨Z1357,(R Z5757 u100 100),Z1357,Z1357⟩,⟨(R u109 Z2323 109),Z7084,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3299,(R Z7696 u64 64),Z3299,Z3299⟩,(R Z4515 u100 100)⟩⟩,⟨⟨⟨Z465,(R (R Z5017 u76 76) u100 100),Z465,Z465⟩,⟨(R u29 Z1554 29),(R Z6370 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2577 49),(R Z7324 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3616,(R Z7852 u64 64),Z3616,Z3616⟩⟩,⟨⟨Z901,(R (R Z5155 u78 78) u100 100),Z901,Z901⟩,⟨Z1928,(R Z6538 u104 104),Z1928,Z1928⟩,⟨(R u103 Z2830 103),Z7519,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3880⟩,⟨⟨Z1169,Z5427,Z1169,Z1169⟩,⟨Z2209,(R Z6708 u64 64),Z2209,Z2209⟩,⟨(R u60 Z3056 60),(R Z7637 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩,(R Z4211 u79 79)⟩,⟨⟨Z1390,(R Z6054 u88 88),Z1390,Z1390⟩,⟨(R u109 Z2363 109),Z7128,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3335,Z7730,Z3335,Z3335⟩,(R (R Z4907 u76 76) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24230 ok24230)
