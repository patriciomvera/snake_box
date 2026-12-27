import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s34623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 6125057704176870785044) (lf 57349)) (node (lf 3557138469) (lf 85772107743256) (lf 3557138469) (lf 3557138469)) (node (lf 1679437) (lf 1080962874132201524) (lf 1679437) (lf 1679437)) (node (lf 7449944167) (lf 1071946881670430756) (lf 7449944167) (lf 7449944167))) (node (node (lf 4899151881) (lf 3285391) (lf 8781695096670051434518) (lf 4899151881)) (node (lf 131403384938639) (lf 7084324429206577840156) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839151123) (lf 131948912164936) (lf 5839151123) (lf 5839151123)) (node (lf 9298240007367613317292) (lf 972891879123910736) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7748434236364146507923) (lf 864780749256523806) (lf 8781623047872106397734) (lf 7748434236364146507923)) (node (lf 3825639449) (lf 95668115193886) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348809) (lf 1130481580922486792) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549861) (lf 7969669054559328321544) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893321) (lf 12886237248) (lf 9003056051943247773766) (lf 10268893321)) (node (lf 12953559225) (lf 918828887218683948) (lf 12953559225) (lf 12953559225)) (node (lf 6376054863) (lf 1130511268139532302) (lf 6376054863) (lf 6376054863)) (node (lf 3482023) (lf 6051207673089068548108) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 3440973) (lf 7674674278363839266836) (lf 1204363)) (node (lf 2617548809) (lf 8264925054926368129048) (lf 2617548809) (lf 2617548809)) (node (lf 112713566560397) (lf 117659824472116) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911015) (lf 1130534359494672422) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797112474035109892) (lf 3375485) (lf 8560118002699601379364) (lf 9887797112474035109892)) (node (lf 1369155863667130412) (lf 864776895194464284) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 102762974726248130400632900) (lf 1008918473160114252) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211049) (lf 1130533263338471512) (lf 7584211049) (lf 7584211049))) (node (node (lf 117110136316053) (lf 107213927022636) (lf 7969930289725995352120) (lf 117110136316053)) (node (lf 1564861) (lf 1134993975838048286) (lf 1564861) (lf 1564861)) (node (lf 14564368537) (lf 1130517864806744072) (lf 14564368537) (lf 14564368537)) (node (lf 2023655) (lf 8560036922513145774088) (lf 2023655) (lf 2023655))) (node (node (lf 7969822186296669536392) (lf 1597512) (lf 9003083079038570184784) (lf 7969822186296669536392)) (node (lf 97926681115943859833552900) (lf 117659287601196) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714764496) (lf 1130494775867523092) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293455) (lf 8560172032700990390284) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 8781623037976501747732) (lf 10000343173)) (node (lf 860169) (lf 8855301930079440338968) (lf 860169) (lf 860169)) (node (lf 52232238784527) (lf 7896125303430559924288) (lf 52232238784527) (lf 52232238784527)) (node (lf 9224444023324234301610) (lf 891820483057057819) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43432789794823) (lf 107212584845336) (lf 9076689887159191650340) (lf 43432789794823)) (node (lf 93091568025198314593222676) (lf 8855355975473992138780) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8117540287063797563540) (lf 14227767374) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 1108015261108060268) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84023517438318590189256710) (lf 107214061289518) (lf 9002902928456405270596) (lf 84023517438318590189256710)) (node (lf 1548349) (lf 138549069316126) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 1130484879725854732) (lf 1826971) (lf 1826971)) (node (lf 135255501242552) (lf 8707745983091911983112) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 8117414155484147122316) (lf 1008922871206674499) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 126458200121538) (lf 954858784151896110) (lf 126458200121538) (lf 126458200121538)) (node (lf 1876131) (lf 1130538756333289492) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 7305649321597894688782) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 7674674279463350894614) (lf 2617368583)) (node (lf 130303739076749) (lf 8855392002071987912728) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 8855401031261475225664) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307900154029) (lf 1130537660042870852) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171593) (lf 864780749122306076) (lf 7674674288259443916838) (lf 1171593)) (node (lf 16577405095) (lf 9298167905236374257692) (lf 16577405095) (lf 16577405095)) (node (lf 122610110881991) (lf 138552693194836) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 8781289765007005958152) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301653) (lf 13087703092) (lf 8781713136357328388164) (lf 31337759301653)) (node (lf 16980091061) (lf 7527136367765052981292) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1062934733606715404) (lf 6241755165) (lf 6241755165)) (node (lf 8389533793) (lf 8560262102494514708488) (lf 8389533793) (lf 8389533793))) (node (node (lf 15100780697) (lf 1135030264486920288) (lf 15100780697) (lf 15100780697)) (node (lf 57729796874309) (lf 8855401021365870575662) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 1130534358420930582) (lf 7315693637) (lf 7315693637)) (node (lf 3506473) (lf 7674737325460087685134) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 155655) (lf 3293509) (lf 7674584206371291693076) (lf 155655)) (node (lf 125906229436549) (lf 6641602569237720039448) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388872717) (lf 8265060178308352278580) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986864231) (lf 1130511269750145062) (lf 7986864231) (lf 7986864231))) (node (node (lf 83572078723204) (lf 3195253) (lf 7231871364596804927524) (lf 83572078723204)) (node (lf 1071961176664260750) (lf 7084333436405832597532) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 1080980466318344264) (lf 16309215443) (lf 16309215443)) (node (lf 132507192090799) (lf 1062963871671484496) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46731190509587) (lf 963859941058854942) (lf 7305793459875714990136) (lf 46731190509587)) (node (lf 12416622745) (lf 7896017198347805163550) (lf 12416622745) (lf 12416622745)) (node (lf 53332287332377) (lf 1130485978969063432) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443547829) (lf 6789140484234552836104) (lf 16443547829) (lf 16443547829))) (node (node (lf 119307280507017) (lf 112163272884296) (lf 9076861042636729712710) (lf 119307280507017)) (node (lf 614467) (lf 8855355984270085161004) (lf 614467) (lf 614467)) (node (lf 15101321375) (lf 1130517865209397262) (lf 15101321375) (lf 15101321375)) (node (lf 3211529) (lf 7305649320498383061004) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3457359) (lf 7305793440084505690132) (lf 1597587)) (node (lf 860199) (lf 810731500642664472) (lf 860199) (lf 860199)) (node (lf 130306960629957) (lf 9298239976024551850036) (lf 130306960629957) (lf 130306960629957)) (node (lf 9076870068535266164902) (lf 882806692436803640) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758472331) (lf 3506557) (lf 7674728330355460833316) (lf 13758472331)) (node (lf 12148170899) (lf 8265006121918684200988) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 8855392030659290234956) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 925807) (lf 1130538760896692312) (lf 925807) (lf 925807))) (node (node (lf 117110136283269) (lf 94568939372588) (lf 9002947957855609290808) (lf 117110136283269)) (node (lf 2056381) (lf 9298077834343338311710) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 1130531058946473992) (lf 761931) (lf 761931)) (node (lf 16577896633) (lf 7231952413996934955016) (lf 16577896633) (lf 16577896633))) (node (node (lf 1286299) (lf 1008918473160097859) (lf 9076843038133824847960) (lf 1286299)) (node (lf 1026937276964839618) (lf 9298239971626505338924) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 827459) (lf 1130512368053829652) (lf 827459) (lf 827459)) (node (lf 3162391) (lf 7969930265536739541004) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 6789140491931134230550) (lf 11074117765)) (node (lf 11745468587) (lf 963853888912949272) (lf 11745468587) (lf 11745468587)) (node (lf 61028197523471) (lf 112163071557696) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930605) (lf 936856485035114564) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961593105863866925062) (lf 954852741401444376) (lf 9002947946860493013028) (lf 9961593105863866925062)) (node (lf 101716973625493) (lf 1008892084881047580) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834291348) (lf 15033172046) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507124990184) (lf 1130538762775740532) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10268893319) (lf 11677491246) (lf 8707800059272789360708) (lf 10268893319)) (node (lf 8389140541) (lf 7895990184446622285868) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 1130494775330652172) (lf 2056395) (lf 2056395)) (node (lf 2072827) (lf 7969885227341442498568) (lf 2072827) (lf 2072827))) (node (node (lf 10551960982613777399830) (lf 1135023667417153620) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1035945575395639430) (lf 918829986730311726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892515) (lf 828747553654112278) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 8707601871202370748430) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 7674728322658879438870) (lf 4765048839)) (node (lf 1062952877763674252) (lf 8855446045267516456984) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12396716465226540220488) (lf 9298167925027583557696) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104396091597) (lf 1130517868967493702) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14026907785) (lf 107212853329948) (lf 7674728331454972461094) (lf 14026907785)) (node (lf 16577454247) (lf 138548935098396) (lf 16577454247) (lf 16577454247)) (node (lf 135804116164807) (lf 131955757547606) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329300533) (lf 7231790284410349322248) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 48932092846103) (lf 918841539252813888) (lf 8560226107782356140102) (lf 48932092846103)) (node (lf 9298023808193998979228) (lf 8265006130714777223212) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980386013) (lf 1098963530625744908) (lf 16980386013) (lf 16980386013)) (node (lf 211114554949696) (lf 8707908112678497615880) (lf 211114554949696) (lf 211114554949696))) (node (node (lf 1843353) (lf 1135039060579942512) (lf 1843353) (lf 1843353)) (node (lf 57729259970569) (lf 138550143057966) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 1130494776941264932) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 8560226076996030562318) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 9002749779680795328532) (lf 1138821)) (node (lf 1026919682161262724) (lf 7822194189957278826520) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344827939109294114947140) (lf 1008905279020580916) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986798631) (lf 1130517866820010022) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 3211639) (lf 8560036937906308562980) (lf 9597722763)) (node (lf 7583686701) (lf 95667980976156) (lf 7583686701) (lf 7583686701)) (node (lf 1744981) (lf 1080981565829988424) (lf 1744981) (lf 1744981)) (node (lf 131957436268718) (lf 1130534362313244752) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 46732801187861) (lf 13087522846) (lf 8707746009480191049784) (lf 46732801187861)) (node (lf 12953526453) (lf 7527136360068471586846) (lf 12953526453) (lf 12953526453)) (node (lf 12691792317210304249880) (lf 1130494775062216712) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 134705544077493) (lf 7969732104954111623176) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14563877013) (lf 13086867528) (lf 9002983999846767853648) (lf 14563877013)) (node (lf 1663171) (lf 1080958476085739564) (lf 1663171) (lf 1663171)) (node (lf 6510338137) (lf 1130533258372415502) (lf 6510338137) (lf 6510338137)) (node (lf 3178765) (lf 8707601870102859120652) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3342673) (lf 7674737328758622568468) (lf 1409359877)) (node (lf 466981) (lf 8855247886883911794712) (lf 466981) (lf 466981)) (node (lf 8117504253868195217548) (lf 105558351347776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145189) (lf 936849887965347896) (lf 16175145189) (lf 16175145189))) (node (node (lf 13758603405) (lf 734172511369134104) (lf 9002893903664964468772) (lf 13758603405)) (node (lf 16308920467) (lf 918820090991411228) (lf 16308920467) (lf 16308920467)) (node (lf 117112149942421) (lf 9298167931624653324364) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584194665) (lf 1130534363923857512) (lf 7584194665) (lf 7584194665))) (node (node (lf 7822230218758660702340) (lf 1135014320024813612) (lf 8707908139066776682552) (lf 7822230218758660702340)) (node (lf 2056383) (lf 10603839518) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 1130534357481406472) (lf 1827037) (lf 1827037)) (node (lf 16443580633) (lf 8560117987306438590472) (lf 16443580633) (lf 16443580633))) (node (node (lf 33537050976269) (lf 13691805772) (lf 8781713156148537688168) (lf 33537050976269)) (node (lf 8412670172895966150788) (lf 98967723868206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843811) (lf 1130522263658627092) (lf 843811) (lf 843811)) (node (lf 3408153) (lf 8707836057283482812428) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221798021) (lf 3539291) (lf 7969732112650693017622) (lf 13221798021)) (node (lf 15772016811) (lf 8265060162915189489688) (lf 15772016811) (lf 15772016811)) (node (lf 1712209) (lf 1080969471202017344) (lf 1712209) (lf 1712209)) (node (lf 110016382146554406048989228) (lf 1130522266879852612) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745222791) (lf 1134996726496591896) (lf 8781623046772594769956) (lf 11745222791)) (node (lf 134702322458773) (lf 8265096193911231774748) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 8265105231896812109908) (lf 65426915254295) (lf 65426915254295)) (node (lf 132506990739664) (lf 8559919828922833928200) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 14429642899) (lf 98966985834548) (lf 8560262135479863541828) (lf 14429642899)) (node (lf 4094009373) (lf 7084360466799689891884) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 1130511268005314572) (lf 6510321749) (lf 6510321749)) (node (lf 8389566573) (lf 9002902895471056437256) (lf 8389566573) (lf 8389566573))) (node (node (lf 1302685) (lf 1080981571400237142) (lf 1302685) (lf 1302685)) (node (lf 40136939708425) (lf 954858784151945262) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990851) (lf 891797948437413910) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 7674593210272011567118) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3391851) (lf 7674737329858134196246) (lf 13355786375)) (node (lf 3154436111) (lf 131951596797976) (lf 3154436111) (lf 3154436111)) (node (lf 132506252353741) (lf 112155421147208) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127590573) (lf 1130531063107223622) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 10469269532) (lf 7674737338654227218470) (lf 1204243)) (node (lf 1107989974287270054) (lf 7527046288075924013086) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076798002144061571222) (lf 138553498501216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936101522781667380) (lf 8559955857719852957704) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 48932092846089) (lf 963875879145439267) (lf 9076734941847163109446) (lf 48932092846089)) (node (lf 4228243487) (lf 918828887084433452) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 698140415144149006) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 8781713103371979554824) (lf 3219847) (lf 3219847))) (node (node (lf 319523) (lf 16912769148) (lf 319523) (lf 319523)) (node (lf 57730333745161) (lf 7896071253637961613364) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241445) (lf 891802890870751259) (lf 15638241445) (lf 15638241445)) (node (lf 3424565) (lf 9076861011850404134926) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 8560036929110215540756) (lf 1138823)) (node (lf 15503581351) (lf 9297933715856727310360) (lf 15503581351) (lf 15503581351)) (node (lf 100344827939107644646129676) (lf 8855392017465150701620) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257863) (lf 1130531060959739942) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957888523) (lf 3342711) (lf 7231952429390097743908) (lf 24740957888523)) (node (lf 532525) (lf 7896017197248293535772) (lf 532525) (lf 532525)) (node (lf 48933972254741) (lf 15033172040) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946281) (lf 1130538760359821392) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339626131) (lf 810742501865848876) (lf 8560181064089500958776) (lf 99516339626131)) (node (lf 516147) (lf 9298023791147809767454) (lf 516147) (lf 516147)) (node (lf 123709622509721) (lf 1130511267736879112) (lf 123709622509721) (lf 123709622509721)) (node (lf 1684411689229664342) (lf 6789149491433807593480) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 12416393353) (lf 117658683621448) (lf 9003056057440805912656) (lf 12416393353)) (node (lf 97926681115943860034904130) (lf 9298113870836938735660) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101321425) (lf 698140415546802196) (lf 15101321425) (lf 15101321425)) (node (lf 3326221) (lf 8560117989505461846028) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3473749) (lf 8560226080294565445652) (lf 4630618117)) (node (lf 7046897701) (lf 864774696573861912) (lf 7046897701) (lf 7046897701)) (node (lf 8707854109071898083468) (lf 1080969471201968192) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 109412288176133265261412394) (lf 1130531062167699512) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112711552835717) (lf 864780748853870616) (lf 8560181053094384680996) (lf 112711552835717)) (node (lf 64325255864341) (lf 1080949679992668188) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 138552156323916) (lf 134705007206597) (lf 134705007206597)) (node (lf 925801) (lf 1130538761970434152) (lf 925801) (lf 925801))) (node (node (lf 17044108140563) (lf 864786796906020910) (lf 7969885260326791331908) (lf 17044108140563)) (node (lf 1400987) (lf 9298167906335885885470) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 1130538755527983112) (lf 1810587) (lf 1810587)) (node (lf 135256306680024) (lf 7305793433487435923464) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10478164998020038606860) (lf 639043) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 98530627489893313900199942) (lf 9298023799943902789678) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892581) (lf 1130533258775068692) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 6051207674188580175886) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 7674593214670058078230) (lf 1543577607)) (node (lf 7315234829) (lf 1080947480969461784) (lf 7315234829) (lf 7315234829)) (node (lf 53331750412361) (lf 8855392024062220468288) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873101) (lf 1130533261996294212) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 783713206178758790) (lf 13087473688) (lf 9076843009546522525732) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 8855401011470265925660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103366625961301253300994070) (lf 9298167936022699835476) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662547) (lf 7231763262812585050120) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642887) (lf 1080962877555081268) (lf 8707908145663846449220) (lf 14429642887)) (node (lf 12953559213) (lf 8855247897879028072492) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 1130517865075179532) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054703804) (lf 8707800026287440527368) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12953313433) (lf 14362001475) (lf 12953313433) (lf 12953313433)) (node (lf 57730333745223) (lf 11677581358) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315726437) (lf 1044920335768289302) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 7305793436785970806798) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 8560226081394077073430) (lf 11208417415)) (node (lf 34637770711055) (lf 8264852999531353325596) (lf 34637770711055) (lf 34637770711055)) (node (lf 131956429430988) (lf 1080976068271767624) (lf 131956429430988) (lf 131956429430988)) (node (lf 9298240007368016167084) (lf 1130534361642156102) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10134659219) (lf 774708756708950046) (lf 8560226090190170095654) (lf 10134659219)) (node (lf 1107989973884518550) (lf 9297933719155262193694) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1777753) (lf 130852286586990) (lf 1777753) (lf 1777753)) (node (lf 16980549875) (lf 6789077433839769534472) (lf 16980549875) (lf 16980549875))) (node (node (lf 10330573028832560988168) (lf 1008913531800387648) (lf 9002983994349209714758) (lf 10330573028832560988168)) (node (lf 1564831) (lf 1008900880974020652) (lf 1564831) (lf 1564831)) (node (lf 1826911) (lf 1130494775464869902) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 6789068428839538032652) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 702645109585575960) (lf 1368227) (lf 1368227)) (node (lf 99740291179273090748661770) (lf 918833285130944564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547845) (lf 936838892849070116) (lf 16443547845) (lf 16443547845)) (node (lf 3359035) (lf 7305586274501646270484) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 6789140490831622602772) (lf 155653)) (node (lf 88255274414894044026257412) (lf 8264852997332330070040) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535388921925) (lf 12080185396) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986815079) (lf 1107975678689460260) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740205143286557491204) (lf 3309935) (lf 9076843001849941131286) (lf 9740205143286557491204)) (node (lf 855780147877691534) (lf 7527046286976412385308) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 639048) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 1130522267685158992) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 89620801454110) (lf 9076770953051996094502) (lf 1220629)) (node (lf 4362543129) (lf 7084360459103108497438) (lf 4362543129) (lf 4362543129)) (node (lf 53332287348761) (lf 698139315229851656) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980549845) (lf 8559964864919107715080) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416393367) (lf 12885450816) (lf 9076843028238220197958) (lf 12416393367)) (node (lf 106115624304824) (lf 7822338316140471222316) (lf 106115624304824) (lf 106115624304824)) (node (lf 6376054815) (lf 891797947900542990) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 6125057699778824273932) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3457357) (lf 7969822183543728963604) (lf 1335435)) (node (lf 7046750245) (lf 8855220865286147522584) (lf 7046750245) (lf 7046750245)) (node (lf 130305886871693) (lf 8855446060660679245876) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781959) (lf 1098969578946330662) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797121270128132100) (lf 3391869) (lf 8707691955289546227748) (lf 9887797121270128132100)) (node (lf 1466419) (lf 864776895597117468) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 1080976068271784012) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 1071975468972752984) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626117) (lf 918828887084204067) (lf 8560226100085774745656) (lf 99516339626117)) (node (lf 1548467) (lf 10603790366) (lf 1548467) (lf 1548467)) (node (lf 15101272217) (lf 972862740790706184) (lf 15101272217) (lf 15101272217)) (node (lf 2023639) (lf 8707610875103090622472) (lf 2023639) (lf 2023639))) (node (node (lf 1269787) (lf 112163272900684) (lf 9076870055333542608976) (lf 1269787)) (node (lf 125908377247941) (lf 8855446056262632734764) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 828747553519894548) (lf 843877) (lf 843877)) (node (lf 3326223) (lf 7969885229540465754124) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074084997) (lf 3178841) (lf 8781695095570539806740) (lf 11074084997)) (node (lf 7046897673) (lf 105563317338136) (lf 7046897673) (lf 7046897673)) (node (lf 61028331806735) (lf 8265060184905422045248) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 891820488761327684) (lf 1941613) (lf 1941613))) (node (node (lf 43433863667727) (lf 918823944382414872) (lf 7969930278730879074340) (lf 43433863667727)) (node (lf 101716973740197) (lf 9298077833243826683932) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 1008923970718318670) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074449) (lf 1130538762238869612) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10256777027746147745798) (lf 954858784151855150) (lf 9076689904751377694788) (lf 10256777027746147745798)) (node (lf 4362575925) (lf 7084333445201925619756) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 698140415009931276) (lf 1728715) (lf 1728715)) (node (lf 134155989614776) (lf 9002893888271801679880) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1302559) (lf 1008922877850550356) (lf 1302559) (lf 1302559)) (node (lf 117661100425350) (lf 963865983540854830) (lf 117661100425350) (lf 117661100425350)) (node (lf 1925351) (lf 738675561106538518) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 7674584203072756809742) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 7969822184643240591382) (lf 4764852231)) (node (lf 846771849111306380) (lf 116558433779736) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192781) (lf 9298122889031309770816) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091621) (lf 1107993270875504708) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14026924169) (lf 878307490923020316) (lf 8560118003799113007142) (lf 14026924169)) (node (lf 16577405079) (lf 123155772080156) (lf 16577405079) (lf 16577405079)) (node (lf 122610110881943) (lf 9298167937122211463254) (lf 122610110881943) (lf 122610110881943)) (node (lf 68727329415253) (lf 5534689829625983565832) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 48929945346069) (lf 105564055601216) (lf 9003074065242245660740) (lf 48929945346069)) (node (lf 12684992669) (lf 864785691690139692) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 1130533258238197772) (lf 8389369885) (lf 8389369885)) (node (lf 8389533761) (lf 8707836055084459556872) (lf 8389533761) (lf 8389533761))) (node (node (lf 1581213) (lf 15033720928) (lf 1581213) (lf 1581213)) (node (lf 44535120437257) (lf 117659421818926) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 1098963531296833558) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 7969885230639977381902) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 7969732111551181389844) (lf 155659)) (node (lf 810742502000967812) (lf 7084324427007554584600) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 59928820162573) (lf 8855355988668131672116) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927751) (lf 891803996086911014) (lf 7449927751) (lf 7449927751))) (node (node (lf 1006739467) (lf 3277173) (lf 7305658340891777351716) (lf 1006739467)) (node (lf 1071961176664227982) (lf 783712102304301084) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 1135023662652096584) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 1130533262801600592) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29139004497941) (lf 1135014319085289502) (lf 7674728341350577111096) (lf 29139004497941)) (node (lf 1515701) (lf 8264952079822667284510) (lf 1515701) (lf 1515701)) (node (lf 48933972287513) (lf 738675560167014408) (lf 48933972287513) (lf 48933972287513)) (node (lf 16443416757) (lf 7231862342004387381256) (lf 16443416757) (lf 16443416757))) (node (node (lf 119309428007063) (lf 5235081251) (lf 8560262142076933308496) (lf 119309428007063)) (node (lf 680003) (lf 9298077842039919706156) (lf 680003) (lf 680003)) (node (lf 14967038111) (lf 1044920335231418382) (lf 14967038111) (lf 14967038111)) (node (lf 3227913) (lf 7674584201973245181964) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 7674728321559367811092) (lf 7158066364012550996100)) (node (lf 3825524745) (lf 810731501045317656) (lf 3825524745) (lf 3825524745)) (node (lf 121509793800333) (lf 131953475846196) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908841) (lf 1130511270958104632) (lf 1908841) (lf 1908841))) (node (node (lf 11610988677) (lf 3539325) (lf 7969876235535350530084) (lf 11610988677)) (node (lf 16308936883) (lf 8855301932278463594524) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400518164) (lf 116561923440716) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584211025) (lf 1062977065811017832) (lf 7584211025) (lf 7584211025))) (node (node (lf 6641530511650192507012) (lf 107213927071788) (lf 8707836081472738623544) (lf 6641530511650192507012)) (node (lf 1564851) (lf 112160789856286) (lf 1564851) (lf 1564851)) (node (lf 778323) (lf 1062934733338279944) (lf 778323) (lf 778323)) (node (lf 16577798361) (lf 7305739390291907379208) (lf 16577798361) (lf 16577798361))) (node (node (lf 1302683) (lf 1080976073842098252) (lf 8781713147352444665944) (lf 1302683)) (node (lf 954875284410613892) (lf 131952938975276) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 827427) (lf 936833944576983060) (lf 827427) (lf 827427)) (node (lf 3211543) (lf 8560226075896518934540) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 7231862349700968775702) (lf 13221601413)) (node (lf 11611234443) (lf 1080947480969412632) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465414) (lf 954868679756595264) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722466349) (lf 1130517868833275972) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961593105864873598986) (lf 954870333587488792) (lf 9076734923155465437220) (lf 9961593105864873598986)) (node (lf 134702591025317) (lf 1080949679992717340) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 1135039055815114830) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587536) (lf 6051162634893771505672) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14429659287) (lf 864790088797028387) (lf 8781587035567761784900) (lf 14429659287)) (node (lf 4094074925) (lf 8264925065921484406828) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 828747552983023628) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 8560181037701221892104) (lf 2056435) (lf 2056435))) (node (node (lf 10551960982613777399822) (lf 14228414548) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 44535120453701) (lf 8265060175009817395246) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990891) (lf 1130504671606538262) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 8781388847497343172622) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 7969876227838769135638) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 9298167903037351002136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716473473078771788) (lf 123158187999296) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 139104396091565) (lf 972886381565771846) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1712269) (lf 954852741669879836) (lf 7969876236634862157862) (lf 1712269)) (node (lf 16577454231) (lf 6420241643651337650206) (lf 16577454231) (lf 16577454231)) (node (lf 135804116066455) (lf 138552827412566) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329169461) (lf 7305577260705321746440) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31337759285257) (lf 107215269249088) (lf 8707800060372300988486) (lf 31337759285257)) (node (lf 1564735) (lf 8855301941074556616748) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1130537656284774412) (lf 15101304989) (lf 15101304989)) (node (lf 3162371) (lf 8781695088973470040072) (lf 3162371) (lf 3162371))) (node (node (lf 1843393) (lf 16107462768) (lf 1843393) (lf 1843393)) (node (lf 57730333810761) (lf 864790089333997620) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906709733) (lf 828752501791981604) (lf 15906709733) (lf 15906709733)) (node (lf 3309873) (lf 8781587005880947834894) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 7231871355800711905300) (lf 1204357)) (node (lf 1368103) (lf 7895981166252251250712) (lf 1368103) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 12080234548) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 6912794663) (lf 972868789379727398) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3252619) (lf 8707610890496253411364) (lf 13624270987)) (node (lf 532527) (lf 7084360458003596869660) (lf 532527) (lf 532527)) (node (lf 64327135158341) (lf 14362001480) (lf 64327135158341) (lf 64327135158341)) (node (lf 131957436235950) (lf 1098992668690514000) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 83418980840614172431630340) (lf 783720896249823267) (lf 9002893914660080746552) (lf 83418980840614172431630340)) (node (lf 12416622745) (lf 7822284265248361283614) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509781) (lf 828747552714588168) (lf 123709622509781) (lf 123709622509781)) (node (lf 9298262528114529304756) (lf 8560027915313891016712) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 101715094446217) (lf 116553870278691) (lf 9076770976141740277840) (lf 101715094446217)) (node (lf 1728707) (lf 11543363628) (lf 1728707) (lf 1728707)) (node (lf 6510288977) (lf 1071941932995690510) (lf 6510288977) (lf 6510288977)) (node (lf 3195149) (lf 9076536751577721241612) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 7969885233938512265236) (lf 2483101701)) (node (lf 303113) (lf 98966247473176) (lf 303113) (lf 303113)) (node (lf 8707800064226900869260) (lf 954868679756546112) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131957033582820) (lf 1130517868027969592) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13758734477) (lf 734173610880778264) (lf 9076680879959936892964) (lf 13758734477)) (node (lf 1482805) (lf 85767142047772) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 123158993305676) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584194641) (lf 1099005862830047336) (lf 7584194641) (lf 7584194641))) (node (node (lf 7822230220957683957892) (lf 11544059948) (lf 9003074058645175894072) (lf 7822230220957683957892)) (node (lf 1466539) (lf 116558836432926) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 1098963530357309448) (lf 1810643) (lf 1810643)) (node (lf 16443580601) (lf 8707691939896383438856) (lf 16443580601) (lf 16443580601))) (node (node (lf 51129237020685) (lf 116561319460942) (lf 9076861061328427384936) (lf 51129237020685)) (node (lf 1630279) (lf 7822284274044454305838) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 1044920335634071572) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 9076861010750892507148) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 8560027923010472411158) (lf 7231862348606289805445)) (node (lf 1417261) (lf 8855355973274968883224) (lf 1417261) (lf 1417261)) (node (lf 44535523156041) (lf 12885540928) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016824881924623630434348) (lf 1044942876092203076) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 11745353871) (lf 1135014318682636312) (lf 9002983975657512042532) (lf 11745353871)) (node (lf 6936804533563976614036) (lf 8855392004271011168284) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 47834326425623) (lf 8855401042256591503444) (lf 47834326425623) (lf 47834326425623)) (node (lf 1990771) (lf 6051171642093026263048) (lf 1990771) (lf 1990771))) (node (node (lf 10671546503) (lf 107214463942708) (lf 8707836088069808390212) (lf 10671546503)) (node (lf 8389107757) (lf 7527082324569524437036) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 891797947766325260) (lf 6510321741) (lf 6510321741)) (node (lf 114852565098911132447113276) (lf 9076689871766028861448) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12953313437) (lf 1135024764781297750) (lf 12953313437) (lf 12953313437)) (node (lf 48933703852103) (lf 963865983540903982) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990819) (lf 936833944711200790) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 7969741115451901263886) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134610055) (lf 3178861) (lf 7969885235038023893014) (lf 10134610055)) (node (lf 7449468967) (lf 138548666662936) (lf 7449468967) (lf 7449468967)) (node (lf 15101206733) (lf 954875276826345544) (lf 15101206733) (lf 15101206733)) (node (lf 130307497500845) (lf 1062958374113345606) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1543675923) (lf 10940022812) (lf 7969885243834116915238) (lf 1543675923)) (node (lf 1107989974287270038) (lf 7895981169550786134046) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076770979996205891734) (lf 138554572243056) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724904574675183108148) (lf 8707529810309797806088) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10330428896601853558792) (lf 963875884313002048) (lf 8560262136579375169606) (lf 10330428896601853558792)) (node (lf 1581247) (lf 94563235069996) (lf 1581247) (lf 1581247)) (node (lf 16980353229) (lf 1130485979371716622) (lf 16980353229) (lf 16980353229)) (node (lf 3227907) (lf 9003074032256896827400) (lf 3227907) (lf 3227907))) (node (node (lf 352291) (lf 16912449603) (lf 352291) (lf 352291)) (node (lf 99135164195684672269221896) (lf 8265006135112823734324) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 891802896575283236) (lf 16443613413) (lf 16443613413)) (node (lf 3506485) (lf 6051207677487115059220) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 9002758786880050085908) (lf 1204359)) (node (lf 1035923583015338118) (lf 94568200896536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114897932) (lf 9298113875234985246772) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257831) (lf 1062940781927301158) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217674757) (lf 3449251) (lf 7305739405685070168100) (lf 42334217674757)) (node (lf 925741) (lf 8264952078723155656732) (lf 925741) (lf 925741)) (node (lf 64327403610133) (lf 1135039055815114824) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584211053) (lf 1044953871208480856) (lf 7584211053) (lf 7584211053))) (node (node (lf 117110136283283) (lf 864785697394393132) (lf 8707755016679445807160) (lf 117110136283283)) (node (lf 516139) (lf 105563719991326) (lf 516139) (lf 516139)) (node (lf 14564384921) (lf 891797947497889800) (lf 14564384921) (lf 14564384921)) (node (lf 16577880279) (lf 7231871349203642138632) (lf 16577880279) (lf 16577880279))) (node (node (lf 14563877001) (lf 131954482479176) (lf 9076843033735778336848) (lf 14563877001)) (node (lf 97926090784102505085681668) (lf 116559775957036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305049) (lf 675621316220600340) (lf 15101305049) (lf 15101305049)) (node (lf 3162383) (lf 8707691942095406694412) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3539285) (lf 8707800032884510294036) (lf 4630683653)) (node (lf 7046733833) (lf 7822284261949826400280) (lf 7046733833) (lf 7046733833)) (node (lf 44535523139599) (lf 1135012667535720512) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040960235) (lf 1062950677531951160) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980775231620) (lf 878307490654584856) (lf 8707755005684329529380) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 10469572636) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 963886874261880910) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584161873) (lf 1071986464089030764) (lf 7584161873) (lf 7584161873))) (node (node (lf 47830433718291) (lf 95668450951214) (lf 8560181070686570725444) (lf 47830433718291)) (node (lf 2056363) (lf 123155906297886) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 698136016963354636) (lf 1827027) (lf 1827027)) (node (lf 135256306679992) (lf 7674728314962298044424) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 85837127663780156267462668) (lf 1597518) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98531217785703672605851654) (lf 105564793733166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 1071941933398343700) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 6125057700878335901710) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 7969741119849947774998) (lf 2617319431)) (node (lf 90673421238057828838834188) (lf 10201186328) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843434569) (lf 9298113881832055013440) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873069) (lf 1071964473856475204) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9597722761) (lf 734173611149213724) (lf 9003074047650059616292) (lf 9597722761)) (node (lf 9002857884217955877012) (lf 9298122869240100470812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 123159530176596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 7305550239107557474312) (lf 16577880275) (lf 16577880275))) (node (node (lf 7895918115861830975622) (lf 1135006073083625524) (lf 8781695121958818873412) (lf 7895918115861830975622)) (node (lf 16980123837) (lf 9297969755648862617644) (lf 16980123837) (lf 16980123837)) (node (lf 8389369941) (lf 972862741059141644) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054572732) (lf 8781587002582412951560) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1581215) (lf 14362894422) (lf 1581215) (lf 1581215)) (node (lf 48933166964745) (lf 7896161322331974303790) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852597349) (lf 1130531059885998102) (lf 7852597349) (lf 7852597349)) (node (lf 3260711) (lf 7674728318260832927758) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355901063) (lf 3342701) (lf 8707800033984021921814) (lf 13355901063)) (node (lf 61026049777679) (lf 9297870667660967264284) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 13690830920) (lf 1728595) (lf 1728595)) (node (lf 8855504637150434525356) (lf 1098987171132375110) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013707411) (lf 878296495940796446) (lf 8781587019075087368230) (lf 12013707411)) (node (lf 1515577) (lf 94568603549726) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 698134917183275016) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662549) (lf 7231799291609604079624) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330573028832560971784) (lf 1080971125838446656) (lf 9076770970644182138950) (lf 10330573028832560971784)) (node (lf 12819226783) (lf 1080958476085690412) (lf 12819226783) (lf 12819226783)) (node (lf 6510338135) (lf 828747553117241358) (lf 6510338135) (lf 6510338135)) (node (lf 3318163) (lf 7231790286609372577804) (lf 3318163) (lf 3318163))) (node (node (lf 1400995) (lf 7895909108658213191704) (lf 1400995) (lf 1400995)) (node (lf 15772262603) (lf 98961281581108) (lf 15772262603) (lf 15772262603)) (node (lf 16443547813) (lf 972867689868099620) (lf 16443547813) (lf 16443547813)) (node (lf 3506491) (lf 7674521155976508391444) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 7231862348601457147924) (lf 286725)) (node (lf 99517413499013) (lf 86871619387416) (lf 99517413499013) (lf 99517413499013)) (node (lf 42336231399437) (lf 918833285265195060) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274567) (lf 828753601303609382) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268778631) (lf 3482023) (lf 9076861016248450646038) (lf 10268778631)) (node (lf 1071961176664260774) (lf 8855211860285916020764) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 963886874261880904) (lf 16309199059) (lf 16309199059)) (node (lf 62129856700463) (lf 1044949473161969744) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 15944596496403) (lf 918823944785068062) (lf 8707908129171172032550) (lf 15944596496403)) (node (lf 1405158271937314840) (lf 7527082316872943042590) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 48934106505241) (lf 1130484879457419272) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980549813) (lf 8707538817509052563464) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877015) (lf 13087801408) (lf 8781713137456840015942) (lf 14563877015)) (node (lf 565315) (lf 7896125292435443646508) (lf 565315) (lf 565315)) (node (lf 6375989279) (lf 1130512367651176462) (lf 6375989279) (lf 6375989279)) (node (lf 3547567) (lf 6789140486433576091660) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3359055) (lf 8560117993903508357140) (lf 1597579)) (node (lf 466983) (lf 95667712540696) (lf 466983) (lf 466983)) (node (lf 130306155323589) (lf 9298167918430513791028) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781927) (lf 1130537658029604902) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797121271134789636) (lf 3416479) (lf 9002839860469435924516) (lf 9887797121271134789636)) (node (lf 11289920812058490978322) (lf 7822284264148849655836) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 102762974726248130400632852) (lf 13690847308) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211049) (lf 1130534362850115672) (lf 7584211049) (lf 7584211049))) (node (node (lf 117108525670533) (lf 918828892922937388) (lf 8707800052675719594040) (lf 117108525670533)) (node (lf 1548459) (lf 8265060166213724373022) (lf 1548459) (lf 1548459)) (node (lf 1008925627905638552) (lf 1130522262853320712) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16577880279) (lf 8781397851398063046664) (lf 16577880279) (lf 16577880279))) (node (node (lf 237595) (lf 954875276826345539) (lf 8707908156658962727000) (lf 237595)) (node (lf 117111747289221) (lf 9298167914032467279916) (lf 117111747289221) (lf 117111747289221)) (node (lf 876645) (lf 882790749048438804) (lf 876645) (lf 876645)) (node (lf 3195157) (lf 8560181039900245147660) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221568645) (lf 3211609) (lf 9076861015148939018260) (lf 13221568645)) (node (lf 10920940896786177097736) (lf 83568118792216) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 43435743043599) (lf 8855355995265201438784) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792478797) (lf 891820486613844036) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9961448981879698046982) (lf 89620398850072) (lf 8560226089090658467876) (lf 9961448981879698046982)) (node (lf 99517816152213) (lf 112160655638556) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 1080981565829988430) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856721) (lf 1099009161364930670) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893331) (lf 954870335063883822) (lf 7969930296323065118788) (lf 10268893331)) (node (lf 4362575917) (lf 7527055302971760164908) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 738675560435449868) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 9076680864566774104072) (lf 1024123) (lf 1024123))) (node (node (lf 34636696838159) (lf 1080980471888609364) (lf 34636696838159) (lf 34636696838159)) (node (lf 126457193447558) (lf 1080959575597318190) (lf 126457193447558) (lf 126457193447558)) (node (lf 1990887) (lf 747682760361295894) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 7969732108252646506510) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3309923) (lf 8707691947592964833302) (lf 2617434119)) (node (lf 1062952877763674276) (lf 8855401009271242670104) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62128917192777) (lf 117660629778496) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823949) (lf 1130538759554515012) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1712271) (lf 89620667236380) (lf 8707691956389057855526) (lf 1712271)) (node (lf 12013854871) (lf 9298239962830412316700) (lf 12013854871) (lf 12013854871)) (node (lf 135804250415303) (lf 123159664394326) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329415221) (lf 6051198663690790535176) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 31337759301641) (lf 107215269199936) (lf 9076861041537218084932) (lf 31337759301641)) (node (lf 16980091053) (lf 7822284272944942678060) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 1071941932861472780) (lf 15101305045) (lf 15101305045)) (node (lf 8389402689) (lf 8781623031379431981064) (lf 8389402689) (lf 8389402689))) (node (node (lf 1843357) (lf 15033172035) (lf 1843357) (lf 1843357)) (node (lf 57730333745221) (lf 123156980039726) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564549) (lf 1130538756467507222) (lf 7852564549) (lf 7852564549)) (node (lf 3178801) (lf 8560181040999756775438) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 8560027921910960783380) (lf 77978150488493595035746308)) (node (lf 1026919682631049378) (lf 774702703623634968) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 51132458639373) (lf 112162266251316) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927719) (lf 1130512369261789222) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885787659) (lf 3309941) (lf 7674593222366639472676) (lf 2885787659)) (node (lf 385069) (lf 7895990175650529263644) (lf 385069) (lf 385069)) (node (lf 16309182611) (lf 14227767368) (lf 16309182611) (lf 16309182611)) (node (lf 131957436268774) (lf 1071971070926241872) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 46731190542357) (lf 10940039198) (lf 7969876246530466807864) (lf 46731190542357)) (node (lf 1581241) (lf 98966650126366) (lf 1581241) (lf 1581241)) (node (lf 53332287234073) (lf 1130493675550572552) (lf 53332287234073) (lf 53332287234073)) (node (lf 139104664461493) (lf 7305649318299359805448) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10268876937) (lf 10939383880) (lf 8707836094666878156880) (lf 10268876937)) (node (lf 1614019) (lf 112161729380396) (lf 1614019) (lf 1614019)) (node (lf 123160269340830) (lf 1130531059349127182) (lf 123160269340830) (lf 123160269340830)) (node (lf 3260681) (lf 7969732107153134878732) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3211601) (lf 7969876226739257507860) (lf 1089541)) (node (lf 7046897703) (lf 7896017195049270280216) (lf 7046897703) (lf 7046897703)) (node (lf 130305886822541) (lf 138550545711156) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282160193960349040712) (lf 891813891691561016) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13758472325) (lf 3383707) (lf 8560172045895129923620) (lf 13758472325)) (node (lf 1466515) (lf 9298023790048298139676) (lf 1466515) (lf 1466515)) (node (lf 119311307530437) (lf 117661435084876) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584194665) (lf 1130533264412213352) (lf 7584194665) (lf 7584194665))) (node (node (lf 7822122132367603810436) (lf 963877534184423468) (lf 8781623057767711047736) (lf 7822122132367603810436)) (node (lf 1564843) (lf 1008893184392675358) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 1130533257969762312) (lf 680011) (lf 680011)) (node (lf 16577798329) (lf 7674674271766769500168) (lf 16577798329) (lf 16577798329))) (node (node (lf 1269907) (lf 1135019269370642508) (lf 9003074076237361938520) (lf 1269907)) (node (lf 1026932878448541828) (lf 138550008840236) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 876647) (lf 1130517865612050452) (lf 876647) (lf 876647)) (node (lf 3277079) (lf 8707800028486463782924) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3473755) (lf 7305649325995941199894) (lf 11074183301)) (node (lf 15772000427) (lf 10201137176) (lf 15772000427) (lf 15772000427)) (node (lf 100948774286038799349235726) (lf 963875879145553984) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 972885282054144068) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961593105864873598982) (lf 1008913529116033048) (lf 8560262117887677497380) (lf 9961593105864873598982)) (node (lf 134702591025301) (lf 10469621788) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254343) (lf 16107044942) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507124990160) (lf 7305541231908302716936) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10671546515) (lf 864790095440904244) (lf 9002947964452679057476) (lf 10671546515)) (node (lf 4094074909) (lf 8855220876281263800364) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956932425629850) (lf 1130504670935449612) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056427) (lf 8707754990291166740488) (lf 2056427) (lf 2056427))) (node (node (lf 10671546511) (lf 14227767363) (lf 10671546511) (lf 10671546511)) (node (lf 48933166964805) (lf 8855355985369596788782) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925315) (lf 882790749182656534) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 9002749776382260445198) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3260777) (lf 8560172038198548529174) (lf 10134560903)) (node (lf 1062952877763625100) (lf 123155503644696) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12396716473473078771784) (lf 131954281152576) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507057627309) (lf 1130522267014070342) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1712265) (lf 963859940924637212) (lf 8560172046994641551398) (lf 1712265)) (node (lf 16577257623) (lf 7084324430306089467934) (lf 16577257623) (lf 16577257623)) (node (lf 9076798002144061571270) (lf 9298240000213807661152) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936101522781798484) (lf 7674512142180183867400) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 48929945329673) (lf 954868685058244672) (lf 8781587036667273412678) (lf 48929945329673)) (node (lf 4362592303) (lf 9298023798844391161900) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 1130538755796418572) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 9003056017858387312648) (lf 3187075) (lf 3187075))) (node (node (lf 1008911880251736216) (lf 16107044931) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 48933703852041) (lf 864790089736650804) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443580645) (lf 1130504672546062372) (lf 16443580645) (lf 16443580645)) (node (lf 3326257) (lf 8560262105793049591822) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 7674593213570546450452) (lf 1335429)) (node (lf 10847144907794593103878) (lf 8264916047727113371672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827885064449117683724) (lf 7896161325630509187124) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040927463) (lf 1130522264866586662) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 3277175) (lf 9002758795676143108132) (lf 7453250302387237781643)) (node (lf 925743) (lf 810733699665920028) (lf 925743) (lf 925743)) (node (lf 46734814781461) (lf 1080987063388209224) (lf 46734814781461) (lf 46734814781461)) (node (lf 131407344877742) (lf 1130537660848177232) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516071190675) (lf 783720904101576748) (lf 7674737348549831868472) (lf 99516071190675)) (node (lf 516157) (lf 7896071241543333707806) (lf 516157) (lf 516157)) (node (lf 14564384981) (lf 1130504670667014152) (lf 14564384981) (lf 14564384981)) (node (lf 2023543) (lf 8707601867903835865096) (lf 2023543) (lf 2023543))) (node (node (lf 119307280490633) (lf 116561319460936) (lf 8707908152260916215888) (lf 119307280490633)) (node (lf 1613893) (lf 8265096202707324796972) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 1130534357884059662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244301) (lf 7231952416195958210572) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 8560181044298291658772) (lf 4630585349)) (node (lf 860197) (lf 864774696171208728) (lf 860197) (lf 860197)) (node (lf 8707854109071898132620) (lf 963875879145504832) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 972878684984377400) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049477) (lf 810731499300347928) (lf 7674737337554715590692) (lf 95118293049477)) (node (lf 64324987412517) (lf 954848888547246108) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307415701) (lf 9298239989218691383372) (lf 119311307415701) (lf 119311307415701)) (node (lf 925805) (lf 1130537662458789992) (lf 925805) (lf 925805))) (node (node (lf 7822230220957885309060) (lf 11543273516) (lf 9076861034940148318264) (lf 7822230220957885309060)) (node (lf 1466523) (lf 8265105202209998159902) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 1130537656016338952) (lf 1810635) (lf 1810635)) (node (lf 16443449529) (lf 8781478916191355863048) (lf 16443449529) (lf 16443449529))) (node (node (lf 10478164980977407000588) (lf 131954482479182) (lf 9076870070726705397868) (lf 10478164980977407000588)) (node (lf 47834058006599) (lf 8265006131814288850990) (lf 47834058006599) (lf 47834058006599)) (node (lf 942147) (lf 1130531059751780372) (lf 942147) (lf 942147)) (node (lf 3490073) (lf 5534689832924518449166) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3375457) (lf 9076536757075279380502) (lf 1105927)) (node (lf 3020201997) (lf 112160387203096) (lf 3020201997) (lf 3020201997)) (node (lf 53331750412365) (lf 7896161332227578953792) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623227781164) (lf 1130531062973005892) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 96217938911371) (lf 10939990040) (lf 9076770951952484466724) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 9298113862040845713436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 117661971955796) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 6124958618387998687240) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532423) (lf 954862087988478004) (lf 8781623064364780814404) (lf 118208171532423)) (node (lf 8389107741) (lf 7822230229749414133804) (lf 8389107741) (lf 8389107741)) (node (lf 8389402717) (lf 1130512367516958732) (lf 8389402717) (lf 8389402717)) (node (lf 139104664527037) (lf 7969930263337716285448) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15100797085) (lf 1135024766928781398) (lf 15100797085) (lf 15100797085)) (node (lf 57729796874311) (lf 1008901980485697582) (lf 57729796874311) (lf 57729796874311)) (node (lf 8929278100447367282850) (lf 1130517865746268182) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 8560036925811680657422) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3195245) (lf 8560181045397803286550) (lf 11208351879)) (node (lf 7449468943) (lf 7084261378811794538524) (lf 7449468943) (lf 7449468943)) (node (lf 16174948557) (lf 963882476215304264) (lf 16174948557) (lf 16174948557)) (node (lf 139104127393965) (lf 1130533262130511942) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3422724115) (lf 10469531676) (lf 8560181054193896308774) (lf 3422724115)) (node (lf 1107986675349635222) (lf 8264916051025648255006) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076798002144061472918) (lf 85221278965768) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 112434676543674628493180980) (lf 8781316786604770230280) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10330573011789929414664) (lf 963877535526600768) (lf 8707836089169320017990) (lf 10330573011789929414664)) (node (lf 12953575599) (lf 954857684640268332) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 738675560569667598) (lf 14832738461) (lf 14832738461)) (node (lf 3260675) (lf 9076861008551869251592) (lf 3260675) (lf 3260675))) (node (node (lf 417827) (lf 16913031292) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 8855301945472603127860) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 891802894427799588) (lf 15906676933) (lf 15906676933)) (node (lf 3522869) (lf 6789077440436839301140) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 7231952420594004721684) (lf 1335431)) (node (lf 319525) (lf 7084333434206809341976) (lf 319525) (lf 319525)) (node (lf 114912724082885) (lf 116560312827956) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577847527) (lf 1130533259983028262) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217805837) (lf 3187075) (lf 7674674287159932289060) (lf 42334217805837)) (node (lf 7583834157) (lf 9297969746852769595420) (lf 7583834157) (lf 7583834157)) (node (lf 51132995510293) (lf 16107044936) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856946257) (lf 1130531064315183192) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516071190661) (lf 878307491996762156) (lf 8781541992974418231352) (lf 99516071190661)) (node (lf 1007679) (lf 918821190503039006) (lf 1007679) (lf 1007679)) (node (lf 15101272277) (lf 1130512367248523272) (lf 15101272277) (lf 15101272277)) (node (lf 2023667) (lf 7674593206973476683784) (lf 2023667) (lf 2023667))) (node (node (lf 14564139161) (lf 138549404860488) (lf 8781713142954398154832) (lf 14564139161)) (node (lf 97926681079912863791333380) (lf 8265105209906579554348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305041) (lf 738675560972320788) (lf 15101305041) (lf 15101305041)) (node (lf 3211535) (lf 9002839847275296391180) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 8560262109091584475156) (lf 4630814725)) (node (lf 466953) (lf 7896071238244798824472) (lf 466953) (lf 466953)) (node (lf 61028331806791) (lf 12885491776) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726091) (lf 1071957876786708536) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 83567715835928) (lf 8781541981979301953572) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 7822338307344378200092) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 1008922871206674510) (lf 134704470204565) (lf 134704470204565)) (node (lf 925777) (lf 1130534364192292972) (lf 925777) (lf 925777))) (node (node (lf 47830836387863) (lf 918841538044854318) (lf 8707755023276515573828) (lf 47830836387863)) (node (lf 2056347) (lf 9298239963929923944478) (lf 2056347) (lf 2056347)) (node (lf 1827019) (lf 1130481581190922252) (lf 1827019) (lf 1827019)) (node (lf 135256306548920) (lf 7969876220142187741192) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 10537312397) (lf 963886874261880867) (lf 10537312397) (lf 10537312397)) (node (lf 98531217821732469624815622) (lf 918829986596061230) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 1130534358286712852) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 6789140487533087719438) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 7231952421693516349462) (lf 4764803079)) (node (lf 130303739125925) (lf 7896161310237346398232) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192783) (lf 116561118134336) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127639757) (lf 1130534361507938372) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171597) (lf 783712100156727324) (lf 9076861023945032040484) (lf 1171597)) (node (lf 9002857885867424645268) (lf 117658213859356) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 9298239993616737894484) (lf 119311441748167) (lf 119311441748167)) (node (lf 16309182643) (lf 7969633025762309292040) (lf 16309182643) (lf 16309182643))) (node (node (lf 1253401) (lf 12080930868) (lf 9003056050843736145988) (lf 1253401)) (node (lf 12685058221) (lf 98967589650476) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 1044920335097200652) (lf 6241820701) (lf 6241820701)) (node (lf 1139548160517701820) (lf 9002947931467330224136) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1843359) (lf 1080987066810892384) (lf 1843359) (lf 1843359)) (node (lf 57729259986953) (lf 8855392014166615818286) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 1062934734277804054) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 7969876223440722624526) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3162479) (lf 8560262110191096102934) (lf 13356032135)) (node (lf 131403384971431) (lf 86871887822876) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 117653516173384) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368015970476) (lf 1130537660177088582) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14161191059) (lf 783713199668355102) (lf 8560262118987189125158) (lf 14161191059)) (node (lf 4362543157) (lf 7084333437505344225310) (lf 4362543157) (lf 4362543157)) (node (lf 48934106603593) (lf 1130480481410842632) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443662517) (lf 7305586267904576503816) (lf 16443662517) (lf 16443662517))) (node (node (lf 10268893333) (lf 1135012670153392192) (lf 8707908146763358076998) (lf 10268893333)) (node (lf 1581121) (lf 1135001672419442732) (lf 1581121) (lf 1581121)) (node (lf 6510338127) (lf 1130504671069667342) (lf 6510338127) (lf 6510338127)) (node (lf 3326211) (lf 7674512144379207122956) (lf 3326211) (lf 3326211))) (node (node (lf 1466531) (lf 8264843990133075312664) (lf 1466531) (lf 1466531)) (node (lf 13758980235) (lf 954862082686779444) (lf 13758980235) (lf 13758980235)) (node (lf 15369543845) (lf 1044925283906158628) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 7969669061156398088212) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 7305649324896429572116) (lf 90119)) (node (lf 125906229502117) (lf 6420241640352802766872) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928820162629) (lf 7822338320538517733428) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274535) (lf 882796796832153638) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268778629) (lf 3178869) (lf 6789149506826970382372) (lf 10268778629)) (node (lf 1071952929991475342) (lf 94568469331996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 1008922871206674504) (lf 14295916691) (lf 14295916691)) (node (lf 110620845065368920025317422) (lf 1130531063778312272) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 29139004465171) (lf 954852741804097566) (lf 9076861025044543668262) (lf 29139004465171)) (node (lf 12953526453) (lf 810734799580200990) (lf 12953526453) (lf 12953526453)) (node (lf 53332287332425) (lf 698140414741495816) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443547861) (lf 6125057697579801018376) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715094462601) (lf 112155286896675) (lf 9003074066341757288518) (lf 101715094462601)) (node (lf 581699) (lf 8265060173910305767468) (lf 581699) (lf 581699)) (node (lf 15101321431) (lf 936833944174329870) (lf 15101321431) (lf 15101321431)) (node (lf 3178761) (lf 7231862344203410636812) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3408207) (lf 8781478922788425629716) (lf 1335443)) (node (lf 319497) (lf 7084360455804573614104) (lf 319497) (lf 319497)) (node (lf 114912724033677) (lf 123157382692916) (lf 114912724033677) (lf 114912724033677)) (node (lf 15503777959) (lf 1107976778201088038) (lf 15503777959) (lf 15503777959))) (node (node (lf 11610988683) (lf 3441021) (lf 7305793448880598712356) (lf 11610988683)) (node (lf 1482931) (lf 7896071240443822080028) (lf 1482931) (lf 1482931)) (node (lf 102762974708232082422267924) (lf 7896161338824648720460) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584211025) (lf 1130537661385048152) (lf 7584211025) (lf 7584211025))) (node (node (lf 117110136348821) (lf 918841537910636588) (lf 8781587028970692018232) (lf 117110136348821)) (node (lf 1548443) (lf 8855355976573503766558) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 1044920334828765192) (lf 761939) (lf 761939)) (node (lf 16577896681) (lf 9002758780282980319240) (lf 16577896681) (lf 16577896681))) (node (node (lf 253979) (lf 954875284275494988) (lf 8781695132953935151192) (lf 253979)) (node (lf 125908377182341) (lf 123156845821996) (lf 125908377182341) (lf 125908377182341)) (node (lf 942181) (lf 891797948303196180) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 8707754992490189996044) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 6125057705276382412822) (lf 10000375941)) (node (lf 3154485291) (lf 954846689523990552) (lf 3154485291) (lf 3154485291)) (node (lf 52232104501263) (lf 9298077853035035983936) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727060930637) (lf 1130512371275055172) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9961593097067773902854) (lf 954846689523687448) (lf 8707800041680603316260) (lf 9961593097067773902854)) (node (lf 103916265447589) (lf 963856087936253980) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002017000365523092) (lf 14362001486) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587536) (lf 1130537662861443182) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118207768879251) (lf 1008901980485435427) (lf 8560226106682844512324) (lf 118207768879251)) (node (lf 4362575901) (lf 783720898397323308) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 747682759690207244) (lf 1728667) (lf 1728667)) (node (lf 1007723) (lf 7674737322161552801800) (lf 1007723) (lf 1007723))) (node (node (lf 10551960965571011592206) (lf 1135023665269669972) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1035945575395639430) (lf 11677532206) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892547) (lf 1130494776001740822) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 8560027918612425900046) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 7305793441184017317910) (lf 4764917767)) (node (lf 1062944631225090188) (lf 117657945423896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396644407632502292552) (lf 8855446067257749012544) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132507057823917) (lf 936857584546742342) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1155209) (lf 918841536836894748) (lf 7305793449980110340134) (lf 1155209)) (node (lf 16577355943) (lf 131951865233436) (lf 16577355943) (lf 16577355943)) (node (lf 119311441649815) (lf 9298239994716249522262) (lf 119311441649815) (lf 119311441649815)) (node (lf 64329148440629) (lf 6789068426640514777096) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 48929945346057) (lf 918839888039215168) (lf 7969930297422576746566) (lf 48929945346057)) (node (lf 16980091037) (lf 7896071249239915102252) (lf 16980091037) (lf 16980091037)) (node (lf 15101305037) (lf 1130534357749841932) (lf 15101305037) (lf 15101305037)) (node (lf 7584096321) (lf 9002983960264349253640) (lf 7584096321) (lf 7584096321))) (node (node (lf 1581209) (lf 15033983072) (lf 1581209) (lf 1581209)) (node (lf 48933166948361) (lf 131953073193006) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564517) (lf 747687708499165220) (lf 7852564517) (lf 7852564517)) (node (lf 3211569) (lf 7969930266636251168782) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 8707601874500905631764) (lf 1106053)) (node (lf 1026915284114751620) (lf 7527046284777389129752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551661581) (lf 963869282075787316) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986798663) (lf 936839992360697894) (lf 7986798663) (lf 7986798663))) (node (node (lf 5033271307) (lf 3162487) (lf 7969741127546529169444) (lf 5033271307)) (node (lf 4362461229) (lf 8855220867485170778140) (lf 4362461229) (lf 4362461229)) (node (lf 8929188018558074372242) (lf 1008923970718318664) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1080995317913796782) (lf 1071971068778758224) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46732801155093) (lf 10603749406) (lf 8560172056890246201400) (lf 46732801155093)) (node (lf 1515673) (lf 864777994706092062) (lf 1515673) (lf 1515673)) (node (lf 12691760790363645214744) (lf 747682759421771784) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 139104664330421) (lf 7674584199774221926408) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12416393365) (lf 5235081283) (lf 8781623070961850581072) (lf 12416393365)) (node (lf 1630403) (lf 963864884029276204) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 1062934733740933134) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 8560027917512914272268) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3244369) (lf 8560172037099036901396) (lf 872488965)) (node (lf 7046750217) (lf 8264952076524132401176) (lf 7046750217) (lf 7046750217)) (node (lf 8707854109071898132676) (lf 918839882200711232) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145191) (lf 1130512370469748792) (lf 16175145191) (lf 16175145191))) (node (node (lf 11611119757) (lf 3211649) (lf 8707745998485074772004) (lf 11611119757)) (node (lf 1990835) (lf 105563585773596) (lf 1990835) (lf 1990835)) (node (lf 134704470319301) (lf 8855446073854818779212) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129722695761) (lf 1071984265065775208) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230220957885309074) (lf 1080971124496269356) (lf 9002983986652628320312) (lf 7822230220957885309074)) (node (lf 1564827) (lf 1080950779504345118) (lf 1564827) (lf 1564827)) (node (lf 104576584825608356753915930) (lf 1071941932593037320) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577667257) (lf 7969822176946659196936) (lf 16577667257) (lf 16577667257))) (node (node (lf 1269899) (lf 13690830915) (lf 9076861052532334362712) (lf 1269899)) (node (lf 1026937276495052932) (lf 7896017207143898185774) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942183) (lf 972862741596012564) (lf 942183) (lf 942183)) (node (lf 3326231) (lf 8560262104693537964044) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 7674584207470803320854) (lf 13221666949)) (node (lf 11745452171) (lf 7896125281440327368728) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929465358) (lf 1008911876090347584) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623630630988) (lf 972885279906660420) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11745222795) (lf 1080971123154092056) (lf 8707836070477622345764) (lf 11745222795)) (node (lf 103915996881045) (lf 7896161312436369653788) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 16912449614) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507124957392) (lf 7969624018563054534664) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 118208171532435) (lf 878307492533633076) (lf 9076734940747651481668) (lf 118208171532435)) (node (lf 8389107765) (lf 95669054717996) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 882790748511567884) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 8781541966586139164680) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140077751713934) (lf 14228676692) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259987013) (lf 112161863598126) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925283) (lf 1130511268676403222) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 9076536752677232869390) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 8707745990788493377558) (lf 11208302727)) (node (lf 1433647) (lf 9298239960631389061144) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078755400) (lf 138551351017536) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104127590605) (lf 1044943975603830854) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114358739894408) (lf 1134992876326379548) (lf 8707745999584586399782) (lf 114358739894408)) (node (lf 855785096216887446) (lf 774706002158518302) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8191327264458147414166) (lf 131956428636256) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724936101522781798452) (lf 7969660047360073564168) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 48932092846101) (lf 954870336271843392) (lf 9002947965552190685254) (lf 48932092846101)) (node (lf 4362592287) (lf 105564659515436) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 698139315632504846) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 9076842994153359736840) (lf 3195139) (lf 3195139))) (node (node (lf 303139) (lf 16107724912) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 7822284277342989189172) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 882795697320525860) (lf 15638241477) (lf 15638241477)) (node (lf 3162419) (lf 8781623034677966864398) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 7969741118750436147220) (lf 1597573)) (node (lf 11745419399) (lf 8855211858086892765208) (lf 11745419399) (lf 11745419399)) (node (lf 100344827939109294114947084) (lf 8265096207105371308084) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577798375) (lf 1044926383417786406) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3309943) (lf 9076545771971115532324) (lf 1155085)) (node (lf 7583834159) (lf 7527082315773431414812) (lf 7583834159) (lf 7583834159)) (node (lf 64327403610181) (lf 1135030259721961544) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974385) (lf 1107999867945271376) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235091) (lf 878297596391964716) (lf 7969885253729721565240) (lf 117108257235091)) (node (lf 1007677) (lf 8855301933377975222302) (lf 1007677) (lf 1007677)) (node (lf 15101272279) (lf 882790748243132424) (lf 15101272279) (lf 15101272279)) (node (lf 205616661282918) (lf 9002749773083725561864) (lf 205616661282918) (lf 205616661282918))) (node (node (lf 119309428007061) (lf 117653516124195) (lf 8781695128555888640080) (lf 119309428007061)) (node (lf 46734412161093) (lf 8855392013067104190508) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321433) (lf 1130538755930636302) (lf 15101321433) (lf 15101321433)) (node (lf 3293453) (lf 7674674273965792755724) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 7969930269934786052116) (lf 1409392645)) (node (lf 3825508361) (lf 7527136356769936703512) (lf 3825508361) (lf 3825508361)) (node (lf 8707854107422429315212) (lf 1008911876090298432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742795) (lf 1044936279022436408) (lf 7315742795) (lf 7315742795))) (node (node (lf 112710479093893) (lf 810737553325326360) (lf 7969885242734605287460) (lf 112710479093893)) (node (lf 64325255864357) (lf 1008892084880998428) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771093) (lf 131955086458956) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584194641) (lf 1108013062084804712) (lf 7584194641) (lf 7584194641))) (node (node (lf 1237015) (lf 13087637548) (lf 7674737355146901635140) (lf 1237015)) (node (lf 2056371) (lf 117658348077086) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 1107970729612066824) (lf 2056413) (lf 2056413)) (node (lf 15638143161) (lf 9002839845076273135624) (lf 15638143161) (lf 15638143161))) (node (node (lf 10478164998020038606868) (lf 138551552344142) (lf 9076897092324469669996) (lf 10478164998020038606868)) (node (lf 56630687948871) (lf 8855301942174068244526) (lf 56630687948871) (lf 56630687948871)) (node (lf 106994141370981130044981282) (lf 1062934734143586324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 6051198666989325418510) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 7231871356900223533078) (lf 1006706695)) (node (lf 7315234853) (lf 1008889885857792024) (lf 7315234853) (lf 7315234853)) (node (lf 62127843434573) (lf 8265096213702441074752) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091627) (lf 1062957274601717828) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 96217938911367) (lf 10201096216) (lf 8707908128071660404772) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 116558702215196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151174) (lf 8855446078252865290324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896691) (lf 6789041405042750504968) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429708439) (lf 963869287243235380) (lf 9002983993249698086980) (lf 14429708439)) (node (lf 12953559221) (lf 8264952087519248678956) (lf 12953559221) (lf 12953559221)) (node (lf 6510321693) (lf 936833944040112140) (lf 6510321693) (lf 6510321693)) (node (lf 1139548161054703836) (lf 8560226073697495678984) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1302681) (lf 14362632278) (lf 1302681) (lf 1302681)) (node (lf 44535120453641) (lf 1080959575597367342) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 1130522263792844822) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 8560117990604973473806) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 7969930271034297679894) (lf 13355835527)) (node (lf 25841409253391) (lf 7895918118056491204636) (lf 25841409253391) (lf 25841409253391)) (node (lf 16175079633) (lf 1008918473160097864) (lf 16175079633) (lf 16175079633)) (node (lf 9298240007368016167116) (lf 1071965573368102982) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5570207763) (lf 13087506460) (lf 7969930279830390702118) (lf 5570207763)) (node (lf 1107989974287171734) (lf 8855211861385427648542) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076798001593970114710) (lf 108862054031430) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936101521842143284) (lf 9002677715489687502856) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10330573028832560988180) (lf 1008911880586788928) (lf 8781623065464292442182) (lf 10330573028832560988180)) (node (lf 1564847) (lf 963864884029227052) (lf 1564847) (lf 1564847)) (node (lf 16980353181) (lf 747682759824424974) (lf 16980353181) (lf 16980353181)) (node (lf 3285391) (lf 6051171644292049518604) (lf 3285391) (lf 3285391))) (node (node (lf 1351843) (lf 7084252369413516525592) (lf 1351843) (lf 1351843)) (node (lf 5302231115) (lf 105565196386356) (lf 5302231115) (lf 5302231115)) (node (lf 15906676901) (lf 1130512369127571492) (lf 15906676901) (lf 15906676901)) (node (lf 3277113) (lf 7231799298206673846292) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 7305739396888977145876) (lf 1597575)) (node (lf 3825524773) (lf 783709903281045528) (lf 3825524773) (lf 3825524773)) (node (lf 130305886871749) (lf 8855401024664405458996) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911047) (lf 1071947981182058534) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887652997285959254020) (lf 3219847) (lf 7969822192339821985828) (lf 9887652997285959254020)) (node (lf 925761) (lf 98966515908636) (lf 925761) (lf 925761)) (node (lf 64327135043605) (lf 16912449608) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211053) (lf 1062968269717995608) (lf 7584211053) (lf 7584211053))) (node (node (lf 117108257235077) (lf 94568939323436) (lf 9002902921859335503928) (lf 117108257235077)) (node (lf 94905178124558540946620442) (lf 1008893184392626206) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622493337) (lf 936833943771676680) (lf 123709622493337) (lf 123709622493337)) (node (lf 16577781975) (lf 7969741112153366380552) (lf 16577781975) (lf 16577781975))) (node (node (lf 119309428007049) (lf 589891) (lf 9076861048134287851600) (lf 119309428007049)) (node (lf 97926681115941660810297348) (lf 8855401020266358947884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101272273) (lf 747682760227078164) (lf 15101272273) (lf 15101272273)) (node (lf 3244303) (lf 7969876222341210996748) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 8707836061681529323540) (lf 9463472261)) (node (lf 860217) (lf 8265006119719660945432) (lf 860217) (lf 860217)) (node (lf 44535523106831) (lf 918839882334961728) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943819) (lf 1130534360702631992) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789794827) (lf 89620398800920) (lf 9002902910864219226148) (lf 43432789794827)) (node (lf 93091568025198314593337364) (lf 8265060165114212745244) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406084) (lf 1080980466318344270) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 1099008061853302892) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10256524826167014998022) (lf 95668451000366) (lf 8781541999571487998020) (lf 10256524826167014998022)) (node (lf 9224227824150015983770) (lf 131951999451166) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056415) (lf 698139315498287116) (lf 2056415) (lf 2056415)) (node (lf 1108019664322756792) (lf 8560172030501967134728) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 103914386137229) (lf 963886879429279828) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217821735768159698950) (lf 95662746697774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876163) (lf 1098963531162615828) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 7231862345302922264590) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543626759) (lf 3539297) (lf 7305739397988488773654) (lf 1543626759)) (node (lf 130304812884133) (lf 8265096191712208519192) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395977) (lf 8265105220901695832128) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639725) (lf 1098986071620747332) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14026924173) (lf 810737553593761820) (lf 7231952430489609371686) (lf 14026924173)) (node (lf 12416508055) (lf 8855446047466539712540) (lf 12416508055) (lf 12416508055)) (node (lf 119311441748119) (lf 131955623329876) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056519836713138) (lf 8559928836122088685576) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13745439023113) (lf 12080144436) (lf 9076843027138708570180) (lf 13745439023113)) (node (lf 12685058205) (lf 864785691287486508) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 1130531059214909452) (lf 8389369933) (lf 8389369933)) (node (lf 9335178535360133824700) (lf 9076734907762302648328) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1286297) (lf 1080987068958376032) (lf 1286297) (lf 1286297)) (node (lf 48933703852101) (lf 116559910174766) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852630117) (lf 1071941933532561430) (lf 7852630117) (lf 7852630117)) (node (lf 3326247) (lf 8560172033800502018062) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3244399) (lf 8781623039076013375510) (lf 1122313)) (node (lf 105015105872015) (lf 6420241642551826022428) (lf 105015105872015) (lf 105015105872015)) (node (lf 5704933395) (lf 123151745400904) (lf 5704933395) (lf 5704933395)) (node (lf 9298226494919463764140) (lf 1130538759688732742) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161207443) (lf 810737553727979550) (lf 8707836071577133973542) (lf 14161207443)) (node (lf 35737953542169) (lf 783713201815928862) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106603545) (lf 698136016694919176) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104664576181) (lf 7674521149379438624776) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84122774184073) (lf 1135014321366990912) (lf 8781695123058330501190) (lf 84122774184073)) (node (lf 532537) (lf 11543314476) (lf 532537) (lf 532537)) (node (lf 6510338079) (lf 882790748645785614) (lf 6510338079) (lf 6510338079)) (node (lf 3449251) (lf 7969660049559096819724) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 8855139800492854706200) (lf 1351717) (lf 1351717)) (node (lf 1053954476615417994) (lf 1008905279020531764) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1892455) (lf 1062939682415673380) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 8559964871516177481748) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p34623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa92ec5ef0bda42a495290c8899343148ff84c8a4a7494c06448038e460bd23d5c17f011113269558f0f218a42d43d587370e5a1ccc86190cb2192133436a84c9209e061c16f908d00d249f4407889f100602240168045244e42a2264c60f070e019c95944c5898a14cc26447aba16a1eac0c0909d24ba4b1c964c22521194b1e86190b501120bb40228041219642a480484cd093205bc5238a490906130429884eca4bb0e1c39587312196432436a8089005a011402090a92012179415c849f073e1dec37947aba09e42743d5815d02c2402492bc04101111eae82790b50f56022402092570e62430c8f5925ca4af402484e90c905b20ae451447aba16a1eac82751eb8e4613ca7c5c38d0bde0eb41d781170056093c05480cf23d51eae03383870336063407380e1218640247c58fc3099e03cc01b81430f561eb444f88810ede204c92b85b107794b16309806903e20e1c13892570ef2214c3ee8214a5870e341d752c187764afe06492bd8f3e204295dc33305054ae61928282a56f22743d4442b871a10aa95ac5a90b4e168c26a92b3a4b6202640a88090e314ab625a84b7255a42a238bc72b0e62432c86486d50e2d4ac631a8650a55f171c2e4802aa4df49bc40a442b809610b41d64421885610842a652ad8bca4322174c05d24f90b9e17382e9067d4aae86292ab047a427494f87372186432c30d82df209e4a748fa90b4a54b059c02c92a4a53b059c307929ca5571cb495052a98ffa2262431c89f10c616da404c853112d1dee3bd8808a54f227444752a5806a489c951d23301054a8611e909ca53f089c846529d80ba0e1c26783bd101a204c44e88810f0e1eb4001488991121bba001c0830006050a94dc02101754a36248928ca53318ec33d529784e61a1a94ac385006a0e7a949c63b0d1d4a4635f91f0a44b0e34912528f8d7e1a3a946c497093642a49129008a5171ee43e2528984a20cfa919d23310054a1e0df8132a50b00d49135283914a215c2ca5281871a17bc1d7527f82fa06f4023921ca4fb0e1c30784cd077949ee2f780ef071a012c1d752798daa1c6293bc00f003e17e425983aea4eb003c00d819124e712d409652719082203a937c8530fb949a640a92690c5949b629e842ea4d7172c34a526990a621ba913c3850bca125c1cf44f5871e489a279c4f30a7613d2933c07d23dd499624184f08daf1b5c2fc85d4a4c712641cf52618bf212cc91447d5871a1f5292fc16724bb133c524525b8c1e13541de525983120f1e036808885ef188c03883c685eb0bd419582f6a4af017c045800ca4ab0314929c7d90f3f224c3cf5251801e056a1e0c38f0781493e44087ac85bb01dc1e242d985ba0c8c16c524d89ca0f02925c6030bb61b543168869249322744478716a48f07dc024820a8d0303e4095467d8d0216ec33e47e3910a1f8a258c4b10a9949161bb82eea48703e40ad524181f204c291fc4850dbd48f6435923b913e22223e8c1fb049600aa37ac61307770e1c1dd45e78bce080c37a87d1111722044455239854e0cfa91bc04f025948d60fc86210ba948ce44f87888fd3224c3f45231a44620aa917c3ef07aa3472916c249050548ae4538837913620da914c38d244f01141d746db8baa1d2c36d854ca44b013c1d747d383de1f4c101439d870a0e72911c89d1019488629c854b08611b663a586d8a43f0e142ee83e107391b6636c854c8e1f1c3c3ad521d81f204b220dc1a706e2030c0e54415882a14a420d44db89b6486e3bf87c6a43331ac677876319e11d762b9875c826b1d243ad875d0dae17cc2ea412f825e004c09a400b8016000c20480a0a42f07dc02185fb0596084290ac04f07551dc600687710edd1ece31f83fe879301ec1e444eb91361eca1e4c38f09d6188c1e452138bde0ea2908c5f10c6547f61c791fc897312bc25c854ca41f0abc19f520d8ada10d2905c38f0c320f1a904c2a705e1481e0278130a40b00840ad47778eee211c28747f791021fda1e1c38f078522361c681f700a200aa273c4830a99002612482628003002400084e690fb227443e477b8ef62232901cd951b261532900c5fd00a20eb23d2c8531011139e08987a50a1d0f0e27383c2a3ff18648fa51fd89ce0f1a8fdc499148d02560d78094a3f3220442351f7871e0f0a8fac38f078947ce3138284a3df0e3c8f751ed86ea0e0a3e1d1ed0f851f2622687818f021f228f8c63b0d1947be31383c4a3db22b442a51eb87fa02528f4c2490511479e2b684c0a3cb29c43b08a72a3c70e3c1e451e1871e189c1e44877900a1e564498794904b22b441247a791021e9a422c89310ed1fd62b384308f4b21143d247858f0a1fd28efc7490eb9210644f8802907b22b441e48298f72215a3c0c78110511dfe3bf88408fa7202442987d2a3bb0d648e651db8a1e47664018845913e21128ebc7f111361eea8eac803113e21aa8e9c249050947462e285cb0d1922a62dc85bb0d191e0e3c188a8a39f07ec0fe833ea39b092413447b9914a1ee28e5c391072615328e4c47d09b5471e15391c584920d7419f51c3834a158c0db486188f615323eac5f9075d1a4e44e87d48d231a442e186928edb1db443085b6a383120c26148a3914a228a3dfc8ad0f851e0e3c187bea37f06942ab8347036d46f60d3857f06de07228ddc3fb085d46e632083390a99) (ReplayFast.packedGroup 6 0x18e643886388b6f219c2db484990ca16da297c8510a5d206e426852e8fdf21242974775909614ba1fcc81b07f10a963f782a4801b1dd400647738ee600323b5c76b00191de63bc800c8efb1df400650cb8c2601a421f83baa193187c1e0476f80c61dba17bc38f05ed0ba61ed82e885bb0e3c16e50c78e9648fa37ac0690de91ece1c887b28ebb1d243ae441b8b0a106a862c38d24290f0e03d83c2a1870e3490950b580f647f2854c61b242104060d681008dbf1d2c36f421b83f2086a1ffc39107fd07060d481c0842307dc108420d83ee0832107c1f7041d0eae1c683aa87630e341d846418e9a19023adc7490eb51d663a487588eaf1d243ab448f8726123a105c1f70415073e0d581ce8ebf1d243af43ad871a0eb21d4c38d075142761c692009e1f018c0348fba884f109c1d6484f86660cb417840039e1e42d40018063109d423624184ec9e1f3c3c964504f8d2e1a327e1c79b1001213e94e8fc284db1694343426784ce0c9413647ad8e461cfa288d22723b2144218fc52f063e1eb44274f0f8c4e3c3c804c07123e9225e01d925c911301c4437c61f23e9211e1c784e505ed1fee31d86768baf49c41dd442b8bea10aa001d2c7000506561bb91c6800706540ae8003216a3c3c846806f255a175a3efc04501111eb642e87fa8baf42343d69009253e222440a885310de225c2eb8003216a0b8486590c3099a181400186b9108e18b22ebc889102a214c4378003216a18142eb90c48f5b423400190b50c0a4a7c17090cb111220544098853110221bc3d687df2186133495948918d4a18b23efc0030fbe4312444c2e1219642d41c3925b05be413a3efcf0f0006176c2ee90c924c242a23d7c7fd0fbd065678792a9031a4b1c8468003216a065486183d90c0a4a7c17090cb099a49f440a885310de225c16f84f311121ebc316488985c2432c423c5a70e311ebe14f830d1479065695490b51e1e06544238003079e42a41c684b5242a48a42e085f5259e413c86392612192175c30292ab213a1cbc865875109aa1b543d7871901e22244903889f05662222955c00325964aaa967c04100da4b3a968c04125414b3e07c921d005602c42ba92cd87fa10d2862d0c50c59211e787804125964234112909d108e496482752cb9e1e4a36037878c8baf3c3c00185d70bba4a323d7c6d509aa1eba423c0030c0a0e1c39787352196211c86452a9a5524b2684692c78452000a962c04524b14aa694f9009000642d417090cb2552430c1ec84cd24fa204c44087ad25670b7c1e2904ea5533c3c94f806f216a000c0cf92a9255b0f3c044804521514aa694f9009216a0b84865838705be413c07984d524b6204c44087ad02851ebe0a1871925521eba955c22d21194a9602292a180de0222515ca2d076a28aa94fc003047e427294ec0e11e1d4a0e3c48082901b203444e878702be020a931c80d113a1e1c041524d8c46493241ac8a5106949761c285dd24c5495e1c3925689771b642a680ff091d12c625d84b0873f0e141cf4f0f9e1e09040015257899e0ef2912d2831069431635c80029f1718f42a6471780fa47821e2c0f302c6050a001c717218a000c30c838f044e0f147874df98326495a38bd0c5000618641c78717211922662b684c2878b01c41e2471780fa0f121d7c18d0111000e86290b50e2e01540018f0f00da01bc035904f211a3f0c0f88613075e427439b872d0e66430c86590c9099e1b5438c889511021f6c1388214875f1c5c001925d1e1d000e38b800f003e42d400190c507b60f4486190a90e6e1cac39885ef09920ebc84e90cb2192402416c85210a2a05ac15c822b145a423426a8079209d21d644f88748e2f42d400190c50e2e1cdc86183db079a3c3c8548045111f06640444717a16a1c5c862909d111e186c964488f8006430c1e690a9218a0f6c787909d1bf24b2443fc38d0bde01141d783ad03f2086c04486331f1621fc39e86fb0baa1a2432c86cc90ff07e42b687270e3a130c2ea854301ce196421a4717a13a42d49508f0f218a1cac865873121921b543c6900905721c5c42190a9008a17bc91485210111210e2f2849f0de51c5e862872b2196183c443889d111e1c5a3cdc89d0f352026449887e8ff309642f0840f25611e360ca9256899317bc26441cd839a056a264c4b52449050645687f9063d000e86284c900aa050403e807b00e242348278f0f10121cdc39687332186432c86481670c22134436a8719112a226444087fd0f1a1ebc001480980e201f4787908d045642720a0c4c900aa431485a8843028201b4037904f211a184c39b872d0e66430c86590c9099e202493e528da55a48a4854525f81e600dc9624141a18a1324787929f1e1e210c85a805500f201d48278141251a430c39684f324bd4a3639b8842828342d48278f0f1f86067486184cf02ba05040c79008828300c407981410105210e84e884324bb01bc9644843a13a3c3c946909d1e1e42d492e8055003e01e482790b521863c3c0b88842a4bb427492e8079251b08ac846525d870e0154827872b0e62432c864860f108f135492d88098daa20223d4c5eb0c761afc33d476f8c1611241dd41418f0e22743d4878f0ffa205c3c4889f0ede0e1c1de8141077216c405f800c9087497442190c90e4e4a748654843899e4a3428788471086220444e878d0f52)) (q (ReplayFast.packedGroup 6 0x18148dc9271077921fe00180cb04ee002c43f8fc9031a225c02f8993216e42ac7c6900b070e10fc01c808b081203cc4c587710ee6079c4168795112a30c24c9c05f000631f48538f89200e0e1401c808b081203cc24c839b10021dac4c389931bef15b42608c7f8a8610c244bd04d087e37dc0f48c7e912b11a414e80a290ff000c0658277001621fc8e38897216e10fc44a489798fa225a2ebc039237218142eb51c79f02414c826904b0c0a10fc03180390bae46e263ec43f099e31f285ec4cf09a243024c7c82f100921fe00582f684ef219c038920b24b642ac1f090cc8197066c00582771f7235d406580031f8a263c7e38fc91f82133c0cc8fbd18fa221430a887f044a3eea4c7cfb905ee3f0403384cf0c0a0ef4409924f031a0f147db42f780e20bdc8f0830f05e909de0cd82770196002c001818d0332263c21f8c7d238e07a463f8df7099e13546fd900b21aa497c30b887f211d37de2c99050931f09dc2f78fc9008a4b0c1d6818d03321004065800b000641346f98f89200e017c04580f3006e263c859861510fe37dc17a487f80de21fa4c7c98f13161dc40f3882d18620a7c2344277833606647e580cb0016000c13b8895833231f444b90bd099e225484f51c79f02133c7c648978332225a85ed053047e4122859c443087e42f225ec4bd0fa93f2e03891f69f9301c490540cb810a032a7c9cf8907a63e32065c045019617bc961838d1f2607e430d8521061e21fc0d781ad00553e4e0cd80cb2416000c0cc894b92962acc1e98225211d37de2b686150e4e130c2a192910869252e84d83d3213d033682883d32099032e00180cd00e2032a1fec3fd012922966f98df70a99227682983d52099033600191f70197066c42e400b800601b44528013005a011401f80410016252c0c0815b0386032c0ed80cd1eee3efc204889d1e1e3eec7c98613110a08947de87331f9a17941ce88010d26085414982951f9122767db82df05da3ef47e7889d1f8a1cc47e54f939e1e3eec37a86131022205c41787af08d20a5410a40cd887e018c9598df505da186c10d826f019a1e743cf884110220eec2d1860f21663e4c204839c9beb018c21f8f8321124aa404580c71be31e743cf884110221f661ce85a30775032e0c088a5002601b40ad81c31296002c9058041007e011401680031f823e248539007011610240ee87d90c36086c1378df107362004402879b0f2a032c051844304b242f494890ba9be3124424c8525216d1f667e08f890116422c559806104e20b8c06290c10f3e18443ec494b80da002c90588a5008200fc022802d0026000c433818902b6070c21d81dd03b6074439b873105b2252c22c843f200e426c85f837f05722fca4a5c2d9000610ec6f8861b043609bc6fa83870796018c84c8f87200a42c4066808b06fe0ae43ce894b1526289c08287709beb0b64803909b217e0dfc8e34df195660f2c84c822521112ace84582252135110639884c688773f041e58fbe80172294009806d00064a7c0c0815b1566002c16f82771f8e09e611f8fbc84ef10fc44b400b8386010401f8045005a000c00580f59f8e08a47dd400b887e10ec22090b91be237d47c490a7200e422c0458385237207c40308801100a1dac3cd879501ee03d400580c5036606c413b8279063d2ace00188a5008a00fc92e802d15663f1c7bb8fbf081246e4402882f0d7611a2559c18100da2294009815b03864a7c0018045007e4974020802d131629144c781db03a230c455992c706060b7c84d8f852132400c850806325694b1e956806325663e0c844900121224ad604591b9020a1dac4004897912e426a959c063219620443cf827101994ab685c92ab8452422a92ec06d24b91f663ec8214a5533e0c2049088a53f01b48fb529da13210247c2525da3ee22b645690b907c2429a92dc3eb07be42b2929c40108d148fe30283baa42b187c8f15213a1420f5484d52079f8e0f547e052019f8e0f847df51fd8c0a1aec1dd923108d947667e283eb1f8d3f267bb8c390d7e099c7e4825916bd471e15c8bec9137226c35f86bd1495229603688a49f970b647e58fcca373102490f4fcb85720dfc5f5489b91363e22456c3d5079642b2452c1810111227e2fa83ac913b13340b78a489137099c85d82591419225e11f90b8912b08fc86648938c2a47c2442c43f087a3f2a42ec85d216e0f548664881847e089484848718c42086a433c867216e0f2c855486787be0f4c8534865a4a608523d3c7a7001921761f583d3217112ee8e584ba90a701ac8fa45e783de179a428c067256921363a691b8884f0e3421347f98d3e1fe236bc38d0dad1ffe1c3925a8e1f1d2438741b7834a06da0e5c1a703951d4e3a28752840707bc10141b9834a06e20ddc1a5037506d60d281b487330e141cc439b870a0e6a1d0c385074107260d381c8838f069c0e3421583e208521dec38707790ee61c383b8877f0e1c1df47fd87ca225a3e5c7ff0f951f063ff87c08f6b21743da477d8ffa1df23f6c7fd0fd91e8e3fe87a28f331ff43cc478f8ffa1e3a3bcc8530ef1205642988148f43214c3d0479790a61e5a411c8851045206644288188fe3226c3f84639914a18e23bac8a50ee9207e452881e8fdf22b43f7484b91022252417c893105d1e4e44f879287f322741fc42a5913a0a923b5c89d0ed5) (ReplayFast.packedGroup 6 0x204a515c0430415265e1f583d32366462421cc07123fd10ce21985350871252e1408870917b41442679052916b0de4179489d80ce495a44dc6f90ba9225635e846890ef00e420487d988d220b4415884124461f62436c0630ede09d495f485d8c4a086a425c62d0e32212c43647f784a217523f0c86b0c591dce93483ba8baf170c33b45b1a17a4132236d1d50c5910ee4c78244878b1784045803904b20ee6051887707390c161388061011600e420480c90f3a1e6c3c9882b01460a6c23442798b1e07b213bc407243d04ee2b4875681eb17643579268819b1764357862c81971fbc3db40c78aca1302062c1bd092204ba005c0030016032c06680c700de47840628fb91f82019c044802d008a00fc0208fbf1eee3edc20480f51f8e04ec13b81610e623ef47e682e10bca127c7e783a124e21ffa09dca4909aa133c09d8fce81eb019c44a84d51f9e0b8413c40c5818e01bc8f080cd0196002c00180c50c36022410d802d008a00fc020826f01ea0ee421f90b3200e226c18281630e6e42da1dcc00300160334063806f23c2032c0628089005a011401f861b043609bc07a8041148a0ee413b87310e6e017c137800305b20f1421d8f85253a400c852808b093e03247e1839a88770c045fd43c5a13205848024277887609dc1708733098a0f1480590d521a6135424f8c84878b133c0b18c85092e404213bc2772006058c84f43b980be429c7c49007060a022c4a58733019242fc3ce849f0bca21041d040f5a09a412c7c0843f00c6022c2048df101910316063806f23c20334065800b000603d402f8089005a011401f8041018a10fc52283b9078a0b8423685b11f1e42b486c84090ffe1af491884688b63181435d83bb244621a439a862d0bb61774858446d887611b48668163201911b630286bb0776203c4088841105e11b42ee8245073e14247c6443ba00a058c85543c5a1423e142eb9098877308fc0b0900c818b017c85c90a71f12401c1c282450812022c0798801100a1e6c3b58795117a265c051813d051a031208dc11b0201091601c91b881eb01bc8f08089008a00fc8e340c7819a002c07a8fc9018e3ee47dd8fc1048a1ccc7e683b90e6e3f121dcc61300ca133c1de881310961cb493c8fce848b3eec1128fbc82771cac7e240c781ea18ac06680cb001601fc00183c5070e10fc0318773208e039c7c1808b087609143f087b5148a1fdc063879d0f3e20441dd83b90b62133c09d8771006e05ea3fbc08b00c610fc1c38139027a265c1dc880f10221dc43cf882f00720324844829524a6220221dcf830116018c001843f070e29140b48161211e10ec8004773800603341e290cb102e1ebc30980630ee5119e2f2839e878b032c001800b019a03d47e4904d2116017c0f8827108ce42cc55980e7216e3e2444d808b02d2058c84d90070e66010485f83c5214e0e1401c922710021e6c3b587df82720312233c0f51f92422c138800b209a017c00180cd1566039c85b8f890116252c064879b1056164c233443b8992422495480390d7a37d42348139027a20b44cb877081eb03d406680cb0016000c7e580e7087610fc956443b9bee017c956898b08761f7c8488f830c0a022c35d83bb10221e7c41780c7019211a409e828d08024aa42058c9116ee01148498667075910ee52484d5099e1f7c21d908e8fbf017c42e90cb102e1ebc3b9c271042910ee3979096860b426c0b0900684ef05840b4900a819b09dc06680cb00060c1439b82770006032c066800b1f720c147e4843b09923edc9308fcd1f823ef416c8161057228aa182d20724b6480213bc0cd0196002c001827700de47843ef80890f1a1cc40168045007e1dcc39b805f05b231f444e8387079640148588f8701e6058415c808b06fe22d418287f70019227602f8f89200e42fc853808b01e6058415c849f070a43023efc27700de478406580030fbe22b213bc0cd04ee1cdc44e48658c2609c44324f9386420be244ec003019603347e582770016039c44e8ab307960e1c02f8f93210e42247c192610bde132404590952452400416c849101e600dc0b082b92183044c45a87a69f27000c0668fcb04ee002c073889d15663e4c1128c7c9f27000c21f8387099207c402f8271044a3e14801808b01e600dc17bc2f701912ace39b8ab28f471e8c064494b8802102444090a6913b411c11287372091220602288318bde0eb213bcfcb019a002c001889d00be20c442e88812426039c13b92ad011609c4114843f01921e7c40883bf09aa1cbc86c485d8c0e184c85c4831a1160f5484842779f1e0f547c440cd8196000c13b80cd23b23f147e483d31f8109de9528276819b000c13b80450016252c7e5885d019a017c0738f9301161cb41e283d3087e423c86a861304e213543edc0c9257a0efa1e2c72d00be42dc84582711062430485e82150fb6493c42583c5200e12f493c90be9063184439690c08f4711ac3d188309297000c065894b04ee496e022905580e20222829c4d521a9414682884cd20a937de823822920a531f684d83cb2131032e07380ca986314ec2d04993855a04024c5c881214208a484340cb8336032a44bc49f18e521fe2d1839c8ee741341e5904a85ef1e7c3b940cb8196002c001827710fe3ddc7df8fb91f8a102417b8fc1099e31d40c68fb7093237dc64248958072))) (q (q (ReplayFast.packedGroup 6 0x6b41c6802b111a0cbc97f8d7504e2245a98ac327067209a498981ad035e386c98a802b03ee4c5a98ac327067209a49898e1b262a4c5e10e8dfea62b16fc10753138a9606b429c81af03f200ac1c685bf086e4c4c6b09315041e37fa98ac38d1cae16fc3108255124e10247449315212a3aaa98ac38f1ce60e3472b83cf12414c4e29c854b071a10dc9898257124e4c5c98a9319846a357298ac5390a960e3421b8257124e4c5c6a78407262a355a98bc257071a103c2058e49046a394c98ac6c30d6a24ba989c5bf071a4c4c12c8927081e083c6f75313841e351248bc1ad035e245c48a802aa623095c6a2530f827a071a387c56f06c21c3a3bbc4cd0eee49f2986c2cb04194c2e04e81b8a6131a2c8fa46658cb219942ea530788aa154c04e81b9233e4bca982c5f50be612fa981c3670aee4b848ef86f925e14c063a6863f0a994bfe0fd81f905054bf62ab9206a5f704a438584c4a5f3053c0aa802aa5ef093c14452f5871a0e4421752f38aa64b22978c6630cae1752977c6ff0e1a1752976c57b18c902de2fc84bd258602dc0e052eb8afe2c6a974d1471eae0f448b452998d824a62973c3cb07c63caa972c5710e064b82971c493083148ae2ad86eb0ea648ac965463d8c7a0ffa970c3670eb54b2e23e84ff0949100e2bb92ca851714b420184a2850f0a2c1968286a5bf19a421752dd88fa1fba96dc84f05094b662458100a5af14cc27852d58bee083a8dbc351236e1bac3e088ab259d4b4e2fb820c83774b3c3c181baa59f19342af8752a5970d9c8ef52c987ee105a963c7050eb5491610b9244a57f199c32d85d4a4c70d9493152bd8156029c01552b5854e0b5a959c70325394ab629e8434a553092406c52a58bea4b0a94fc54308694a761b292878ad21d6a93cc3f7082149c609084c2a4c715a490f525f8bf20eb292ec21701a20a0a92dc7c11075495e24184ee889f0fdc227525382420b5a918c0750055487e33591dea42719b40598268a40f042c0db5201866609928fec483097d476e1968264a3b3193457251c786ea0a228dcc47d09ad0ad615a825aa36f0d2c2ac809d022206ea8dac0d3051146ce45491af8c2a18ca8cfc8230f7946260218088a2cb17ec10651358f721ec2883c4c3097e4376027889ea1b3013410550d58be20832865c07b23ed43060bf9242a17f05bc24c803b23b60e7a85ec5f12167010c107509780ee21ba84ac6c30c65119e24f8466929701d44a544e18bfa13827e6c04d1f9942260239286a10b01342fd82d10421414e02583aaa0a317f402883b0a09b063c097504b809203ba823c0f9059204c2270c0512585137627084dd0a994116200909c884f17f421350078b3e14927f8c5ef084d12f602784bc884f012c2134fcf8286132c8f14fcd8be23f0e16482109f8301ec8ff4fb387f619027bac6190c653b0615382f2992301dc8ff430599223b048d98fb3060a3dd411e8233226a437402891650e6e0f9c8d74fb39d8246cc016800f060a3dd4113823d0466441c89a90dd05be0134842904500b2057c07980830f0e4adc0a184cb241646242678737235d32461828f7519223ecc86e83051eea17c4108830b047a44d27d9c30504663dd2760c30504823dd26f8c6270435324612091b280af00bc02b43b98c160174017843d24c60eea02bc05724c61dba182c0e71be20ee47609135033e0c14022808900de441c114873723650c167d98c91210a45941c28039081203847f8808b00be3f04038806f2312441c1e5843f06093f0664890851f660ee47609135033e37e40449045008603cc86e81ef04aa1dac3c880a299230ee492c804319224372760cec1044a441a760cec1047e46ca761c5fb04213b067618ec11f6e08c486e4f77833602226fbc2a706ee0bca1dccdf700e20ee486e80431eee08447c7c5b923e93dde6fb80711eee46cc1dc90dd00863e3c0444fbf86ba47327c7c23f061244d27bbc4391bed051e0a381009bef039c7bb83b921ba010c7d98df704220d747c74df7a35e46246fb91b307b218141dc90dd008617f42fd9165236e1cfc01c92271002488c44e8fb921093e3e7bb91cd04d237dc8d983b921ba010c7c78229220d3e3e196833300de022410d830905e6171c0a287d09bef3ddc8c483b921ba010c8d78ec31d8217c4108835d1f6e441c30980691bee0f341e99165233e427407180e908ea11cc7f88fb3239a18cc138808b0c2a46d422480c917aa1e7c2808811077d37de6fb8f8f1be13ee6036818701113e3e1dc90dd008617c41088f77231207dc0738f8e9f6f010c0378c849f1f10fc031835d1f6609a40458333049a21b48da86150c661a5c43b9165071a4b0c2ea8f878e16431a7bbd1890772437402191af01c203b40738ff1233e3ecc03183d3087e3ddc8d98f818be2083a7bbc6050d760eec43b881122ca20bc929909c9bef03847f843b9877232448424df581ce10d21dcc0e70771265e21f91fc877303b41dc81ff235e3ecc13382551bea41140b18997033208c489a4df5a33e37d40388045075d37d609b91af231213cc26783d316ed265e8cf899714190ee68b2803d0bd246bc07080ed01ce3fc48cf8fb307be0954204808b077137c6076919e99230874118910705be44d2642c61b0be231f610d8211032a083a559c5fd042129161968268902717f410747778eee) (ReplayFast.packedGroup 6 0x6ac2288107072a0e142f0840f086e248c5418af10b3e03945c38cff0afe155c2ca808b10aa028c3c8879510de201468d83a11cbe1dac23f87ef0c6e11141fc4107864e0ce413488f90da61e943af8d5b04b200b49988d1703fe07bc0278d03141221bc68d83871cbe039467f808b020d397e031932e9b7f08c411a8d130e6e349a504c5e304b2080c11882350576344c69387331a65041e6818327066a1f343e7876b0f2a03cc04f8d070212041408381851422282425982da8ebf356c2a58539008a10dc3af933101da01140208da504b224a411a8dbf1ca51d7e29c854b008a10dc020804304b2103c6b4840f0a72152c21b8327066a21bc5b88da7079e36cc39882db0e6e1d7a6b4c045008601046b481a91506066c507810b021a2d4c3858b829b7f011402180410e6235a60d48a83064e14e419a854705b6131c5a981111705356e2a5853919f601140218041086e4c446a282351aba35a46df89290e6234fc6a785390a8e356c2608499170536fe69f8d4f0a72151c36191ff1aa61cc46ad84c10d6a0f3424c8c889ad334fc6a28d4f064e14e419a85471ad20b6c26393388f4b1e941208d5d064e0ce41348233047a35146a585f10616083243cc1af0356036414082271a8d1e9636988f90f4a21e46df82411b164c8c1408e23844e385a6dfc24116b2394c0288b8b846637f25acc3d1078921e643782411cdd1e9611987a4909b213473383ed1cd521361eb83db1d011fb636186b517551d7e29c854b086e0c9c0d485470ebe131c3f68b5315062e2c5c186eb022236fa3f6c40f125238a472f8da50d860ae45ac864716b51e963d2807f263a096447c8327067209a42a581ad0a72151c0d7888d009a17c421b823d0fda4c3426382271c0e367c711840f093e2e0a3f6c2271c091e9611e86d30c2a096447c8327067209a410d87ed0f4a1a2485443c5881e0f123f6c327067209a42a085471bd60b7c1708dc31c061cdc6fd84f109a2059c1878a128f4b005c1938335009a17c486a92350f2e1bf416b4797866a151c17093428da723e400a8017064e0ce4134854b0a820cbc29c83350a8e213498f8285266e08cc120823d0f4a1b4c7008eaf0f2e38f23d2c3350a8e35146ae8d4b0f2f17c430d82e126891b4e29c854b11f215042a3884d06720cbc98f8285266e08cc120823d267a10dc34f8289005a005400b832704d2096436993410f2e103c6488e428f2f186c2a085470f2e38a472182df05c2478439b84f08f2f09640d58af103522a0c34f81a30bc21fe443c887b0f2e1e943f683a1267e47d467b53419ca6103c5c480e50d951b4e3698e530bc21fe420783d110e721e43d2839c8da7182c1c382590c6a186c9a08deb1c5217c42f087f9081e175443989230da61db29a0c61b066a151c16f82e1268217c49a2c5d526874c3436f53418a820ecc2a384f71bde370c701840f09aa2e1299ec015002e0cd42a380511bfa4d046f5533786720cbc98f82850a7215042a58547109a23e400a8017066a4cf499b8395266208d41188d271a264d0630d85ef05c2175439986dea66f4cf467d825919ea0c9c19c826911f20cbc98f8289266e1a7c016854b034606a429c81ab086e345c2f087f9081e21e443d8a8315e21e5c3d287ed07424cfe2ae80bd04de028c1508b81011e0dbc1a3858503961f143dc8775092a06da99ec339065e4c7c99dc0e105114ce624f82bb16a94cde0708d2ea6634cc402880451a154cc668b80431bdd4c860b5815f1bd60b7c6e1531fa63e4c849989332a66b013c6ce53339a164c74120821b0c3637f2998d321263e4c7411982350436186c693532f81ca33fa990d31f2642351411a821d1aba4cac6a353218a72152c47c8045086e0c9c19c8269263e4c44022932f264237ba997c045046a08745c6840f1ca64cac703532d81b2480a995c61b04354c7e29c854b035e06b4446843711f2010c193833904d24c7c67d82271a8e086c30d93298482357298fc259263e4c862078b8ca63f345c1138e070436186c75dc2411ca5249627282f291f30c9c19c8269262623e247dc0e5051123e647c8327067209a40d6832f035e4c84988892511f60a2414281f900560e3498f838d1ac237fc72b84091d12038c48bc2331a5523ee98881ad035e245c47d8ebb04e6386c0fc802b0b8e086a47dc917035e06ac06c81ad035e4c940fc802b071a23ea988d32726223582990c8f9064e0ce4134854b035a0cbc29c81af086e0e3401581f9050a4c8c9928917264e4c846b0532784aa09646ff5325a64a09d41388e1ea64b152c2a085390a8e35dc1399202a64706bc0d580d8a643351c69d8d4504e2095c48b5313835a06bc98953179a8e08741148d451f02357298ac21d000523e698a8327067209a40d681af11f2095c12c8d452627083c0fb85bf005523e6193833904d24c4c98a93170a72152c21b88f9124a4c7e0728928924b06b40d78925124e00aa494c9290816101c6a749299aae103c72448f9867206b419781af03560a0c48b88fb005624a447c931f124923ee0d5892b124e23ec98fc0c31afe103c69d531da63a08741198d0ea63b379c1138d0aa6374c6c11a82291bcd4c6e6fe821d1c2d4c5e193833904d206bc0d6838d00561704989854b0a720eb421a93170b92170411a821d212a385a98bc1af035a22346f380e5035e)) (q (ReplayFast.packedGroup 6 0x2ac45b88989005601341028db317f2042c088808324660e6a09fc1ad035e10245a58e52811f1ff40d681af23fe349c5a587fd07f247fc7428d27035e06b41c7879703f200ac01686271ca60f8c1198dfd009a36cc0478dd900b203cc0af80830f0e4adc7e7408f85be364a046c05901e6057c04187890f0e1e2c4208793256e1fa41ce839b014602940a1813f0542169c2d5849d092a0444047808d0362160c1b782a5063d4d0637c86dea66f07e4991c5eb066a151c31d85d50e661cb436f51f382be377a5e2c6f90eb51fb612a8b708f2f47fc3fe87ec87f32f143fe83f91a4e1e5c19c832f23e60a241138df11c2d2f163fe83f9178a39ba711c1ad0352013416481970255364e11e8e3697b70b7c6ec4bc58ffa0fe469387971d5e35745e28e5307a221b40728d8a978b06b40d78b4b911a2e2a3f6ce231a4d0fe63cb810706720c9c2f586c507f2098c3f686331a5e06bc0d6888d06720cbc30d86190c2e214c6878285009a09cc5a5873726812d2e6818d371a36345c2a085390a8e348c27684c1093213345ed47ed969603943cb87ed0c3618645b1c2271a8e387c705886d1aed2d2e0d781ad064e0ce41fc8263111a041c36285eb16963dd49134b4b864e0ce41fc8263020e1b140d781ad111a17ac39b86330c3208f471683d11c5128262f583270a7218cc2e18a08968700bc01a8d4e87f31e5c19c832f11f60fe499b932b044e08f498e90d5062238121fccbc526461e5c08383f9266e1b140d481ab08e647fc0f68b6316962d0c14d8bb696970a645a6876716952d8e0d681af264a07e48548b63051e0a5c497934316f52d8e99281f903564d141488b6315da1a140618d92a68b06b40d7897b18724d0e01592270322014a99fc233047a37aa5e2c1070d8a17ac99f867a88ff1aa45e243f98d8a17ac29c8547084a43741d4867d08fe0fe299bc1070bd61b1499b8679267f170c3195337a67e4cda9a0cd13064e0cbc1c186a906fe2eda99fc327066a43549898705009a4cf618582d6a66f0c9c29c8d0b0462344c399875a8f2f041c31d86c1255e1e5a913d22707b60f4472652279c860f9c73551af806600bc6a24797820e46bc3fe8d270c76089c119823d1c2e37f471b81f90c4217dc9898797002e17528d7c1070ffa46bc91393370c42388a99cd22309960ef299bc6c123e14cbe3609292a55f185434652278c2a041c36083270672098c2fb8632a35f1ff408386c1064e0ce413185f7235e349a72fce5f07a246bc7374e5fa35e394a3fec107067206b419381af0ffa4cbc91392af111a098c72f52af90de4cc41f483dd255d4cc668d83cf1a2d489e99787fd2662347c1ea92271a354cc63fe932f07de0f749138e66a65f09048f087fd067206b419781af111a090468b83cf1a3647cc14482291be2343a8f9c339065e06bc0d580d923e60b723fec2410ff94abe4378e429cbf17d472f5227a12e03ba2e5c5cb0cfd1ff619c832f265e34bc3fe80e519fe0a2413a8bc68ffb1ff4997862b0d9d1ff69978d2f0d4a489c68b87fd1a4633ec99892af1a3d4cc60728d2f06720cbc67f828904ea2f12436c08b089221b2997c1070c7633ec9138d170ffa348c9578d1f0d8208a4687931f8c421a32957c6b90bba0914420886b0c5a17fc30186051a6e346c27291e2a44f06b40d792268ffb06b40d787fd0482345c913c88d23c308d46854e5f884a4a621dec05d07791ff612087fc913b06b40d4804d02591ff611f85dd19f6344c01c82350452342c687889d0ffa489c68190851a6522761708d370c0613e42a0854710022104911886b0c5a1a94697862105be341c278889d23c6346a6d7c63b2469283e2188a0e901b20343ff4d5b840a098a5c1c1ad035206440964b538bea10941d64a0f88122622504c9170ced1fb63f6810692471b1431949178e621d6a47cc7030eb5214e0d681af255d1fb636287cf8bd618ca3d2c28501b11d7e29c8547088231ca23fc3270a721b1421287310eb619f21fcc7030985041e47c8327067209a42a58539020e35841fc84371cae11fc695804326221d7c73987a51b1e038c744840907962dc23d2c0ed1ce63a241e5843f16e51d7e437810711f211fc69580431bfe0ce4197821d046a386c755861b0436214c14446d381da3a2223fc107064e0ce4134847f0c6f0904755447f846637fc2f8823d041a0c2c71d43f980a2011448b8dfe820f23e4193833904d21b4c3d2810707f2151c29c8045008213042a584370086356c12c8637081e2e0c3af8daf08fe21bc6d3475f83522a0c1938335021a04445078b5303320b4a31bc5470a72011402084c104b23934076892916e22e0c2858087141d0fe60838327067209a447c86d30f4a356c12c83f90c6e103c99887ed046a349a31bc7a50da623e4193833904d2356c08383f910de346c6918259005a11fc9988d17009e340c50487cf0f2a4cbc2f1c08b014511fe2a58539072a0f3421b8b7087f3348c12c8327067209a42a585410a7210d468f840b0b42164c5c34107864e0ce413488f90da61e946ad8259005a152c29c875f020e10d468f86b7081603bc1fc93311a2e178c0278d0316e2425c5048d1b0f9e0f544228d270caa430c25987511a650fe612c840b16e2425c1e58d1a820f1e94193833904d223e4369875f19ea13e46ad8259005a152c0d181a90a72) (q (ReplayFast.packedGroup 6 0x9b6084826c854b09546f7426d864e0ce40528263020e152c29c838d0862016c197828304da0a9499287a92635029602d802f020e152c19c81ad065e14e40d781f7111a010c218885300560294084828304da0a9499292930d2e1afc1dc8e171aee381c1ea843f00c621da1dcc2710452362a152c93d1282102421f8d7e84db351c69d813f887e09c44a0410981c200ba052c38f005e354c721840901c20e3c7058339065e0a0c6c18271127902660fb80430055016e707802f035a14e42a381af00b608a410e82251d0a000c71881f7111a010c7e69217005639246d58e93098e127c4a28271011f03846c3405b86720cbc0708282805f0ce419781af03560fe402d810907f200bc68f808f1cce0a943fe809900ba06b40d78233047a000c718888d1f9a0b7c1708e491b56374c74b83d11019016e1fc802f1a3e041c3fe808f01321afc11382331c1e42a4001402f827e0a9401787fd07f2023c04c810704da02941dc84091aa6016c04643b99c8610f421f8e5b1afe18ec35f86150d1e0a041138e06814b00bc09f82a504da0fe420087fd011e0264083854b067206b419385410a72151c0d7888d04c61ea4052843d04663802046c08d1aa50a960d681af235e22345a1426d827e023c1368d5307ae0fe43fe8099054a182c6b2887901dd0a9602e83bb044e08cc11e88171a8e35146a5878f1f9a0b7c0418d3f02be350a136c13f005e10043fe83f9011e0264083840904da390c1eb83b90f52089c119823d1c0e0a946f743b98ffa0fe40478099005e102413686bd027e390c1eb810706720c9c1318c810d7e089c11e8e07054b38a47e682df077109b609f802f011e0ce40d68327035e223413181af035a22342a585410a72151c05281a907ae2dcc04e8acc827f00bc20087fd07f2023c04c8107067206b419381af19f6346c2048d17111a098c68587a904aa34bc21e8b92805f041c3fe83f9011e02642a581ad0a7206bc0178cfb027e342c44684311a2e0a941364007879600e42348877105a001c3c980a2854b185435f863b03ee346c34782a5087e33fc1408d0f0d7a26ac991839b844a344a152c6bf0d7a328a136cd1b079600e40d781ab1a5e1aac21e860b10da125467f882d10560364420887d04de09b41ce413f805e33ec0478d1b0ffa0fe404c810706720c9c2a0854703fe09541318231263a344c0fc861b05be0b8468384f71a6e13544969323171e10f469741098f4a03ba017c08f0a9606b42a085390a8e06bc01783d707c6390c44680a584662292017c3f9020e1ff40478099035a06bc0178d5300ba089c1198d471a8a22348548b431a9e1a5c35f87d9011b10f46b2405b887e21e469d402f8466016c01783f9011e152c19c81ad064e150429c8547035e023413188a500ba08f498e933f021207e416f82e1102e370c27b8e030f1e1354041892d170a4c8401593352441023602d83f90ffa023c04c80a5035e06b44468e4319ee00bc0d18227047a382c716861b04360b7c7e690a904de37446d38697011902961fc81af035a223402d802f0ffa023c04c805d054a203c408881710821e4c417878f0bc602940418227047a057444a843d063e0e6c248810d113a04fa18fce5b063e35fa09fc13f1b3e252c6b742a587f2016c3fe808f0132041c11e82a4863f252c70342a580ba06bc0d6888d005e0a9418f849d0b561bd41dd887f1c0d16ae21e843f0b561e1e31d86150ebf1afc34645ab8a960ce42a0832f0a72151c0d781ab050a4cb224ecfcd00ba06bc0d6888d005e068c30d821b05be42a413786970d7e0ee443b843d027e377c67c808c8773396c6d28dcd02be0ee218fcfcd00ba06bc0d6888d10161e3c0418227093a0b7c170831f1b9a1ffc731449d82ba06b40d58d9f02be3714171815b1c4e132c30783bc863f0174405878f01060b7c18f843d21521afc8f9813e863f1af43ec42a580ba06bc0d6888d005e38a41138e05054a1e244168083063e20143ca85e31af6252c71e84958d5610f4234431f82ba06bc0d6888d1c5206ac1ce839b0b4612441de889d0996368c0ad815f1b910a964208793073a178c2d18d7b0776252c21e8e3c80b700bc1fc81070ffa023c04c85eb0a9606b429c81af04a6095402d87890f0e1e2c4209223105e08f4084888d08621ea40d781ad111a4c4c02682a50d5611a421e8e2d1c86369c98684671cf50a9672d813f1c7a119c9868ec48213152c2a085390a8e22946f5805d263a0b7c1708dc30ffe380a02dc08f0212017402d80591c16374416f823d1c59042612a802f07f21ff404780990106089c11e81091c1637cc71682df1f9a37440af8da682130a6c11e822704aa0fe43fe808f0132041c0d681af054a11a44159223077617fc3058109071a22346f38e01266e37aa152c29b047a089c12a81ad035e10f421f8109111a379c7009333050235d2084c25504a61ff41fc808f0132041c2a5853908621ea4084813f9c0238f47e68dba821305b408181a9156231e408686bf0ebe3a8a04cc54b035a06a429c81af1aba349c7428e6f005e0f5c1c3805d027e0a9412a8dfd03ee22342188e531562261c4c48099005601346d981090f12020c113823d02be385c5ed8e36821321043b8810907350a966ae8d271d0a39bc09f805d07ae00bc2a581ad035214e40d782331bfa07dc44684311ca6) (ReplayFast.packedGroup 6 0x16840f9c02f035206ac077808503d9071601786bf00d601d40d8800c836706b40d492728363089c1208e1683471cd43ad4113805e003c1138233048237f470b8d5d1d56204c03a807d1d76362c5ac8e6e81ef0034017800f0a960ce42a0832f0a72151c11980f71f0201d403e80ef1aea22943618e01051209d42248b46820b08f4702400d822600bc0068cff00ea01cc68782251a261cb40824143803a007c30a9322822700bc0068cff00ea09b46874105865e0cd417c400d805e003468d807d1a1e09b4017800d1a3601f403d832f017a0ce41418d0f04e2050c0f88d0719f6022c02a800f064e04142f580f704c6044c10841438736343a089c2b30a72151c39b8fcd0596348c68184c31a66126c0798163006e250c084c7a702250416017800d1a3601f419c800f064e09a407bcf81263900360848d23001a03da050c4050fdd003605e80ef020a003413a8d2f04de068c69386210212348c1d98cfb0286345c99880a1078a4a4c69541a3805e01e4007801f06720c9c7c082a504d1050e017800f06720c9c5a98269102603de6df8d0a8143345c36086c31a56349c99883c4801b00bc0828217017a03bc228802f020a01e468381091a460e1c67d808b19ea01540d1859f01ee05740ce81911a26340c079803703621dac00687710f22493c3ce80c9088e11140d981430aae154c05041438b2a050c42a41b383ce0dfc5da41438fde134c0a141b1834606a40d581f303ea23744a388fd036206cc2bf8595038a050442a40f78212348c2cf802f020a01e46838cfb011601540d481ab03da0df407b80c90f3e204418f8d2f0c16287c57f813d077d0c7e017805519f6022c06487a10fd604143108469252633ec19c832704d234ac12c8b4681ef0424691859f035606a40f6837d005e041403c8d0707660e1c67d808b00aa0ce41938447088a11246978621063e340c25b86c108d209a469587e704b2244c07b44b799f60ce4193929304d234ac12c8a0702c20c34689431f8b3e003c0d48b8324ea12dc2488d171a6600e42f2831f100a1e543f48469252634ac12c840f0bc511a634b86c105420964695431f9a2e0e7c1d093310802349c3618478820b33ec04580bd005e015419c832f1a1e0a0c0778865089234bc18f869081ef1e4c2288cf5034600dc3b880f7013e0284129825904aa10046958d0b0bee4a6207bc0f7036604143f78a2110aa165218fc6c304db08a46934109817a03bc017826d1a1e01e468384cf09f215042a383b309de33ec19c83270356042413782751a5e0c7c1348d2b04b22bcc0618b8e863f188499742a58c76188419783350bd64cdc91a871d05e50426017826d1a1e085c01780791a0e133c27c85410a8e0ecc27781091a5e11245e94109805e01e468384cf09f215042a383b309de04245e1426d89f202f4017800f06720c9c19785390a8e084c1388283263a08a41128d271a263e042f88fcd04d2084468182cb1a66130c24d80ef0d8a2f7414f8311176504261ec8d270d861a42047c6a5133502361bf8964805f016c076802e80b7041c02d808d011e04242d58e84821300bc0478107021217dc0218211047e0c2c71841098212023e017805b03f209b4347875f011e0f541f08e42811f1d7c347805b011a188410d826f011e1a0c01781f904da084c1528e43063e1814031808b087e4b02152c1af035a016c0fc82a50056023c2a58539005e09b450742a58ebe1a3c35d810700b600bc0fc826d011a16ac4a5808f00860a942048245100a20bc23482351aea10fc6f9475f80b6023431091f4854b010c152468f820e016c2a58539005e07e41368431011a16ac4a5808f067206b419381af1ca61024347838f0056010c02082631bfa36cc12a8d6916e20f7c74d468f9b1609b47298e6f079610fc63845ab8c424a42047c05b011a1884083863b011e1d7c6ae408f80b602344a58d3b005e07e41368d4f035a06bc1f0808f008600ac1c78d53087710fc4c8408f846a3512046c789005e016c0fc81ad035e0234742808f071e00ac0218109846a000a047c789011a3a14746802f00b607e41368e491aae399c1e7886d011d0236017805b06720cbc046804310a61a3a046c02f00b61e2408481f904da0ce4193826323de152c29c8431011a2e0415284090f150a9672982351bdd023604682a508122dc41e583e11cdd0a96721843d1cb5042612982a5021216aa152c043262504260fc826d054a04241f08d5d04aa37f2084c1f9087647bc084443b84da0a9421d878ba632351221dc255081237f4700843b09291e26017805b06720cbc30d868fa676086a2d5cd57093b095400142a5854a353a1fcc30f02961c8c17940078812001a1dcc10f245504262a585410a72151c6a98255114902966c582711c2d016e02d80a52636152c2a085390a8e47fc084426d835a06bc1c6804500550426705821d1149016e052805b1a8e08746a2405b865e0ce408482830a9609b419380a504c6016c01781070a720ee424e843107f210243f68de71e1e35d4309843f011609c4960449d865e0ce414183b9035a06bc022802b123e263412a843f1ae90ee60d681af07960fe402288530056173c1dc928f264a245449f825511090fe66f78d7f1c0e095421f8271168d0ee6193833507aa0f4c9528dfd1d3612cc25a82551d6636cc16d82bb1231))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c33b8401084a028c72f87932505016e1208b8a801b015c02d800d1a4e02948f041438c76015c19a85470362041412082331bfa17dc052802f003e003c91a821105960b8436f41058482364a02bc1830c2e4a4413080a500b600341368057047a38f202bc05b04c20294006826d005e041403e818300ae42a4362872b1099015e13080a5005e016c006826d020a01d403e818302861cac11e805684db1cb40c1c2a10287016c13080a5001a00bc03c807b00e604140a1826d16c6020418f8183044e382a18fc2271aed060e0178073065e01e419c828308924c940c142a1865e0cd4150861b05f10a8613080a5005e003c7c085eb0422007c0fb83350a8e0c7c16582a0863f0cbc19a82f2820b089c08242a18dbe175432d87ce814b0124052426180b64c7430d82611a1608c468982df00b608c46898d070a8214e42a387370e5a13c46918d3709a21f3c3628d1f0b42164c672426180b64c7430d85410a8e08cc99f82df1b861cdc39684f11bf6380c26887cf1bf6150429c86c5000616841f68593191d015e6e48d7b1c5a38d46a5816700ad06ce02781b281ef1dec42140a58bee0984107405b814a01b402d40a5814a0cbc19a80e7005e01bc17740a583320ce419785390a8e029402d800f00d601bc038806d050637146b88dd1045208741388dd91b86050c7e692171bbe03dc6cc8de3098e11246e681f5893e2f42052c0a5001e00fc017405b81da039c02d40a5814a03b4044813706721504197854700d601bc03882832636050c39684f7001608749928e0f1aee382c713844703e713545e940a581da0ce419785f7242e084410782c904c200bc035806f0506029407b81f3213a19b434841f3805e01ac037831f03ea01c41978339050614e42a381ab088e4c9450f8aff027a227c9528bd30cda130c289831f264a07cc0face0f04523a120f9c44717ae2f542328bbe81ef14e42a392a50e6e130a052c2610592485c2fb81f70a72151c26380f7005e01c4037806b065e0ce4141802f00aa0c7c0f9858f014907ce18881f281ef152c29c84310a8e131c017807100de01ac02a801f04a604dc2a0833502861cb427b86df03ea1a5c07b865b06fa07ac2ea85250bfe126c99282a10fca1a4c10a41f58a8214e4504831103e9126e2a385390982150409b84ef1c26382c7038d9f099e12640b18a5c827f11d4319409981323a2424d82411d56146472b813f001e02647448ff106720c9c13482331f0237fa28cc13f00aa003c28c85ab00de01e46958ddd048208cc11e8eab1bfe38ec2f8868f042118de07584368b57386c31b85aa8a3318dc69583d11ce604fc00f800f0226146231bc0990da5126e0768d2a827f0264744810781d600ba04cc099020e039c6b040999a5602641198dfe822706b40d781f900fa00aa04cc1071ac2026470d811301b616aa089c1071ac206bc02481ad022607dc015838f1ce6026470d8339065e363c141813e822718dc739849b0132386c0898d8f06720cbc05e843f04e20a0c5df463780e234ac04c8519844e386a24dc1071ac2012424d85191a560fbc1f183ed1d56395c74f84c924ee17c419383350e6e0b5c10845198936041c6b0804900e239cc1ea83cb1d56395c7c080b31101126e0838d61009207dc0d681af111a18dc0154099835a06bc24d85191a5601bc04c888d0c6f0e3c72b83cb1ce5146624d81ad035e0f5c1f18e731cae01f4446449b820e3584024851900ea01bc03e80791b1e34ac739843f0c6e17c4108875f1bba39cc2a085390a8e3f3416587371b6e3afc2618e9f09de133c24d8cba8ebf08f471d468f806a3f341658db71d7e057c95184668c6f18dc6954519820e358402481f7035a06bc015838f1ce6044c21d8d8e8227041c06e8d60820f025c0838d8f0a32044c2d5c2271a55146670d8075005d044e0838d8f012e044a04cc1ad035e0262083c0970a3234ac2d5843f1ce601c408345ab8b56386c05e84510a9614e404b843506720c9c0d4832f04d20a0c1388a8b179202745a345ab8a3234ac04b806f020d146605e8451012e01fc07741838306287a0c7c519078103de07b818f0d2e0ce4193832f005e09a4007805501de07cc03780710b1e0a0c2a58539086a16ac7448d571b0e383c12c8271168a08744948813000516ae98b81a90b56363c70d8e73011609c421f87a3168e027454545ab881609645b08293168903de0c78339064e044c13480f6822701ac08340f7831e00bc006800f022603dc9888f812651044e006802f001e03dc9938f81022503de00680f70225134e4c7839c896f01d406c41c58c5a4754122418f831e03940c781c5005e01d4039832f066a1b3c39682f884db089c70f418f84da00bc0078339038a0cbc14486c5035214e42a381ab01da11d423b800d03da06740c7889f098209046c58eaf1ca636cc74d827509320f9c5e044698736111e221843f1ced111603e8df0880b0b84278439b8a96150429c85471b0e480c21e8d8284db150429c81f5038a1cdc36741c586720cbc36086bf005e003c02a81c504da03bc0f9819d00de01c42c782830a72151c98d92170bee083c711866d213a131c18f80a5814a382c1148e6e863f362c1148d76814b0c7c742843f01490c7e11482a51c1d02960d480a51b66287c545810d17a10a961ea899684db1b042a0853903eb) (ReplayFast.packedGroup 6 0xa345764e2d96fa143450c4aeb85260a6457547078df61c1a6d2c56f1b4938a61b78b3a9c4f1e2c96992470865388e1808a689c3f00bc19f4e1b84022fca70bc149042e0bd2709c5eb0be61cea707c3ad0989382e3b189789c0f1ab47ac4e058dd6044477b4e038ce21c043ac4a79834a069c53c41258e16494a05ac57106c602d40924dc982163722700c58b24c92e8e1008ba29bff006c0984dfd8e46056a6fdc35b1be70dcc6e24df186b623e26f7c04d04c537ae38d848909d91b6e31186da9bcf043c9654de3869e1d4a3dac5c524d50afe3da82be9bbf1c8c28a873c9a7f22146588ba50c9633b2442cd3f0c8e221269fcd3f17452f161b28bc49bbb0d9419f4dd98bee19da6b0c34d1ac235c26e9c09307fd35961a6810b1aca1d1a6e8c2af05e1123624686de9b9b0e5c2554dc9821e2b4218fc365063d3716186838291f315bc47c4d61822235826e1c6690ead36fe09e8176913715cc44d4d698e0635a26dbc35b0eb5226e33787010ead1d762b9875d0eb61974337889a9b6718642ea4da58e061d5a5e4c3791791368e29084be8fe733ec3dd47b58f6a1fca6cfc3b51d9935fe2fb8d7e9b33085c14142e585ca0a0a6c9c2ad067d363e12491cd04ca362e02487a49b0f0abc6c1c6fb218d35fe02182109af71c8c0a58803088a2bca6bbc5f104cd35d638a87409ae30d342ae8111036d35be020812a9ad3148439e4ab380a22aca6b2c7bb0fe20af26b0d1d7057d1c1e38385d4941f158c1aa8a0f0851357613482650def012476146f187260e3425f40478092011c16945a78dee169c3784d57801e04b26a9d21d1a65353e16b804d05a9352e67b87589a8f15b421b8543098d351602284329a8734d43a88d2c9a7f19346574d3b82a64912091c1230413082416c4d3783f607e41424d3385a633e41074d2f9152083a695c5f70cf1349e15387090dfa204a68fc74d2511344e0a9814d0055343e1ab91ec9a1715b464742db8e960b6a683c04700920b62681c361258d139e2b684e699ff1f1c67dc4eb02ed265e1bc8996824f1c2c2b8812699f30b4c2fd82d689b7160c27f84da824f049c6474cf785aa17dc44a452d8a160e5c250852d082133d6020812c991f14548e04bdb8b16073a5e8c56d085d2f262c58157039d283e3e08a0e97870dc459d42399e323c1c11c8f20976b14c42604b8f8a8a14dc2604b8ba26a05ea5c0c55d17012e16275817a970715741a38b81821a06da5b9c14924892dc68ed838296c70ec4828804b04c52d662e385cd0d19277e1ae820513bd1c361ae870d0ce21d625a5c23d0482089c8714b47844a3c6a5a2c35523852d0e244871b0dfa227226dc47d09b52bce28d84f295630f3c7a34a8b854e0bba507c8ab0ea5282668a823f1a51281e3a88f36858b0b1419f49df807e098a3fec6670ff9277627f91c8932f1c8c0ab82f2909b15c4426498f854e081c0ca874b131d19561b089428ca719ac24d45a58caa1694329498f854e06541bb874d1025261e385812105b125ee3828788928f19b413349458cd6100a4a1c6690eb9250693384f2927f08648e9493d881e442a494c6431f7d247e29892ac92331d34126833e840f0d74103870905a924560c682d881af06b415491c481ab035c06a49138daa03da47ec0790435046608c812300552376199832506721fda45ac333064a0b5206ac0d50055229608a802a913b0aac36f40f781ee119a44ac2d505ae0134107488d93ba277c2ea48858c922e1a43fc55f0ac62afa3fbd1cf0fee0cfa43cc0491f010b6e155833e84d709ac16d4877867e473c12685d490cb081c133485380960ec2161c2c3067d213609381c08f970dbc0e545478f96151a416c543085d205e09084c490271754406821905e109ae199826a8dc71b8c431480d8e3a1c842ea47ff854e22d23fec35d040e092413247ed8d121a2c2ea47eb879621da294c06910c9016e1f3805a851714a414547e986a24c1a3afc70b0ebd02de2fc80b68b5715ec2d5446988a211a21dcc34f07711f9e22a92f28fcb160c9874747869a481a0e6c073039918e63a386388ef70d443bd449b86c2126a214c35508511f661f3928488cf00ec23347a980da43023d3c353259d1e962f882108f430e3c926479d80ce1ffa3cbc4490d3e182c13a86350d0d044e1c781128f17014440947898aee4b823bdc5612615049609281c08ebf0a9c093933c8da7156c0868355036d1a4e38e87210cc91a3e2b384710b4102de1d48575016d19d638584c289b7136c0e44109811600dc084465b8b0604f40e445ab89f647222a3c3f70ab214ba28cc70b24e1126e382875881230a1414480912461111e1ae920105a910a62b181b8865f19b4134431f8cea1d72150c41f085215320dfc047037e4a6c844413f8c3604fa02bc1ad035e015a136c00f23e9098603980d883e707cc7358e6707be390a0f9c1f31c9a0f4c72441f3879a0f2c74041b186fe25ea0c1c4491ccd050e22486a917ad041606e802e80b705b48fd405783ee012401540318bba0e72006c09900ae00340d8805b014a00bc03e8057001a016c2fb80a5005e003c1078253020a084416582c9036201d403c8055067215041978547048239bc6d98d5d1bb2362c018815f0306050c17082891d5e13dc75b827503e5060e0458e6f0bee0c9c29c8449087e3abc742863b0d82)) (q (ReplayFast.packedGroup 6 0x18c467940338bde17ac31885f10e5a1c9c39580330c6d28662b284be942742641e6909a94233ca41e68f2a8c6f48045b8863719360a6c5be463796e2480431b8a111426079c910829b16b6286404083011e5d29be0018f55046e4482509c0ed03d62dc49008a13244229bc23286b5231929be5d28c2519620804230800294232dc490081e7053638b40f58ba4910b3c2c1e68f0c8c6f2dc490081eb175233b44428cdd0c6e32d422f8b75142214340f38a6e96eb03b48728003122a08046144a11a4022842442d20103d633b428388851423079c53780811e5e08c47884a0d87a242aa442c1e7240207ac6768507240229bc2488b71175248840f180e7142630a4572812f196a043c04e8f7e806718c42f8872d0e4e1cac0198a0d1832124444281eb03ce28442858b749423494c11890d2910b1cac393872d0be218c42f585ef0066283460c888501da2dc45bd864d142231e2525c7511e8642c411b9112910b49ac5b88a4b03d6221428391fc949749ac24892071496325428581e716e9292e284850703ce292a60cca0d006617bc2f586310be21cb4393872b183249ac5b8924f1c4632249038cd70a1a079c530524f8c6e2dc45d5864d196d18de86d856d0c6e2f428fecc790c9a2dea793c3e707b6442411b90a6843f3c9c78b821f140d3c5e3a88f169e4f1d447a18f27079a1c5c7a84c19806617bc31885f10e5a1c9c3958c1903ce43940f58cd69833283401985ef0c6217c439687270e56079c8728c8914c21434929830124423062872c4c50082022400d804103c6488409550db8a8614d425f4e23972e19346544a0d806617bc2f586310be21cb4393872b141932be61586eb19bd2e562c3925696ef159461884be941b28345b8851103d6079c07680e716ee388c9108caf1729388e1808e2314a6285c525820108be000a657cc0b180228c422f850d23192e567118c2296ef44ac88891251f36164c2048cae96eb298453485071495283650985118a2208f411990a28a233c541188f32806717bc2f585f10e5a1c9c9278511141a00cc7828a1381da28460738432941b144492785ef0bd617c4393872b03ce1924919920714222de450685030a122ddc8fe8b7494232e5450a85010a0e284c8fe8a10973b15b425f4b958a1a142c2828b9523fa2e72288c5eb0c6217c4396851103d61d845b888848fa71f4c1d04511a49e17bc2f585f10e5a1c9c2885065a222087c877421b80de086a288c0331e0a03b435e800304624492019c033215e428c86d876107ce00d40b88510806708dc1108033222244cc87283e70ec20bb4288816720c93c167b98f411e2a3ccc3b0803d043e3c8c1768f0502d214441e68f4d0e461c5a288c4970a21493e35a924ea4d7494c86982371ecd434e3a890d2a4a71d44897524f8bd617c4396872b219e08c4895524da19e08dc8954d578036355a5b8c35916e148ce0598266a463455c3a891529ecf3d8c3a88f66a45706d4912c8290b2948861ab8ebb0705481e239856724da16828fec56d23f948061ad8758a3f715442bd9225259515ae2b581c0a383159428991c09f174c1433b874d1f1547ce5a2928b039147be3a3928b0cb54786153830924a5476e3348da4a3ab0d6c4a151c98402000a8e2c619078101d603a932a854b018c1524eb3868e3aca701c3651c0521fe2aa887e8ebf0d7c3af448d869a4bf2158c2b10919470e19c800d0c860c9c13440919a6e024251ad1c31866142451a51c38a1a141c51d51af846a087487c51358e4613b2880cf3d07c23d827e9c2d5097a0b4a718ce311fa609cc7f750c186a206e2859c14b23d5422619082f29d670d4475949878626261a0a3c115028d2d1e5a390df044e3ca25a3c23d168d3fc62bf857b166d3f3e2fc83b0896712cc16b4f8786de196a787c07b23c5214e31385d4885b10b44294ef79e520f3c7954ecda21e0f4488c426b84d60eaa762ce971d373cf474d8f609ce739cc7b082291e3d3b0e2dc91e29d7f30f42838c5c9d770cac19082d481fb03f40964eb7843a08cc78e4ea383ee3a8a759c35516d921361af884c8237121c08d42ab85563e1a757c3e922892826504823d048238e2755c34703713a5e74b915107a245ca751c1fb04c93a7e74b8f3d1d370f3c7a44e9787ba0fa489c4e938bee19fa744c4e10865122e0258434828f122c0a34e8584ae09547d64e8184663cb273dd09d075243142fc82d89cef17b42f882d49ce7089c12090fc98b715542a88c5a9cdf39bc51d850318a939be28484fb1479398e2848c5c9697155c2a98551157909ae028826a934f154c2a889a68b972d2c2e58229047e3c622e5cb4b1e42089479845bd8b7a172a72fce5f1e3e08747884e5f8466089c8474e5b8aea10ba72bc3ad002a1752154c0ad0055046e154811a9ca717dc85941478552051a721d09d1c8539262aa85570aa62b0a721c4c105a212fa43bc35d10ed24f649e91249c7b459c8c583dd1ea92bb62fa83a890a717d442948a58082229404442c795d62bb2161c7c30391090e16382c2847338f41218e43044608ec11c42439c7a090c11682389c873c2411790869c7b38f4721821f046e08e2721d0e304423cc271ed0a1212208ac789426b86ba012c027826a9c77478c2e2848e9c6f01cc03a8a8a9c6b15542a98c469c6309d4138910095fb0a345b34aed95fa) (q (ReplayFast.packedGroup 6 0xfa402ac5fb0bee16e42ee838506620cdc16e8f8f00aa01ec03e80711a2234946968d351a02181c5d18d310c6a09ec3d78d390e5e0bba3d7c1f10daa16dc3d7821490a70e3c19d8549065207dc0748089012a09a401581470415042643188531a5201c47c7886310a634a4038804301120e3c0fb86e3042238640788e8707be066c74e40f183e20acc044815d070a0cec2a483370a8a038c0748d8d1abe0254030802b114a03c40808db50212496424c8e9c90c707dc2f88b7c90a70f9c74e88530786218a492c2271c31218e3978331066e499c17c4853878638e4198833710a608ac70c4853924a1c5a371c74d0e960e3c429464f90ea1b8c32746458c8a001443144b389c212d42594c01809a411a5e8c3cf08cd2ea62ee83e92529109e028833b0652109a5d1c74d06760cc430f909705061a52213c42716a609a2046c38301192df63a6874b071e36ca5bdc40f07392dd6198833705dd2dc66888e0d07a238225b6cb6d1a4a39b41e88e5096db2db468c83db1c8d2db61e683e71a392ae655c8e5107c23a0a5adc4910a492ae61f283eb1c9529be198833705e1299653283d507c2391a532ce69079e392a525ce1100d239a20bfc17f248128663a6874b03ee0e342fe85d49423177c24b84070731281e7388e5507a234a2269c5dd0bb63982237c4070bc2134c237488584ae3e32439c5f923811fe618891ec8fa715b463f84c685cb0ccc17247ab821a1fcc5c046f788ea19b4366463786c215a4963450f8bd21f4a274c2cb0ded111e03680410f5508de0b384cf0a1d087e207803910e61fe20dfd115079a442a019c1bf043e17bc2f585f10e5a1c9c3958447110a00cc11b84e907ce3c141188f1689d349ac9268f668067111c0df821f006617ac393872b09d21c8c31b8fc922ea1d448bc46378ec631941da8c5289d3111c10f80330bde17ac2f8872d0ec613a435a90af20ca0bb4837872318ca3f24267913c89d3087c35a81bf079a17ac39384e91496461a274c1bf079a111c10f87630ec2221431b85eb0be2125c2748231217513a601985ef0c621c9c3958fc909d2486450c8c5c910b1c9c39685f10bd617bc10f84470e562dec0df8ba307ce22141e68617140e402488d4a078ea210e488f4885940e3c12223ca650c6e06fc10f80330bde17ac2f8872d0e4e1cac442829b052a2db45dc844704ce09246c780b30642311c2308a1101d21ad48924a1194de284406f9267050522165328637037e087c01985ef0bd617c439687270e560a6c14a823d04622db45dc844704ce363c0598c4708c21c8c0018b5b01d222147884a6f94de442c1f38f2c94232ae4508910d07a23cba508cf2714212ae688b910907ce3caa101c03d0405299614f821e94971c8c7e44a13831a4b4231bc1bf043e00cc2f785eb0be21cb4393872b09363694701889b0eae15a414f829b16a22d945b48b610a0e0e5c8ab910d056e42aa0dfc21f006617ac2f887270c6e284c61d840309363694701875911362a845f58c3316be30bc0888201013a192c80781bf1f21284e39587270e5a17c42f585ef043e18dc48a82fd0ece292c5098201193e380c3ab856916f1292e39385eb043e18dc3b38c9f1b4a1d5c2b48c869427429484c8497213d245664f849b180518de10f80330ec630f210fc631193a2ae410f872b0e4e1cb42f886310bd617bc0198a130c6e2dc491882370e46292c1818b7514ca140448a8a6114d203b45bb49158e561c9c2f585ef0e5a17c43188033142618dc5b8821f1572245411b4a6599a6261c5324b7585b213f40c68a6494972dd427e8c60846f292c85782371e812dc6019872b0e4e1cb42f886310bd617bc509863716fa31b424887652432481c5b84b7d8be218c410f8b7d130e337a5bec72b0e4e1cb42f886310bd617bc0198a130c6e087c55c8b75060629c25bacebb18b2261c97d8a4101021c8c63085051ece0224036806f15152ae655c863119392ae6393872d0bde30045d4421f8c6230ac3188c9d0e561c9c39685f10c6217ac2f78033142618dc55c8c19043e2df45e88c23056e433c39183e718c22dd478a4c2396f6428c1ef83e7040244947998b6b183f03a41334bd18e5a17c42f585ef0e561c9c318803314261d4431b4b7d96fa0adc3a890ae96eb1314282818d1481087e2628b75060229043918bd1043e458c0c68a4a97a313148d6818d24d5087e26283e7031a087c7b94b75a1b62dec5ba9113188a0f9c2b68bd11e6e03a421b4c198e4e1cb42f782fd17520bf4600c72b0e4e1cb42f585f10c6217bc0198a130c6e2dec30b875122220f341f3911b20123cca5d4d1130e561c9c39685eb0be218c42f78033142618dc5bd83cd07ce2ea255cc631006631b439587270e5a18c42f585ef006617c4509863715720bf45bd83cd07ce32bc5d4c7270e5a185c88f90091e6d2ae655c8c5905fa2e8e8898b7d8ea244425bdd25322552dd6899912f22260f7c1f3840f22523cdc0748f9c95731bac918911309fa0bf43918c609427100c24d8da51c061d6444d87570ad2284c6338c4517ea2dac61c8c59072e080428390aa9427284c55c8c0119122dec63c82fd0222080404e9003037e3e12509ca1305fa30aa509ca13221a2dc665b839719bd284e3918b5b14262dc460f850118452dc61008ba30a0e2e5a5adc32106460f2438b82ee8c6f) (ReplayFast.packedGroup 6 0x152434b81471d3a1a6c0bf886d8482349234dc1471aea1a6c0a38e39141208944368e188d3729942a486970c1e051c08485dd16e21a5c3078147021208b4316886924461e7434d8a0896e318b4434922314121e7448a8dca8d37245434d4a65828e3954428c23f1c551a6e4368dc682ff010c72885dd0c1e042429b8545242e12fc753862d10d621a4420922317a21e746d88dd7059205fa2a4c69b028e152474e8eb1028e39544288ead0e9a299498f8e1894cb051c35a81090e92089471c873519361d4475a485182121d343a480a50bee19dc6958d5f0802094c01c8851073a201453287951c32178c4a58d8c90a304242f28eb50e6a21446ed891514112996084880124461e741138ddb122a34a22a4c69b0c1e04243a6874914ca3a9472e85dd16e23af405285f70cee359c20080390d7215225b8c5dd0c1e0424356862d10d2488c3ce8de1122a090469847739b22396403185dd0ee5299630781090e9a1a343108a6510d208a470485dd15731ae43164a658212488c3ce82291c2a371c48a82411a2124560219258809b01347e1486d808601bc7bb469b82121aa464e454988da0e7228cce65060a103c6b6414781ca03ac2f8843706620cec1448109028e359c69e827508922efa0a3c5f1086e0cc419d8289028e04242a483290a7e14dc2a2869b04d23e04007932b0a32480c72e83c51d791a6e2f8843702121b148548519044e388228cc86d044e35e20a3c0ed028e1b142f8810906760cc421b90a91a6234441428273178d051e27a81471a5913d685e832f86760ca427a41479a3217840a38d351a3217c43a6874b0a6e1d242a281f7065e34e430b872b0baa12fc6928d43092e2722197cd351a32042436a832f1a0a01343d282b31a862452197cd3508ce127c403888b1a861bb20a3cd19021242143988d051a4a1ccc3938d151a72133485f41098212051c28c85f1065e42745b68ab916ea10dc5b88a651a622f4c696869b0e6234d25e9c74d0e921b1433b4a65828e0cbc84e8ab90a322dd45b885f1086e1d343a483d11cba29947308c190cee396434dc69b17a5306634b86c517a63962532c147065e427455c810916da1cd45324bd38e921d443178cf296eb2dd41eb83d11c952dd669083cb1a312dc60a3832f213a2ae40848b6d0a3217c439b873103ee1d2c3a685d506520cc43a489230706299468a8d4306fe25fa55cc147065e427408485190be22db43a6874b0e9207dc68e8e4707c639a455c861b0baa1cc449189f51cfa1d4473a4ab9828e0cbc84e81091a3a089c5b84a6587a208f471544378c2a4252197c519028e042421b84e116da1cac29f85450882167c197852509ee1cdc55c927f14c92ae628c8147021210dc2708b6d06521cdc398833705ae362c532432f8a32051c084843709c22db4398873706520cdc0c2819105ae362c19790a916e911062a485370862029421744378882146402685f1041e02cc0a38109086e110428c8fcd14cb0cbc8548b71044e089468a4437888214647e690851432132430b873c865f152429b832f0f1610c43628436888314640a381090a6e15145038ab308822db2503c3290a6e0cdc2a2870b09861cdc16b432f86760ca419745198a32051c0848a071a5239c41eb88a584f63a1a28cc109028e48bc28c83dd079e306468c45198212051c9178d1d1cd20fa413d8e4689eb03a4134414789ea0424076806d00de0cc419b8ab9028e299428c8e710e560be228cc4f5010a04240768ab914ca01b4037806b003e1d343a581f70a3217c42ea862f11492ae607684f502121e2c50c909d06620cec035806f050601b4194808524261a444528e691b0a383473c844315712296198833b05061a444528a6f1b8e37546b98de1087e2ae6355827117ad29be198833b05061a445378e111af2388421f86ab04ea2f5a537c53f0d220cc40e78a6f1b1236543558273087a2f5a537c69106620cdc50f8eb10c2e0be250fc2710a7e15142248aff143e2f5c112813d0d5638cc5e98e870e5a13da452c3d5184513d6021810909ea16fc1088089071a03b41948337028e299445287311ce2146672a83cb1d0d13d6021808906761524194833709ea29bc55c851919122aca55cc043011204242a4833b09ea29bc0cd814694df03a4071809489eb010c19b854503ee00ac27a80ed0a33010c04481090a6e15140a38ab30a3213820a3c14714de39b41e58e8294df0f7c1e68e68828f391c72583d31ca1042663f8c47008601c4044838f067615240fb810901d2038c04a802b0db6051c7e546db86760ca410582110bee09a227ad2590f1a0402084c10918fe311c643804300e2022427a819b157113d663f8c47008601c4044838f0e9a152419e83290a7e14dc19b854503ee17f455984f50dc61b6c0908c890986485c5374c89a4c22292643c04300e2022443181f71caa17f43718e19044a066471c4c7f8212218c1208e5518cf218c0fb85fd0dc62492623c1f7021234642fe8c3b8dc6344443182291a513066690827b884e1e2a084c38f0e9a152419e853f066214dc19b81f704f61b8c36d810900f60be2084c10907d207dc13d86e307ca0f8460c8c298452344260cc1f7071e1b8c19d8549066e1514021820f183249643c6810100564af404a80e3184708a47084c1984523852452c78d033e0b5a13dc10907ca)))) (q (q (ReplayFast.packedGroup 6 0x34b20c5c43b1b2103d63a687490d7e19da041c49901ea101c20480831d5a02946af4083800e126407a84090e9a1d2c3768083014a17dc34d8d3d246a10fc4dd4083800e126407a84090dda1814203818b0d2e0424041843f0ee5062e02d8441018a3ab437681c481eb016c220810901ea03140c585a51d59062e02d844101ea0314003810906760ca40e286ed012e09a40c580431a5d062e28c818a838b1d3419d83310d1a1a44310828281eb001c24c81090d2e071417480a51abe0c143768d3c810718140848d91010608fc6be82e105be365c6b980f50f391bb64a5869b0452090406d8d108d3708a46a443058bba18149348304838b016c36884990d2e134c00381090bee071434d8d8d1296386234dc49900b6110429b8545044e08946948e39242e013475a84c71b6a127c65544d380c610fc3f540839b1a08a46bc40078932016c22081090e9a1d240fb80070d361a5c0418ebd014a17dc33f8d670812134c75881c58c0a17740e244d38e96262431792be8107001c24c81090bc2101c2698d3100ba00d41ce880b10821e3c43586ed047a089c0418e3f1c423f3416f8dbd02be3782376ceb10c0a0332269c499080e190c34d800700b61104365810906760ca485e8c71087e134c6ca469b800e016c24c84410212031475e84070b4b1adc63c45198d5e31e2269c0db04d1001e02d84410932134c21e8007021215240628ead0d463202062c74d0e923762003c05b08821264269843d02121d343a5874903ee1a5c28c85f70cfe001c4c892be800f126421e80a500b611043a687490bee19fc129800702121694204823f048208a46a68cfd1a92013490b80430c4a03146b582111ada191615989128b4b10f402d8441021231c2003c0071abd146602d844109321b1c269c43d02121d343a581f70be214642f8843d0e9a1d2430d862f0cee152419d8331050a134a2a4c4070d3a328a269ce1d0d5609cc5eb449980b61104084874d0e92392c24c8e550be2134c72c86770d7e397421e8c8289a7126472a805b1c961d3426986970d3a4abc72e44d380b6392c3228e5d087a191472e860b00b6134c7258441021231c42a4840b1106354440a83bb00ba1692322c4d30c86126472a85f10e9a0cec3a5832903ee18542ea8017041e09a44a58e09044e169606d8d188a93126472a85f1021207dc2a485ff0c2a186c72e8e090c6a4a5a2a4c74d0e9614664c885d489a7126472a85f100b6392c08481f71b0210fc28c84d3102114663a6874b0dea1dbc7048e5d132248d2269c43f0e9a1d2c40487971cba18544dd85d48933181402d8e4b021208fc12082290d7638ac68c8e09242e0b842698e650c5a21a4911879d05be373a1dec2291c110c16031843f247d00063a587490e261cc4393873305663a0c74c8e3309320002174c05b0da108de073826882ff00e45bd414781ce358a062c407081236e40528d4080b7031427c814702121d2c3a480ed02fe3954694805d046e17ec8428b8f1b6a1c4c02d816d09320b2c0d087771c723ae411582ed1c3108de0a3817f1caa03b469480c502123ad424b87d91002201c91191f905d208dc75c8ddb05da24920bfc0ed02fe065e1208d1882ff051c06284f901da1d2c3a48a0902fe17ec842819385962e3c389417f828e031407684f90c0a28242ee81090e9614dc2a284bf02fe17dc02682411a6a341424b822908ce265468888411b5e21ac4488d3082ff031427c85450a6e12fc076810902fe090469a417f82fe062e1208d2c82ff1d2424b8751191500060b784cd00021dda062c0ed018a051c50440c582fe062c39a80c50e5e3b22062c18b0e6a05fc0a3810903263ae4732860509a603b469c86b90c5a21ac4208bd1252a370424881971802051c75c86051bca03b469c8e650e6a14dc2a280c51b82131c24f815f14c503160768d390e6a134c084804d059243642fb8253060a1ab41828e650ea218b443588751082169494a80c50a31064e397818b82fe051c74e8ea90c0a062c3948ea71ca23a742ee8109032636c4233884110d62ae20c9ce9d02121d2402685f71d421ab43a88c9a83173a744368e51021214dc2a28043242e12fc753818b1b6237e416481931bfd062e34b85dd16e905fe34d85490d2e183c0a381090a6e15140bf87350c8a395473084d30c5a1b5443588692476488c3ce8dcf122a34641de818b0922131c376804d0bee1d4472c418b8996062c80346458e6a1a5c307814702122d6c48a818b11161774322849118022ea469a8c1910d2488c5b84c198d2e04243164b718c1e2dc25d4c4910bba1a5c307849f0c5a21a49118d0516e30ef426590068c8b222c2ee81470d2e2d6c0c589150e6a183c1c381090a6e1514322804d098e2dc469a8d0516eb11b42334b71a52a306499c88008c8b04242fb82df073e34d41178e24873f177436a862d10d6210491d8ba9073e0e6437686451a59222e0a3869716b6062c48a87350c1e042429b85451d6a34a42f286d516e22004403922311160ef42658b751832131c02685f71d5a1d443764c1988ee14925bac491093e30046da4b718bca042423392951b6a12446004b5b8e2a0ecc084853f0a8a13dc5ad8ddb09aa324a5adc53f02121c542a283b309ee183c2ee862d10d621a442092230f3a2dc42cf819d16b62ea25b8c0ed1a112996934879c82ff) (ReplayFast.packedGroup 6 0x8ac1658e2e800b001c22884410002042419d832903ee00142f888631c8e347485e80311cea09a420380551cf231c406d808280ab1d343a5861513121752018c00110c6391c0038451088204240528d55081231ea002c001000a34740008e710326000408480071c8e39c40188e7500aa3554228844100b639e436580db0a92020e2218d8480b700040038e71006211444a586d1038901562ee821f078a064c73c894b1b0900c60008e470bba001c228844102120294062805b1aaa1a5c12980390812091440288410f2a21ac2f18d850326252c73c86010c5900160fb80050062015469685f70dc630a202ac09100aa051c04880cd010601543a68ebd0c3e17740038245108221ac8278071021218b4303808d1c3901561c7874d0e9607dc2fb86e30baa187c02a40cd871e1d343a581f71cb239742fb861f0ba902460fb80911cb217dc37183bc8123042430080070d461774316886b108209140fb8147014a17dc371869a810701c40218f76806300141c7800708a21104084874d06761d2c19881f71d5a395405285f71abe1b8c2ea84091c32187c758828504e62ef2002c109006200140418e5501c2363407383c51abd020e0388043010639747bb83bd03ee1d2c3a6838f0c3e17542fd8e511cc2001c35785d90212214416f82e11b9e399430186d509a2212a041c04306620cdc0418071108e022492c819f05e5020e0418071011b07dc37185fb0c4e478c3d6853f0a8a0b7c2024083800e101c3578643071e114422081090e9a1d2c29b854503ee015430f85d50bf608a471280831c2a12fc24b86d11951020e71280710a6e15143c68da1098e225a02ac2291c410016018838f000e04243a6874b03ee34a46988d190bb21abc30f8385080e17542fd8d3500aa0334435886910824a9c13b8a1107320014692864f0b6630a430f807d23c6132c27287191a71015669486070c06344469c82e1141100c600380311a32101c1c28d290c02176434e86830c860e3c228844102120cec1988749066e1514078821f0d962f3467e8cb5050a012450482df05c2024402a81011a7234d4164839f0dd6302a018c0070d3a1a0c32184510882042401886cb01061a74341833b0662023406d8289088a0ef2046c64306760ca41348d51081609645c44083880e31e2018c0070d3a190c72a84070d06001c228844102121b2c63c40078002023400386430062020c07a80ed1a5103d643184f51a39020e018808d000e0004084874d0e9614dc3a4854503ee03d47238e71070a17842f880f71f9a01546d484c71cfa119c24f8801027e020c2ea413f8bfe185430b861b1cf239fc70686350daa07c43b640f7800208f471740f58062218c11392671c3100c6018808d048203d4076817f1a6103d600080ed1a3901563a587490bf6421407a4031811a001c321803100aa010c03880e3065e214c761820e80ab065c04680310c02001c34c85d90c86042410f80f7048233f42748d3508da0e14300810908ce34140268055092e0e7c69c822905c2344207bc62b141103c61378273088a3442018c001000e04242ec8e47043e355412080e91a39001e000810901e2391c73a85f701ee39c409f8d1d0086084415980311cf21a9411f8e2f242e0b2473e80071b5100c609f8d1d1ca6094c0528d55007203dc73881090d8203142008031100a1e542f18d851296064e1148e0c827f03dc1208e7081ef17dc5e986c502120cec198813f086e383473c828504e611fa078c1f7071e218c07b8e551d5a17dc3718e19044e34a4021807101e208420bfd267174503de9338229048203b4688408d800207dc73488631d0e023474585f70dc6308a046c0011cd2218c743818b000239a44318e87011a3a5472585dd021203dc708807d05c23a6436a860302fe3a44358862d10d24a9c38c84cb242905fe34c924a81ef0004734886304523a1a046c0011cd2218c743874b0e9207dc2fd90850dc6023407ac73503250236708822d1c65016e3a687491d25001e2ee846701ee21042d787e08003016c24c800700023a1c0468e9502fe03d20c5c23f1c6505fe08480a50bee090411f82291a4238cc708804305c2013436d8e990c8a36b207ac00700b63a2c24c80011d0e17743028109047e08a43588e331c220b8474c82df14ca3752046c241047e348490b8e328003001c24c805b021217c404690851b5a00043988b8e811b016c00381090be21d343a581f701ea186c2ea801704220c2c1948331011903d6003805b1d2a11042f8817f01ea3a4424c810906760cc429b85451c220a1413982251c663f346d684c7093e2f020bfc5f1000e126402d83b302121d3419d874b066214dc2a281f71d160ba4748860b0c6a062c2ea86170c363a647088a4b02fe35641428273044e08946908e3301b6485c7e68d891d2a36b4263844903e905fe0f885e1070e05fc40092230eda49f436a8e830e623a520c5c00700b63a2c1748e910d3e005c7c0833b065209a4198818b0d9a38cc1c181b085d3001c02d8e8b0be204243a6833b0e960ca419881f70c2a175400b8f8104d2062c046c08d1c65062e003849900b614dc3a485451f9a13a46d684c71d2a127c041c7511391001e24c805b088204243a6874b03ee001c04185f10c2a175400b8f8101ea0cec19482690316101c4c4418b8316252c70e822701b6)) (q (ReplayFast.packedGroup 6 0x36c04480e901c60e3c1c681e903ce06040c689790a02141c4ba806b12dd03a607480e3037e0e3c1e683df045a09161bf9114837f038c0df822d802e007c44780da837f0dfc1c7838d037e0f4c88441f381c23f9a0c9c969072e25ba074c0ed01b5038e06d85c70b7e0e3c00f80170112038c0008211062603a4735911718fa089487940e981b603b400b801f01b6022407185bf0422171c18980e9079600041c7838d03e6448463e822521ed03a62df80170b8e000400f838d1c9a443463e822521d5038e1c780e3216e005c00f80db01120e3c118830f222d038e2e385bf01c6064c49180e88327036c1c6819281c7036c1c680e3032703b40c940e381c616fc21b80e9802e007c06d8089071a03a41e5830f048903a60018231061e4482071c0db045a1b34074826701c5091685582312219038e06d80e3048a43448678f8d1f8a0964224892a848b091412b827784aa3ec2122c017003e036c044838f12560ed4859892c845b0e3412280db0b8e16fc3198193183e08b2122c3cf046a42aa116d0cd234a469c12b869f125d064e0c99145079e462a0c9c3d50796454206dc0db032608cc1164193871a0e3c06d85bf0b8e064c9138b6d003e005c63e824507a2089c8794245871a089c875422d8326036c1c7838d141a42da115c9ef0ece26120c9c0db07ce0f6c1c6838f027e489c5b6801f002e089c11990e7190a429a09fce9707b60fc41f3913a81ef0f341ec8f3e81b704fc4f3838f01b6276c2808f49076a26ea06dc38f01ee036c1158f4903261b0c7b280e51376112476e422b871e143485988d883eb0ed44b5419786b247b206dc0db032d00f601e850e83270e3c1c68e9a82fb09144f740f781ee0e341c785bf0b8e07d207bc0f7027e05f438189cf0a0e279a0bec22b071e0e3407b8193079a0f947a58727027e0e4c11689e70a0e143412289d1138a233c279817d23cd09163b089f4845b17342e385bf0ba2141428088cd111a27840f38e0a8457036c09f847881ef0e341c785c70b7e03dc0face9f0c663d8207bc5bf071e064c1e68f510b9a0e341c981f501ee12fc2b786771e9a1d444fa41f58326125c09f89c513861d9c4b78193092e04fc0fa421fa4de0efa0fac9c30a1a079c46541b181161f6a0c9c38d0b7e171c79e838f1e720f643198f3e827f0e341c78b6d0326036c0d883cd07b6345c09f41c587ca3d2a0d8c19301b60e341c78b6d0362346c09f41b18326036c1c6838f16da489c09f4193871a0e3c5b68193032e04fe1c88393027d065e1c7838d032e3cf47a483cb1ea9065e1c7838d032e0f5c1f19138832f0e3c1c6914507a2459a0c9c38f071a489c691418b8ace4bd209fc59d0b32153206dc0db071e0e3409f414787d22ac209fc1211e720f4c79d412187be0f347a340db87ce036a084c3570ff103de2b686f081eb208c20840f18f7620dc25140db871e0e341f683db226d033624f83a0818b03b40738091893a3ea2046c5b90b8619ea035c483176a495a02ecf61046a3c4202dc4c124be130a026c231224500d68ef84030ad207b2002c5691b6d000602d8005006a000450c8331066e01340628e86809b016c002818b006b00d40008ab3059617f402685370a8a130c270405b84f6000201ac00115660ca419b84b3000a000455982cb00d63a5402e8a1900b6189474c85db0daa1d341c6874b0bfa48d474885ff0566042435080350c5901ae02e80011432016c3a6838d0e9617f491a8ab3059617fc159805102122d4c270849100d63af476385d90ea21ab4316923d0b4d01ae0848001213a01743508475193901760008a1900b6186c00288a480b70014000878b084e016c39b8e8680b70014000878b084e308a01ac86b24761bcc24884e0800b000450c8ab30f16014419d8329066e016c02e862b011a001493084b5213a0b5c0cf808900d601bc0389213038a1cbc314400580020014046805d0c5600d45594005811a016c00085fd0a6e151490b8004811b1384000405d80b601740008a1915661e2c0288331066e4274270808d012239c4062c6170c360bc2048c45106760ca40488121088e0224035806f242629bc6e382251b95024619483370e160b5a046c4510002138484e805b00ba2acc2fe878b00a20cec194853f0662151490b804d11324b140cf808900d601bc9098283039e07145038e191ce2376c6c68a1f1d6101760008395190d016e000805b00ba02346338001143239c430d82271c190236120805d8002016c2fe81f71876347202dc08d08a21d34000838d0e9617f402e92351432186c36782411d621aac02d408d88a21d34000838d0e9617f402e92351432186c6948d310d7610f43678ccc80bb04240008a19011a024402e86151249017602e8001143217fc08482271c4210f41dd8811105e411424a409186760cc46888d290c2a0a14698843d04e62efa046c2411851016e21e8ccc806300c43c54055887e10f46ca40358e161d0a018c0b32139001e0268898800b013426140018002499c002800110c6090449240018002001c73882410009001e00280011c8e00d40038451088204240fb85f1006239d42f08407073a2014422805b04a6023402a8e78811b1a74958405b8002391c00380311cea101c0028035021217841ce88010be20e143a6874b03ee43547c080170baa186c09f8e0d1cfa) (q (ReplayFast.packedGroup 6 0x1a8a012c42f004a17342df810503520e6423f91cb00aa037434d818a820b007c4f3808f03da06ac8e587490d45007e21780250b9a16fc1c8838d037e166c2cf8597003e472c3a489bb00aa037436686af086219fa02ac02500a9007e0df859f003e04140c189ba885f00a400b842f037e07942cd859f0b2e04b4236822d11ed11b61c7846d0a32472c6d384f51b5514661c78dad1b5213d621e89ba88db00946dd8dbd239510be047822b13cd0e6e1bd91b48727023c1c986a2845b236408689ce811f023c0bec3591be5023e0f1808f08a207ac4f3837d02fa11d427a86e3134201ac27c859510ae1ee4234419f86a22e020bec1eb13ce37ec0be418d931608c411a821d21c5023e4d0808f031a07ac4f3819f0ae605f20cfc08f031a08b40cf806b0b9a16fc1c8838d085e19e41ad8916833f067c2f0422d811e06340738391071a10c42ba8432833f07ac4f3845908ca26d20c6c08f03d6279c01285bf0052007c00b91d5134201ac0c681e70d9e23643988737041e02249108081025614fc1168459033d08b61cd8002833f26cc47489b71c0a254a0c6c46d011f07ac4f38519004a171c2df808f031a1b34319418d8b9a16fc6fd867e811f17342df808f045a19ea047c18d004a0e3c1c6916b233a45248ca83cf045a023a0c6c18d004a190c36385490bc201ac2df801f002e083c0018089033e01320c6c643004a1b34321818d24021cc40df454992422624325899a88d323dc4d8877b126d0e6e1188f2c845b009436741f586761a62041c3d507de3ce202ac08300aa3a442248d88810700941c78e79010639a20c1c025071e11a41cd81831d19062e33f86cc82673adc00140258266279c0f2813313ce07a40fa8b59004a04cc4f38471031619b411688f71d661a840df85490d3a25fc46989c912162e043db87bf0a2e169a34ec38d0722159c2188097037e10a43db87bf130a23644888f870a2e276a2a4c51d037d109e119821d046a3c82012c02503eb04cc34e4025804a25a40fa896b08a625920fac13313ce2d6423b81bf071e0e3428b851d03e9009609989e7037e1a842a480250a2e14744d889db139e236448889f513761d1421346af837e166c06e869a8d4304cc0ee89e68d37007c01791cb06520cec0008262804b04cc4f381bf0b2e166c5ac801f002e00943a49263239602ec0174549826607a44f342cba10e089c784428b88fa043414587ee84f713e403589950a1223020c9c4f50052005c1c686a3117625a413d84f905960d9c4bd88f9129e25bc098810f032640aa165c8bb11c60e4c2a2896f129e0b2c329809d1239143e088902a89eb13d40f1854883eb064c0fa91368327064c4b241338d361a845ac89b10de2143c368801f002e2684035873102661a8c4fa81e711b2022404086ae826726c400b80250806126c6d284b511ee02ec4b08133139e24dc04e86f48de32d6435089b10d361afc37846f582223df2379d12322160f3c88a46f1803e005c4d0806b08be3ddc2f046e38afa26ea34dcb590d821144350869b0d46100c27a849b1b4a268403584f90dc6146c376c9bb11ee23644b0857d0a891b8e4d086a302660e3c1c689b1137623dc4e7896113b60e5c08883b520511b6e28482ca8d3717342e386950d360d6c1ba8dc48d372d6436086a10b9a171c34a81e30d3627d44dd89b111ee0c1449b46a196b211d45ac822d13ea2d6411686a303ce2d644d0806b0d42007c00b88d9011202042f086bf0e621abe7ac87511eb91a8e4fa876513091a864d08459137511b61c8838d08d915d62e685bf0aea19ea0c6c18d13d224c432589ac8d3b07ac4f3469b84920d6407582688d33000413246778afe2442327c64b0fd115d62b9867888db15d4236464582d63ff2316c5570a89189e39a87888c0f0d1c3d5460592f607b2301d2251ae118061538d3283eb25d40fa89648bc30e3c1c685e125d20f3c2ffc3dd1e7517861c7838d226e051c8b444d1970204345c543938052005c1c683930ade1c0c26845dd871e0e341fb83971c8a1fba2edc82310b517460708201001516ce1da844a8b5f140c2a08f868b4f234c7c389d48b4b0d1c2b8c5090b2a20a45c0404d846a01322a4c5550aa625fc25289688a8f150420d45458b2a20a424645418f86165229fc38d072615b4263453786e247ba28cc50f134611644c4435786ae0c441c1450f88be11544c84177821605da164c2c912d113d62ab855311cd13be2b88515097d13a63858521102d1396334840289a31c3c09584c6896b0d94335875889670d9490f44a588ea08b62b9822c893b35c424cd25b0949125e285808102f50e761ce8ecd1e6112567c3813d19fd11fe1c8838d0aea11d4236c0b10861119e22b92c8888302c442641338052005c1c68393026604ac381856f1b4510ee1ab8df2886f079c04444278b0a069c23e85471f0d07062ba80b1038110162bb80eb078b0d9c0e043bd8aee03ac0e0430786ae0c1a1ddc5731a050e86382836105ad0e7e1b092b4873b3bdc1ee83e922110e663a481a90aee472a183c2a7060e0b5a197c37305dd0c1632687e885d3114472d42cb821a48aa164c45512d509ee0358964845b0e441c692de820f150408385a0837f01ac4d0418d831a26ac326892e831b191c324892681d308d410e90fc81c7161c27740db86ea48b2035c017003e) (ReplayFast.packedGroup 6 0x11cc00b449186de158c8f78763092211dc4f544918922275a24bc5650a3a1682248c5870a2e16842b289ca891f041c4aa894d11fe256c2b2851d168a1edc3df8f8712ae161c3b185a108ee25620e1c8d5004e005409588f312ba041c6b887bb09d6070c3758773092e26720e1c5c10ba6041c248871303f2406c0fb821d2021041e2e485c1002a0074013810709f2148c28e851702624b0c8f181c30f86123c45b81e50b3e22c408880890cf5123e08384f90a46147428b81c30f8600742e491e30b82005496180270262123c03f81e50b3e1f4433d448f89f21f0c00e85c923c6170400a92c30ba6009c24781310ad21d240fb81e50b2e167c0f581dd02b61f4433d80e701c2002c017854d07ea1bb40d2855d0fb2255c4a688ff08fa2e0c2c1813d0f6e366c3f747d98aba0d346b884d10f760bfc15b8837259625ca376c8df11da238437688da8fa3043408788de8f87254445f8999021e07ac0ee896312061bb617f84948d5f04f4357467b8cf61bb481883e320511bb61e883d7205519ee7758ee907963bb20e1c1070a3a145c29181c303ba241a0e1c9bf12aa232427c8583027a07940f588eb12da042c376410783ca257400a802703d204ac3e187d9020e1f6c4e54107820e235428584ff069a2e043db87bf0cf603944c6841b038624ea33dc5690b42161c4eb41c386ee4bfa083c1070aba04442b485c9003a07ac6b888b90f6e1eec1b787bf106e070c2d090370af2161c0e588c523c610fc81941c38cf611cc37088c31b9a22fa083c569003a041c3a485cf004607ac0e185870b4219ec23986e107fe218424e41c3822207e480b81f720160d340e1801d004e056c7fe813d12e60bfc3e847d9804e00540f4812b0fb61f0c4ae87d911d51f6e2b487da8fb322c40f588e105fe15a42e485c1002a0074248810f0fb2408c3f085a10cf611cc0768733076223948fa813f1ddd1f862bc85870d5e04f447647d98a1623923e1c7c303ba236a3e1c027002a07a4095895d03ba1f0c1a685691166042c3ec89070fb71c0c261867b18611f662b4801d020e22cc3a485cf004615745c087bb106e1f642c385a108e60ffc48289030a9a142c1cb847b09451f6645981f903ee242427f900b202e1f4611084d08f87077445982ff03d624022d8c8bd0b6242da3d6c14b100519ee2b485cf0b821d5c94e847708e619ea3cec703191d1e5e00a802703fa07dc16a82d30e1604b23cac1a90e920d9c8e7478f8afe161466447779bfa0bc23b9c8d112b60bfc4be445788ae113a3b7c76f1dfe41840b58ffa8edf1dbc776816520411dbe0b0815f1e591db6144857505051d7607b8f3881ab0a2469b80d48e531fcc5a2471989d242744c34707854e491237ac57f0aae14342a246f18e8a156c3ba46a18d421eda296c5590a591bb617f86ae84bf4b2c12f865a8d8f092436346e3849247a4363c283239a060c13146af86de1a8e67f81c88933043424c46a18f7e106a24ec55d0222127226dc13d09b5097e41b87c684bb097412f833e8d3b1c8c0a58af281470964051469b86c21c146a546998b860c2c15385c50b7214fa349c365178a380c8ef865f073104d630e91df0c7604d233fc07723ed19de2be8b308ccb11f42bd84d88293161c8464145828a052405442c38afe0b0c2ca4017802e395a313c01710ed046600b81188bc3005c38345dd802e344a2eac0170eb9173600b8d2681ab005c06a45c7802e1fda2dfc01711b9169e00b898e8b1b005c3494575802e36ba2a4c017257d14fe00b88128a33005c3f644f5802e203225fc01725f1129600b930288ff005c978446d802e1992234c01725dd110e00b92bc885f005c3e843bd802e48d209ac01702690e6600b85d48057005c0154393a3ea170c1ff4391a3fe003c418438f871e3fbc21f9176871f10f42218fe2871b0c2c9044355808a0eaa164c85d05e50aa600082a91a2a08c468642a9800208cc11e8dec84f708741198d10845b331c5f1868519d108ae2418513097d06d608681b4808f005c1bb8249054e065406b81af2386011c0158e371b3106ee1aa809d037506fe199832505a5064e45680028153005c05482a883170a6414f8b888307005c2fb8dae80af005c02b802e820b004c928408f811e04147d484071f3d0416205840f2289023e8c68fb10812454a035c0d303d901565cd85091435007e1848df6802f005c4d0806b0a4201544f389cf0aa2007c4d881050cee005c035850708be146c2ca89db10aa023c4dd410583ae005a047c47d071e0e341cb83b51c82177202ac0170a4606fa014c8371041007e047822b094a1a8a00bc017003e07740e8839313cd0096069837b23d1007e00b801f0a2a06fa00fc017011e06fc28e89e703da163402a4017937610bc00f802508ea279c2be89a708a209ec2ca885703061ee400b80290ca611a2014c025085e007c00b847513ce269c228827b0dd9005e0c180250052005c1b3897b02620ef2012c01f13ce023c351801f13ce10bc2be808f094a062c21784a5004a14c400f89e7134e00a400b8d0304f623644e789b10262258422a82ff021e1bb48108627206d009600f89e70afa10bc012854f020a060c252819304f623dc4d8822d08aa48948df4193885e060c252801f13ce15f4047818b8592064a0c1c01f011e1a8c4f34105803e279c04780558732)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8a065cb450ac6032a05bc1e9016e235c4d7847303ca07744cf84ab0a16141440d44ab921e23d442584ab103727342e489d88eef1b3428fc6f903f910de1e091f70b72003c1d641e1875a08aa07ac07b23e902de28f8401016e07841c380f508ee27b21c3c5650b4214ec3818da516ee437426141e183d207741c2838b071207844cf890f13e6235c4dc81a706de1ddc0f2874508a60e1c297881b11ea25243e088230ef61d1c214841110ba24d20f0c5610abe079447740b783ba273448780b711ea218c4cf850b10c102de4e6899f016e142c0f040b7834e27342ac899f0a3e0e141c58389016e27cc3a289b90eee114c3f7881d1066104c25084a3012e1bac081843712bd02de0d3838507160e241b387890dc202dc2508e4f10661ddc3f7451f89f2145c4ec851f11ea214448784ab03c12146428851f8a2e276427c88690a3e235c255885290d313e44e68863909621820f0c1e111ad00a62088029094103d60f280f48957160c255921b1f0d03d62008763135e27cc47a899f08c218dc4af88610ac20e141c487470f7a1ad407a438781860e1a430c1e911ad217604b892912bd214e0ee890e90a3075447a484d8ad21682425c385071615762ae810d01e22e0a40ac2a7132d1f460ec88d68f2f208c20c4387870e0e242c287c903951dde2c289b88dc70bf489044ab87160e1c09e84d8894f129c29384aa870306f46f7813081d303a41c046d78c36008a024c24906460ab413291cd0092007234dc2491ab91a6632e80228d270d8c05791cc8bc301dc90545dd80e237e2212c42515d9175633691dc8b9b19ac36645c1964604f464945a799321d8464f458d83ba2c8a2b5c0d3050d15262a4856b13f20444523456b8216043c55a4549952a28a40868bfc802b005440a453f802a1b8a0d6c0150359051600a8144826b005409a4519802a1a4a27ac0150d31011e00a80468153005405444bf802a2df208cc0150231129600a85e088ff00542ee446d802a1752234c0150b99110e00a85a6875f00542c64399802a152212ec0150a7d07f600a851883f7005427a41f9802a12fa0fbc0150949070e00a847e820f005423640bb802a11a2015c0150885009e00a86d6804700541cc401d802a00aa00bc25d041d005600a81c3020d00560118015003a02240cd80270f2e070c05d801712ee0ebc00e8023002a02242b587770b824b0c4b6891b03fa1a6c4a6820112c607e40fb908f215608941cb909f03f6259a2b5c5c1002a1c0c8ed85211c1d0ebe1d7802283f715cc33484750da21ccc3ab40238046009c3cb81c3002e24cc05d828d127207ec1bb856a8177009c3cb82991265008e013879703d224cc14c8023004e1e5c0e181f903fa07dc4bb869b129a08044258225044e08a43e880bb1e25212e0fc81f71e0e08f412087d1212202ee39b87771cbd008e01387970e1e008c0ef893323b6070c0fc81f70532253442582011d96089c7c14023804e1e5c00a802323b64b9405d4799846a4062013c1c3004d124611282311e0d009e0138490875f005400e83ae8f2b1e6443d402783ca009a2b5c79503d9041e2b58017020d1a6e189869a8ad715ac4f1484b9236238404e8966908f161c28b868e8923278c2488980908b1b3c31d86d0908303cc02f876a85ef017c04582f6905f0ab496c407d80fa1eb240bc71d055e0bca40ac56f0e06369433186570eb61ce4191862f218e0e62297c55f07ee14ba409c5ed0bd61d5a406c0432541001e90b8006835b06b422191c290172acc219404d809a000a371c37704920a0c10b874906ca1b8c22181ad1b251b8e1b2874906ee09248e1920f0dc52026811815f1e5d173618585cc8ccb13ec332425d800209720dac55d036906ee2b081ba819b00ec06640f787b603da090c3e70241051e1f0814685cb0cac17247ad800232122e4c5650b911e7618787ac8bd315bc3ce41498a260522115c5650455080e2f482028b7f0cb42df480780023eda0fac32903e920160008de88fef0004686453f86ee14fa2e6c3770b9909ae576826a8b4f0c2c2d342438002090a092c313024916fe19d85be8fdb0abc36f47eb86be07023cbc3650f2d1f8605989468fb71d246ee47d981b603741314107820e26023e8c1f903ee1f0e165821d04663c623cbc66b1d451dde4b6850712c515ae2b589808ee70ddc17c46ed8d820a1a00bc637002d1ba61878d7a8dcb0d1c2b081b68b6f1ba437285b6804f1bb40f48027002e1e5c19081f903fa1c8c1784713a5ae1682376c30b002d174e23e849c804f07a400b81f9003a009c0fe830b0f2e0c8417781dd02b5173e2b98dc28b93161c28985a083f707e40fd837b091d15ae3b389ea89231d944f8443786be15aa1e2c5770789070e1b9830d03860ca41c141c38386005400e84368387070c0fc81fb03fa07dc98e833e891f034c1414381a11e08a4866432fa14609547cd41c38702079c0ed81c2820f041c4f841c383f2007401381fd06e61ddc0fc81fd065d041e3b189ea802f005c0f481e511aa23cc085895c802f07a446a81e903ca07ac0ee81c3004e0054095810711d6147400b86ed11da1414472410783d207940f581dd0386009c00a812b020e123c4c081dd121a07740f4801d004e12444e3851d002e274c0ad813d1ffa14144ce40178aca173c2e485c10ba6161c24185a10982) (ReplayFast.packedGroup 6 0x15145fb4095955e290c2a98c530afa02545b787e90522027432186db1b4a316204ac3650d22290c47c8e63040a0d9447c857d034a154c2ca854510aa215c3dc881f1106154c3a78b430e0a340c24d87790a6614d432192790fce00e404b8094840b1a1463640958e3e20941fb857d04a6154c2c5858f067e112c05e83b309ee053c23c80951d1e46848d182050fde1b5400184930bcd23860868bee802b00546d244f39756191c5d64049849201220dfc043008206fc4ef4445888a0b8416f84f2889f46bc00143b1808a0ec215ecd65159a2b5c2be82bc867f15f42274049842e012402b833e80930abc10c80488487090c13148df82ca41da46ec5eb1aed236e298926c8983011402084c091b3122446c482f82a220ba46cc7250fd9235e2dd82108b4f163c2d38c9c919b233466f48d59f8213b22ebc5b90bad234e46891950d4a4672468c69f0d62465a467c6cf108a1a52466c76119c1232e81b8f5502be41da464c2690bee098a2ffc7690bfd231610b81591005230e3508d708c07155c283860291830fc41f28f3a90bf141c64f47858a1a0b0a15ec509021e165415e878510bd22fe45f87670eca33ca45fcc6d0ec231ba45ecc5d155e31bc3698a42917331642848a4087431c1445c83a091771b3c366862f073122e66a7921c905b14cc41648b78e1218c43a148b3849a008a3bcc779093509ae1d485f904d522c67aa822721ed22be24184ed00f64992226c57d07ee115422648ad983a2e0451948a58aaa155c55648978aae154455248918a2a3804252c5150e3e1292441cc5d17ee35c45574869985a33846b88ae890c7138413348498cd63692420c045113d20ee6018abb0222323241cd26721ed205603f817a8c7f18fc6e9467382b2054400e46618d3a499c3ce4627861620522ffc6730cc2008a217c2070c4d0b3639c82cd0e810b1600082c483f34ba40a385ff226d02560aa81f9085e0252419c50d0a123232252c483094a21d41d18b9c8297122436f401f8296007a410c66b23991ebe2a887ae8fa30ddc3ed47af8aa632aa3cbcb3f0ec22d02098c01b001e04c21c0c1a904920e0407d87da8f03299c2848cd48ee708643b9477d9b4a35a432e81fa8d370d9447c45db86ca19ac34d84b4882b154c28383970b2a176c20a42ad855a00723bcc6710cbe008a3b8cc650ece33a22dac5a90b691da63a5920e8b6f1da42db40b7816e210217bc0b705ed16de05b85b68ed702dc3d74769816e1df2377c0b70ed516d605b88488b5302dc3bc44a9816e1dc2125c24b08fd07d63b18ce881af042c0868c1481ab156c3758de281730dec0d5866d06ba09243fe8fbf05b607d405c81fd01ae035222bc10d23e510662b187468717155c56d43898eca31921c2cceb0ec233a2024c39900910c1e2c286850186106c3c0845683b30d9418f83a915da17e43ac40cb88a2165205bc891070a07644e689f303ce235c1c48745107202dc487857f0196040c085895f0e160c1a1c4c1db112107661c28891107202dc2ab81a507160e244f9874503b220cc41d87ef0f8215fc36987d083b30e144f98745112220e40ec80cb021a079c46b41d9816e20e42bf8591121e218c0ec810d11ad0e164488839016e155c1ad8df110421eec3dc883710ae27341c28419135e15cc681875b12be1b8425444199be2273405b8463112e079c4344385912237c441089cd0f7620dc3a78797107202dc2ab85b5070a0e2c2d489ed0ed21064457923b1106257c377888d10d21282441c9cd110602da410c8911be227344488839016e155c1c283891ae2257c24d83111a061c143218573135e1dec49a866b1c06197c4f684630822208440f883710ae225c27c84fb0e7a21d44ec4897907202dc2ab859510c615fc08687d18fa2243a448c7971305223e22c859490f71cec31887ed00452176252873b0c62361c011484b855e4d023cbc0b70ece1d94425879710f621744f688d7111a257c441c8830a0e267a446c51b1686126c38283130386222e38f873c90bb217405b4797816e217405b876713da1e5c20c4883816e20e46b881110f7620dc4314419816e20e41c589cd13b213ec4458935083226bc2b986691a06220c3ab488b90720e2c25a865311071b8424e895e883320e405b8557070a0e2404e877b0f7a1eec41188370832218c32181110936257a3cbc0b70ece1d9441c8557070a0e244f989ed0ade36948ed84b30c8626bc49a809d0f2e1dea425c84b107202dc2ab8385071227cc4f6856f1b4a1c3c8ed84b30c86257c4d78935091a02743cbc7970f79212e42589cc90f727344f989ed10ef369428a8015802a198c32b88758e3e1c6c011484b816e20e4284884a90db190c6d240cb907206941c58389019521ae23a891e895320e41c2838b022212a2430c58b03f2073a41cc839016f02dc4f2483991ea218441c89cd0a12077c46b486190c24b944f9486991ae14244e64863870a0e2c2a884a2907302dc4f288f5107227cc430c1e30eca260a41cc839080626bc33489ed10c2078c4c14861816e1d9c4f24839880202dc1c2838b0712100c97287890c86218437089cd094220e4411841113ca117c4cf4861816e21844e08559135121862a88553134921763b289f290a70114952439f86160e7a428c835094d02de05b81eb1305207623985a09037058c77444ab87f6)) (q (ReplayFast.packedGroup 6 0x2eaa249caaf0eca2ba2102caf70c9a2cf20e3c3772471032e48881c70aa6163c24980cb11721dac2bf836711f208143b3884b11da1652102c5530e9d032e2498911038e005427780150aa615fc10287650c4e4b940fb868b0c5e1b3c41980ca8c4f154c313834e840b15fc2a982050a5b21b42ca44939222071c00a858f10ae124c3b5852d0ece02d414c8baa8a5b163c3b584030c861e24370836711f220d440f88ed0a59124e48881c7002a124c277c7db1029124e00a84930eca02bc3ed82991759124e00a8c5308aa1f6c057885707ee15fc0d388a3103e154c6378b6f0e8a19343d3877524f21b8423d8395092613bc62e47db83ee1a2c3178219050e039436740af86ee06a41b18249015e47344648769073207f449f438184a20a12156c0cf01a2007205ac0b506ce1d241bb81a9015e06541c083c4816b0ddc0d482490a7e1f6c05a80cf01a20ab2024c001009114b662e852d187924460e3827891732c6c3b38b3e902b2c6c3b28b408e9f2054231874e902b154c45c88150b29243e1858df6808f0c2c02346db8db62aba3c2c77b16de2e0c5cd41c783c61e140e38dfb16811e1600a81c70f0a37ec57447859bf60dd41ab8553185a05f45d6878506320c041008d64869f24142ca42bd887630b20e3c01506ea071c3b0835718562b9c085830d032e2eac8db81bb19be1b846ef41c7802a04240e38a7d153e0d3c0be8a8702122a7c2a9830d0f0a0c6456684550602080415e85151bbe459455d850d213d071e0e3817d15f6242632687e91661071e084855302fa23fc3db87b90f7e215c2bf810906ea154c391830d1be60c8c19282f105e6086409b81c7017a0a24344885d12121154485c8330b2924265c98c13236e330247fc7470ef62d7215ac2711e49005615a8015179d23d65f4876117cd005615a8a25002a23d45e3845f0a1a23fc0ed8b00920f1dec22f922491ff15fc316843b17610ad615a801503c623fa481c64b23b121963268cf28af315f45c942b5802a37ec15a435388be2932188ccb70ec232e215ac311002a295465c81e3158a23dc1b8857f06e61c8c1868df308760c8c4838c0c82830d4c32687450ef602743db87bd141e05043f182b486230054484831103b62812188c909002a05f448582470af20c440f181db168229f4410864d06a602743de8a0f0fc61b8412d81ff244115e62bc81db168115e648581e303b62c8c4328b0d14fa117c8db862d166615e4481490b83b62bea484c0151212242c486c28d1435242e0be801492130dc448487858afe0dcc391830d1be6078c19182f3026e07243c287c50f721dec55d4909921205f45d6490986e215fc1b9817d0e460c346f9843b03c60c8c5ae8a87120f0bcc085813723e5241622a8cce8f0b117c3c249038a2a0dcc391830d1be61d04457832326560bc2480c45f0c0523fe7248df1169523de0ed8b2a91eb078c5484865940a143459147118cce2192308c61104ea09cc7e842098e2204a410448f38c8e192c57c48ef81ca38c2195c35b0e0a126c329835706220cac67b4833906629342838a6291db117c2318c9c91a329341cb8a62909729c42848cde90432bec3bd8a7c8c2343ec1388fea8a5f1d1429740178bee005a032c0650c210b3e35b88d0858b0b3c162476b917e48622f2c3651041176e32985da82271c74425407d822601f227ac37709e903362f280cc8c2318443b548e78a0647ea023c35d008d16be2c185ae802b239c00a88eb98f623a622c8ca491cf0054472c45f11c7115464148ad90da30fc22c8c2e90db1154629481588aa118c62845458a8a311422a8c508a8b11742318c3e802b151440a876517d220543b38545002a2c045e78a2517ce15fc2a9887717be14242ca88570f72207c41a8b8315221e2420186e10c8614b45e34815977615161498015148615149758b1b1c6a08142ca88550f7e106c62945458a8a290c6248c530aa615fc20d83070f7e31b442a88770e9f398c2ca46db8ef62dba2a2c015163511e60818814867f154c19f40558ef61d1c5a84015802a1d9402a8cb9199e154c2be876514e6189c23c81d115d111e63b2854508f1189e2868c9e88f3189c6164055802a1d9c02a8bcf144a2f645f385530afa21dc5ef85090b2a215c3dc8b8303a22a4202ac0150ece015452a8ca5196e15f443b8cab0f5e14242ca88570f722e0c0e88ac480ab00540e887670db601541478b9280ab1c7c23c887700aa02561478a8680ab15f42a9828f00aa02545cd44798afa154c5738bab08f2169238fc28f14351b6e3b385e70a5615f42c88acd199a1a6c25a865319821b8424e8c128bcf154c34d85e70b4a12d432986e11066165442b87b9106a1c7c1a386da8e3f2b5c54f8abb021e373236dc7471159169657385a519bd179e34d8a0114e2298c32984f79466180c52640958b2a20a45c1401583a2314c00a8095189231bc557830516dd025600a8a4318920254102c50d1879025604a851518de2abc2be8e350b2a215c40f87b90a8a2fdc3858429168a025c08184c5072a49e4321909d04cd025671a857d0b2a215c3dc88bc802b07446248bbb148602545578205002a314a19fc09d0db5005619f84f9002a28d223cc86d0fd10cfe2be85530b2a151442b87b9103e1dec5a8849b0e1e190c5b29279072e2d7a102c8490ca628d462985530afa) (ReplayFast.packedGroup 6 0x15dc3c484b30dc225ec97281b90496115459886e11f0e1f1441a8c131bce3302125c5030b2a16bc42b8b0d057a2cca0dccba10fb60a3c5f141b591ca00547f880a100aa154c0da81b90a0616bc2ca8829104106e67f88add166e2e8419f877b19aa1edc38787bf184246f437a85c0836b00547f880a100aa05e63b385e68143015400a80a10eca33ac0bc81d1168105e63b28553120a16ba050c055002a1d941be855319d6124c2bd85031226028420281790ef505de17f817681430df424985030af61d942a980a119c22e0c0bcc7b910ae0d3a050c765120a140c2bd87650c5a0b14616405580aa07440bc40558496015400a82b7014206d4231855303724bb491286da836b028412580550aa600545558c6116d615ec28181b481430adc1258055002a0b1c2318aaf06ca154c0dc92ed0ee2165447c885510ae028462e42c78496015463641b58ef61ee442b81b4856f092c02a88be8497076c0bc41b58a8a16520bcc055002a05e40da857706ce1e24370824b03c631b447c8d0308c60ada15ec8351bcd0ade62e88e717ed092e0f18770836b005402a817903723fc42a981b5056e0af42318b3f18da2b9c5d5877b0f6e1eec3df88370cb60c741258df119bd0af62a9859510ae1ee46fd86da856f3fc43b88ba106b623e466a8add10a20cfa0dac01500aa05e40dc81b508c605f4636428b82161fca0dcc5030a121dc46f88cd4836b3fc42a981b5037222e46f88a7d1666165442a885701431ee441a80a08373154c09e85950586215c18a87b906ca23e40be8c5d17022aba0dac17d0ee105e62c7876b03c600541c28ff10a06163c3b58553036a06e422a859510ae1ee412d877b02f22eaa12dcae70ec22ba20dccccd0ec2333a0dac58f02fa1daa0bcc7610579026e22a854680ab01540e88055036a00540f1809b12f610144bd88c5102a0d7c3af830b18ba31bc436813d0a063fc42a985950586215442b836b06e220f44518bbb13ba1e9c38a86e11d82482495a82172485026e00a81b500aa078c632855301361e2497287db0dc20b1c5fb8c5d1776043c1b8825e8137005402a81e318ca20545fb8ff10aa60c04436813d0a06165442c84eb02f101560da80150136076c0dc80bf04b600540da809b03b64bb455785030aa61d3c02a425b802a06d404d81db154e2d9c3bd87b910ae4bb442585530b2a143461a41b9a5da154c2028aaf118a02741a8850303721ee442b852c8497069414540c18602400a04dc1b5013609e205fc3610e0a126c18582a719ed026e6fd80151fe2092c21d809b15f62d044848a7c8137140c2a98df306e60d04192809b08aa2e4c566813d11fe1edc3de87bf0fc6196c18d8c13199e02743268a0f04b6042c15b8728813704f40d385030aa61654161885510ae0c6c18e83710f7e20943dc881f11460e7c3f288ff017a2ba454f8a8711e22b34144864d0f4e0fdc05f80c10d061f9c3f786390896026c24083b70b6d092e6758ba115ba193447b41b5836a154c00a824b128a1a6c32981db25da39bc43684998b2a215c3dc8882849706d40e88015036a076c46292ed155e245c5fb85530932092a0bcc179010230f224ccaaf0a061b843858c5d117a11f424c42c58e16092e1ae81ab06f20c2c15392b51a9e0b5448c8207058a07ec12549178a0621b431648c58712318a0dac015122e06d428184b50bb6194c37084b30ade19ac201855302fa20cc5578bf70a6e2eea419cb0314ea174c58941b58cd6100c259856f0ca604bc2ed8ff10aa6163c06b81d90a4a20cc81f902d123a101c0da88c4923b154c81f902d080e165248dc10d18390af62818ae9199e115415e4917802a245c48d81e3102a314c09e85030aa611541618371015e2eea48dc1e318c9245e7f889170a06246c0be8aaf18a61154316804717ed246e281855302fa20545dd8c53027a0dc422a82c2922f05f463242bd8c5a0af248ac2971509244e1be827890a3115442849119c46337206bc0d71532043c56741b590aa215c3df87b9036921462318cc4836b244420d88508143069423e8b81036a04340504911958e1d1c607490b849e071a47bc7e9198d1ffe22a8cc6873f2ec42468a908497092c3ff43178e0a0e7a050c4a3062e0282473c10f11cd23ae2818dbe918b2ebc3168a8c90a329dc3a38b0890971154626463f85b607f20a8c6630cae07ea091c74105e60bc431788fc808f110c19e804681971c8c1bb81a906be0c2c27a82a71686243c4628d1f004605442348cf90246007416a824f0589005606580150c7e1d943b38cb9196e176c3bac299171918fe065863f18911d3e3dc8857115a1652188cdfb062118fe06588eb0196295400a80cb03c604246068ac511ee1bd463d462794e21d9c52144f78fd2296a202cb6f0eca2eb2065c0150196034c5e443818c7e0e041ff41f78afa314a065c1f7019628120fbc57f019600540fb91e514e21d9c2318a4306ea078c6f8835714020d4e27b8a6283ef15fc2a9801506a61d3c521876514e621dc531877514021e240fb86e10d1618bc36788d11066189c2024775802a176c50d887706a6154c3bd87b910ae242a3a7c01506a615fc2a981e314021d3c50d809d0ef61ef43dc882310ae16543ba8df110651dd650d8a730c9a1f9c52d474f861a065a313c5950206214442b448989124d02277cb6f0ece))) (q (q (ReplayFast.packedGroup 6 0x11d490986f70da2093431786948eeb333c3428cf2894b162c38585151122120c252873902aa47fc276475f86fa0a3c202475d88b2327a3a7c4fb24491c7e3b38be68e1b1c746c346ff8eca30b237ac70b23c11b6e3858d0a8c8f194c38f8a248c830eec04a463988ea02cc336880b0fc1179e2df82848bcb11d471345c1a5a6435436445b7863235922c8c22f1f7512ae219920d074612aa240c5450901153e1918f928a8b151446083148a8b0f7c1f583ed1e7d14d6039920504c112ce7ab8e3d07b23d1a240d1011ea90e86285850519a10de602783ac856f3d8c8d2822f21fd0a5e57a8201161507fe00882b680d7164418f806a832b06540ff816f02e23bd20ffd04102d63d920cad12d204e05b479a40df81f248da05dc2c905dd02d638682490cd6179425a84b30dfe14d40fe86410d921b3405d861b01be0a1a035c06b0b2202d43a4853f032a03440d640b580d60a9c240815d0b220d94382830b062e353c103869b09361e241d0812d0cbe006c0fd873b26560bd2035cdfb00d5029e007812a80d702d4053859109020574035853e816b029c2c8848102ba02d2053c48102ba164414b8849128a12d409781d9014e2fcc6218c57186e37242858397205a1cd4180901c814f0a5c2c884b50dc225144248481014e2a6c6048c1717fe2e0c0868544814f164414b884903b212040ae8945025e12d417f8dc90b6e164442489450902372417f83430cd612d4259854f0a621b840ae81ed06f21d1c3dd87f1058207fc13380a70156037423f81ce8b6f2afc5688ab70a160e5c81687352039151628583970a8a1eea14bcc6b17ca0a5c6774481890229b40f38c6a8903164418f837d0b22143c32985db0902309a2d9c0cf25ed16466fd85908b5f2afc5648453156d16962b9866908ea226c3bb87568b230e1c6354581a0061cd480545279152083226cc52709b115de187889b0ef9157e27f87aa8a8f4aec17c4481870e040434d84810a8e075c59d454797ca336c4618cc88a8b20dc253452d8d7e0a1a1c3c299174d05461fb8386823b0c3c6d281511ad1045608a811d003914ae29084c48a1f31ac14f8cee8903077c571447b8a362d0c382831311161de21cfcb69013a2aa21c3c58125b90dae31881fc824316041fb84530b65040608081eb14d90406536812106d60e7c5218a55070e11dc0f281dd14b6040450244638aca130a080c58506de069c1fb8a010692157c3a283b706ee011c51982fd08c61a240fe81fb055e360c531812f1ae21bac08887b70f761f048f987ef0fe222ac09b847b05821d4c17c810103fe190c10b84798056099a231ca3314020edc45d8a4d0e3a0abc2298d8314c6234409783a90a1d0ede31886670da10e7e521829314490e1e9318a7286d7290c14c8a1a858b0b141e0435195da430c368434f8a3a0e1a19fc90d14490c7605781ec86371584325809d0ef6467c233412194da07ac0908a7114aa079450d864b140215843bd809d0f7a208c2338a5a85171584755412185160484520829314450a2e14583650ad2477c321800d0eb61b840f28249024229044ff863711f228c453082fd1ac20a8c3e841218242295218ad14723160f9c7ab412182420a2a14acec5027e1d72090c12105290c464fb8a3b0222289a090c5690a320d9447c91df0eb617cc1248b63058e2934230812101c214fa090c1210a2e1cc40fc82c58c3e1c5c14380d123ed048635482c50c36185430c88b10242452a162c6b90d520b1430f9196858f039429f42c59d8a04fc35c80f71e950af69338286852b0a5414f8a1c856f003c06c428b851629ac528855f14d2191c125817d142a0adc04e877b0f7a208c2338a56856f078c4fe428b83d6092e5218a7103a71d8c53941b9980a11645fc41b586020a2c3a3417982f22a5c0878abc82f3042c0868c06812b015404a8cb702f21d9c624417980aa0c4404ac055012a05e42aa8cb925ca1eba0bcc055036a02542bb84b3171a05e40e98299189105e604a81b50aee0d9c3ad86e1002a01546568b2b02f231247c38d0325ca1f1460682bd195506d602a8cb90eca31240bcc1e3012b015404a85571589025604a8055002a1d946568ac5197205e40508c0c82f312343dd88370eea12d442486e11bce32aa04ac09500aa076c62440a18ca602fa04ac09500aa10ec624409580aa2cac02a8095014237ec62440a1958a04f42818cb9181a042c1808728812b00546568055802a015404a876706fa163c3b8876b0a0602842bb83671a0623e46158cdf05fe043c24a81d1117102862bd837d0b1e1dac3b3855315ce0284615870f11da1692050c5030af623b43164095812a07440da409591ca005402a80a10372140c2bd837d0aa6165442b87b9103e05e412580950e1e126c3c28ad70c860b1493c409580aa005405081b50372140c2a9857b0b2a215c3dc8179012a092c47f8a9f05fe0dec28185530af6165442c84eb10ae20d440f80d3056e2b5c23e810f09460b161cb8aba856f154c2b78da50e0623e43218663064a1f9c93c82890eda025c1ca86c1090a03bc23c84c6812b02fc2a988ff012a0e7a125cacd0ef62e4a0bcc01500aa02840dc857b02f106e63ff8add03722e84663857d0fd20cfc3218da519a906e656e8767096a179c42486530dc214ac2c88cd5093a30820dac0a100aa154c00a8ff1036a) (ReplayFast.packedGroup 6 0xacc00e407d856601f2320c2b30d3901562008054812b057404a463f9d0a000a2d5c201183915fe3428b0084ef09dc12c888484ef09dc867452b846a08cc7ab44f38c9232e226dc3711775110638f8d7117650ff661e845918a50fd61008a9e8777117c5fd4361862e0ed422c819d22290c5e22c882085d31e745db42db8f721dec6554243950211d42f291c8823f047c1d2852a835f1d7c320414f89e62e3205ac31306c21d2405a8316822b1174629401f8e46007a05ac2a716e604540d7890a803b0db400e80bf0212189c05a81c4817f0074159836d017e02541ae824924261eba05fc01d05660db404a835d04920dd468780b32386090a00ec01d012a0acc1b68109017d04a62df8fb282331f443c0401d87760acc1b68109038a04a4159836d0caa007428681090411032e62e876519c100760948655003a0acc1b68109029e11043f58103102a032c08c876506de338426d83fc82330acc1b6858f003a042422087eb0206195440a80cb0afe069c62e88c518b611f408c82db107e1dfc378830b023620d442c83f50eba128c2ca83af072a0ba21fec65519d504661af81a918ba0c2c065811b06ee13d4632824f027a04642d582170e2a0e3216dc3bb18dd04a609488bf04f3078c0a7c2b306da0074084827882530acc1b683610e0a04a41dd87590f12190c04a814f14a6285c4ff87e914b1053e04a8767146e282c4fb864f147104a61b087f8817346ec346401d85660db400e8109025202e42ed8095038904a600e82b306da0b6c159836d02121e1200ec30b029e1c3c159836d03b6071404a80d30e160dec094801c841330f43b28c9e829f076c0a78095017f02fc0e2414f85660db4104814f03a211d4069858f06160ff41bd863f05121a243ae83af03f600cc36844f5854e071c00082d487fb1c2437e829583fa19da0a7c47501a62d0c0a78677015a1a2c07781070fe508261dd81db117d0716521876514e504fe6298765199d046e27a87090dfa11a42df810703fa3eca07bcec5052a04fc07b81c4803b034c153811b1a760ff400e41298ada0e9409482091096218426384850ed921861d281291a0e351a42fc5250e711cfe1eb91728c7f0ccc19288b50e7e33dc3c5863e90a314cc94f41558e620b620a7c0d306f62f6c0aa814f10c20ff605483fc90970ccc1928d4e8ffb39dc44a473f9a9e354a36dccbf021a2b2a31fc8db039d00961bd81ab04921ff41ae863f00491b1e021904a8d4b1b1c34f86a523491b1e8d586b1234d0b6e069837b035609241ae802501660b6c3634647a4aa0852322c24906ba356a1fec24f07f90db621d836c8c0b1914780436d8c0a0db436d87650c8e29ca36dca4306db181403e871f094a163c04a884b0e7e163c0f6836d0db61d9404a87eb0206025432a8ce109b7154426d484b90a2212c04a48518b1e07b436d8371012a1fac081865518ba316c26dc65b0f8e13ac3e2883509b61c54265858f11d64b2c17d86e10ebb149439e46db90a20252302c8bf094a163c30245418afe106c22c85408d0b2cc43428b3e80fb10ec03e46778d9a1b3c2b8c62f020d049e33b888f166101f638f84a500fa049c2b8875d0db6194c3bcc28f17411d7658a8c410afe231420ac3610e0a194c4bd870f0eb22d9c5538c550c86105461a4571824e1ba400a4127824e0eec2b886db8eca33aa2b8c3bb1189142622c8c34824f21b403e871f024e1d9432a8779051e2eb2093c1270caa22946298779155e106c75987c50f7206dc08186db18ba2e043748a42824f049c28487650caa15fc6678ce1083615443df88550eba217c2ca4509824e31742b8850903be290a2b8c655024e314c20d87bf10aa316c2bf85710b2921b603e84a510a3195440a45558aaa155c53d484b8b1e1cfa03ec771117e1ebc03e80149053314422c8c38871715541c5479d8836314239fc44103d91c7e5d8869d8d3a079c414469d8d3a1d945dd469d8d3a1cfc329871e8d3b1a74387873e8d3b12944258b010d3a1cfe3d38bb88d3b15fc1b087050eb6126c2b986430d3a2a4238fc71f17751a765a78bdf179e2f1c20ac09d08be105203ec51b0e0a0d8418982a70d3a1c8c3ce8d4f05aa01f439f484b83be20a65d8843b144a02541dd87a717751eae23a87aa8c8329fc14e8a8e894b076c252864117ed20861da91669017063451585ca8fff1cac6c185248fe703b46a244a583ae12923f7caa308b22a823d7c8bf0ae61eba3e9c4fb0a0230ca252c641094a076c0e88aae8b171a1462944a58c8212940ed8d030ae6025452144a583b6290c3f781db117e02543bc84051d66076c45f8475094a15c622c8c3c894b31bc2be85570fa60e24252857118b912962c581ab094a1d341fd84e68fa731bc2be85570a06165442b885b0f72206436990c1036e317404b81030e1630f41da87d3072a02041f947ef83b6314a3e8c50309f6298a320c7d10c822ec23e8c1d70fa11f9e3b38c2a8fc7139461647d18c821f4404a8a328fa319043b28c2d063e0a3c5ae47ab816619b474487e08c8319043d581d7012a289237ac35d0de91eae32087aa8f5f340c45f47ab87761e9e3b28be88ebf0a3c48a411b829a046a320c6410ebd1e1604a86268c83075c1be87850c82189a3c2c36112860254323475f86fa1d7c3b288bf0ef2075c3bec09514e51de61ae87778cda)) (q (ReplayFast.packedGroup 6 0xc1c1488c49063e13ba0eccaaf0aae15ec62e874f1105049e1919088823b016463640cb80b222fa050c3590eed016602c81e704f201646fd805902fa01640f380b10af6028423a809514aa280450d8a4d0a020a2a050c11d0196025402c80a103b6079c2f28df3061a0c8c09385030996304c10881d90462000a108cc130b1e076402691210c621ffc14a41278aae1d1c2818127027a06d2093c7b910ae049c59141d988b2300a08ec0b10196090c04a40cb80b2079c0588a011436296c51980cb0402179408cca5b0006116452640cb94aa1df41828a1a814302c402c830d019604742ab80a106e637cc1918503023204f40da871f06e20b0c601819d88b2304a08eca87051a2a4208cc0950bca155453e8b0d0e8e0c0408581b50f7604dc27582f305de0b240bd83af00de0204368851116421c9c3959252819701640f3833e8143076c02cc0cb0142032c058805923b621246d280950c86046452a8a0109ee286a08cc0cb023a016205fc62f0d9d016605f80cb016215ec02c87d1033a04642288475012a0d4a08cc7d1033a155c2bd81190ae619a42d287570dc20f140ec85d318261c7c2528541161907665318c1d19821164316419d825e2a7c56b8a0105fe043c04a8573063e19a4543875707ea17942c0405985b60d8423a84510162032c05f80590aae15ec10685951c060d9425a866b03b2215c37086f90f720f14755809704ce09a412680230c5e1b2430f8211010e03dc0ce837f07390d8605880cb017e01641b085730cd2226c3ab86f905b61b841e283f308b2304c2e98cc087e7155c2bd859510ae1ee47558097086a0fec011862f0da10f1664685d318050d8606580b1017e016408cc11905b7140427d8c8c823304642bd820d05b6117c47442db91c631ea106c5570b2a215c3dc91bf10760834606828b16b9083630182db173501662bd8a9f15ae23c42a884fb08fa083422884750b2a2b3455d8ac510aa215c42d83f7072e0ed4412883d103e20d440c84110826112c226866509ae128c25083f30bbe18d401b86090116016407986e70b69083654f8119041a090e56685e50d0a1954001420d95ae11f427d857b158a2aec2a8845f072e165442b88350946128415d82b900064144885819d228902fe12180b1019608348ed809513ee28dc4248a0b1b4a190c3f480be862f0c4415f88e08517155c4834243841a0474065420d81960a2c2b986690eae0c7c23a80b10b4a226c10682430dc2225c3e9831708fa12745f5871f094a2fb42a08832862f2fbc5b28c33189611648e4424384862a4a145c0b1112e15ec3e988ad093104662ed83ba8197032c00e811903431bfc5fb41198af602c424980cb038a140c31683fd0411032e0d0819b034202c424981190eca15ec06584fb062e075c40a87ab19720f141458097027e470c04d84430f4d068608c8765185a0d8429084030c72075c65c881504120dbc05884930aae15ec280845f0b2a0b0c42b81370f7246fc1878103034203b4371440382321d9461684050806110465c436182321d9461680b10926155c065886909f611f408887bb106e128c18b863919720e5c10443178d3a04662368119033713a44c386f50f15046606584fb041211b408c84750162124c0eb88150aae132c09f8541076a116432082c5062e0d840cd823d1e8d11b608c8bf70c721014220c20906ce0ff622c813e823302c424981d7102a155c2bd8c4907fa1c6406584fb078a1dec202820908be165409f804702310f163dc88570162124c2ab857b09f60f121fec3fd0162124c0eb881517ee110406585210806155c2bd846d049204fc22a859510aa209418b80e504120484341837705110c5e09f84cb062e0822236cbbb013604fa220c4fb08fa12743758c6e880702c424985570af610143bd87b910ae0f141fec50104110f162ca845f04110d9e23a85e523910afe085810f1549097e08386cc8383041c48f411990aa215c3df87b90836110454440b183c6046415f87890dc20d9c058857b03be0db43c2862711f207440e085031172040c26d813d0d46097c62e82ff0de1097e2a8825e82330afc27280b10af6132c04a83c503be289452a92e50232026c52d43c5857e139404a81df03a2281215fc0b103be078c0e285030412074440a84db027a196c3e3877f027e15ec22c83b509b20b0a151c4590411026e2a9809a817f28e402a8c3e816302c40f180bf03be071205fc7db0162078c0ef862681631abc05881e3017e2fda098c7af17ed02c6357809503c60acc05888bf08ea18e420285e504020ff400140b185660254058815d03a2078c265836709ca0c7c3c48403078a22e427786e10e061c0432e810308da0d2c098924306ee07ec10c82f505f20bec15182bf11d51abe04a80bf0d5e1bc63b287e30fcd1abe04a80b103a2078c17f86f1012a140c2bd84e5078a22e408186ae8de302fc04a88bf0c721a7614c84048d0b0fd454342438fde090a18bc2c5062d194e62c860317e9173608a882887770d94329866b0b9a12d470186d10f6a357431788b2837306e422a83ba824b0d74092465588b22aea135c71904d5193e33687e10bca02cc7df43178a020c5a322c37725b50d3e8ed834e8a8b13e42a243a18a1a0e822f2c6390bc9136e1b784da815702ac32244898e36122205fc15d017d0db6159836c803b) (q (ReplayFast.packedGroup 6 0x18e41c3417383d200540eb830f184e33bc6728b3b19920a6417e8ba7193205cc1da845317ca0ddc162911501ca03b48f48f2b0d86090488c41738b06106c1fb83b508a6030c3e44157802a2cea09fc015174d04c63c787ca823f12042a2811f062a0f8c8a8411f87de3aba08ec0151c362da208cc015052d045e16e82bc822b1c743f640cb8ec62cfa060c0151991026e08380230c621b2a04ac0b30ba901f60d182f4809309241bb876903fa09241bb876923a60864024839904c901b6087810b15ad0166124835923ba470c2ff405580da056a00ec0e10015005600a805500b201f400e811481230e3c048405980b237ec02a4059802a016402a81e304b6155c03e91e50e460dcc1868df306460bcc09b81b50a1a169a00ac05503ce007404a8c03033a01540f3801d012a28cc00a850d1805005602c805503ce005423a801d0bca000c31c809516ba28cc0f18a9f013614542d5810d033e1eec11982311709026e00180c504663d5204ac05503ce007402c80150bca18e423a80950aae1c8c1b9830d1be60c8c179813701360c04246810b036a1eec2c984eb000608cc0b9409b9436080408c409580aa079c00e8059002a179431c847503c6280434283010006164c186909f0a2a030202cc05500b2026c1c2835b1be201f400e8c2114ce02540f1857315ba035c3ad848d0dc21eec3f8831f174202d61a5820106020b0204dc05500b2079c04d91d503b637c404a8ff1065629745278a2d03c627ec4808a488137016402a81e714ce02540f18add003a18e45d08c2101363fc459b8df306460c341b9838b08ea1794180848d0f7613ac3db87bf021608046b280030632164c0e4817b213e04dc12082f30e56428204dc1db00a901f60f3805580aa01f404d80b50ece032c3f3897b0f5e126c00e847b15ce32dc32182c309dd032e05a805500fa032c18f8290819701543c2809b0a3601f4065856f0e0636942419106819702d43b38055196e1e14666857d03be2b9c4768cdf0c06327205ac05500fa032c5fb897b155e026c098878508f602d2065c05500fa032c3c2831f09de0a6c63640cb80aa01f408e81df155e155c04d81f703ae22e40ab811718ba032c6b887b918a6215c22e813e822f226c3818da511f217a408f832306420c9408b82ad09121db2065c05503be2abc0fb82b30b9a032a0abc15705d21f143dc8d710aee31720abc2111775047602a807d023a1a6c62e81df155e31242a988ed03ee35c43dc8857027f3afc2ca411d80aa077c55780b5989213bc3bd87bd1046027463685530c96119c629409b80aa01643b8407d917e015603e8055013616942ed811d016a21dc00a81df111a2a7c60e81b91806304c283857d0419047603e809b0bb6169402a80b510ee00540ef811d027e0a642bc8b9317362dfc22a8602827f32ac6528c7b0afa1164301411d85322a1a05ac07d0136176c02a805901630a645d0409b80b2026c0588015003a18e42028441034102c602c86610135015603e8059016202d42d280550b4a04744468bf6823b4bb45f88415188102d605881a1023a0072058c07d00b202c42d280550cc202d2058c11d00b202c4462411d80b219844624055802a0152058c015027e0acc31c840505460d9a03ec05900fa02c408e80150c7207140ab8299169d07165dd81578162047400a858f039607144a185cf03da0c8c3918157132e153c39a8444838b072c249811d038a016403e81a1091a1eec27580b1002a18e4202810b06ce0c042c9817b010208220e5c11d01620054272805900fa18e41468404823b1ba4058c05900fa02c423a85e50c7204743bc8be2823b01645f88b67189a080428480028163016404d807d012a299c05a8c2101623fc40ef8add05322e8434d83bb19aa11443018c92816b016463240b180b202540eb8a6681370e246754055947a015462040598136016405a837506ae02c408acdfb052902c608e80b503ce0164058857b022a37c48f2825b0a0618b423285a6822b04546fd87d10af6479435e862c823b026c05a837506ae016461580b100b202d40ed81e7023a37c48f2825b05161e5a08ec1151bf6233413c86eb19e504566fd825a816b026c02c88bf023a1d9c08a813117ee02d43c24115816204743b38aaf00b215ec08a82430c4d045602c88bf022a1a6c08e857701621d9c02c84ef155e312418d8c52822b02c408e8767056604540ec411d80b2072c45f8785063e13bc14c811c8397016445f809b039602d43f38bf48397016445f81cb0aee01640e588bf0d36369432184ef01622b9c65b82c38fd233320e5c0b100b22b9c45f809b0af6075c45c8c6d06de337c6b887b70f7e072c05e853f05230a6427740cb8ca630e204dc09b1bf6032a060c12f14022b5c342810f0181032e065836d00b20a4414acc2b0ec230b2148c0590162096c2ab80cb23ca23d404d853703b61e5a145c503027a155c0da40cb83ce026e058857b01360db40658767155e290c5fb82438a06045431640cb8136032c02c82430f0a2f9c18f828a8487026c1b68059016215ec5208bf51556140c2e6862c8137032c02c82430ece2f9c04d80590d360a2e14784ee813701641218767199a02c45738be70af6337c27d81d71172106c04d87c5196e1ee43d78d710fcd09e627d85d28487047402c80cb1776075c45c821198a6) (ReplayFast.packedGroup 6 0x42403583c50402079c1c28301061a063416580e101ce14b40d04279900a089c3fb425f8ad201aa026c30d0099065e2db91ee809b01340f58197057a096e14d813e83770a6c1b9405383c60d4a026c1eb03ce076c02686450432085c1bb81e30212065c1c185c106460c9417991c701ba014c12f814b0dc20eec035838b027e0d4c08582970832475c05a4053820204fc1dd830104023e141a9809d054501361bb81e3021216040f38197070607ac191835b05e20bcc140804d0a8e04fc029868103760eec08083010b26080407580032006042c26b405382120ddc0f1819703d60e0c1ad832303ce16042c582f105020134158854700a606ee2de8e130ed9014e080813f00a6164428886c301ce15f413c833f08060b6c04e84531f59014e080813f00a60c041e2864d0805014e09f869700a61b0c01681a101ce012c12b8f09213211bc001405382021b4407580ed10de1cec37082ef00a60e7408182c304b60d2c0dd828a85df013c0d0858f150e101408590028563079c08081eb0a4e19f425185910a22220407680e707120c042c9854106cd01361bb838306460bc410c819702120bf4344885d03ce07ac1bb838306460bcc1788219021216042c5819705020bf434485e50562078c0978475026e0ca41938341261201343a086bf0c6207f418c843301ce0bbc118823d00063b944338548863348a43ea80ad01dd0bbe46d84331bd6039c1778319065610fc74080028657426c1198f2a86333ef41198ed685df0cac18c845f0abe0bba026c12f08ea1a5c398852509c6137c368804d105e0a84054856d0b2a08d488c8f991fae134c88745959f0a3ef484d84d3213115b60978231047e064c2a4900c85631cf443d84df0a49052e0a582b102b50bf61c1832305e60d6c0f581e703c60bf42a3d16521aa1cea17ec2fd025e1a04027856d017247c42ca4389880a0a6c61542fda3e20e2409f83bb0602151c100851120061ad417e438989320a6c1c4459581d603b4288813f0b2a164c1c54595878a192461545938602068217ec10b05f916462c88231047e435a2c8d131046a428a2c7c257046a2a1c202810b2049162e1bb925c848344c411a82412146010c799458184fa213a01ec49f0576095401e457d8602151e07381a0862f0ddc2a341e18afa078215fc317057e2a4a2bec22b009e470228ccc2b021614622bdc57b205240d41f290328af715ec81e83cd205d15ee1ec83cf205915e62bc857b23360f2c8af457b87aa0f3c8a74579a2e2450c1f091828aef46048b783e1228115ce2b99073222e05947a445738ae6417c0b38f2a8ae705a40b88efc8a0f442c88a83d11e590836283820d20560584834420d879e0f84106816120e115be317863103890fd608683f48ab319bc34c45578b0e145c4264555a0c23cb40b391208447088c76f8fd504423f1a111c5551daa088c7694555847616422a9c55321ea088485c4553847608bc84545518a7e0f547b0453f896614dc1f583d31e9514de1f783ed0e7d12ce2598e3d07e20f6c8b444cf8a6e31b2266d0f32206135482d41f9899a133c8414147820a4962041c53f03f2051c0414545a0f241d41e5906c8a83444489284091f35137626e8e3a8a7f07e429f83e307963d2a29fcf3f07ae44ea29bc58b17751466615810f15a500ae01588dc8a1f076c03586970ed514365768862805311f41fb80288a1313fc17f810f0929141e83c912302c240e2281c59f09e713cc302817102de3b8a279cef920c605b47fa40b9a3e202e20a7c14f0a06192c279450390ca32da280ca830c922b0a27dc8f315e219245944205840a2c9a27bca8512062b02277c4710da1097e23a825e89d317bc2fa86d089b72d1426d42cf859e234c35586bb23611396059843309c248ca26dc6e509111366059866d08ea10ca237c3e308dd00a62ac802888af160c09e8456802b00546e444d7802a16ba035c01500d5040600a8100873f00541cf446f802a11ba25ac0151c51129600a8a788947005469f44a1802a2f0a152c0150549127600a87a2893700545014499802a2852249c0151441123600a8cec891300546584481802a2b8223dc015194111b600a8a5e88d7005462b4467802a3362232c01519b5117e00a8cc288bb005459a4459802a317a22ac01519c5113600a8ce4888b005458f4441802a2c9220ac015147d104e00a8c68882300546214405802a2d5a201c01518110ff600a8a2e87eb005460b43f3802a2fca1e2c01518490eee00a8c26871700545364389802a29a21c3c01513f90e1600a8a6a86e700545d2436d802a2bd21b3c015170d0d8600a8b6886af00545544353802a2b8a1a5c015156d0cfe00a8a9a865f0054235432b802a2b2218cc01519790c5600a8c4e860f00545e54305802a2f5217ec01515bd0bbe00a8a5685d3005459642db802a3042164c01516710b0e00a8c968583005463542bd802a33ba151c01519650a5e00a8cf0852b00545f24291802a3262145c01518ed09e600a8bfe84b700545bc424389fe1342108d02b041b40e41e790308093190c333800d0091082683891c520f107de2b3881c83b307f42df8288839700540ee8c68838b1d2c3a68022837315a428c41b5864229120d0c32f04ae09647c2419f802a31ac0cec01502e61a5c0f4850e82e700540f4806b0ed600540b981e91966))))) (q (q (q (ReplayFast.packedGroup 6 0x73c1a981a1024203bc03f853b071611341dd80cf048611940e181191456174409f412186f6034c0ee81db03a204820e1c6fb0229064e04080f482430d4c160806b052e025c21487b701821134412820b23d202cc34182a3024203d20a9c2890d9e0ccc192862f0c62076437e889d0e5a1ff206dc0db01e902a605490cb03ba143c15e820d01a6054c23f86c701ea0b940ed837b038615ac24786890492072c6c1838d004618c41d38193023a082e14c813e839707ec17186310319070e17282df05da360c42e85bb03b1054e0ee850f057a034c1bd85b3049e1a24345828305be0bb442e414d89d24b0a054c14d02a6077486580f503a2075c06981cb01de49fc05481c320a6082a0e5c1dd01ea07440eb81db00fe111c0e18015034201ac1a98211078a072c1c2846705fe0e842684211826e0e2c06783a10e51082e00a867a83870dec069850f057a0a9c0e1832507360a0c344830b08d20b6436382ed02a606ac3d6873a83870dec0d58d1f061611a495a41a78a823e542038f968107020c07a417581ee03d209dc39701e902d6453810f0fe202d207ac0f5027630f20a8c4ad105904ee0f58290826b120c7c540f581ea0a4c5e340f581ea04ec09a8c9d18f60a44641831b056104d609a8057193d04ee1488135193e04ec2398556826b1d8c64e81350522211c09d413598f603d409a8abb0ef61ef4411864d013a283c3e081510ec632742b182910276161c0d38477092e3234641858507ee4b8c29741518b1a0a4207acb7f052204ec2c38151193e1d8c28b8c9d08ee046408985c50e3637ac07a84f082a30a4409d82c70aad051e33684ee827704ec09a8aba827704ec5268c930522051c64f80570c6e32746018151191a13fc2e986e1000a4a7461e829916fd05461488df1256630f414e8b7e828f0a440a381eb1879051e649813b028e29320a5c1510f6d051e1488763193a11dc2c6856305220dbc2c1813d08ae47bc8f98c8d1806040c2b2851d022619d209dc1e9052104d60f28290822714cc61841118b0e1c4a084c3a915da082a03cc07902120fc41f3902e82133bc41f28ee880f340f477783e92059015e08486630cae07ec0358569022207a408980570c5e1cc439b81c30eb60abc19082f105e601e40a5405780d611dc02b86ce82470b2c108407d8a9e01f2089c10900d611dc2b480570b4214ec08980bf038504460ee806a821301ac02b86c90d9a15a409d91df0e661cc4393832306420c9447d812280af015c03540cf86060c041f94015802a0e1c1fe811108d9005600a83f5067d015e02b81470ad205d41208755026a198c37c8575051608bc070866903d204040f281eb0b4216242ab92630c6e0d3c86483a9025e0aa4067854901ae141408484cd045245ca067c57b019e0a92154c105078d09061458057045e03840a385690eb61ce43a18321064a18741708283119d08be0ba80570cae198c0a3822f03f61ce2117c6370516015c0f481e5069e051c2ab90c901b6152409781750cc6498c37c857525a6109c800900d045e3b920bac14705161b420a3c6bf0276090439980570ad2477c19083230e4e048a02bc0570d7e1cc409d40578a3a148c27c828b0aae498c31b85690552173c3c4813b000a1d6c080812f0cc6195c1a092d32192015c55d854903ba051c16181370ac207ec0db873b0f760bec67d41478a46040428e84f924c618dc0ee82c30ac206dc3dd84eb019e3ffc7f9823b02e9033e067813d16fe0a6461a40cf961e0a6457740578a3a0aa42e7813b15da148c1458557010607740a385230a3a0aa42e7813b15da0a2c0ee863724c64b4c0c986570cc61e2409781010aae033c16580d700ae04f40fd857909aa15dc15d8b0508a62c1a067c057019e1cbc2bc821101ae08d426a916885970b2c81a83cb205d0b2e1ea82ca80af015c16d42a59ff63ffc7fc82a51f690b6e83c9069079e41c2165c3e120510b26207840b20550b0e6178c7317f22c742848c748563079455d42a985161be4380873524c618dc42283bd10150a2e23b806a84a704ec03542418e02147a106c62f0e421a2c10c862884171c0409d41f9875a21cc1d54109876607e408484d520fa0f5483b41f987b207e20f1cd710f0603520ddc077242906b61cf8410834306841f98347067d06861a1834d06ad065e12480e501d61bb40da828282330edc0fe88ba8213464c8d483d522f5036e259853f0a6e15447a440cf841a1bca02cc6a92101015e2a283e107aa419a024c1eb009101360e285c6809304241dd804d0e461c846f983250b16478c186817d03ce078c0ed8057009204241a9805906da046424d82e908ba042c0d6909b076a111202cc5630e4604fc1c5844d0402065a02bc1090776079c180838a809301ac0f1848102120f1402681e7070a042c18081a100ae01241b9830d03590126026837506b2092406d91d301ba033c30e91dd1192016402487fa80af000410b82e100ae06b41b9835904920b9a0d6c25325a6435486c92470416090412c8f788343042403583c503ce0e1418081e30902076c164804d03420bb410c82e1035a0dcc0dd8201091a412409e84550e4a0a2c073857d1f0a041c04e848885173c2404082c2835b0134170821706b2092413181ad05ce039c15441a180d606841b9835904921f620d0c06b04a606840dd848c8343) (ReplayFast.packedGroup 6 0xc6488e43b78b760e8c1ff4343868608bc61f438389ee2a1c3258500868b0d1c1a28a8682172b5408582bb9836043454e415382a62a1a0b6c15d025e05e45768355075216e41db82bb02da0d4428c416d845e381c0b6815f03961ab48c6916b216a41ea15dc3b7075217e41aa905315da17f4861817902ba04bc1c1816d02be05ac1e283510a3208bc8ca815d002a07ac0bd859b0eae000c8cc82bb0ea22a743038c1a878b3ebc8d2840b23150ede1d485f906aa2bb42fe90c302ba00540c983b71ed23c4c7b682bb0ea216742cf87571ec20a7c60d43b782ba005423b86b90a310e0e1c18f6882db05b407a82e7065640ac861903886e7047c8c48356863f448c88582f1222909ee2b0877b233e0dca04ac09509320a340248492812b068404a810084f309ec13c41d38d6a00320a3c101076e286c1c5856708e602cc0e98a710cda1bdc0a384350c2a0fec327869483a70ed452183b71436040418f81d2876f0ed414c8a42876b07ac1c543b186424ae21c0c38105450e9e2c3851722690e862cf83a086d7036c041851d2585048e33b836b02450e8614f83a08247048c36784e903f90e8609d8f3c8013002419091e8873f0c8c1738fe4873b3fa41a58fda87373d141748f52872f453c8b882fd1ebd0e367a882e91eb90e2603c85d6870f161c27342638226038a0dec1bd1aad092600792c283eb19d461540ab99d607d46324017854e0d748e1824901563efc1bb801704c50e1627488a887073d5c2058ed087030d4c3bd813e86fb0b0c797437b853e064c2684375a2d60bbc8a44373813a193420b436f836a47a21b6c0c708c6187401340658c6a01921b3c04503f10d961b28367229a0bbc8c8436785fe0ba48ab4365a2f24504161916e80b7159402d436386220bc48a6435b8c7e09dc17f80f686b343d410e90b886af03a4227818705860d3e876821d215903d61f380f4869b0fa407a434b87ca03d21a1c45b01e90d061f180f4867f0f8407a432b87da03d2192c4fd01e90c8e1ed80f486370f6407a431987ae03d2188c3d501e90bfe1e980f485fb0f4407a42f1879e03d2177c3cd01e90ba61e580f485cf0fc407a42e587de03d20c3c3eb01e902860c382a8812b0254050417b82f60c42034c61300d10b6e829850c833b0df40ce401d81da0072165c5ef2451069631b806a828306940a0421f81260e02034c069043e0852164d03b05923df2163c5ef06f1029e00d80a685870f7c07a4217853212620acc15901a2085c18b42bf88a603d215ec1ff004204b2158c1d10aa90a96932848311a90a7e28580f48343068415e420589f608120a5c3570826104418a845908d61d1443f814b08510a4631e854c841b0d8c13441b98522083427941238106425c3674079824603b403c419585260a7c5ee407986ca23e403c4081855a0a1a03cc06b0246166412f83650eb6097c035812306ca11cc152808100f207943a491df0c86197c0ee81e9001a04040dc81950c6e04ba0dcc4bb07fe0064902419585220834281408180d6048c2cf836511f201e46fd806b024603d423981e524c6097c1b281e901ca477c080865f0ce206e431b8875025e1d0430a861b0482065414384cf06fe0204773407984be0d943ad812300d60a9423981e9020237ec07a81e524c61a6c31b81090e6641341208078854b01ac2cf8122852313cc404816302ce3b9a0e8c1d102e2237a127c8cb049e058c0b68efe819f033c07a428b8afe04f411640218042006c06c425da086058c8d3425b84be0d943ad424fa06e3fec0b38eec8247097c03583651c061a6c94e831f23be07740918fcf085a0ec41278b62824701ac1b2825f0246068c94e873304b6047e08f80f484b701ac2ab926303ca1a6c31b929d063e07a4080812f06ca097c09181a30e6607ac12d871723be35fc00e825d043a1e6212ec06b0c6e07a40f5831f02021a6c0f292630481096e07a82410af5048e03586370d3607940f4812f063e040412f836523be155c94e8e030372498c0f5825b02461864393861b01ea09746bf80e7109e098a12ec2410cf5048e0f581e50246096e7e7842d07622d8c0ee824f8022003c95480ee8247048c38b8fcb0b95048e0ae812f024603d2121d0770d5641fa120c519053e05ea117c46101e9048e09181790a3205ec230837f0de5084658b813d18c108360b0816902ca3bba0ecc40b1279075e0368a9e83a33d540b48efe839f000484e84e1083a139a00fc01f0dd1068634b806b03421daa02cc6b900b1072e1ee80f4835b141407a41ab876a03d20d0cdf306b2096a0bdc15d057d054e085810d16a90486795905f02be407a07bc0f71f12095c7d340f784aa096485d40d38e8e042c5c540cf8a0e4b9c79483d7221100960698bc903ae077428782bd004a11d408082c501ea03ac07681d103b60204067820b08b20c540d68d9e819f077428782bd004a03d40eb8475020201ac0ed808103a20d4c16280eb01da034c1bd81ab23d2110c0cb86c30d82033c133909d01ee0e7427c852505be1cd40e7853b0a62131c081817b0f621ee426d8b4518dd02a6009801b01110096069837b0152073c09081dd0a1e0af40d0802502a5070e185846905b1054e29d815301de1a24185846915160a9c383881704ba18c445b86d103061e3416c41a186f6034c0ee850f057a076c0eb81d10152)) (q (ReplayFast.packedGroup 6 0x71c00a835f08220c541a982bf00490136318804d06be0c1a05ac049015e04fc05d821902e6190c00483bb25a60a6410080b500061c340838304815f01240ed831c810f02ec02481730c860024170830b05be021c39b83bb017e0464057870d06a6078c23240bf87764b4c09f820b0402499c8f585b108b102d620a836107e611ac06a86eb0169021e185830f0176086402480090d9e21144a580bf0e2e021c38683990046060c27480d10105021e05d80090d9e02fc38b894b06160b8418780490c86021c057885f25a6002439a80db01a3002c00a811c817f02ec00486cf05be02fc0c84087802e021a05fc0bb06160c3c10c804900121cd446c8399020e060c00a811d062a104415f8002817702ec05f863b0d7e03440988159261204dc28a80bb061602fc345813100921afc31d80d102b24c2409b873511b20e64969810715da05cc004844f04160eec232834f023a1bac1b192aa826f0c2c00491eb01b635fc7dc804506ad04c605d80bf0c761afc068868b061e0ddc00481db058a04c4292870d004613a404180a101c20c5a098c73901b617cc0508023055e0ff2068c0090e5e07ec27485f706ad02fe05d8009017e1cb436740bf817e0ddc142833301760c3c00482f901a21b3c1bb873311b204da068c28701a20a1419981db02b603fc09887330dbe04da098c0090d9d02fe00480be817702ec390868b0c8902ee1bb8131017604de31886bf0bcd02ee1bb8131001202ec36741318e3a374205dc1fd0bee0632043c35300d631bc23581e307e5011e78a82272125005610581a100120a4c14a81db02ae046405780470e1a0d4c00b8015017a0c24098401783b6055c0b983530ac603041a481db026e10a40db8097020603bc0f68199010e02140c08661033a0a9c00b80bb06420cb430082d704d21b84321875311421efc20d8294802f19840ce817306a610a404b8017041504de0ed81ed01821edc3df841b052a04a6060826b0f6e0c3c3c787bf039204dc41e8661033a11346fb819b064a06ac38a91b8813718c4317857103fa04a404d433d86161c7437e8b430e1a1d72184c06b0f8a1ee426d863904150c1e0ed81ec860b0c5415f84108337066c232429781ce12aa13dc2e91df909ae0ed84b4849b1d3419d833d06520c2c23484f4848f11f427f855c841b0cac1618f0b043a3c6a0c8c2e11281050619582ff05863ce2029d0c5075a0edc2584025854609ec1fb80c0801311dc0048053004a0a3c09f402588ee009414a405380a611dc160405388ee014c21d847508ee09ac14b820d049a091c0c881db077612840a0429783b61102135c47503ce0404106824d048e064423b837108760eec0a084190d4211ea126c20d032211dc23a8451004a0c1418383f704f6014a106c477001204fa0cbc3f704f5064623b817380d60a5a012c04908ee002409f829905810026075817304ce05f40cb847700120094106932b001e0642106c47702fa05cc004802501d608340cb4025804a1a4c0f6420d8d92188434a81db049a08340f641918f4a0c2c0c8417381ca1b040b9837723d106d612681fb109d065e0cb817388ee05f422b401f8d2e011c3308172801311dc23a80eb01da1114004845d003e00a6189871904d6116c5a3401f88a20d749338309054e030420b8191003e00a40ba4191854e470c362861b0ade06d447e8817085d00a61848191256a1b8427c85210e621b2432184650546116c014844c88bb03ac00b8009888a03b407280eb08ee079c23a869708ba117c0cb92670011117e23b81e706df1ba40cf400986de0024362909d02e9111607580ed0d821b0c222835d0e223efc13487b5049a0ef418985ca888b11d407586c104ce427423b81e70d2e1174222926710de187c0cb800f11ae1a5222ec51b02e60b0222dc46502760a8a0edc1db004a115e16082930529115632887950145114e1bf9062888b1b0c221c0ed02e9105e84e8fd287fb07ec17c43ef87de0ff2209c56725990dd6076843908260dd416182ff2279104e8c6915305d245d2207c40f082645f4174919488270cfc178916a881f456489e83112291102e885912101ea3cb21f2c3e51eb5101e7ac8f5d1eb61d443ba4405a35646141779160818731440618b1684e71a7c31a82730c1a1a1a201c403228a3cec19191368807100c07a82fd22cd100e7a382ef1ea90ff61fe914887cb0f948a543fda2d60bf47ac43f5a4ce3c7a1f8c6b707df0fbc17483191e810fbe89e83411e990d3e1a782e906b10fb662a8c6f0dd62fc20ddc6cf0376020a1f5c2ff05863ce47748fc102c63bea1bcc379096216e41db801923e90fa677883111dd50f9e83c834120d90f9617e834122d90f861f08f6287c741cc83b83191e01055639b815487c30c648ba430186022fba065c0cb16810f7e17e907086f70dec8b78f5d05fa45321eec33f069a3d721edd19506823da21ecc33f069a3d621ebc3d707b20c6c0e58f6287b33d34173917487af3da48d2832322f90e361c6912487ab46141918f7087a70f447b18f4106963da21e8c3d122a60b9c8ac43d1869a03d48d243cf996e332c3268b90879b0f347a68f6305de3d021e6c3cd22a60c8c89e43cd81ea0bf48ba43cb86820cac8a9438d9e660d04888437b86f6450418c8f4286f70d041c641d986060dea0d3c54103b2069a1e2cf35224e) (q (ReplayFast.packedGroup 6 0x3b7c031860b089206c20b3c1710646059c173911905be41d20ecc009026203ac05a80bb01f2009408d80ed01ca014c0ec822304d20b9c18d8f4f04ea3b6a134c1dd04ea0e7c76f4223844609a40e58fed04ea469a134cedd04ea3d92111d17704ea3f8a0ecc009026202d405d802501da039409f814701d603e408d8053044601d45db8a8f068e064c0ec88fd00ba2f7492b81ad17c1088e0c98e5f084e3c3418d8f1281870a4c061822280a7499c1e091f5050e0064007889f0322099c0d7932504f2014a0d7cbb705322d3207cc025001204c404685c30b7202ec05a80eb01f2499c312811b01da04940ba83d707520eb484e81490022003c13383ff005e06bc05583cf035603dc5d541af8e9212e43ab40f981da002405d81af027e051c098808d0b8616e405a80eb023601d4072812511de0a7c0d6826902ea188c992826b04da03e46d280aa81f307a493280f9059a04aa136c1750022003c1ff91f7090609e42a6426b8012337a134c3a9075a4274008800f04ce0ffc0178269031e09e425c4269973e09361478c60835f0394143800917cd02ee05a80090176186430b861b004a03b409f80e5028e0a1c0d782870326093415a8ee0849b0a4c26741af97ae06540c98edd1eca11247a44195853e06b45ee814917c102ee00480eb026202ec06586330bde237401985ed04a6098c012811b01da04fc03a8147068a09348e282a5035e07640ca4263816a002463640bb8176002409880eb019618cc2f788dd0bda094c01280ed049b053c1e6424598a61d8c667423f99ce2cf424a8c6e847b21bc3674237a05e0b94774422b87e20f9434f83ee842f085c115833f05d24602115d14106224572103c20720710896188906c84373bfc77d833f1e0508667b683dd1e85085e8cc836322dd08368b8919b05e2453a105d0f105e243a20bcc519045e05e2103d03105e240aa100c101039a093a0f5c1ad071e07aa0fec1fd017e10da0fed0c307520d541d585b904da036a0f5c1ad0356459a0edc1eb03b507ee08c84310a7a04a20c0c181012a0aa20a0c4030282100c0fd8f3d05d23d220fdc40306320d0489c41eda1fa10e487941eb83da061c0f541ed83da0bfc161913a83db07b48a341f783ee32e20fcc173030507de3b18c4883db0bbc8b441eb83b60c6c1a59136808f011c119821d1e4504ce099820d1cbd04d60b9813483c705cc0f141e98906031a0f3c173017e060c1a841e5881607941a0837c83cb3ca4195910c83c704640944135828a04d20f0c3d70d4a1ac434f81dda2fe0c8c7b540d183ba078417f80d083c3442c177911483bf077c0f0918f063645b20f0c187062245da0efd1a722fe0bfc8cb41dda22e4484174910c83b7076c8a29139062245420edc1db22ce0bc48c541db85d20cfc8b941d580060ba485b4015882600520e4c1f70029071e1b6801483830dac00a41bf874200520ddc367002906de5ca8014836b098c00a40e381c6005202dc05b0029031e063801483430e1c00a419f874e00520cec8470029066e3fa801483334a1c00a4113822600520c8c1f90029063e0f080148223044400a4109821200520a4c149002906361158014830b2ddc00a4005800a00520c1c68f002905f60c7801482e7161c00a41598a2600520abc51d0029052e28b8014828b159400a413f83d2005209bc1d5002904c623980148253168400a41258b3a005208ec59b0029046e2cc80148233159c00a41178a46005206ac343196e0afc62840d185864422065c7cf011b0e2404640c18b2e005205fc5c9002902ee30c8116816b07ac00a40af802a159c30a80b8812f025c0578f5f067e3dba057c34d0682466a04bd15f1e8a0b948a7409583ba0052043c283051222a41de400180020cdc39b873105a9021600a868f08e2070203ac1e5002901ae836915f09aa44ea026d06920e20bc483c4029a05e41b40b19150804b167c00a401f81962c6a00ac0150341005e3e1823d092100560268009002a007c0778097010e00940578095054e049403587ab03b6077c25280170295007e0438025015e007c153812506261eac10383a9002a00240dd80750051009600f86e8802b025400f801506de013200ac0b5010e0c2c0df801f054e081c1ae8009002a02140c08025043621c42e288ba804b021c18582a7040e06d41ae82f50e421c741cc8236802b021c04a808900de01c40da9213002a009205ac087061606fc00f86e901120f1c0378802809b025402640af833e02560be8087803e0a54146813e803f021c00f81e70129007e043838b0176002400f80af0da20c3c1bb800901361cc408a8817028a2142057c0bb00120c3c0ef864f016a1a241bb806b015e15bc318809b03f61cf415786fd102e385c2c08369028a387a05dc08702020c3c05d82c5004a113406081ab017e0afc15140bf80120912012c00908b20c5418281ab1cce009488a822521e102ee05a80870d121a2c05786310cc2008c0808415168618e410b40b58012007c36640af8012007c368408780920574026c0150581007e00f80490581009688a8231047a08fc0018f47100e45a200fc025010e02ec10c804903b601340ab801f03be04a41c0404d86ee0ebc08382af102e0fe40c2819d02361cf2012c0bb043201240b983770c86003400480af027e02d4153833d049a041c02686cf04fa) (ReplayFast.packedGroup 6 0x6e0c58b608033002409f801900f6016c00d80e700ba00d401e802d0066451487b880d05be010c0ea40338012006403d805b0036039c02e803d005a00d4019862b027e01540f6880d05be010c85b40558012006403d805b0036039c02e803d005a00d409f82e921d6203416f90ab008708c4068403d9fba3f8c1748fe6805b002400c801b01ce0174021802d011600f2021cfa91f3e0ba47d1402d803600d409f802d078d00f6004801b01ce017400c80330d2e00f42d685a30c2618348b391391f4645dc20486bf06ea096422a403d8036039c02e8035003204fc02a803d043a0f1c02190b680ab006c09f80a90012006400d80e700ba459c7d4827100c200d40198095027e01542658069042a11243eb918f0f261afc1ba808f014500d6004801b01ce017403d805b027e040400c8035228a3ea47f3907722ce00e40458063010e43dc1388613011b023409c8646811b07c42d487dd0429021e00480e71f52022c01c807f027e203495081d5018a01040f79037016e05843c887cd0bc6027c101840d01a500d600d80e700ba01ec02d813f003200cc01a8fdd1f3e41ac89c808b087e00f4875806f101a4cac95090ab04de00b402081ef05ee03cc816403d887e14a201ac01b01ce017403d805b027e040400c80330d2e0ba47f18fa320e6022c01c840900be00d48198041254243cc0f88271093a0e3c35f837501461e443cd87df0ddd00d600d80e700ba00641748fa3081200e403d805b1fc600cc004813f020218ac0b080d1006a07b44068733216e00f41b2403581e6022c00d80e700ba01ec02d8019006607c413880b705ee1e441c780a30069006e03d813f020200cc00481410036471203dc009011a07ea00cc033001201ec02e80e70032136443c92670265006603d805d01ce04fc0808019010d01ee019862b00ea04fc004814101ce02a40fd810100f60b0c17780bb030208240b4816301a240c439980c3830a33d205dc113028205cc0da84ed088e0b8c061903080f704fc004814101ce07ec03a807b0175031e0b98141022606d4276844705c640ac061c16f01a102ee0a080a90302044c05d81450982061438580c7014e022205dc101035a0a7c6538cbb19ea0afc815816320d101ee089819e80330cac16180e70012050405d807b0032206c77d40bba3fe00ca00cc0330012039c0a0813f003206f2046c1f90012039c0a091c50065021e01980090282186403a813f0032006c9058f0f1aae093a02ec009006607ec02d80ef027e040400d8fc880b704fc0808033001203840a0801b0bc100d635f8374806700240ed811f00e208f200dc0330012006401a805b0e5a006a02dc00900b500d630c82fb0e7a0f2421c807505f6057401a81b880b710e40f240359aae47d2019c0090e4e006e7e081108033002405f91c4801304c400d802502360064004839123fe47140c68727115d002600c8009004a00d4098803300b6032c35a86a92355016e00c8009236500ce00c8009236603b401a80330d6a1aa41ea4033803204c400480ca803303b40128035003202ec35a86b90d520f5c01981dd234d00ce2fa8032803301d409f80ed0236009400d81450262499c02e90c902fe21bc2418019001e016c3d980a70a9a390c98e405d8236009400d8145006a04c400486b500a6003404691f50782006409a84830c7a1d242a640538d72030a00dc053001246cc02981310012032c098801b075200d402e80250d6a1aa4202405d80a6006c0048f7480a7009402e808700a604c400d83a9006a030c01a88890d6a0f4a061c6b50d5246c2043c01b00660024098808d00a60ea401a805d201200943548f6b234e03d48ad405d803604c41d480ba80a71ae401a4033826200243fd80792531006e01a86b9006a002445480330d6a006c35491b10be6014a02cc0a919e9014e0128738806703ac09880090bd617b446e8253029e02d42f585ed04a6002407588dd0bde22a401a813103ee00cc09d86a922c100ce14d8b9a8037002445480350262006c0198425004a014a019c01b006602ea00dc009006622a42dc80350f4247d41e480750036003c09f812d028e1aa435c825d00b1014e861835503c100d6098800900a600d402e88a90751017609280e5023600d402980eb0262002402e85f9095e0eb4008800f0f6600bc25c93010db20cc419d80870d210176004813f028e01d40128131006a427402e8053196e03ac2288253018622a40c740c384ce2eac13b81ad198a2b640cb8ce6806b00940298009006a46cc221403580a60024348800900a604fc0a3813100ea0254864888924ce425c1d9805d04c61a0c05a80eb08a20ec401a91cd018646cc1e940c3996e0e0c1e7820507ee161422588270f722e0c3728911020607a202ec0530262002402e40bb804a110a02ec08d23e1014e05d8131001232dc01280ed027e051c029909d02ea499c02e829f0276454411490ea80bb009409f807500a604c484e80f9017603b40ba83c123ea09ac0f4818d05a2029a029c009027e051c072809501da009407c80bb016a04c465b80eb00a605d493383c1050e030c0d78193263a01e413381bf026a2f72029c13f028e03b401280bb00a6064c02e405381ca0764143826f001204c407580b5017603e408d80ed00a604fc0a381ad02ce06c418d82351e1906c60ee8f4b1da2)))) (q (q (ReplayFast.packedGroup 6 0x54077801b085602d406d81fd21920b1405982cf0d962eac1268be0802b0064004801503fa078c33f4015802a04fc0158021028e0a7c0d68cd48043002400c813f012a0054015802d016a00a401080790cda0102010c095007e008409f8075002a00240158019005a009c1d2814500461214155812b0df6130a011c009003204fc04a8015005600b401380dd01b600cc01a8029008600642f780230ae2186c33c854f11f1010e014813f016a025400a80090056006401686590cba0102014c0950012006409f8015005600b406e8145005100fe09f809501ba005400480db005600640168033004e00d41d282ad007e03ec3b98009016a037406d8019027e025400a802b005a0e941568033004e00d401f80fb097a431c2558559020e01060a381ad015500fe2438992806b051400c85ef00e6490c0ad8535090e130c01a861b0c661c3404240358e661912013c14501ba002406d8019027e025400a802b005a00cc30b803500e6490c0ad853506ee0bb424382850986094401340358012005406d802f0e5a0ac417f8572805f04fc0a3402d81b617bc08083ad058e004c082820106560bfc77581631df900ae00c800901b617bc06e809502e600ac0a28149036e120c30b8073038a00bc2a6809304c200b41d282eb05da087a016c173028a120c2a680930ce500ae00480db02e600640e490c2802b037403a813f003200240158f55005a036c7a485ef002a00d486192c30066013c7b28eef0d5610f40f3803d8db6051a01ac0150037002405f4015801200b406d813f002a040400c82c7012a17bc1d6810503720ea40a281130e66130a00ac009005a036c0158f5501ba01d404a80b5027e00640198f650d563d240048f551eca10f408c80bd072a005400d814718a233145658b2f0fca091c09e87c7197e3c0427580732486056c0bb848703e9006e767866d17260954788805125a900562008009002a006a019c00900661afc48f81828067185408c8009112610d41fd868c805b01dc93391ff1ce500ae09f8193028d00a648f8128803700247aa8f631eca3d2431a860b087a0cbc415887d04e61a1c78f826f096d0066014801b0032002401580e1087200f2015c029003200240158fdd1fce0d0476e402b8036002464881408053006c014802d0c3200cc16e802a8067006c21c802d80520064004814101c23f841778fda8053006c00c800905860cac014814119223b62014c2ff0586006c00c80e108723f6200dc0190012047c00d80290586061c0708fde8053006c004811f003203841ce401b8012047c00c81f30012047c00c80e11fda0cfc7ee40198066002401680330872006401a92110052006c01f821d215500fe0048019006a4844014801b043a075201ac0350052006c10980bd0032186430a82871c620e3c5eb86ab22ee0ba48aa40358052006c10980bd003200241388035007e186430a9167050e050c8c7403f806a002400c801b24224c5201ac01b00520024114918a806702f40198009027e047c0a080ef006a02fc0de91fe806b002408f91c5028100ce004813f028e047c0a08619006606e43968111078100ce004811f1f820502014c01b017a0024014811f01de04fc0a3802b05860cac1f5813f028e002408f8141042600cc77d816903ca3f34099402b801204fc0a3811f0282186403a80ef005600cc158872d0e6604448f181851aad00ce30c8f0f017e49fa015c009027e051c08f81411f82093a014c029005600cc01a813f028e0024815816f02c6442c8348095018e0282019c439006500d6177813f028e00a40158033006a05bc04a8163001210e406890710176028201ac009087240c2019c009005b04fc0ed80710036084c1b9402b805204fc00480410056002421c802d088e41a41779070805b04fc0a3800902d2034403a87330152030a015d05503b500a609f801b0426002401481db00e20dca014c2ff0586006409f81470036084c05e80290c32185430b8287227e09c435581948053006490882ff0586006c21c821d214d006e05e80190012006c014802b027e051c01982c3030e0bfc87690e71f9202fc05a8075006a404c0b7802d21bd00d602085dd243a437c0b4905680670064004802b027e051c874834b05de43e48788fc9017e02d403a8033202a01042ee921d21c205a482c40338012051c0b790e1005b0c2c120402b805643a407a8f1c80570b0c1958f1a805300240149267028100a6016818705860064004813f00de20340a3829f142600a430d92a10c661f3c054932b007e16ec2f6802b0866070c262807502f240147bd8255173500a6817802902de0b7c887402d801200b409f8147053e00cc93381da806704fc406806f0032002430d92a10c661f3c054932b009200fc02085ed005618fc262825316ca2e5c3b18b98805b002408f814101de1c5c09f802d017e051c0f281d102de05c493f8eec8037002400d8839003600cc19f803524ce43f201ac01b00660d0421c83f48067006c93390ea805b0b7c39681108037006400481db028204fc01690eb2152186c95086330f9e02d401f88dd0866023c1ad801a805b00b40048141027e076c00c82e921e642a430d92a10c661f3c05a803f11ba10cc04780f7003500b60048141027e076c00c914521ee42a430d92a103aa18cc3e780b5007e3a1446e8433011e) (ReplayFast.packedGroup 6 0x64172903080c7107c576406182ae0154962814b027e0f0c04a8105029a070402ed2a50029015602a805b831202540a582a8805b00b410340558786020a029c21b07ce0d34172906880a309ec77d40498632072c83c40479e5a3cac1888f308087010c18f4039a1921b3a004c00920f23fa47d5914722d243e4309808b04e200e4046404380860ba419f91188087443c18891088083002435c9194807f01d4097403d82f6146414e8152805f00bc004802187de00f401084e1007e0c6411990ba807f002401783ef0042138400182330079008601f8157004100f601780091e9a3d6417f83e10182002404c802f07de00fc6968f4d1eb20bfc1f08041027e01d404a80ef0d7a1324779804309c24a040ff804705023dc4366843d0079010e004802f1e9a3d6417f815707c10106025883125020544210403f801200bc01f8f4d1eb20c447b4403f807e0b9418c917c807f46540e5916a806b0ed4125402f805e0e5401a83d3004a00d401783d907b500d68e2814b000d00be017803524ce00fc1139104807f010401f802f008602648e291ff001e4a040d0841d017d0106933803f005e00d48ac90ef0082471430c819d0c6501062f88221215d00fe0178043006a026401f91590c323f040049149079605f40208100807f10dc0b9803f0322004400791f5072616e41d484b9031d010e7568e590bde12fa020d14920de0f2c0b28737071900be01780359e82001c019c14b006500be01a802e807f0de4862403585ce18ac01a803f0e2e0ada01fc2e705ca00d48c6809902e6073c11d90ce806b0b94012803302b2138411d80028067055c018d1f7078216e4124402f85ca18ac1e88025229100b60168311067e40a2016d03505d240ba015c3e91dd9009e0128045059648a495285b92012009a014d2c3004f1b4400a4023872e0e6c1a08319228500660e583111dd9005645480070012047400c80e70046020c2fe8014804700242f785ed102608ac1f7837b0ea233ca00ac01901ce04fc0a388a90012014c04185f904a6008c013831906223dac7b48f6d087a0052013c0090006064c11a8f568047014c004802303263d1a011c0090106001c0ab905301662eac01182e522fa095c85c40239e9a095c78640199152002400c843307460e542f785f90bfa13941298053027e051c03a80b5000e052c5d5801d81ee02ac00dc1ab159632fc1238c50803304fc0a38007023a01d405a88a90012055c0a5801904ce006c2f788130e6e008c115801d015233d40aa81f7001208bc1648e8502a5008e133813f028e02d40048cb71756069c31f830301a9006e133800702ae00240298cb7175618fc00582bf1595006609f88a9001242742f885fb0106103c029821704a603844068cb7050e2f9c30882bf002b1d44665400b801203dc31f809d05d20c4418c8ed106aa3e82003c009003200540228021000e42741d6884101ce1b441c28022800f00540048019008a04fc070801b01ce072448f92a50bea14ec013800700164a8401482350042005400d8fcb00560bfc1ac402b8012113a014c02101d1009e04a81c90a76002400a80e7123e00bc00c8015008a4a9403a80b5003604fc0548089030201bc014802705e900a600a801b1f96008400c80450012077c3678081099e08b414581ad08a5009e31d861d038e1a5438380a68047005400d8fcb00420024167826706b62eaa010c0150042185400c8881004600248f882cb23a20a5a011c11900121afc09480e7123d008600c8015003604fc02292a1004e00a41438be3002a04fc00c80452542025400d80210f52008c0138029050e051c7e48009035a07ac5eb8aff027a090a014c0e10029009e00a80e1002a04fc01181470032006c010804525420b2c71881ad015202d403a80ab0e1e35ba011c019002a220400d813f008a4a8405a80e10dee009c7188147035a008a013c13f028e006400a800911021b3437b8e5301ce038400a813f00320114950828700363f240048029004e06b45f14029972607ac5a44027801202445ec40218032005416588810012008429d8899004e00a437d85710d9900a600a801905962204010853b113204fc0a380270052006c7e480452542002405a80e10e0602ac0d681eb1c6209145eb40298032005409f80452542038414340278042006400a8881004e1afc073886a804f185400c80151102008429e8119001247c46fa4021803200540e48880803700540b980190036002405f8015027e00640228075004e4b0c06f85b90041009e24180fc80434024071401b839206ea00ac01900120054077804b005a006c96192810b72036c1e081730391006e004801501de0064025802d0166025409f801b004200a401991c5005618bc018802715d6051c0d6813d07c623f472f40278012009a015c02b0067008400c8009002a03bc215801b027e036c93390c9058a0b3c3658147035a38c45f3402d83fa20c406d402980420064004801501de10ac00d80b5027e00a40a381ad0056036c93390c9058a38c41678bb68057008400c85ef0012005409f8147035a03bc01886330c36397a014c01900120054077842b016a008400d813f0da247146298147035606b40c98f488043006c05a802118c9009e386809a8043006c0108009002a03bc00c804b106202cc05840238ef22bf2010c0090032)) (q (ReplayFast.packedGroup 6 0x45c0828011061a0122008c015002d0036005815710a602d404a80010e6e00940a5811701420124022400b82ae002c01380010e6e0264006800b0036009439a814b042e103c04a875101422cf4673813d0089002e04c80010e6e003401280830016055c2708395004a000439b80b500ea006c2728011009600a2008cbab0296055c00e400b82ae0094000873701061384010905300ea0b6c00d8bab0706002c65b400d82963f2c0a5809902ae0034018802f0d66009400087350e6e007c17282190ea20094000873702960f0c0088052803f00bc359802500021cd439b814b0786014c008875122ba0d0410c401199ce04f405a8095003d00360178099004a000439a873705f6052c0ab84f9006600340118035228e46643a886b5002100d61a686ad229a1d4405a8075012a08fc66e810d15c9008e7ab82191e761ab43a88011996e04ec66e400d80021cbc0128737012e00bc0a587170e6a045c0ab843300e60f0c8fb8053037a00347ab82191e3a101c7ad85d900c900360af9039069a40aa000c0250132052c02091c50e62008c00880b5022e055c0008075012a041490e82a9019e0dec027800d00ae18c43d5803f041e1d4416c80350601003600880410296471408b8023012a0004154804f016a02bc0438c6c80030104395873100460044000819b0866150c1fd85eb05ea045436b400181ce052c02091c50e62004405a811702ae01441bd8075009e011c015812f18de1d4406080590002003402140018652000202cc0410296004439880b50056008c03a811702ae04bc04a872b033603bc2a182bd113a048c0244047819e01440b281610ede3bac1748ee88087008c05680110082013c03a873106f6046405a811702ae00ac07e8c6f0a9a1d4421180208083052c008804101061c5c2e54041829600447e5804100c20112020c09902963f2c08b801102ae010c0b0802d008201d46ab40418022010c0b0878d0059008e023814b00461c5c02085ca808f052c0234049812202aa023d1c500450106011814b1f95008e02080110046012402390670356009402c837f016a314a023c02500460044024805906fe02d40ab8c5d02763122020c01100460094024804700a21cac08b8101016a052c0ab8075009a010403a8c4118aa2a9c09d810d1fed0166830905f05d24172026c075022e055c02e4049808e1cac0128023022e04040248075009a025402c804180820bd202ecd570f190106008814b009e045c0ab880d251a055406b8303008101660ab813d1666091c53e404d829601340ab8cd5027632b2027c37f019d013608b8101027a02540ab8b3302762caa024c075012a011c39587310046045c08080b502ae13e4026813d166629d4093810d0332012458c404d808e1cac3988023022e040405a814b02ae13e45538c4118aa0bd4093813b021a066463186d30f7620dc25383ed256a243c6ab932a808f00940118011008e0112024c13d166629d4588847d0ab61b4c09d80f0808b011402640478022009403a80430106045c080815702c201640164045810a01dc8334041a0424074174901e806b2fdc1dc8c648057045c0ab81a50f1204ba011c117020200440a58157004a025402d80cf01061cc4395837b00461b54015803500f205ac15c8f471e76183c4219249110d00d6008802500b6020c398837b019e02d401a878704a600bc3a8803f86fe31ba01ac157022e052c05a8011012a016c01280830e6200ac1bd80cf023a0304080837f01aa015c2b786cd18de00d407780a502aa0c043758bf6806b190c0068535039a0ddc2d980ff052100ae08280752439004608b815700660094008810106aa430c73d90c5003200ac0b6813700e1005e0238efc802b012483a82e520e1004600a8011004a055c270814d0d9e012c02280ef129608e200ac03302ae005c91485f50029006e35e86b50081005e01980250022055c08b8017034a00d400d805d2585006e02780610055005e0ab8117007e00cc0128011022e0254038802b028d004604a81572502003c00984c909c205541658731004a00cc1ca80b5029601c404c876f013601d40088253005e11e4359801b0d9a252c00b401b803e02ac03d813d00363fe2008c157022e02d40198025099201d4165807101321dbc270815502961e1c008806f01120c640b581651ff102260478ef501121a9c1bf8210811f0dfc0bd406f8ede01bc09083c50d7a3b9c21e86da8023055c03192810022003c04d80d9059601c4270872b023a030404780928137055c165802524f5026608b8146812715bc2b8854d0dba005c13f82f28123092c09e801e811f055c2708117066a0c9c0d982d3022e06cc19c83270352055c2708025001a190c132808f0da2074c0a385191756095c6ce408f8a9614e4940848b21850236774833f1de10146028906907be3bfa028c05106320d0483340899ff20c6477140878d7a1aa41f24085867e0ba483a40718296045c0828157250201c2036c06d1236075a03dc51900f619240a9407b80f60aea040c6b9207101ee159810f021501e68158eed05fa40c203bc225009901ce08c861f017100ae015801880e30094030406f8ede0c64090402b80561dbc0af816b0632417a023cf0306223bfa015c019008e1dbc0b08f0306223bf200cc02b003240d418c903880d30c2c16c40198056) (q (ReplayFast.packedGroup 4 0x1ac3078067016a03840738fdf1f4210fc0458037077e203c40884a90f3e25c414980c88013002c001802500021cdc8b4872f041a451c39a82170106052c08b815700aa02a4022807501c2039c26a806719ea00b424f8a5d0012035c406806880070004012800b0e6e020c08b800d062208d41148003101a082a006c0010e6e002c0128083022e003419f82350452000c40690f0801b020c11a8229214e2034873400b801a055c0008737004a0014005803309c21b3c368842d01de252c213800f1e1a0c44789400f8632154a006c02500021cdc0ab80050016138429580028017214c3684005804a000439a873702ae0264005874904be068c0d2825300561e241938005021201b4952800f002617d491480630032030426e82a0800b000439a800b0f1200ac12d81a5000a026401287370296045c0ab800d00223f2c01e802c8023004401e808c802301fc1a0803d046d0036005809900021cd43c4802b04b6069400280250e6e045c0ab800d007a0202006c01500021cd43c4802b034a097c012872f0e6e052c0ab8519005a1c5c03e400b812a00340a58fcb0016045c0a5800d02ae004495280b5002a009400087370092014a00ac02500021cdc03040118296003c8fb400d8016003401280010e6e020c0ab92a5012a009400087370296) (ReplayFast.packedGroup 2 0x1c00080250e6e052c00280390016009400087370106016c022804d005a000c39a82170296045c0ab8009001a0ba401d849f01e6038407380951fca3e94599805f0116102406688010dde26f409e88c6801b0024000873700160094041804d005a016c02280f300061cbc0a5913b22be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34623 : (runProg 6 (evenMask 217) (s34623,get4 s34623 0) p34623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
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
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h24 h27 h63 h64 h72 h80 h88 h91 h100 h103 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,Z7202,(R u1 Z3 1)⟩,⟨(R u20 Z894 20),(R (R Z4920 u63 63) u127 127),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1924,(R Z5613 u100 100),Z1924,Z1924⟩,⟨(R u49 Z2576 49),Z6386,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u20 Z161 20),Z3823,Z7384,(R u20 Z161 20)⟩,⟨Z1193,Z5091,Z1193,Z1193⟩,⟨(R u45 Z2096 45),(R (R Z5764 u100 100) u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2786,Z6602,Z2786,Z2786⟩⟩,⟨⟨Z455,Z4210,Z7614,Z455⟩,⟨(R u20 Z1427 20),(R (R Z5234 u63 63) u127 127),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2247,Z5960,Z2247,Z2247⟩,⟨(R u124 Z2983 124),Z6772,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u80 Z596 80),(R (R Z4550 u63 63) u127 127),Z7784,(R u80 Z596 80)⟩,⟨(R u80 Z1644 80),(R Z5473 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2393 45),Z6132,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3335,Z6918,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3674,Z7240,(R u65 Z28 65)⟩,⟨(R u20 Z992 20),Z4974,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1957,(R (R Z5642 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u113 Z2614 113),Z6436,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3873,Z7516,(R Z269 u8 8)⟩,⟨(R u24 (R Z1225 u8 8) 24),(R Z5138 u100 100),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2157,(R Z5791 u103 103),Z2157,Z2157⟩,⟨(R u64 Z2845 64),Z6636,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z501,(R Z4332 u100 100),Z7705,Z501⟩,⟨(R u93 Z1484 93),(R Z5275 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2284 124),Z6000,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 (R u91 Z3034 91) 124),Z6812,(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨Z615,(R (R (R Z4588 u63 63) u100 100) u127 127),Z7812,Z615⟩,⟨Z1737,(R (R Z5498 u63 63) u127 127),Z1737,Z1737⟩,⟨(R Z2482 u128 128),Z6184,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3388,Z6995,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,Z7274,(R u65 Z63 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z5008,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1986,Z5719,Z1986,Z1986⟩,⟨Z2731,Z6533,Z2731,Z2731⟩⟩,⟨⟨Z318,(R Z4084 u100 100),Z7537,Z318⟩,⟨Z1333,Z5161,Z1333,Z1333⟩,⟨Z2184,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2184,Z2184⟩,⟨Z2869,Z6682,Z2869,Z2869⟩⟩,⟨⟨Z534,(R Z4392 u103 103),Z7738,Z534⟩,⟨Z1500,(R (R Z5312 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2321 109),Z6036,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6843,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z722,Z4655,Z722,Z722⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5544 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2510 113),Z6228,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3458,Z7086,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,Z7345,(R u1 Z100 1)⟩,⟨Z1140,Z5038,Z1140,Z1140⟩,⟨Z2042,Z5739,Z2042,Z2042⟩,⟨Z2770,Z6560,Z2770,Z2770⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4146,Z7580,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1395 91),Z5185,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2220,(R (R Z5852 u63 63) u127 127),Z2220,Z2220⟩,⟨Z2946,Z6744,Z2946,Z2946⟩⟩,⟨⟨Z568,(R (R Z4468 u63 63) u127 127),Z7759,Z568⟩,⟨(R u93 Z1533 93),Z5455,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),Z6082,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3278 64),Z6863,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u80 Z816 80),Z4704,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1830,Z5573,Z1830,Z1830⟩,⟨(R u49 Z2528 49),Z6280,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3514,Z7137,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,Z7207,(R u1 Z9 1)⟩,⟨Z929,Z4953,Z929,Z929⟩,⟨Z1937,Z5620,Z1937,Z1937⟩,⟨(R u49 Z2586 49),Z6412,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3843,Z7491,(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1198 u88 88),Z5104,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5770 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2817,Z6610,Z2817,Z2817⟩⟩,⟨⟨Z466,Z4230,Z7688,Z466⟩,⟨(R u91 Z1442 91),Z5241,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2255,Z5968,Z2255,Z2255⟩,⟨(R u124 Z2987 124),Z6795,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z600,(R Z4556 u100 100),Z7789,Z600⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5477,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2412 109),Z6140,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3352,Z6950,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,Z7248,(R u65 Z32 65)⟩,⟨(R u24 (R u20 Z996 20) 24),(R Z4981 u100 100),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1967,Z5648,Z1967,Z1967⟩,⟨Z2626,Z6494,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z277 72),Z3878,Z7523,(R u72 Z277 72)⟩,⟨(R u93 Z1286 93),Z5143,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2161,Z5798,Z2161,Z2161⟩,⟨(R u64 (R u24 Z2849 24) 64),Z6648,(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨Z505,(R Z4338 u103 103),Z7709,Z505⟩,⟨(R u93 Z1488 93),Z5283,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),Z6008,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3082 124),Z6829,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4603,Z7821,(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1759 u100 100),Z5504,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2493 49),Z6200,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3422,Z7009,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,Z7309,(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),(R Z5015 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1996,(R (R Z5724 u63 63) u127 127),Z1996,Z1996⟩,⟨Z2749,Z6538,Z2749,Z2749⟩⟩,⟨⟨(R Z323 u8 8),Z4094,Z7543,(R Z323 u8 8)⟩,⟨Z1347,(R Z5167 u103 103),Z1347,Z1347⟩,⟨Z2188,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2188,Z2188⟩,⟨(R (R Z2888 u88 88) u128 128),Z6704,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4419 u63 63) u127 127),Z7743,(R u91 Z546 91)⟩,⟨(R u29 Z1504 29),Z5425,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),Z6052,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6849,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4668,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1817 u103 103),(R Z5551 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2514 113),Z6250,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3464,Z7090,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,Z7354,(R u1 Z104 1)⟩,⟨(R Z1145 u88 88),Z5047,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2053 u8 8),Z5745,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2774,Z6572,Z2774,Z2774⟩⟩,⟨⟨(R u72 Z392 72),(R Z4160 u103 103),Z7589,(R u72 Z392 72)⟩,⟨(R u91 Z1404 91),(R (R Z5192 u63 63) u127 127),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2229,(R (R Z5859 u63 63) u127 127),Z2229,Z2229⟩,⟨Z2964,Z6754,Z2964,Z2964⟩⟩,⟨⟨Z575,Z4520,Z7770,Z575⟩,⟨Z1552,Z5459,Z1552,Z1552⟩,⟨(R u109 Z2358 109),Z6090,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 (R (R Z3286 u60 60) u63 63) 64),Z6869,(R u64 (R (R Z3286 u60 60) u63 63) 64),(R u64 (R (R Z3286 u60 60) u63 63) 64)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4716,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1834,(R (R Z5586 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u49 Z2532 49),Z6352,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3547,Z7146,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,Z7212,(R u65 Z20 65)⟩,⟨(R Z933 u84 84),Z4959,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1945,(R Z5627 u103 103),Z1945,Z1945⟩,⟨(R u49 Z2590 49),Z6420,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3852,Z7495,(R u65 Z221 65)⟩,⟨(R u24 Z1205 24),(R (R Z5114 u63 63) u127 127),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2136,(R Z5775 u100 100),Z2136,Z2136⟩,⟨(R (R Z2837 u103 103) u127 127),Z6616,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z478,(R (R Z4252 u63 63) u127 127),Z7692,Z478⟩,⟨(R u124 Z1452 124),Z5259,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2268 u60 60),Z5980,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z2992,Z6799,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z604 80),(R (R Z4560 u100 100) u103 103),Z7800,(R u80 Z604 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5484 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u64 Z2441 64),Z6152,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3372,Z6954,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,Z7257,(R u1 Z37 1)⟩,⟨(R u24 (R u20 Z1000 20) 24),Z4987,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1972,(R (R Z5709 u100 100) u103 103),Z1972,Z1972⟩,⟨(R u124 Z2665 124),Z6502,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u72 Z288 72),Z4050,Z7528,(R u72 Z288 72)⟩,⟨(R u93 Z1299 93),(R Z5148 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2171,Z5809,Z2171,Z2171⟩,⟨(R u24 Z2853 24),Z6660,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z509,Z4364,Z7718,Z509⟩,⟨(R u93 Z1492 93),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),Z6016,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3092 124),Z6833,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z688,(R (R Z4620 u63 63) u127 127),Z7833,Z688⟩,⟨Z1763,(R (R Z5520 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u49 Z2498 49),Z6208,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3433,Z7017,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,Z7313,(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),Z5024,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2030,(R Z5728 u103 103),Z2030,Z2030⟩,⟨Z2757,Z6544,Z2757,Z2757⟩⟩,⟨⟨(R u72 Z332 72),Z4114,Z7548,(R u72 Z332 72)⟩,⟨Z1353,Z5173,Z1353,Z1353⟩,⟨Z2199,Z5838,Z2199,Z2199⟩,⟨(R (R Z2892 u88 88) u128 128),Z6725,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4430 u100 100),Z7748,(R u91 Z554 91)⟩,⟨(R u29 Z1508 29),Z5432,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2330 45),Z6064,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3169 64),Z6853,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4680,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1822,(R Z5559 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2518 113),Z6258,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3493,Z7099,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3803,Z7362,(R u65 Z118 65)⟩,⟨(R u24 Z1154 24),(R (R Z5053 u63 63) u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2070,(R (R Z5753 u100 100) u103 103),Z2070,Z2070⟩,⟨Z2778,Z6580,Z2778,Z2778⟩⟩,⟨⟨Z406,(R (R Z4185 u63 63) u127 127),Z7597,Z406⟩,⟨(R u91 Z1408 91),Z5213,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2238,(R (R Z5868 u63 63) u127 127),Z2238,Z2238⟩,⟨(R Z2969 u60 60),Z6758,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z585,Z4529,Z7774,Z585⟩,⟨(R u29 Z1567 29),(R Z5464 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),Z6106,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3320,Z6874,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4730 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1838,Z5602,Z1838,Z1838⟩,⟨(R u113 Z2552 113),Z6365,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3566,Z7165,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,Z7221,(R u65 Z24 65)⟩,⟨(R u91 Z980 91),Z4964,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1949,Z5634,Z1949,Z1949⟩,⟨(R u113 Z2604 113),Z6428,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z255,Z3857,Z7512,Z255⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5121,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2151,(R (R (R Z5782 u63 63) u100 100) u127 127),Z2151,Z2151⟩,⟨Z2841,Z6624,Z2841,Z2841⟩⟩,⟨⟨Z491,Z4318,Z7699,Z491⟩,⟨(R u29 Z1473 29),Z5266,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2275,Z5992,Z2275,Z2275⟩,⟨(R (R Z3023 u27 27) u60 60),Z6807,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4566 u100 100),Z7805,(R u80 Z608 80)⟩,⟨Z1733,Z5492,Z1733,Z1733⟩,⟨(R u80 Z2470 80),Z6170,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3380,Z6986,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,Z7266,(R u1 Z42 1)⟩,⟨(R u20 Z1004 20),(R Z5004 u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1976,(R Z5713 u100 100),Z1976,Z1976⟩,⟨Z2705,Z6512,Z2705,Z2705⟩⟩,⟨⟨Z292,Z4078,Z7533,Z292⟩,⟨Z1323,(R Z5153 u100 100),Z1323,Z1323⟩,⟨Z2179,(R (R Z5816 u63 63) u127 127),Z2179,Z2179⟩,⟨(R u64 (R u24 Z2858 24) 64),Z6668,(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨Z513,Z4378,Z7734,Z513⟩,⟨(R u93 Z1496 93),Z5305,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),Z6024,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6839,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1787,Z5540,Z1787,Z1787⟩,⟨(R u113 Z2506 113),Z6216,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3452,Z7054,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,Z7324,(R u1 Z90 1)⟩,⟨(R u24 Z1111 24),(R Z5032 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2035,Z5734,Z2035,Z2035⟩,⟨Z2763,Z6552,Z2763,Z2763⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4120 u63 63) u127 127),Z7555,(R Z352 u103 103)⟩,⟨Z1357,Z5179,Z1357,Z1357⟩,⟨Z2211,Z5845,Z2211,Z2211⟩,⟨(R u113 Z2927 113),Z6738,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u91 Z558 91),Z4454,Z7754,(R u91 Z558 91)⟩,⟨(R u93 Z1528 93),Z5439,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2334 45),Z6072,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3206 u128 128),Z6858,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 Z809 80),(R (R Z4691 u63 63) u127 127),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1826,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1826,Z1826⟩,⟨(R u49 Z2523 49),Z6270,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3501,Z7128,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,Z7371,(R u65 Z128 65)⟩,⟨Z1165,Z5068,Z1165,Z1165⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5757 u100 100),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2782,Z6588,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z434 65),Z4194,Z7606,(R u65 Z434 65)⟩,⟨(R u91 Z1412 91),Z5220,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2242,Z5939,Z2242,Z2242⟩,⟨(R u124 Z2973 124),Z6768,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4536,Z7779,(R Z590 u16 16)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5468 u100 100),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2382,Z6120,Z2382,Z2382⟩,⟨Z3325,Z6906,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4911 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1894,(R Z5608 u100 100),Z1894,Z1894⟩,⟨(R u113 Z2556 113),Z6370,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3589,Z7179,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,Z7204,(R u1 Z5 1)⟩,⟨Z908,Z4932,Z908,Z908⟩,⟨Z1925,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1925,Z1925⟩,⟨(R u49 Z2577 49),Z6394,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z163 u8 8),Z3824,Z7386,(R Z163 u8 8)⟩,⟨(R Z1195 u88 88),Z5093,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2787,Z6604,Z2787,Z2787⟩⟩,⟨⟨Z459,(R Z4214 u100 100),Z7616,Z459⟩,⟨(R u20 Z1430 20),Z5236,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2249,Z5962,Z2249,Z2249⟩,⟨(R u124 Z2984 124),Z6773,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u80 Z597 80),(R (R Z4551 u63 63) u127 127),Z7785,(R u80 Z597 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5474,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u45 Z2395 45),Z6134,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3337,Z6946,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,Z7241,(R u65 Z29 65)⟩,⟨(R u20 Z993 20),Z4975,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1960,Z5643,Z1960,Z1960⟩,⟨(R u113 Z2615 113),Z6438,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3874,Z7517,(R Z270 u8 8)⟩,⟨Z1254,(R Z5140 u103 103),Z1254,Z1254⟩,⟨Z2158,(R Z5792 u103 103),Z2158,Z2158⟩,⟨Z2846,Z6638,Z2846,Z2846⟩⟩,⟨⟨Z502,Z4333,Z7706,Z502⟩,⟨(R u93 Z1485 93),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2287 124),Z6002,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R u91 Z3035 91) 124),Z6813,(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨Z618,(R Z4592 u103 103),Z7813,Z618⟩,⟨Z1755,Z5499,Z1755,Z1755⟩,⟨(R u49 Z2490 49),Z6190,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3390,Z7002,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3725,Z7279,(R u65 Z64 65)⟩,⟨(R u20 Z1009 20),(R (R Z5011 u63 63) u127 127),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1987,Z5720,Z1987,Z1987⟩,⟨Z2734,Z6534,Z2734,Z2734⟩⟩,⟨⟨Z320,Z4086,Z7539,Z320⟩,⟨Z1335,Z5163,Z1335,Z1335⟩,⟨Z2185,(R Z5823 u103 103),Z2185,Z2185⟩,⟨Z2872,Z6684,Z2872,Z2872⟩⟩,⟨⟨(R Z536 u27 27),Z4395,Z7739,(R Z536 u27 27)⟩,⟨(R u29 Z1501 29),Z5420,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),Z6038,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6845,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z724,Z4656,Z724,Z724⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5545 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2511 113),Z6238,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3460,Z7087,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,Z7346,(R u1 Z101 1)⟩,⟨(R Z1142 u88 88),(R (R Z5041 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2044,Z5741,Z2044,Z2044⟩,⟨Z2771,Z6562,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z386 72),Z4148,Z7582,(R u72 Z386 72)⟩,⟨(R u91 Z1396 91),(R (R Z5186 u63 63) u127 127),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2222,Z5855,Z2222,Z2222⟩,⟨Z2952,Z6748,Z2952,Z2952⟩⟩,⟨⟨Z569,(R Z4514 u100 100),Z7760,Z569⟩,⟨(R u93 Z1534 93),(R Z5456 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2339 45),Z6084,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3279 64),Z6864,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4706 u63 63) u127 127),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1831,(R (R Z5576 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u49 Z2529 49),Z6282,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3531,Z7138,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,Z7208,(R u1 Z12 1)⟩,⟨(R Z930 u84 84),Z4955,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1940,Z5621,Z1940,Z1940⟩,⟨(R u49 Z2587 49),Z6414,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3847,Z7492,(R u1 Z195 1)⟩,⟨(R Z1199 u88 88),(R Z5107 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5772 u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2820,Z6612,Z2820,Z2820⟩⟩,⟨⟨Z471,Z4248,Z7689,Z471⟩,⟨(R u124 (R u91 Z1443 91) 124),Z5242,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨Z2257,Z5974,Z2257,Z2257⟩,⟨(R u124 Z2988 124),Z6796,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z601,(R (R Z4557 u100 100) u103 103),Z7797,Z601⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5479,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2421 109),Z6146,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3353,Z6951,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,Z7249,(R u65 Z34 65)⟩,⟨(R u20 Z997 20),(R Z4983 u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1968,(R (R Z5649 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2628,Z6496,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z285 72),Z3879,Z7524,(R u72 Z285 72)⟩,⟨(R u93 Z1287 93),Z5144,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2162,(R (R Z5801 u63 63) u127 127),Z2162,Z2162⟩,⟨(R u24 Z2850 24),Z6654,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z506,(R Z4340 u103 103),Z7713,Z506⟩,⟨(R u93 Z1489 93),(R (R Z5284 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),Z6010,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3086 124),Z6830,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4608,Z7823,(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1760 u100 100),(R (R Z5505 u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2494 49),Z6202,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3424,Z7010,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,Z7310,(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R Z5017 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1998,(R Z5725 u103 103),Z1998,Z1998⟩,⟨Z2750,Z6540,Z2750,Z2750⟩⟩,⟨⟨(R Z324 u8 8),Z4096,Z7544,(R Z324 u8 8)⟩,⟨Z1348,(R Z5168 u103 103),Z1348,Z1348⟩,⟨Z2189,(R Z5833 u103 103),Z2189,Z2189⟩,⟨(R Z2889 u88 88),Z6717,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u91 Z548 91),Z4425,Z7744,(R u91 Z548 91)⟩,⟨(R u29 Z1505 29),Z5426,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),Z6058,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6850,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4670 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1819,Z5554,Z1819,Z1819⟩,⟨(R u113 Z2515 113),Z6252,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3467,Z7091,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,Z7355,(R u65 Z115 65)⟩,⟨Z1146,Z5049,Z1146,Z1146⟩,⟨(R Z2054 u8 8),(R (R Z5746 u63 63) u127 127),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2775,Z6574,Z2775,Z2775⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4162,Z7590,(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1405 91),Z5208,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨Z2235,(R (R Z5862 u63 63) u127 127),Z2235,Z2235⟩,⟨Z2965,Z6755,Z2965,Z2965⟩⟩,⟨⟨Z579,(R Z4524 u103 103),Z7771,Z579⟩,⟨Z1553,Z5460,Z1553,Z1553⟩,⟨(R u109 Z2359 109),Z6092,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3317,Z6870,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4718 u63 63) u127 127),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1835,(R Z5598 u100 100),Z1835,Z1835⟩,⟨(R u113 Z2549 113),Z6358,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3550,Z7148,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,Z7217,(R u65 Z21 65)⟩,⟨Z936,Z4960,Z936,Z936⟩,⟨Z1946,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1946,Z1946⟩,⟨(R u49 Z2591 49),Z6422,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,Z7496,(R u65 Z233 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5116,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2144,(R (R (R Z5778 u63 63) u100 100) u127 127),Z2144,Z2144⟩,⟨(R (R Z2838 u103 103) u127 127),Z6618,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z483,Z4313,Z7694,Z483⟩,⟨(R u124 Z1455 124),Z5261,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2269,Z5986,Z2269,Z2269⟩,⟨Z2997,Z6800,Z2997,Z2997⟩⟩,⟨⟨Z605,(R Z4561 u100 100),Z7801,Z605⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u64 Z2452 64),Z6154,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3373,Z6957,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,Z7258,(R u1 Z38 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R (R Z4990 u63 63) u127 127),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1973,(R Z5710 u100 100),Z1973,Z1973⟩,⟨(R (R Z2677 u84 84) u100 100),Z6504,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R u72 Z289 72),Z4054,Z7529,(R u72 Z289 72)⟩,⟨Z1307,(R (R Z5149 u100 100) u103 103),Z1307,Z1307⟩,⟨Z2176,(R (R Z5810 u63 63) u127 127),Z2176,Z2176⟩,⟨(R u64 Z2854 64),Z6662,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z510,(R (R Z4366 u63 63) u127 127),Z7724,Z510⟩,⟨(R u93 Z1493 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z6018,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3093 124),Z6834,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z689,(R Z4624 u103 103),Z7835,Z689⟩,⟨Z1765,Z5535,Z1765,Z1765⟩,⟨(R u49 Z2499 49),Z6210,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3434,Z7029,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z87,Z3756,Z7314,Z87⟩,⟨Z1095,Z5025,Z1095,Z1095⟩,⟨Z2031,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2031,Z2031⟩,⟨Z2758,Z6546,Z2758,Z2758⟩⟩,⟨⟨(R u72 Z334 72),Z4116,Z7549,(R u72 Z334 72)⟩,⟨Z1354,Z5174,Z1354,Z1354⟩,⟨Z2204,Z5839,Z2204,Z2204⟩,⟨Z2893,Z6734,Z2893,Z2893⟩⟩,⟨⟨(R u91 Z555 91),(R Z4440 u103 103),Z7749,(R u91 Z555 91)⟩,⟨(R u29 Z1509 29),Z5434,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),Z6066,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3183,Z6854,Z3183,Z3183⟩⟩,⟨⟨(R u80 Z806 80),Z4686,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1823,(R Z5560 u103 103),Z1823,Z1823⟩,⟨(R u113 Z2519 113),Z6262,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3495,Z7100,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,Z7363,(R u65 Z125 65)⟩,⟨(R u24 Z1155 24),(R (R Z5056 u63 63) u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u72 Z2071 72),(R Z5754 u100 100),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2779,Z6582,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4186 u63 63) u127 127),Z7598,(R u1 Z408 1)⟩,⟨(R u91 Z1409 91),Z5216,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2239,(R (R Z5871 u63 63) u127 127),Z2239,Z2239⟩,⟨(R Z2970 u60 60),Z6759,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z586 u16 16),Z4530,Z7776,(R Z586 u16 16)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z5465 u100 100) u103 103),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u109 Z2363 109),Z6108,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3321,Z6875,Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4731 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1840,Z5603,Z1840,Z1840⟩,⟨(R u113 Z2553 113),Z6366,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3569,Z7174,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,Z7224,(R u65 Z25 65)⟩,⟨(R Z985 u84 84),(R (R Z4965 u63 63) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1950,Z5636,Z1950,Z1950⟩,⟨(R u113 Z2605 113),Z6430,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z266,Z3861,Z7513,Z266⟩,⟨(R u24 (R u20 Z1214 20) 24),Z5122,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2152,(R Z5784 u100 100),Z2152,Z2152⟩,⟨(R u64 Z2842 64),Z6630,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z495,Z4326,Z7700,Z495⟩,⟨(R u29 Z1474 29),(R (R Z5267 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 Z2278 124),Z5994,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3028 124),Z6808,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 Z609 80),(R Z4576 u100 100),Z7806,(R u80 Z609 80)⟩,⟨Z1734,(R (R Z5493 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u80 Z2474 80),Z6171,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3382,Z6987,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,Z7267,(R u1 Z44 1)⟩,⟨(R u20 Z1005 20),Z5005,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1981,(R Z5715 u100 100),Z1981,Z1981⟩,⟨(R u113 Z2708 113),Z6514,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z298,Z4080,Z7534,Z298⟩,⟨Z1327,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1327,Z1327⟩,⟨Z2180,(R Z5817 u103 103),Z2180,Z2180⟩,⟨(R u24 Z2859 24),Z6674,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z516,(R Z4382 u100 100),Z7735,Z516⟩,⟨(R u93 Z1497 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),Z6030,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6840,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z696,(R (R (R Z4648 u63 63) u103 103) u127 127),Z696,Z696⟩,⟨Z1788,(R (R Z5541 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u113 Z2507 113),Z6218,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3454,Z7082,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,Z7325,(R u1 Z91 1)⟩,⟨Z1120,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1120,Z1120⟩,⟨Z2036,Z5736,Z2036,Z2036⟩,⟨Z2764,Z6554,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z380 72),Z4122,Z7558,(R u72 Z380 72)⟩,⟨Z1358,Z5181,Z1358,Z1358⟩,⟨Z2212,(R (R Z5846 u63 63) u127 127),Z2212,Z2212⟩,⟨(R u113 Z2933 113),Z6739,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z560,Z4462,Z7755,Z560⟩,⟨(R u93 Z1530 93),Z5441,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2335 45),Z6074,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3207 u128 128),Z6859,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4692 u63 63) u127 127),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1827,Z5566,Z1827,Z1827⟩,⟨(R u49 Z2524 49),Z6272,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3503,Z7129,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,Z7372,(R u65 Z129 65)⟩,⟨Z1167,Z5071,Z1167,Z1167⟩,⟨Z2083,(R (R (R Z5760 u63 63) u100 100) u127 127),Z2083,Z2083⟩,⟨Z2783,Z6590,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z440 65),Z4196,Z7608,(R u65 Z440 65)⟩,⟨Z1413,(R (R Z5221 u63 63) u127 127),Z1413,Z1413⟩,⟨Z2243,Z5954,Z2243,Z2243⟩,⟨(R u124 Z2975 124),Z6769,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4540,Z7780,(R Z591 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5469 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2383 45),Z6126,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3326,Z6907,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4915,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1905 109),(R (R Z5609 u100 100) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2557 113),Z6374,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3595,Z7180,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,Z7205,(R u1 Z6 1)⟩,⟨Z926,(R (R Z4936 u63 63) u127 127),Z926,Z926⟩,⟨Z1931,(R Z5617 u103 103),Z1931,Z1931⟩,⟨(R u49 Z2578 49),Z6406,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z172 72),Z3830,Z7390,(R u72 Z172 72)⟩,⟨(R Z1196 u88 88),Z5098,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),(R Z5768 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2797,Z6606,Z2797,Z2797⟩⟩,⟨⟨Z460,Z4218,Z7618,Z460⟩,⟨(R (R Z1436 u27 27) u60 60),Z5238,(R (R Z1436 u27 27) u60 60),(R (R Z1436 u27 27) u60 60)⟩,⟨Z2251,Z5964,Z2251,Z2251⟩,⟨(R u124 Z2985 124),Z6774,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 Z598 80),(R (R Z4552 u63 63) u127 127),Z7787,(R u80 Z598 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5475,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2397 45),Z6136,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3339,Z6948,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,Z7242,(R u65 Z30 65)⟩,⟨(R u24 (R u20 Z994 20) 24),(R (R Z4978 u63 63) u127 127),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1962,Z5645,Z1962,Z1962⟩,⟨(R u113 Z2616 113),Z6440,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3875,Z7519,(R Z273 u8 8)⟩,⟨(R Z1278 u27 27),Z5141,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2159,(R (R (R Z5795 u63 63) u103 103) u127 127),Z2159,Z2159⟩,⟨(R u24 Z2847 24),Z6640,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z503,Z4334,Z7707,Z503⟩,⟨(R u93 Z1486 93),Z5280,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2290 u100 100),Z6004,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u91 Z3041 91),Z6814,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4595,Z7818,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1756,Z5501,Z1756,Z1756⟩,⟨(R u49 Z2491 49),Z6194,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3413,Z7003,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3726,Z7285,(R u65 Z65 65)⟩,⟨(R u20 Z1013 20),(R (R Z5013 u100 100) u103 103),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1990,Z5721,Z1990,Z1990⟩,⟨Z2742,Z6535,Z2742,Z2742⟩⟩,⟨⟨(R Z321 u8 8),(R Z4090 u103 103),Z7540,(R Z321 u8 8)⟩,⟨Z1341,(R (R Z5164 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2186,(R Z5824 u103 103),Z2186,Z2186⟩,⟨Z2878,Z6690,Z2878,Z2878⟩⟩,⟨⟨(R u91 Z541 91),Z4396,Z7741,(R u91 Z541 91)⟩,⟨(R u29 Z1502 29),Z5422,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),Z6046,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6846,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z741,Z4660,Z741,Z741⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5547 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2512 113),Z6242,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3462,Z7088,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,Z7348,(R u1 Z102 1)⟩,⟨(R Z1143 u88 88),Z5043,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2047,(R (R Z5742 u63 63) u127 127),Z2047,Z2047⟩,⟨Z2772,Z6564,Z2772,Z2772⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4150 u100 100),Z7583,(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1400 91),Z5188,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2223,(R (R Z5856 u63 63) u127 127),Z2223,Z2223⟩,⟨Z2953,Z6750,Z2953,Z2953⟩⟩,⟨⟨Z573,(R Z4516 u100 100),Z7761,Z573⟩,⟨(R u93 Z1535 93),Z5457,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),Z6086,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3280 64),Z6865,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z4707 u63 63) u127 127),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1832,(R (R Z5580 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u49 Z2530 49),Z6288,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3545,Z7139,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z7209,(R u1 Z18 1)⟩,⟨(R Z931 u84 84),(R Z4956 u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1942,(R (R Z5624 u63 63) u127 127),Z1942,Z1942⟩,⟨(R u49 Z2588 49),Z6416,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3848,Z7493,(R u1 Z200 1)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5109,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u109 Z2128 109),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6614,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z472,(R (R Z4250 u63 63) u127 127),Z7690,Z472⟩,⟨(R u124 (R u91 Z1446 91) 124),(R (R Z5246 u63 63) u127 127),(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨Z2260,Z5976,Z2260,Z2260⟩,⟨Z2990,Z6797,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z4558 u100 100) u103 103),Z7798,(R u80 Z602 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5480 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6148,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3355,Z6952,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z7250,Z35⟩,⟨(R u20 Z998 20),Z4985,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1969,(R (R Z5652 u63 63) u127 127),Z1969,Z1969⟩,⟨(R Z2649 u60 60),Z6498,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u72 Z286 72),Z3881,Z7525,(R u72 Z286 72)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5146,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2164,(R (R Z5806 u63 63) u127 127),Z2164,Z2164⟩,⟨(R u64 Z2851 64),Z6656,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z507,Z4348,Z7714,Z507⟩,⟨(R u93 Z1490 93),(R Z5287 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),Z6012,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3087 124),Z6831,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4616,Z7824,(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1761 u100 100),(R (R Z5508 u63 63) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2495 49),Z6204,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3427,Z7011,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,Z7311,(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5020 u63 63) u100 100) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1999,(R Z5726 u103 103),Z1999,Z1999⟩,⟨Z2754,Z6542,Z2754,Z2754⟩⟩,⟨⟨(R Z325 u8 8),Z4104,Z7546,(R Z325 u8 8)⟩,⟨Z1349,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1349,Z1349⟩,⟨Z2197,(R (R (R Z5834 u63 63) u103 103) u127 127),Z2197,Z2197⟩,⟨(R (R Z2890 u88 88) u128 128),Z6722,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u91 Z550 91),Z4426,Z7745,(R u91 Z550 91)⟩,⟨(R u29 Z1506 29),Z5427,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2328 109),Z6060,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6851,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4671 u63 63) u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1820,Z5555,Z1820,Z1820⟩,⟨(R u113 Z2516 113),Z6254,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3488,Z7092,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3797,Z7356,(R u65 Z116 65)⟩,⟨(R Z1147 u88 88),(R (R Z5050 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2055 u8 8),(R (R Z5749 u63 63) u127 127),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2776,Z6576,Z2776,Z2776⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4166,Z7591,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1406 91),Z5211,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2236,Z5864,Z2236,Z2236⟩,⟨(R Z2967 u60 60),Z6756,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z580,Z4526,Z7772,Z580⟩,⟨(R u29 Z1555 29),Z5462,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z6096,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3318,Z6871,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z826 80),(R (R Z4719 u63 63) u127 127),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1836,(R Z5600 u103 103),Z1836,Z1836⟩,⟨(R u113 Z2550 113),Z6360,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3551,Z7152,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,Z7219,(R u65 Z22 65)⟩,⟨(R Z962 u27 27),Z4961,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1947,Z5632,Z1947,Z1947⟩,⟨(R u113 Z2602 113),Z6424,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,Z3855,Z7498,Z244⟩,⟨(R u24 (R u20 Z1208 20) 24),(R Z5117 u100 100),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2145,(R Z5779 u100 100),Z2145,Z2145⟩,⟨(R (R Z2839 u103 103) u127 127),Z6620,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z488,Z4314,Z7697,Z488⟩,⟨(R u29 Z1468 29),Z5262,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2271 124),Z5988,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z2999,Z6801,Z2999,Z2999⟩⟩,⟨⟨Z606,(R Z4564 u100 100),Z7803,Z606⟩,⟨Z1712,Z5489,Z1712,Z1712⟩,⟨(R Z2457 u16 16),Z6156,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3375,Z6982,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,Z7259,(R u1 Z39 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R Z5002 u100 100),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1974,(R Z5711 u100 100),Z1974,Z1974⟩,⟨(R u49 Z2682 49),Z6506,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z290,Z4069,Z7531,Z290⟩,⟨Z1316,(R Z5150 u100 100),Z1316,Z1316⟩,⟨Z2177,Z5812,Z2177,Z2177⟩,⟨(R u64 (R u24 Z2855 24) 64),Z6664,(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨Z511,(R (R Z4367 u63 63) u127 127),Z7725,Z511⟩,⟨(R u93 Z1494 93),Z5298,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),Z6020,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3094 124),Z6835,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4636 u103 103),Z7844,(R Z693 u16 16)⟩,⟨Z1770,Z5537,Z1770,Z1770⟩,⟨(R u49 Z2502 49),Z6212,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3437,Z7037,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z7318,Z88⟩,⟨(R u24 Z1107 24),(R (R Z5028 u63 63) u127 127),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2032,Z5732,Z2032,Z2032⟩,⟨Z2760,Z6548,Z2760,Z2760⟩⟩,⟨⟨Z340,(R (R Z4118 u63 63) u127 127),Z7550,Z340⟩,⟨Z1355,Z5176,Z1355,Z1355⟩,⟨Z2209,(R (R Z5842 u63 63) u127 127),Z2209,Z2209⟩,⟨(R u49 Z2895 49),Z6735,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z556,Z4442,Z7750,Z556⟩,⟨(R u29 Z1510 29),Z5436,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2332 45),Z6068,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3202,Z6856,Z3202,Z3202⟩⟩,⟨⟨(R u80 Z807 80),Z4688,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1824,(R Z5561 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2521 113),Z6264,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3498,Z7101,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,Z7364,(R u65 Z126 65)⟩,⟨(R u24 Z1158 24),Z5062,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u72 Z2072 72),(R Z5755 u100 100),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2780,Z6584,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4187 u63 63) u127 127),Z7599,(R u1 Z414 1)⟩,⟨(R u91 Z1410 91),Z5217,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2240,Z5875,Z2240,Z2240⟩,⟨Z2971,Z6760,Z2971,Z2971⟩⟩,⟨⟨(R Z587 u16 16),Z4532,Z7777,(R Z587 u16 16)⟩,⟨(R u93 Z1581 93),(R Z5466 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2364 109),Z6114,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3323,Z6876,Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4732 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1871,Z5604,Z1871,Z1871⟩,⟨(R u113 Z2554 113),Z6367,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3570,Z7177,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,Z7238,(R u65 Z26 65)⟩,⟨(R u24 (R u20 Z990 20) 24),Z4968,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1951,(R (R Z5637 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u113 Z2612 113),Z6432,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z267,Z3866,Z7514,Z267⟩,⟨(R u24 Z1216 24),Z5125,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2154,(R (R (R Z5785 u63 63) u100 100) u127 127),Z2154,Z2154⟩,⟨Z2843,Z6632,Z2843,Z2843⟩⟩,⟨⟨Z499,Z4328,Z7701,Z499⟩,⟨(R u29 Z1476 29),(R Z5268 u100 100),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 Z2280 124),Z5996,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 (R u91 Z3029 91) 124),Z6810,(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨(R u80 Z610 80),(R Z4582 u100 100),Z7808,(R u80 Z610 80)⟩,⟨Z1735,Z5494,Z1735,Z1735⟩,⟨(R u80 Z2476 80),Z6178,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3384,Z6989,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,Z7272,(R u1 Z45 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z5006,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1983,(R (R (R Z5716 u63 63) u100 100) u127 127),Z1983,Z1983⟩,⟨(R u113 Z2713 113),Z6518,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,(R Z4081 u100 100),Z7535,Z300⟩,⟨Z1328,Z5158,Z1328,Z1328⟩,⟨Z2182,(R Z5818 u103 103),Z2182,Z2182⟩,⟨(R u64 (R u24 Z2860 24) 64),Z6676,(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨Z519,Z4388,Z7736,Z519⟩,⟨(R u93 Z1498 93),Z5308,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),Z6032,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6841,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u80 Z708 80),Z4649,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1789,(R Z5542 u100 100),Z1789,Z1789⟩,⟨(R u113 Z2508 113),Z6220,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3455,Z7084,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,Z7343,(R u1 Z92 1)⟩,⟨Z1128,Z5036,Z1128,Z1128⟩,⟨Z2038,(R (R Z5737 u63 63) u127 127),Z2038,Z2038⟩,⟨Z2768,Z6556,Z2768,Z2768⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4133,Z7559,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1359,(R (R Z5182 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2217,Z5848,Z2217,Z2217⟩,⟨(R u113 Z2939 113),Z6741,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z565,(R (R Z4466 u63 63) u127 127),Z7756,Z565⟩,⟨(R u93 Z1531 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),Z6078,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3208 u128 128),Z6860,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4694,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1828,Z5568,Z1828,Z1828⟩,⟨(R u49 Z2525 49),Z6274,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3505,Z7130,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,Z7377,(R u65 Z130 65)⟩,⟨Z1187,(R (R Z5072 u63 63) u127 127),Z1187,Z1187⟩,⟨(R u45 Z2084 45),(R (R Z5762 u100 100) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2784,Z6592,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z441 65),Z4197,Z7612,(R u65 Z441 65)⟩,⟨(R u20 Z1424 20),Z5224,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2244,Z5956,Z2244,Z2244⟩,⟨(R u124 Z2976 124),Z6770,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 Z592 80),Z4546,Z7782,(R u80 Z592 80)⟩,⟨Z1606,(R Z5471 u100 100),Z1606,Z1606⟩,⟨(R u45 Z2384 45),Z6128,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3327,Z6909,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4916,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1906 109),(R Z5610 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2558 113),Z6378,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3613,Z7181,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,Z7206,(R u1 Z8 1)⟩,⟨Z927,Z4952,Z927,Z927⟩,⟨Z1936,Z5618,Z1936,Z1936⟩,⟨(R u49 Z2579 49),Z6410,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3842,Z7490,(R u72 Z178 72)⟩,⟨(R Z1197 u88 88),(R (R Z5101 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),(R Z5769 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2810,Z6608,Z2810,Z2810⟩⟩,⟨⟨Z465,Z4226,Z7625,Z465⟩,⟨(R u91 Z1440 91),(R Z5239 u103 103),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2253,Z5966,Z2253,Z2253⟩,⟨(R u124 Z2986 124),Z6793,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z599,(R Z4553 u100 100),Z7788,Z599⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5476,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2409 109),Z6138,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3351,Z6949,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,Z7244,(R u65 Z31 65)⟩,⟨(R u24 (R u20 Z995 20) 24),Z4980,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1963,(R (R Z5646 u63 63) u127 127),Z1963,Z1963⟩,⟨(R u113 Z2617 113),Z6442,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3876,Z7522,(R u72 Z276 72)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5142,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2160,Z5796,Z2160,Z2160⟩,⟨(R u64 Z2848 64),Z6644,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z504,Z4336,Z7708,Z504⟩,⟨(R u93 Z1487 93),Z5281,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),Z6006,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3080 124),Z6815,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4596,Z7819,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1758,(R (R Z5502 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u49 Z2492 49),Z6198,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3417,Z7004,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,Z7307,(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R Z5014 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1995,Z5723,Z1995,Z1995⟩,⟨Z2748,Z6536,Z2748,Z2748⟩⟩,⟨⟨(R Z322 u8 8),Z4093,Z7541,(R Z322 u8 8)⟩,⟨Z1344,(R Z5166 u103 103),Z1344,Z1344⟩,⟨Z2187,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2187,Z2187⟩,⟨(R Z2887 u128 128),Z6692,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z542,Z4401,Z7742,Z542⟩,⟨(R u29 Z1503 29),(R Z5423 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2324 109),Z6050,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6848,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z746 u16 16),Z4666,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1815 u100 100),(R (R (R Z5550 u63 63) u100 100) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2513 113),Z6244,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3463,Z7089,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,Z7353,(R u1 Z103 1)⟩,⟨(R Z1144 u88 88),(R (R Z5046 u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2052 u8 8),Z5743,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2773,Z6570,Z2773,Z2773⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4156,Z7588,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1401 91),(R (R Z5189 u63 63) u127 127),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2224,Z5858,Z2224,Z2224⟩,⟨Z2956,Z6753,Z2956,Z2956⟩⟩,⟨⟨Z574,Z4518,Z7769,Z574⟩,⟨(R u93 Z1536 93),Z5458,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2357 109),Z6088,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3284 64),Z6866,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R (R Z4708 u63 63) u127 127),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1833,(R (R Z5583 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u49 Z2531 49),Z6350,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3546,Z7145,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,Z7210,(R u65 Z19 65)⟩,⟨(R Z932 u84 84),Z4957,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1943,(R Z5626 u103 103),Z1943,Z1943⟩,⟨(R u49 Z2589 49),Z6418,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3850,Z7494,(R u1 Z201 1)⟩,⟨(R u24 Z1203 24),Z5111,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2133,(R Z5774 u100 100),Z2133,Z2133⟩,⟨(R Z2836 u103 103),Z6615,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z475,(R (R Z4251 u63 63) u127 127),Z7691,Z475⟩,⟨(R u124 (R u91 Z1449 91) 124),(R Z5258 u100 100),(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R Z2266 u60 60),Z5978,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z2991,Z6798,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z603 80),(R (R Z4559 u100 100) u103 103),Z7799,(R u80 Z603 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5482 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,Z6150,Z2435,Z2435⟩,⟨Z3359,Z6953,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,Z7251,(R u1 Z36 1)⟩,⟨(R u20 Z999 20),Z4986,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1971,(R Z5708 u100 100),Z1971,Z1971⟩,⟨(R u124 Z2659 124),Z6500,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u72 Z287 72),Z3888,Z7526,(R u72 Z287 72)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z5147 u63 63) u127 127),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2170,Z5807,Z2170,Z2170⟩,⟨Z2852,Z6658,Z2852,Z2852⟩⟩,⟨⟨Z508,Z4356,Z7715,Z508⟩,⟨(R u93 Z1491 93),(R Z5288 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2312 45),Z6014,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3088 124),Z6832,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4619 u63 63) u127 127),Z7825,(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1762 u100 100),Z5515,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2496 49),Z6206,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3430,Z7016,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,Z7312,(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),Z5023,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2001,(R Z5727 u103 103),Z2001,Z2001⟩,⟨Z2755,Z6543,Z2755,Z2755⟩⟩,⟨⟨(R u72 Z329 72),Z4108,Z7547,(R u72 Z329 72)⟩,⟨Z1350,Z5172,Z1350,Z1350⟩,⟨Z2198,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2198,Z2198⟩,⟨(R (R Z2891 u88 88) u128 128),Z6724,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z551,Z4428,Z7746,Z551⟩,⟨(R u29 Z1507 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,Z6062,Z2329,Z2329⟩,⟨Z3158,Z6852,Z3158,Z3158⟩⟩,⟨⟨Z776,(R (R Z4672 u63 63) u127 127),Z776,Z776⟩,⟨Z1821,(R (R Z5558 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2517 113),Z6256,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,Z7093,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,Z7357,(R u65 Z117 65)⟩,⟨Z1148,Z5052,Z1148,Z1148⟩,⟨(R Z2056 u8 8),(R (R Z5752 u63 63) u127 127),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2777,Z6578,Z2777,Z2777⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4183,Z7592,(R (R u72 Z402 72) u88 88)⟩,⟨(R u91 Z1407 91),(R Z5212 u100 100),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2237,(R (R Z5865 u63 63) u127 127),Z2237,Z2237⟩,⟨(R Z2968 u60 60),Z6757,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z581,Z4528,Z7773,Z581⟩,⟨(R u29 Z1556 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2361 109),Z6102,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3319,Z6872,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4720 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1837,Z5601,Z1837,Z1837⟩,⟨(R u113 Z2551 113),Z6362,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3553,Z7154,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,Z7220,(R u65 Z23 65)⟩,⟨(R u91 Z979 91),Z4962,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1948,Z5633,Z1948,Z1948⟩,⟨(R u113 Z2603 113),Z6426,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z3856,Z7499,Z247⟩,⟨(R u24 Z1210 24),Z5118,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2150,(R Z5781 u100 100),Z2150,Z2150⟩,⟨Z2840,Z6622,Z2840,Z2840⟩⟩,⟨⟨Z489,Z4316,Z7698,Z489⟩,⟨(R u29 Z1472 29),Z5264,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u124 Z2274 124),Z5990,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R (R Z3021 u27 27) u60 60) u63 63),Z6803,(R (R (R Z3021 u27 27) u60 60) u63 63),(R (R (R Z3021 u27 27) u60 60) u63 63)⟩⟩,⟨⟨Z607,(R Z4565 u100 100),Z7804,Z607⟩,⟨Z1723,Z5490,Z1723,Z1723⟩,⟨(R u80 Z2468 80),Z6164,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3378,Z6984,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,Z7265,(R u1 Z40 1)⟩,⟨(R u20 Z1003 20),Z5003,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1975,(R Z5712 u100 100),Z1975,Z1975⟩,⟨(R u49 Z2687 49),Z6510,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z291,Z4070,Z7532,Z291⟩,⟨Z1322,(R Z5152 u100 100),Z1322,Z1322⟩,⟨Z2178,(R (R Z5813 u63 63) u127 127),Z2178,Z2178⟩,⟨(R u24 Z2856 24),Z6666,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z512,(R (R Z4368 u63 63) u127 127),Z7733,Z512⟩,⟨(R u93 Z1495 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),Z6022,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3098 124),Z6836,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4644 u103 103),Z7846,(R Z694 u16 16)⟩,⟨Z1782,Z5538,Z1782,Z1782⟩,⟨(R u49 Z2505 49),Z6214,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3451,Z7039,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,Z7322,(R u1 Z89 1)⟩,⟨(R u24 Z1108 24),(R Z5031 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2033,Z5733,Z2033,Z2033⟩,⟨Z2762,Z6550,Z2762,Z2762⟩⟩,⟨⟨Z343,(R (R Z4119 u63 63) u127 127),Z7552,Z343⟩,⟨Z1356,(R (R Z5177 u63 63) u127 127),Z1356,Z1356⟩,⟨Z2210,Z5843,Z2210,Z2210⟩,⟨(R u113 Z2921 113),Z6737,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u91 Z557 91),Z4446,Z7751,(R u91 Z557 91)⟩,⟨(R u93 Z1527 93),Z5438,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2333 45),Z6070,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3205 u128 128),Z6857,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R Z4690 u63 63) u127 127),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1825,(R Z5562 u103 103),Z1825,Z1825⟩,⟨Z2522,Z6268,Z2522,Z2522⟩,⟨Z3500,Z7122,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,Z7370,(R u65 Z127 65)⟩,⟨Z1160,Z5067,Z1160,Z1160⟩,⟨(R u72 Z2076 72),(R Z5756 u100 100),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2781,Z6586,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4188 u63 63) u127 127),Z7605,(R u1 Z415 1)⟩,⟨(R u91 Z1411 91),Z5218,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2241,Z5919,Z2241,Z2241⟩,⟨(R Z2972 u60 60),Z6761,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z588 u16 16),Z4534,Z7778,(R Z588 u16 16)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5467 u100 100),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u109 Z2365 109),Z6118,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3324,Z6887,Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4910,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1873 45),(R (R Z5607 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2555 113),Z6368,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3585,Z7178,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,Z7239,(R u65 Z27 65)⟩,⟨(R u20 Z991 20),(R Z4971 u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1956,Z5639,Z1956,Z1956⟩,⟨(R u113 Z2613 113),Z6434,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3868,Z7515,(R Z268 u8 8)⟩,⟨(R u24 (R u20 Z1219 20) 24),(R (R Z5126 u63 63) u127 127),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z2156,(R (R (R Z5788 u63 63) u100 100) u127 127),Z2156,Z2156⟩,⟨(R u24 Z2844 24),Z6634,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z500,(R Z4330 u100 100),Z7702,Z500⟩,⟨(R u29 Z1483 29),(R Z5272 u100 100),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2281,Z5998,Z2281,Z2281⟩,⟨(R u124 Z3033 124),Z6811,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z611,(R (R (R Z4587 u63 63) u100 100) u127 127),Z7810,Z611⟩,⟨Z1736,Z5495,Z1736,Z1736⟩,⟨(R u80 Z2479 80),Z6182,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3385,Z6994,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,Z7273,(R u65 Z62 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z5007,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1984,(R Z5717 u103 103),Z1984,Z1984⟩,⟨(R u113 Z2719 113),Z6520,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z315,(R Z4082 u100 100),Z7536,Z315⟩,⟨Z1330,Z5160,Z1330,Z1330⟩,⟨Z2183,(R Z5819 u103 103),Z2183,Z2183⟩,⟨Z2867,Z6678,Z2867,Z2867⟩⟩,⟨⟨(R Z533 u27 27),(R Z4390 u103 103),Z7737,(R Z533 u27 27)⟩,⟨(R u93 Z1499 93),(R (R Z5309 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),Z6034,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3102 124),Z6842,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z714,Z4650,Z714,Z714⟩,⟨Z1791,(R (R Z5543 u100 100) u103 103),Z1791,Z1791⟩,⟨(R u113 Z2509 113),Z6222,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3456,Z7085,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,Z7344,(R u1 Z99 1)⟩,⟨Z1139,Z5037,Z1139,Z1139⟩,⟨Z2041,Z5738,Z2041,Z2041⟩,⟨Z2769,Z6558,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z383 72),Z4138,Z7578,(R u72 Z383 72)⟩,⟨(R u91 Z1394 91),Z5183,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2219,(R (R Z5849 u63 63) u127 127),Z2219,Z2219⟩,⟨Z2942,Z6742,Z2942,Z2942⟩⟩,⟨⟨Z567,(R (R Z4467 u63 63) u127 127),Z7757,Z567⟩,⟨(R u93 Z1532 93),(R Z5454 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),Z6080,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3209,Z6861,Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4696,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1829,(R (R Z5571 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u49 Z2527 49),Z6278,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3506,Z7131,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3821,Z7379,Z141⟩,⟨Z1191,Z5088,Z1191,Z1191⟩,⟨(R u45 Z2090 45),(R (R Z5763 u100 100) u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2785,Z6596,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z447 65),Z4202,Z7613,(R u65 Z447 65)⟩,⟨Z1425,(R Z5227 u103 103),Z1425,Z1425⟩,⟨Z2246,Z5958,Z2246,Z2246⟩,⟨Z2979,Z6771,Z2979,Z2979⟩⟩,⟨⟨Z593,Z4548,Z7783,Z593⟩,⟨(R u64 (R u24 Z1624 24) 64),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u45 Z2386 45),Z6130,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3333,Z6910,Z3333,Z3333⟩⟩,⟨⟨Z883,Z4917,Z883,Z883⟩,⟨(R Z1920 u103 103),(R Z5612 u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2575,Z6382,Z2575,Z2575⟩,⟨Z3620,Z7182,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34623 ok34623)
