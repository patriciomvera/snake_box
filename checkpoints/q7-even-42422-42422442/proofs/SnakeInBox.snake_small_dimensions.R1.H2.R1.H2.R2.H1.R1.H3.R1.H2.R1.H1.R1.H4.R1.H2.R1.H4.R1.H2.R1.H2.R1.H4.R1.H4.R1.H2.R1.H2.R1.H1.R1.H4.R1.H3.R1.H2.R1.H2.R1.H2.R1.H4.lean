import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s30244 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105564056190992) (lf 57349) (lf 57349)) (node (lf 10478020865789331144716) (lf 1008900885805629480) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 614467) (lf 1107976778201088038) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 7674728322658879438870) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 40134926016521) (lf 107215270019116) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663433) (lf 747672307484549128) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747527) (lf 1130537660177088582) (lf 7449747527) (lf 7449747527)) (node (lf 16577896665) (lf 9002758795676143108132) (lf 16577896665) (lf 16577896665))) (node (node (lf 6420178585566483398790) (lf 864783497095872528) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189349415) (lf 1130494775464869902) (lf 26941189349415) (lf 26941189349415)) (node (lf 122610110881991) (lf 114358336749576) (lf 122610110881991) (lf 122610110881991)) (node (lf 3490079) (lf 8781695128555888640080) (lf 3490079) (lf 3490079))) (node (node (lf 7822230220957885309074) (lf 954846689523990552) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1396146674166186006) (lf 1130534358420930582) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 1013431976714764496) (lf 101164599672846) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3424597))) (node (node (node (lf 1597587) (lf 107215269855256) (lf 1597587) (lf 1597587)) (node (lf 122606218043535) (lf 864786797509853228) (lf 122606218043535) (lf 122606218043535)) (node (lf 98531217821732469624815622) (lf 138004547862576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 11140464678) (lf 16040943787) (lf 16040943787))) (node (node (lf 684626317392527492) (lf 954862087988478004) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 89464347826477860678582280) (lf 1130531058946473992) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1728595) (lf 1130533263338471512) (lf 1728595) (lf 1728595)) (node (lf 2056427) (lf 882796790993518630) (lf 2056427) (lf 2056427))) (node (node (lf 44533509398537) (lf 1008905282241593360) (lf 44533509398537) (lf 44533509398537)) (node (lf 1071961176664260774) (lf 1130534357884059662) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106603593) (lf 828737101985349640) (lf 48934106603593) (lf 48934106603593)) (lf 3440941)) (node (node (lf 118207768879239) (lf 864785696924467228) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622745) (lf 16846028880) (lf 12416622745) (lf 12416622745)) (node (lf 1876131) (lf 90169885884436) (lf 1876131) (lf 1876131)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 963856087936163868) (lf 13221568645) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 123158188638254) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 1130533261190987832) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960233) (lf 108863999754296) (lf 16040960233) (lf 16040960233))) (node (node (lf 9887652997286160605188) (lf 15033958467) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1400875) (lf 16845471756) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400632852) (lf 1130537662861443182) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3482023) (lf 1071957873766367280) (lf 3482023) (lf 3482023))) (node (node (lf 1204243) (lf 6198817661073102192664) (lf 1204243) (lf 1204243)) (node (lf 16308920467) (lf 1130512368053829652) (lf 16308920467) (lf 16308920467)) (node (lf 761939) (lf 7969885227341442498568) (lf 761939) (lf 761939)) (lf 3359031)) (node (node (lf 48929945329673) (lf 123155771883548) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466539) (lf 90170355744804) (lf 1466539) (lf 1466539)) (node (lf 7852564549) (lf 7674737328758622568468) (lf 7852564549) (lf 7852564549)) (lf 3482023))) (node (node (node (lf 4764917767) (lf 783718705078321192) (lf 4764917767) (lf 4764917767)) (node (lf 2751782919) (lf 123159665180758) (lf 2751782919) (lf 2751782919)) (node (lf 14027415749) (lf 1071964473856475204) (lf 14027415749) (lf 14027415749)) (node (lf 7852433461) (lf 135253218738246) (lf 7852433461) (lf 7852433461))) (node (node (lf 11611119757) (lf 864774701002719248) (lf 11611119757) (lf 11611119757)) (node (lf 33538393350181) (lf 1130531059214909452) (lf 33538393350181) (lf 33538393350181)) (node (lf 9003002018649834406036) (lf 82472499068936) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195157) (lf 7674737355146901635140) (lf 3195157) (lf 3195157))) (node (node (lf 99516071190675) (lf 864785696656031768) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025301) (lf 1130494776001740822) (lf 134702591025301) (lf 134702591025301)) (node (lf 1663131) (lf 127552744914956) (lf 1663131) (lf 1663131)) (lf 3195205)) (node (node (lf 119309428007061) (lf 1008905283181117470) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559197) (lf 882796796832153638) (lf 12953559197) (lf 12953559197)) (node (lf 7047274535) (lf 7969732112650693017622) (lf 7047274535) (lf 7047274535)) (lf 3408255)))) (node (node (node (node (lf 1138821) (lf 954852740864573456) (lf 1138821) (lf 1138821)) (node (lf 85837127663780156267462668) (lf 1008901985317273640) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 138001057775664) (lf 1663171) (lf 1663171)) (node (lf 13282128667113555558440) (lf 8560226081394077073430) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79791760605864921497911300) (lf 123158389948460) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 137997836484616) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449665551) (lf 1130522267685158992) (lf 7449665551) (lf 7449665551)) (node (lf 16577667257) (lf 1044925280483147812) (lf 16577667257) (lf 16577667257))) (node (node (lf 783713206245908614) (lf 6420241635954756255760) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 61026184060943) (lf 882790748645785614) (lf 61026184060943) (lf 61026184060943)) (node (lf 135804116164807) (lf 135249057988616) (lf 135804116164807) (lf 135804116164807)) (lf 3227941)) (node (node (lf 1237015) (lf 1008923974476415000) (lf 1237015) (lf 1237015)) (node (lf 1396180759026647062) (lf 11007123492) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 123709958062288) (lf 118756785979406) (lf 123709958062288) (lf 123709958062288)) (lf 3424599))) (node (node (node (lf 1409359877) (lf 954846689523949592) (lf 1409359877) (lf 1409359877)) (node (lf 999903581552459918) (lf 1008905284120641580) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 126457193447558) (lf 138005084799024) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941739) (lf 127554489745446) (lf 1941739) (lf 1941739))) (node (node (lf 756688309946753156) (lf 123158390014004) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 101716168335497) (lf 1130534357481406472) (lf 101716168335497) (lf 101716168335497)) (node (lf 14295916691) (lf 1130538760896692312) (lf 14295916691) (lf 14295916691)) (node (lf 25636552814) (lf 1098969576328527910) (lf 25636552814) (lf 25636552814))) (node (node (lf 10035389090457605750792) (lf 954842291477479440) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8781505959233624260750) (lf 698140415546802196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549287205854937112) (lf 1062924286098276360) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3440943)) (node (node (lf 7895918115861830975622) (lf 1008900885000323100) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864792845361676440) (lf 16846225512) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1990891) (lf 114359142055956) (lf 1990891) (lf 1990891)) (lf 3342691))) (node (node (node (lf 11074183301) (lf 774708756708950046) (lf 11074183301) (lf 11074183301)) (node (lf 125905692598437) (lf 963875885453852724) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745221) (lf 1107986673805738040) (lf 57730333745221) (lf 57730333745221)) (node (lf 15973843176) (lf 135252279214136) (lf 15973843176) (lf 15973843176))) (node (node (lf 95118293049483) (lf 116561319460936) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745468587) (lf 85221546786828) (lf 11745468587) (lf 11745468587)) (node (lf 119311307530437) (lf 7305541231908302716936) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211529) (lf 972886377069330480) (lf 3211529) (lf 3211529))) (node (node (lf 7748434236364146507923) (lf 864778000074522648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 1044920335634071572) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810643) (lf 8560226073697495678984) (lf 1810643) (lf 1810643)) (lf 3506487)) (node (node (lf 10330573011789929414664) (lf 7822176178857304195102) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2056363) (lf 891802896575283236) (lf 2056363) (lf 2056363)) (node (lf 15638241477) (lf 9002947938064399990804) (lf 15638241477) (lf 15638241477)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 92369916067880) (lf 11208302727) (lf 11208302727)) (node (lf 127004935774343) (lf 137997836312584) (lf 127004935774343) (lf 127004935774343)) (node (lf 15906513093) (lf 1107993270875504708) (lf 15906513093) (lf 15906513093)) (node (lf 16443547861) (lf 135253889826896) (lf 16443547861) (lf 16443547861))) (node (node (lf 25840603766799) (lf 6346382602065745772560) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926403915789) (lf 1098963530625744908) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 6789077433839769534472) (lf 1761367) (lf 1761367)) (node (lf 3424537) (lf 8560262135479863541828) (lf 3424537) (lf 3424537))) (node (node (lf 117110136283283) (lf 6641611576436974796824) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 882790749182656534) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241820701) (lf 7674674273965792755724) (lf 6241820701) (lf 6241820701)) (lf 3342661)) (node (node (lf 972878684850667668) (lf 123158188507166) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575599) (lf 936839992360697894) (lf 12953575599) (lf 12953575599)) (node (lf 7986798631) (lf 7305658333195195957270) (lf 7986798631) (lf 7986798631)) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 123158389719056) (lf 1138823) (lf 1138823)) (node (lf 990895282651873428) (lf 105564391145512) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11953940565910847266882) (lf 138001997414448) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1908967) (lf 11006246948) (lf 1908967) (lf 1908967))) (node (node (lf 84122371432583) (lf 95668450951214) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833158153) (lf 1130511267736879112) (lf 31338833158153) (lf 31338833158153)) (node (lf 1504262754050555918) (lf 1071971070926241872) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 15638143161) (lf 8560118002699601379364) (lf 15638143161) (lf 15638143161))) (node (node (lf 26939175854093) (lf 7895981161854204739600) (lf 26939175854093) (lf 26939175854093)) (node (lf 11142049619144025096206) (lf 936833944174329870) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 135804116066455) (lf 7305649318299359805448) (lf 135804116066455) (lf 135804116066455)) (lf 3162407)) (node (node (lf 5838675991) (lf 7895918118056491204636) (lf 5838675991) (lf 5838675991)) (node (lf 3825541145) (lf 2056240) (lf 3825541145) (lf 3825541145)) (node (lf 942183) (lf 747675606690611214) (lf 942183) (lf 942183)) (lf 3178841))) (node (node (node (lf 2483134469) (lf 711654507528044572) (lf 2483134469) (lf 2483134469)) (node (lf 1351843) (lf 123156845625388) (lf 1351843) (lf 1351843)) (node (lf 48933166964805) (lf 1130511270958104632) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 12348489776) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624254603) (lf 116561118781524) (lf 13624254603) (lf 13624254603)) (node (lf 128105521160357) (lf 1130538755527983112) (lf 128105521160357) (lf 128105521160357)) (node (lf 1744981) (lf 1130534363923857512) (lf 1744981) (lf 1744981)) (node (lf 3219847) (lf 8560181054193896308774) (lf 3219847) (lf 3219847))) (node (node (lf 114908697059465) (lf 1008922874427899920) (lf 114908697059465) (lf 114908697059465)) (node (lf 26941055115281) (lf 738675560972320788) (lf 26941055115281) (lf 26941055115281)) (node (lf 14564384981) (lf 7674674271766769500168) (lf 14564384981) (lf 14564384981)) (lf 3211569)) (node (node (lf 963857191810515078) (lf 810733699665920028) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548467) (lf 16375832692) (lf 1548467) (lf 1548467)) (node (lf 8929278100447367282850) (lf 134150351650836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260777))) (node (node (node (lf 1105927) (lf 107215269904414) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 123157382496308) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852041) (lf 936856485035114564) (lf 48933703852041) (lf 48933703852041)) (node (lf 15839592656) (lf 127556503011396) (lf 15839592656) (lf 15839592656))) (node (node (lf 95117487743109) (lf 123159530987604) (lf 95117487743109) (lf 95117487743109)) (node (lf 15772016811) (lf 882790748511567884) (lf 15772016811) (lf 15772016811)) (node (lf 134704738771141) (lf 8781289765007005958152) (lf 134704738771141) (lf 134704738771141)) (node (lf 3457291) (lf 1044953867785797680) (lf 3457291) (lf 3457291))) (node (node (lf 29139004497941) (lf 1008893188150378520) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 1071941933398343700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827027) (lf 9076842994153359736840) (lf 1827027) (lf 1827027)) (lf 3391803)) (node (node (lf 84122774184073) (lf 7895981169550786134046) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074925) (lf 1130531060825522212) (lf 4094074925) (lf 4094074925)) (node (lf 15906676901) (lf 108861718052886) (lf 15906676901) (lf 15906676901)) (lf 3375485))) (node (node (node (lf 13355835527) (lf 963877533915988008) (lf 13355835527) (lf 13355835527)) (node (lf 1035920284480454790) (lf 698139315229851656) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15906414733) (lf 972886381565771846) (lf 15906414733) (lf 15906414733)) (node (lf 2023543) (lf 135255768875116) (lf 2023543) (lf 2023543))) (node (node (lf 81604190059559036492267526) (lf 6198817656675055681552) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130303739125925) (lf 698139315632504846) (lf 130303739125925) (lf 130303739125925)) (node (lf 65426915254295) (lf 7969669054559328321544) (lf 65426915254295) (lf 65426915254295)) (node (lf 3440925) (lf 9076770969544670511172) (lf 3440925) (lf 3440925))) (node (node (lf 99516071190661) (lf 1008901984243531800) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825623079) (lf 936833944711200790) (lf 3825623079) (lf 3825623079)) (node (lf 15101304989) (lf 82472901722126) (lf 15101304989) (lf 15101304989)) (lf 3293511)) (node (node (lf 237595) (lf 7896161313535881281566) (lf 237595) (lf 237595)) (node (lf 106115624304824) (lf 1044926383417786406) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257863) (lf 891795194289455126) (lf 15638257863) (lf 15638257863)) (lf 702640711203520528)))) (node (node (node (node (lf 1204363) (lf 756694357796782104) (lf 1204363) (lf 1204363)) (node (lf 1288046537603203086) (lf 954855485617012776) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 14295801989) (lf 138003205521456) (lf 14295801989) (lf 14295801989)) (node (lf 7449976939) (lf 118758262374436) (lf 7449976939) (lf 7449976939))) (node (node (lf 92918464454789) (lf 123156979802158) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728186064937) (lf 1130517864806744072) (lf 57728186064937) (lf 57728186064937)) (node (lf 1843409) (lf 1107999867945271376) (lf 1843409) (lf 1843409)) (node (lf 1108019664322756792) (lf 7969885242734605287460) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 44533509398543) (lf 7895990169053459496976) (lf 44533509398543) (lf 44533509398543)) (node (lf 131403384971407) (lf 1044920335231418382) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076770979996205891734) (lf 6789149491433807593480) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326247)) (node (node (lf 87421443301523) (lf 7822176177757792567324) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288703129) (lf 16845930564) (lf 106115288703129) (lf 106115288703129)) (node (lf 1892581) (lf 8560172033800502018062) (lf 1892581) (lf 1892581)) (lf 3391835))) (node (node (node (lf 4630814725) (lf 107215269888028) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 864790096179003438) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 1130517868027969592) (lf 57729796874311) (lf 57729796874311)) (node (lf 909359) (lf 15570108464) (lf 909359) (lf 909359))) (node (node (lf 1155085) (lf 117660629778499) (lf 1155085) (lf 1155085)) (node (lf 1044936279962468516) (lf 1130484879725854732) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 64327403610133) (lf 1130538761970434152) (lf 64327403610133) (lf 64327403610133)) (node (lf 3318163) (lf 891813885987192880) (lf 3318163) (lf 3318163))) (node (node (lf 936828446616682632) (lf 864776900562878488) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1466419) (lf 1130504671472320532) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 7674728314962298044424) (lf 15101272277) (lf 15101272277)) (lf 3391797)) (node (node (lf 48929945346069) (lf 963875883843239964) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564851) (lf 16846340214) (lf 1564851) (lf 1564851)) (node (lf 7047258181) (lf 747678905225494548) (lf 7047258181) (lf 7047258181)) (lf 3195245))) (node (node (node (lf 4764803079) (lf 123155906060318) (lf 4764803079) (lf 4764803079)) (node (lf 8412526037914533249156) (lf 117660629778504) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 1044942876092203076) (lf 1663051) (lf 1663051)) (node (lf 9224480056519836713138) (lf 118760544075846) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11611021453) (lf 6198790635077291409424) (lf 11611021453) (lf 11611021453)) (node (lf 26941055131661) (lf 936833944040112140) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330671253) (lf 7305577260705321746440) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244303) (lf 7969876246530466807864) (lf 3244303) (lf 3244303))) (node (node (lf 29139004465157) (lf 756688305114120216) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447589) (lf 10403102742) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728715) (lf 9395634188) (lf 1728715) (lf 1728715)) (lf 3522875)) (node (node (lf 119307280507017) (lf 7895990176750040891422) (lf 119307280507017) (lf 119307280507017)) (node (lf 499757) (lf 91269867372582) (lf 499757) (lf 499757)) (node (lf 1892455) (lf 135249997512726) (lf 1892455) (lf 1892455)) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 783720904101576748) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174565) (lf 10402988040) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062970472298791052) (lf 1062958374113345606) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16577880279) (lf 6789149506826970382372) (lf 16577880279) (lf 16577880279))) (node (node (lf 96216999387271) (lf 7822131135164449013776) (lf 96216999387271) (lf 96216999387271)) (node (lf 1062944631225090188) (lf 10403037198) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12618104419557713788950) (lf 9127198728) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3359007) (lf 9076734941847163109446) (lf 3359007) (lf 3359007))) (node (node (lf 117108525670533) (lf 1008905282778464280) (lf 117108525670533) (lf 117108525670533)) (node (lf 3422871575) (lf 1044920335768289302) (lf 3422871575) (lf 3422871575)) (node (lf 15101321431) (lf 8781325797102559870990) (lf 15101321431) (lf 15101321431)) (lf 3408207)) (node (node (lf 1302683) (lf 6641602578033813061672) (lf 1302683) (lf 1302683)) (node (lf 12953567416) (lf 1071947981182058534) (lf 12953567416) (lf 12953567416)) (node (lf 16040911015) (lf 1107967979624464406) (lf 16040911015) (lf 16040911015)) (lf 774698305241579536))))) (node (node (node (node (node (lf 90119) (lf 107215269789712) (lf 90119) (lf 90119)) (node (lf 10478164980977407000588) (lf 864786797241417768) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 680003) (lf 1130538757541249062) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 8560172038198548529174) (lf 1908841) (lf 1908841))) (node (node (lf 40134926082057) (lf 94568939323436) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128487) (lf 747682759421771784) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436399631) (lf 1107994370387132486) (lf 5436399631) (lf 5436399631)) (node (lf 16577896633) (lf 828752495148138532) (lf 16577896633) (lf 16577896633))) (node (node (lf 711647915559436422) (lf 756683907067609104) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 26941189349391) (lf 85221681004558) (lf 26941189349391) (lf 26941189349391)) (node (lf 135804250415303) (lf 118756383326216) (lf 135804250415303) (lf 135804250415303)) (node (lf 3522847) (lf 9076843033735778336848) (lf 3522847) (lf 3522847))) (node (node (lf 7822230218758660702340) (lf 963853888912949272) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1396180759429398566) (lf 1098963531296833558) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 1013431976714764496) (lf 107761669537806) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3539285))) (node (node (node (lf 7158066364012550996100) (lf 89620398800920) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855771350710796430) (lf 1008901985585709100) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023044231) (lf 130852286480432) (lf 127008023044231) (lf 127008023044231)) (node (lf 9224444023324234301610) (lf 101166210285606) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 756683911430455428) (lf 954862082686738484) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101716168335525) (lf 1062934733338279944) (lf 101716168335525) (lf 101716168335525)) (node (lf 5839167571) (lf 1071975468972752984) (lf 5839167571) (lf 5839167571)) (node (lf 958573) (lf 936839987327270950) (lf 958573) (lf 958573))) (node (node (lf 10035244958226898321416) (lf 105562780532752) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1071952929991475342) (lf 1098963530759962638) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106603545) (lf 936823494652854280) (lf 48934106603545) (lf 48934106603545)) (lf 3457325)) (node (node (lf 118208171532435) (lf 774704902646890524) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526441) (lf 14496784472) (lf 12953526441) (lf 12953526441)) (node (lf 1990887) (lf 9932505108) (lf 1990887) (lf 1990887)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 123155771580444) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 123156979843118) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933703852101) (lf 1071957876786708536) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960209) (lf 114361557975096) (lf 16040960209) (lf 16040960209))) (node (node (lf 86321394720907) (lf 15033983168) (lf 86321394720907) (lf 86321394720907)) (node (lf 3154485291) (lf 738675560435449868) (lf 3154485291) (lf 3154485291)) (node (lf 102762974708232082422267924) (lf 1108016360619688046) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3514795) (lf 1098979471933243440) (lf 3514795) (lf 3514795))) (node (node (lf 1543675923) (lf 6346391613663047041048) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 936833944576983060) (lf 1482805) (lf 1482805)) (node (lf 680011) (lf 8560181037701221892104) (lf 680011) (lf 680011)) (lf 3408183)) (node (node (lf 48932092846101) (lf 1008922875233206300) (lf 48932092846101) (lf 48932092846101)) (node (lf 1466523) (lf 137999715532836) (lf 1466523) (lf 1466523)) (node (lf 7852564517) (lf 8560181044298291658772) (lf 7852564517) (lf 7852564517)) (lf 3195253))) (node (node (node (lf 4765048839) (lf 810740302842593320) (lf 4765048839) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 963886874261880904) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906463941) (lf 1130534361507938372) (lf 15906463941) (lf 15906463941)) (node (lf 13724904574675183108148) (lf 118761215164496) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6346382602072256233604) (lf 684626313029550096) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 1062934733606715404) (lf 26941055082509) (lf 26941055082509)) (node (lf 9002984002601856041108) (lf 6051207670890045292552) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277077) (lf 8560181070686570725444) (lf 3277077) (lf 3277077))) (node (node (lf 117108257235091) (lf 774702703623634968) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 85222217875478) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956932425629850) (lf 135249326424076) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227973)) (node (node (lf 119309428007049) (lf 105563720056862) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058221) (lf 1130511269750145062) (lf 12685058221) (lf 12685058221)) (node (lf 7449927751) (lf 9076536757075279380502) (lf 7449927751) (lf 7449927751)) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 963859940119330832) (lf 1204357) (lf 1204357)) (node (lf 103914386137229) (lf 864790095776350248) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 107762541953072) (lf 1728707) (lf 1728707)) (node (lf 13282128667113555558440) (lf 9002983967960930648086) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79791760605869319544422404) (lf 105564794544174) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339370061861) (lf 828747552714588168) (lf 31339370061861) (lf 31339370061861)) (node (lf 1504262754050588742) (lf 1044949473161969744) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16443580633) (lf 1062939679261065252) (lf 16443580633) (lf 16443580633))) (node (node (lf 783713206178758790) (lf 864785696119160848) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 25841409253391) (lf 1130511268139532302) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211661586583) (lf 6125057697579801018376) (lf 118211661586583) (lf 118211661586583)) (lf 3260709)) (node (node (lf 17044108140563) (lf 6346391615862070296604) (lf 17044108140563) (lf 17044108140563)) (node (lf 1515577) (lf 11141341222) (lf 1515577) (lf 1515577)) (node (lf 123709823844560) (lf 127552879132686) (lf 123709823844560) (lf 123709823844560)) (lf 3473751))) (node (node (node (lf 2483101701) (lf 963853888912908312) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 963875884916981804) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035945575395639430) (lf 135250333057072) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726061) (lf 130853024677926) (lf 15906726061) (lf 15906726061))) (node (node (lf 1006739467) (lf 12886237256) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160359) (lf 1098963530357309448) (lf 128105521160359) (lf 128105521160359)) (node (lf 16309215443) (lf 1062977065811017832) (lf 16309215443) (lf 16309215443)) (node (lf 3162371) (lf 1107976775717486630) (lf 3162371) (lf 3162371))) (node (node (lf 10035389090457605734408) (lf 963849490866438160) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 26941189365801) (lf 1130485979774369812) (lf 26941189365801) (lf 26941189365801)) (node (lf 12691760790363645214744) (lf 1098953083654111240) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3457327)) (node (node (lf 963857191877664914) (lf 783712101901647900) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 417835) (lf 15838961772) (lf 417835) (lf 417835)) (node (lf 1925315) (lf 118757188632596) (lf 1925315) (lf 1925315)) (lf 3178857))) (node (node (node (lf 13221666949) (lf 810734798842003486) (lf 13221666949) (lf 13221666949)) (node (lf 99517145063557) (lf 123158188687412) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933166948361) (lf 1130538758749208632) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857723298000) (lf 108864805060676) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10537246859) (lf 963886874261880899) (lf 10537246859) (lf 10537246859)) (node (lf 11611234443) (lf 137998104920076) (lf 11611234443) (lf 11611234443)) (node (lf 134704470319301) (lf 7674476113383164837896) (lf 134704470319301) (lf 134704470319301)) (node (lf 3260681) (lf 1062958370958917680) (lf 3260681) (lf 3260681))) (node (node (lf 1220629) (lf 711652308840333336) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 1130531059751780372) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810635) (lf 8781587002582412951560) (lf 1810635) (lf 1810635)) (lf 3522871)) (node (node (lf 10330573028832560988180) (lf 7895963155152276619294) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056347) (lf 1130512369127571492) (lf 2056347) (lf 2056347)) (node (lf 15638241445) (lf 90170020102166) (lf 15638241445) (lf 15638241445)) (lf 3449251))) (node (node (node (lf 13355786375) (lf 107213658587176) (lf 13355786375) (lf 13355786375)) (node (lf 783718705347707014) (lf 698134917183275016) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027366541) (lf 1130538759554515012) (lf 14027366541) (lf 14027366541)) (node (lf 16443547829) (lf 127557845188696) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080514063) (lf 702640711539064848) (lf 2080514063) (lf 2080514063)) (node (lf 90671650296583557193433100) (lf 1130537656284774412) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48934106587207) (lf 7231799291609604079624) (lf 48934106587207) (lf 48934106587207)) (node (lf 3490073) (lf 8707836088069808390212) (lf 3490073) (lf 3490073))) (node (node (lf 86321931657349) (lf 864786796167675928) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 1130511268676403222) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761885) (lf 7305793435686459179020) (lf 761885) (lf 761885)) (lf 3162439)) (node (node (lf 7969822186296669536392) (lf 954849988058873886) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575583) (lf 1130517866820010022) (lf 12953575583) (lf 12953575583)) (node (lf 6912794663) (lf 7674593214670058078230) (lf 6912794663) (lf 6912794663)) (lf 734170311808974864)))) (node (node (node (node (lf 1204359) (lf 734172511369134104) (lf 1204359) (lf 1204359)) (node (lf 990895282651873420) (lf 954868685393788968) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940559313576148996) (lf 114359611818032) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908965) (lf 101166076067876) (lf 1908965) (lf 1908965))) (node (node (lf 92918464454791) (lf 954858784151855150) (lf 92918464454791) (lf 92918464454791)) (node (lf 57728185999397) (lf 891797947497889800) (lf 57728185999397) (lf 57728185999397)) (node (lf 1504262753647902734) (lf 1130534362313244752) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 135256306680024) (lf 8707691955289546227748) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 44531361898509) (lf 1008900884195016720) (lf 44531361898509) (lf 44531361898509)) (node (lf 11142328842871013457958) (lf 1130517865209397262) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 9076798002144061571270) (lf 7969732104954111623176) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211559)) (node (node (lf 2080563219) (lf 1008893188418813980) (lf 2080563219) (lf 2080563219)) (node (lf 31339638497305) (lf 12349300792) (lf 31339638497305) (lf 31339638497305)) (node (lf 843843) (lf 7969741115451901263886) (lf 843843) (lf 843843)) (lf 3211609))) (node (node (node (lf 4630618117) (lf 756694358065217564) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 7896161321232462676012) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 891813891691561016) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941677) (lf 13288128560) (lf 1941677) (lf 1941677))) (node (node (lf 11476787339) (lf 116561118134339) (lf 11476787339) (lf 11476787339)) (node (lf 128104447385737) (lf 698136016963354636) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327135158293) (lf 1099005862830047336) (lf 64327135158293) (lf 64327135158293)) (node (lf 3260675) (lf 7969930279830390702118) (lf 3260675) (lf 3260675))) (node (node (lf 114908697043081) (lf 1008923973939544080) (lf 114908697043081) (lf 114908697043081)) (node (lf 11215841098488869093392) (lf 747682760227078164) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441764505) (lf 8560117987306438590472) (lf 119311441764505) (lf 119311441764505)) (lf 3244337)) (node (node (lf 1253401) (lf 7896017197248293535772) (lf 1253401) (lf 1253401)) (node (lf 1548459) (lf 16846323828) (lf 1548459) (lf 1548459)) (node (lf 1876069) (lf 135249863294996) (lf 1876069) (lf 1876069)) (lf 3309929))) (node (node (node (lf 1006706695) (lf 86866250981406) (lf 1006706695) (lf 1006706695)) (node (lf 6641602578041397330052) (lf 1008922876843819060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874249) (lf 1130517868833275972) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986913395) (lf 134153572876356) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731940485) (lf 123159664312387) (lf 9731940485) (lf 9731940485)) (node (lf 8633859947400709554314) (lf 1130511268005314572) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311307415701) (lf 81372987424776) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195149) (lf 1071975465952673840) (lf 3195149) (lf 3195149))) (node (node (lf 46731190542357) (lf 6346436649659320827928) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025196665124454420) (lf 1130534358286712852) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1827019) (lf 78074720927756) (lf 1827019) (lf 1827019)) (lf 3440955)) (node (node (lf 101715094462613) (lf 1008900885134540830) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074909) (lf 1062939682415673380) (lf 4094074909) (lf 4094074909)) (node (lf 16443547845) (lf 114359276273686) (lf 16443547845) (lf 16443547845)) (lf 3391869))) (node (node (node (lf 11208417415) (lf 123156577935400) (lf 11208417415) (lf 11208417415)) (node (lf 1035923583015338118) (lf 1130484879457419272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970472298791108) (lf 1130522267014070342) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 974963) (lf 135255903092846) (lf 974963) (lf 974963))) (node (node (lf 87420906365067) (lf 6346391609265000529936) (lf 87420906365067) (lf 87420906365067)) (node (lf 130303739076749) (lf 1130484879860072462) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426780905495) (lf 8559964864919107715080) (lf 65426780905495) (lf 65426780905495)) (node (lf 3473693) (lf 7969930297422576746566) (lf 3473693) (lf 3473693))) (node (node (lf 117108257235077) (lf 864790094702608408) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825524759) (lf 1130517865746268182) (lf 3825524759) (lf 3825524759)) (node (lf 1810645) (lf 6124994650483552600078) (lf 1810645) (lf 1810645)) (lf 3342663)) (node (node (lf 253979) (lf 1008922875367424030) (lf 253979) (lf 253979)) (node (lf 106115624304824) (lf 1130531060959739942) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257831) (lf 936831191234248726) (lf 15638257831) (lf 15638257831)) (lf 734173610343907344)))) (node (node (node (node (lf 1335435) (lf 774708756306296856) (lf 1335435) (lf 1335435)) (node (lf 157232243359766) (lf 963862685005971496) (lf 157232243359766) (lf 157232243359766)) (node (lf 1026937276495052932) (lf 127553751547952) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13355938164705535279146) (lf 127554355527716) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 92919001325701) (lf 123158389964846) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128457) (lf 972862740790706184) (lf 57727649128457) (lf 57727649128457)) (node (lf 15101206673) (lf 1130538760359821392) (lf 15101206673) (lf 15101206673)) (node (lf 135255501242552) (lf 8560181053094384680996) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 26939175837705) (lf 1008901983706660880) (lf 26939175837705) (lf 26939175837705)) (node (lf 131403384938639) (lf 1130531059349127182) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061472918) (lf 7674593206973476683784) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3375401)) (node (node (lf 118207768879251) (lf 1008898685977034780) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526453) (lf 13288824902) (lf 12953526453) (lf 12953526453)) (node (lf 1925349) (lf 82473304375316) (lf 1925349) (lf 1925349)) (lf 3440987))) (node (node (node (lf 9463472261) (lf 85766739353628) (lf 9463472261) (lf 9463472261)) (node (lf 29140078370853) (lf 1008905284254859310) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453641) (lf 972878684984377400) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943791) (lf 16375513136) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957921293) (lf 117660831973462) (lf 24740957921293) (lf 24740957921293)) (node (lf 1044928033423917192) (lf 698140415009931276) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327135043605) (lf 1130534364192292972) (lf 64327135043605) (lf 64327135043605)) (node (lf 3326211) (lf 936849882931986480) (lf 3326211) (lf 3326211))) (node (node (lf 114358941237388) (lf 702645109585575960) (lf 114358941237388) (lf 114358941237388)) (node (lf 434227) (lf 882790749048438804) (lf 434227) (lf 434227)) (node (lf 14564368537) (lf 7969876220142187741192) (lf 14564368537) (lf 14564368537)) (lf 3424565)) (node (node (lf 31337759301641) (lf 123158188490780) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564843) (lf 747687700647411739) (lf 1564843) (lf 1564843)) (node (lf 7047258149) (lf 8560036929110215540756) (lf 7047258149) (lf 7047258149)) (lf 3244397))) (node (node (node (lf 1543626759) (lf 123158389833758) (lf 1543626759) (lf 1543626759)) (node (lf 8412526040113556504708) (lf 15033958472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614411) (lf 1130531062973005892) (lf 614411) (lf 614411)) (node (lf 2007157) (lf 127556637229126) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049477) (lf 6346364587667236257808) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926672416811) (lf 972862741059141644) (lf 59926672416811) (lf 59926672416811)) (node (lf 134704470204565) (lf 7674512142180183867400) (lf 134704470204565) (lf 134704470204565)) (node (lf 3408145) (lf 8560172056890246201400) (lf 3408145) (lf 3408145))) (node (node (lf 46732801187861) (lf 7895963151853741735960) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 16845553686) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056403) (lf 107761535320076) (lf 2056403) (lf 2056403)) (lf 3350935)) (node (node (lf 119309428007063) (lf 1008901984646184990) (lf 119309428007063) (lf 119309428007063)) (node (lf 499741) (lf 137999849750566) (lf 499741) (lf 499741)) (node (lf 7449944167) (lf 738672805482364950) (lf 7449944167) (lf 7449944167)) (lf 3539325))) (node (node (node (lf 1122313) (lf 878297596391964716) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 16845438984) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970471896088716) (lf 1130533262130511942) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577781975) (lf 7305658340891777351716) (lf 16577781975) (lf 16577781975))) (node (node (lf 96217938927759) (lf 7895918111459421437968) (lf 96217938927759) (lf 96217938927759)) (node (lf 1062952877763674252) (lf 16845488142) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12618104419557713690646) (lf 101164197019656) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3408159) (lf 8560262136579375169606) (lf 3408159) (lf 3408159))) (node (node (lf 117110136348821) (lf 105563317403672) (lf 117110136348821) (lf 117110136348821)) (node (lf 7986372647) (lf 1130531059885998102) (lf 7986372647) (lf 7986372647)) (node (lf 15101321375) (lf 90169483231246) (lf 15101321375) (lf 15101321375)) (lf 3457359)) (node (node (lf 1269907) (lf 864785697729773608) (lf 1269907) (lf 1269907)) (node (lf 12953551032) (lf 1130534359494672422) (lf 12953551032) (lf 12953551032)) (node (lf 16577781959) (lf 7305739397988488773654) (lf 16577781959) (lf 16577781959)) (lf 783705503086960656))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 79169669586960) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478164998020038606868) (lf 783718698971414568) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1614019) (lf 101158828245019) (lf 1614019) (lf 1614019)) (node (lf 1621353597059760200) (lf 7674737329858134196246) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 79790579942186610048679940) (lf 123156846370860) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 1130494775062216712) (lf 31338833174537) (lf 31338833174537)) (node (lf 7449747471) (lf 1130538759688732742) (lf 7449747471) (lf 7449747471)) (node (lf 16577798361) (lf 891802890870849572) (lf 16577798361) (lf 16577798361))) (node (node (lf 783705509597364358) (lf 7895963147455695224848) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 26941189316623) (lf 828747553117241358) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441649815) (lf 127552476479496) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178789) (lf 8707908156658962727000) (lf 3178789) (lf 3178789))) (node (node (lf 7822230220957683957892) (lf 123155503448088) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1396180759429398550) (lf 1130537656955863062) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 123709958095064) (lf 108861181181966) (lf 123709958095064) (lf 123709958095064)) (lf 3359063))) (node (node (node (lf 1089541) (lf 107212584845336) (lf 1089541) (lf 1089541)) (node (lf 999886538786652302) (lf 810742495758942252) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 126458200121538) (lf 138004682096688) (lf 126458200121538) (lf 126458200121538)) (node (lf 1941613) (lf 108862791794726) (lf 1941613) (lf 1941613))) (node (node (lf 756688309476966532) (lf 123157383241780) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 92919941079177) (lf 1130533257969762312) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430150867) (lf 1130534362850115672) (lf 14430150867) (lf 14430150867)) (node (lf 1711431637323710524) (lf 972868784883105830) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10035389073414974177288) (lf 963875883037933584) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1071961176664260750) (lf 1107970730014720014) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106505241) (lf 972852292208689160) (lf 48934106505241) (lf 48934106505241)) (lf 3359023)) (node (node (lf 118208171532423) (lf 7822194192156302082076) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526425) (lf 16846094424) (lf 12953526425) (lf 12953526425)) (node (lf 1892547) (lf 101165002326036) (lf 1892547) (lf 1892547)) (lf 3162467))) (node (node (node (lf 11074117765) (lf 123155771842588) (lf 11074117765) (lf 11074117765)) (node (lf 99517413531813) (lf 1008923975952810030) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874309) (lf 1130534360702631992) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927441) (lf 118759604551736) (lf 16040927441) (lf 16040927441))) (node (node (lf 95117487743115) (lf 116559171977288) (lf 95117487743115) (lf 95117487743115)) (node (lf 3020251147) (lf 747682759690207244) (lf 3020251147) (lf 3020251147)) (node (lf 102762974726246480931749908) (lf 1130538762373087342) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3547567) (lf 1107986671322202160) (lf 3547567) (lf 3547567))) (node (node (lf 10134659219) (lf 6420178589958019465240) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 1130517865612050452) (lf 31339638464533) (lf 31339638464533)) (node (lf 1558296054108602394) (lf 9076689871766028861448) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3424567)) (node (node (lf 48932092846089) (lf 1008923974744850460) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056371) (lf 828752501791981604) (lf 2056371) (lf 2056371)) (node (lf 6778560549) (lf 9076689878363098628116) (lf 6778560549) (lf 6778560549)) (lf 3277173))) (node (node (node (lf 9597689991) (lf 105564391890984) (lf 9597689991) (lf 9597689991)) (node (lf 96218610196615) (lf 123159530078280) (lf 96218610196615) (lf 96218610196615)) (node (lf 13624713357) (lf 1098986071620747332) (lf 13624713357) (lf 13624713357)) (node (lf 16443662549) (lf 127557308317776) (lf 16443662549) (lf 16443662549))) (node (node (lf 1171471) (lf 7895891089861657165840) (lf 1171471) (lf 1171471)) (node (lf 59926672416805) (lf 1071941932861472780) (lf 59926672416805) (lf 59926672416805)) (node (lf 9003002017000365523092) (lf 6124994647185017716744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3375385) (lf 7969930296323065118788) (lf 3375385) (lf 3375385))) (node (node (lf 99516339626131) (lf 7895981166252251250712) (lf 99516339626131) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 137998776008726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810525) (lf 7674584201973245181964) (lf 1810525) (lf 1810525)) (lf 3260741)) (node (node (lf 828746454143238280) (lf 954868684722700318) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058205) (lf 891803996086911014) (lf 12685058205) (lf 12685058205)) (node (lf 7449927719) (lf 747680004737122326) (lf 7449927719) (lf 7449927719)) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 963849490866397200) (lf 1335429) (lf 1335429)) (node (lf 846763051944411276) (lf 810740296735686696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 138001863180336) (lf 1613893) (lf 1613893)) (node (lf 1621353597059530792) (lf 9076770944255903072278) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 79791760605869320014209030) (lf 105564793757742) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786647049) (lf 1130504670667014152) (lf 26940786647049) (lf 26940786647049)) (node (lf 1504246260973486094) (lf 1130531063778312272) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16443580601) (lf 1098968476816900132) (lf 16443580601) (lf 16443580601))) (node (node (lf 1187857) (lf 774698305577123856) (lf 1187857) (lf 1187857)) (node (lf 61026049810471) (lf 891797947900542990) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804653068487) (lf 738665108900970504) (lf 135804653068487) (lf 135804653068487)) (lf 3309861)) (node (node (lf 2080579607) (lf 711654507863588892) (lf 2080579607) (lf 2080579607)) (node (lf 3825639465) (lf 16845684774) (lf 3825639465) (lf 3825639465)) (node (lf 843877) (lf 130851414065166) (lf 843877) (lf 843877)) (lf 3490135))) (node (node (node (lf 4630585349) (lf 123155503407128) (lf 4630585349) (lf 4630585349)) (node (lf 303139) (lf 123158188621868) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 138005219033136) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726061) (lf 134151559610406) (lf 15906726061) (lf 15906726061))) (node (node (lf 80396297311661228071944203) (lf 12885491779) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 128104447402121) (lf 1130537656016338952) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430134419) (lf 1130533264412213352) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 8560118003799113007142) (lf 3187075) (lf 3187075))) (node (node (lf 79724190736521) (lf 123154966577168) (lf 79724190736521) (lf 79724190736521)) (node (lf 26941189365777) (lf 10403086356) (lf 26941189365777) (lf 26941189365777)) (node (lf 1549287205720621080) (lf 7231952413996934955016) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3506479)) (node (node (lf 963853893275631750) (lf 7895990175650529263644) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1414163271698956314) (lf 15973179502) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1990851) (lf 127553281785876) (lf 1990851) (lf 1990851)) (lf 3211625))) (node (node (node (lf 13221798021) (lf 105564056305694) (lf 13221798021) (lf 13221798021)) (node (lf 125906229469349) (lf 954862082686779444) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259970569) (lf 891820488761327684) (lf 57729259970569) (lf 57729259970569)) (node (lf 15973843152) (lf 114362363281476) (lf 15973843152) (lf 15973843152))) (node (node (lf 11610988683) (lf 963886881576763476) (lf 11610988683) (lf 11610988683)) (node (lf 15772000427) (lf 828747552983023628) (lf 15772000427) (lf 15772000427)) (node (lf 117112149942421) (lf 78074452492296) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293449) (lf 972891874627551280) (lf 3293449) (lf 3293449))) (node (node (lf 15944596496403) (lf 7822131139562495524888) (lf 15944596496403) (lf 15944596496403)) (node (lf 93089501971846011145191444) (lf 1062934734143586324) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2056413) (lf 9076734907762302648328) (lf 2056413) (lf 2056413)) (lf 3277113)) (node (node (lf 10330573028832560988168) (lf 1008898686111252510) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9224227824150015983770) (lf 972867689868099620) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443613413) (lf 10066722838) (lf 16443613413) (lf 16443613413)) (lf 3187075))) (node (node (node (lf 10134610055) (lf 954855490918711336) (lf 10134610055) (lf 10134610055)) (node (lf 1035923583082487970) (lf 1130480481410842632) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 15906513037) (lf 936857584546742342) (lf 15906513037) (lf 15906513037)) (node (lf 16443416757) (lf 135254426697816) (lf 16443416757) (lf 16443416757))) (node (node (lf 3154255887) (lf 7895909104260166680592) (lf 3154255887) (lf 3154255887)) (node (lf 90673421238059478307651620) (lf 1107970729880502284) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 65426915254343) (lf 7305586267904576503816) (lf 65426915254343) (lf 65426915254343)) (node (lf 3375389) (lf 8781623064364780814404) (lf 3375389) (lf 3375389))) (node (node (lf 99516339658901) (lf 783709902878392344) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 891797948437413910) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305045) (lf 7969876222341210996748) (lf 15101305045) (lf 15101305045)) (lf 3211591)) (node (node (lf 972878684850667656) (lf 963857187447832606) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819226783) (lf 972868789379727398) (lf 12819226783) (lf 12819226783)) (node (lf 16040927463) (lf 8781397859094644441110) (lf 16040927463) (lf 16040927463)) (lf 684626312694005776)))) (node (node (node (node (lf 1335431) (lf 702645109250031640) (lf 1335431) (lf 1335431)) (node (lf 8117414155484147122316) (lf 963875884648546344) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115941660810297348) (lf 138002668585008) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241449) (lf 108862657576996) (lf 15638241449) (lf 15638241449))) (node (node (lf 92919001325703) (lf 963865983540813870) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112224777) (lf 1130512367248523272) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 1098992668690514000) (lf 1712209) (lf 1712209)) (node (lf 135256306679992) (lf 7305793448880598712356) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 26939175854089) (lf 864786795630805008) (lf 26939175854089) (lf 26939175854089)) (node (lf 11142328842871013457934) (lf 972862741193359374) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8191327264458147414166) (lf 9002749773083725561864) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227943)) (node (node (lf 5838659603) (lf 864783497901178908) (lf 5838659603) (lf 5838659603)) (node (lf 1405154423310975000) (lf 16845832248) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 942187) (lf 828740400520232974) (lf 942187) (lf 942187)) (lf 3277145))) (node (node (node (lf 2483200005) (lf 105564056289308) (lf 2483200005) (lf 2483200005)) (node (lf 1400995) (lf 1008922876306948140) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 1130512370469748792) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 13959299120) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 116561320345684) (lf 13624270987) (lf 13624270987)) (node (lf 128105521160329) (lf 1130481581190922252) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327403610181) (lf 1130537662458789992) (lf 64327403610181) (lf 64327403610181)) (node (lf 3285391) (lf 8781623047872106397734) (lf 3285391) (lf 3285391))) (node (node (lf 79724123619464) (lf 5829873772398985314328) (lf 79724123619464) (lf 79724123619464)) (node (lf 1369121227842846736) (lf 1130494775867523092) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 15101272279) (lf 8781478916191355863048) (lf 15101272279) (lf 15101272279)) (lf 3309873)) (node (node (lf 13745439023113) (lf 1008905283046899740) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 16509747227) (lf 1548443) (lf 1548443)) (node (lf 7315726437) (lf 6125057704176870785044) (lf 7315726437) (lf 7315726437)) (lf 3342697))) (node (node (node (lf 1543577607) (lf 954849988058832926) (lf 1543577607) (lf 1543577607)) (node (lf 8412526040113757855906) (lf 1008923976355463220) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57730333745161) (lf 972885282054144068) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577896691) (lf 135253084520516) (lf 16577896691) (lf 16577896691))) (node (node (lf 95118293082253) (lf 123159665205334) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 891797947766325260) (lf 1417261) (lf 1417261)) (node (lf 134704738771093) (lf 6124985639985762959368) (lf 134704738771093) (lf 134704738771093)) (node (lf 3244301) (lf 1099005860212703280) (lf 3244301) (lf 3244301))) (node (node (lf 29138736029701) (lf 6420223625954293252120) (lf 29138736029701) (lf 29138736029701)) (node (lf 101716973740197) (lf 1130537656821645332) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056415) (lf 81373255860236) (lf 2056415) (lf 2056415)) (lf 3473723)) (node (node (lf 119307280507029) (lf 783713201413275678) (lf 119307280507029) (lf 119307280507029)) (node (lf 499765) (lf 1071946881670430756) (lf 499765) (lf 499765)) (node (lf 16443547813) (lf 118757322850326) (lf 16443547813) (lf 16443547813)) (lf 3416479))) (node (node (node (lf 13355901063) (lf 123156577148968) (lf 13355901063) (lf 13355901063)) (node (lf 1384489) (lf 698140414741495816) (lf 1384489) (lf 1384489)) (node (lf 990906280788394124) (lf 1044943975603830854) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 974951) (lf 135256305746036) (lf 974951) (lf 974951))) (node (node (lf 96216999387275) (lf 6420178585559972954128) (lf 96216999387275) (lf 96216999387275)) (node (lf 846771849111306380) (lf 698140415144149006) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12618104419557713788998) (lf 90169080578056) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3490077) (lf 8560226107782356140102) (lf 3490077) (lf 3490077))) (node (node (lf 117110136316053) (lf 810731500642664472) (lf 117110136316053) (lf 117110136316053)) (node (lf 7986421799) (lf 972862741730230294) (lf 7986421799) (lf 7986421799)) (node (lf 14832803997) (lf 675618012652552206) (lf 14832803997) (lf 14832803997)) (lf 3408201)) (node (node (lf 221195) (lf 1008923974879068190) (lf 221195) (lf 221195)) (node (lf 106115624304824) (lf 1062940781927301158) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577847527) (lf 1044917583901753366) (lf 16577847527) (lf 16577847527)) (lf 711647910458277904)))) (node (node (node (node (lf 1597579) (lf 810737553325326360) (lf 1597579) (lf 1597579)) (node (lf 157232243359758) (lf 123156577189928) (lf 157232243359758) (lf 157232243359758)) (node (lf 1630279) (lf 138004279394352) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 134151425392676) (lf 16040960235) (lf 16040960235))) (node (node (lf 92919001391241) (lf 105565197197364) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999369) (lf 1130522262853320712) (lf 57728185999369) (lf 57728185999369)) (node (lf 1712273) (lf 1044953871208480856) (lf 1712273) (lf 1712273)) (node (lf 134155989614776) (lf 8560262117887677497380) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 44531361882121) (lf 810727102596153360) (lf 44531361882121) (lf 44531361882121)) (node (lf 131404458745999) (lf 1062934733740933134) (lf 131404458745999) (lf 131404458745999)) (node (lf 9076798001593970114710) (lf 7969741112153366380552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457321)) (node (node (lf 87421443301511) (lf 6420241642551826022428) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973658265) (lf 16845946950) (lf 101716973658265) (lf 101716973658265)) (node (lf 1990885) (lf 7674521155976508391444) (lf 1990885) (lf 1990885)) (lf 3473755))) (node (node (node (lf 10000343173) (lf 107212853280796) (lf 10000343173) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 105564793798702) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57730333745223) (lf 1130522266074546232) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911023) (lf 16509747248) (lf 16040911023) (lf 16040911023))) (node (node (lf 80999653353768227677749252) (lf 15033958435) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044936279962468488) (lf 1130485979237498892) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102762974726248130400632900) (lf 1099008061853302892) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3350935) (lf 972878680487821360) (lf 3350935) (lf 3350935))) (node (node (lf 114358941237384) (lf 7895909108658213191704) (lf 114358941237384) (lf 114358941237384)) (node (lf 12148170899) (lf 1130511268542185492) (lf 12148170899) (lf 12148170899)) (node (lf 15101272217) (lf 8560172030501967134728) (lf 15101272217) (lf 15101272217)) (lf 3506485)) (node (node (lf 48929945346057) (lf 954848888547246108) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564827) (lf 747687708499165220) (lf 1564827) (lf 1564827)) (node (lf 7315693637) (lf 972858889278455828) (lf 7315693637) (lf 7315693637)) (lf 3309933))) (node (node (node (lf 2617368583) (lf 774711505823563816) (lf 2617368583) (lf 2617368583)) (node (lf 1368103) (lf 963886881375436884) (lf 1368103) (lf 1368103)) (node (lf 1925323) (lf 1062957274601717828) (lf 1925323) (lf 1925323)) (node (lf 7852679221) (lf 130855172161606) (lf 7852679221) (lf 7852679221))) (node (node (lf 10537246853) (lf 6420151563962208682000) (lf 10537246853) (lf 10537246853)) (node (lf 59926403964965) (lf 1130522263121756172) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002018649834406084) (lf 8559955857719852957704) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3457297) (lf 7969930289725995352120) (lf 3457297) (lf 3457297))) (node (node (lf 83418980840614172431630340) (lf 1008898685708599320) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 738675561106538518) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728667) (lf 108861046964236) (lf 1728667) (lf 1728667)) (lf 3547567)) (node (node (lf 101715094446217) (lf 810734799177547806) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559221) (lf 828753601303609382) (lf 12953559221) (lf 12953559221)) (node (lf 7986815079) (lf 6789140491931134230550) (lf 7986815079) (lf 7986815079)) (lf 3359103))) (node (node (node (lf 22541666230281) (lf 810742501865848876) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241189) (lf 738675560167014408) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472298741900) (lf 1071965573368102982) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 135805928259798) (lf 7969741127546529169444) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 96217938911371) (lf 1008893187613507600) (lf 96217938911371) (lf 96217938911371)) (node (lf 1062952877763625100) (lf 738675560569667598) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12618104419007622332438) (lf 107761266884616) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3440927) (lf 9076843028238220197958) (lf 3440927) (lf 3440927))) (node (node (lf 6641530511650192507012) (lf 963875883574804504) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7986372631) (lf 1130533258909286422) (lf 7986372631) (lf 7986372631)) (node (lf 14967038111) (lf 91268994875406) (lf 14967038111) (lf 14967038111)) (lf 3375445)) (node (node (lf 1269899) (lf 774711499716657192) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 1098969578946330662) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 7674674279463350894614) (lf 16577781927) (lf 16577781927)) (lf 783705504496336912))))) (node (node (node (node (node (lf 1106053) (lf 107212047974416) (lf 1106053) (lf 1106053)) (node (lf 10478164998020038606860) (lf 7895990182247599030312) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1630403) (lf 101165472088112) (lf 1630403) (lf 1630403)) (node (lf 1621353597059760168) (lf 8560181045397803286550) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 79791760533807327459983364) (lf 123156845584428) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999399) (lf 85221278351368) (lf 57728185999399) (lf 57728185999399)) (node (lf 7449698375) (lf 972891879123910736) (lf 7449698375) (lf 7449698375)) (node (lf 16577798329) (lf 972867685371478052) (lf 16577798329) (lf 16577798329))) (node (node (lf 783713206245908618) (lf 1008898685171728400) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 61026184060967) (lf 1130504671069667342) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804250415255) (lf 134149546344456) (lf 135804250415255) (lf 135804250415255)) (lf 3195173)) (node (node (lf 7822230220957885309060) (lf 1008922874964770840) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1396180759429300246) (lf 1130538756467507222) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 123709958095056) (lf 114358739402766) (lf 123709958095056) (lf 123709958095056)) (lf 3408215))) (node (node (node (lf 872488965) (lf 954852741401444376) (lf 872488965) (lf 872488965)) (node (lf 999903581552459926) (lf 7896017206044386557996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117661100425350) (lf 134150821412912) (lf 117661100425350) (lf 117661100425350)) (node (lf 1639370194860933164) (lf 118758396592166) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 756688309946753158) (lf 123157382455348) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 128104447402149) (lf 1071941932593037320) (lf 128104447402149) (lf 128104447402149)) (node (lf 16309199059) (lf 1130537661385048152) (lf 16309199059) (lf 16309199059)) (node (lf 974959) (lf 1044926379994775590) (lf 974959) (lf 974959))) (node (node (lf 10035389090457605750796) (lf 123158188392464) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1071961176664227982) (lf 1130538755930636302) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972287513) (lf 1044909887320358920) (lf 48933972287513) (lf 48933972287513)) (lf 3408175)) (node (node (lf 711652314142883974) (lf 7895981168451274506268) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416524441) (lf 15570526312) (lf 12416524441) (lf 12416524441)) (node (lf 1892515) (lf 107762072190996) (lf 1892515) (lf 1892515)) (lf 3195235))) (node (node (node (lf 13221601413) (lf 123158389817372) (lf 13221601413) (lf 13221601413)) (node (lf 95119098552453) (lf 105565196451892) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120437257) (lf 1130537659237564472) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709713) (lf 127555697705016) (lf 15906709713) (lf 15906709713))) (node (node (lf 9731940491) (lf 116553870278723) (lf 9731940491) (lf 9731940491)) (node (lf 7181017131) (lf 1130494775330652172) (lf 7181017131) (lf 7181017131)) (node (lf 102762974726248130400518164) (lf 76974940848136) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3178761) (lf 972885277557686320) (lf 3178761) (lf 3178761))) (node (node (lf 14161207443) (lf 6641539518842936737816) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 1130522263658627092) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827037) (lf 7969930263337716285448) (lf 1827037) (lf 1827037)) (lf 3473719)) (node (node (lf 10330428896601853558792) (lf 756691603649003550) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1400987) (lf 882795697320525860) (lf 1400987) (lf 1400987)) (node (lf 15906709733) (lf 8560226080294565445652) (lf 15906709733) (lf 15906709733)) (lf 3309941))) (node (node (node (lf 10134560903) (lf 107215269986344) (lf 10134560903) (lf 10134560903)) (node (lf 127005338443943) (lf 123159664312392) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832771269) (lf 1130537660042870852) (lf 14832771269) (lf 14832771269)) (node (lf 16443662517) (lf 130855843250256) (lf 16443662517) (lf 16443662517))) (node (node (lf 17043571204107) (lf 1008889889078575120) (lf 17043571204107) (lf 17043571204107)) (node (lf 59926672416781) (lf 1130534357749841932) (lf 59926672416781) (lf 59926672416781)) (node (lf 9003002018649834291348) (lf 675614714117668872) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3408153) (lf 8560226106682844512324) (lf 3408153) (lf 3408153))) (node (node (lf 117108525670547) (lf 1008900884731887640) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 1130504671606538262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761941) (lf 891789696731316236) (lf 761941) (lf 761941)) (lf 3293509)) (node (node (lf 972861642219094152) (lf 963875883977457694) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12684992669) (lf 1130512369261789222) (lf 12684992669) (lf 12684992669)) (node (lf 7986798663) (lf 6789149499130388987926) (lf 7986798663) (lf 7986798663)) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 123154966536208) (lf 1597573) (lf 1597573)) (node (lf 990878240020267148) (lf 1008905283852206120) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734143692805) (lf 108862053597232) (lf 46734143692805) (lf 46734143692805)) (node (lf 1621353596925313064) (lf 91270471270436) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 79791760605869320014209028) (lf 107215270035502) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727649128485) (lf 882790748243132424) (lf 57727649128485) (lf 57727649128485)) (node (lf 1504262754050588686) (lf 1062963871671484496) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16443449529) (lf 1107975676205858852) (lf 16443449529) (lf 16443449529))) (node (node (lf 9346855575561) (lf 7822194185559232315408) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026049777679) (lf 1130512367651176462) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609976533143) (lf 6789140484234552836104) (lf 122609976533143) (lf 122609976533143)) (lf 3326245)) (node (node (lf 47830836387863) (lf 7822131141761518780444) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639449) (lf 1269808) (lf 3825639449) (lf 3825639449)) (node (lf 876647) (lf 135249460641806) (lf 876647) (lf 876647)) (lf 3539287))) (node (node (node (lf 1409392645) (lf 123158389784600) (lf 1409392645) (lf 1409392645)) (node (lf 319523) (lf 954857684640268332) (lf 319523) (lf 319523)) (node (lf 44535120453701) (lf 882806692436803640) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941733) (lf 135251071254566) (lf 1941733) (lf 1941733))) (node (node (lf 9597722763) (lf 13087801416) (lf 9597722763) (lf 9597722763)) (node (lf 101716168319113) (lf 1107970729612066824) (lf 101716168319113) (lf 101716168319113)) (node (lf 16309182611) (lf 1071984265065775208) (lf 16309182611) (lf 16309182611)) (node (lf 3195139) (lf 7969876236634862157862) (lf 3195139) (lf 3195139))) (node (node (lf 114908697059469) (lf 7896161305839299887120) (lf 114908697059469) (lf 114908697059469)) (node (lf 26941189333009) (lf 16845537300) (lf 26941189333009) (lf 26941189333009)) (node (lf 123709622509781) (lf 7305739390291907379208) (lf 123709622509781) (lf 123709622509781)) (lf 3178801)) (node (node (lf 963857191877664902) (lf 1008901984511967260) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1564861) (lf 16846274670) (lf 1564861) (lf 1564861)) (node (lf 1990819) (lf 129752305074196) (lf 1990819) (lf 1990819)) (lf 3228009))) (node (node (node (lf 7231862348606289805445) (lf 105563720015902) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 963869282075738164) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333810761) (lf 1130512371275055172) (lf 57730333810761) (lf 57730333810761)) (node (lf 15973810384) (lf 118760409858116) (lf 15973810384) (lf 15973810384))) (node (node (lf 86321394720901) (lf 123159530078275) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745452171) (lf 1130504670935449612) (lf 11745452171) (lf 11745452171)) (node (lf 121510599237829) (lf 7674485120582419595272) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326217) (lf 1044949469739221040) (lf 3326217) (lf 3326217))) (node (node (lf 29138736029715) (lf 7895918115857467949080) (lf 29138736029715) (lf 29138736029715)) (node (lf 93091568025198314593337380) (lf 1130533258775068692) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810587) (lf 8560262102494514708488) (lf 1810587) (lf 1810587)) (lf 3359035)) (node (node (lf 10330573028832560971784) (lf 7822194193255813709854) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548349) (lf 1044925283906158628) (lf 1548349) (lf 1548349)) (node (lf 15906676933) (lf 101165136543766) (lf 15906676933) (lf 15906676933)) (lf 3219847))) (node (node (node (lf 11208351879) (lf 963862685005709347) (lf 11208351879) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 698136016694919176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906611397) (lf 1130517868967493702) (lf 15906611397) (lf 15906611397)) (node (lf 1103514964915290292) (lf 135255500439656) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3154370575) (lf 1008892088101863440) (lf 3154370575) (lf 3154370575)) (node (lf 95119232770189) (lf 1130538755796418572) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 7674521149379438624776) (lf 48934106488855) (lf 48934106488855)) (node (lf 3391773) (lf 9002983993249698086980) (lf 3391773) (lf 3391773))) (node (node (lf 117108525703317) (lf 7895990173451506008088) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424645268) (lf 1130512368188047382) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843421) (lf 7969885229540465754124) (lf 1843421) (lf 1843421)) (lf 3260743)) (node (node (lf 972878684850651272) (lf 123155906101278) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105565935485086) (lf 1130522264866586662) (lf 105565935485086) (lf 105565935485086)) (node (lf 16577798375) (lf 828744798566744086) (lf 16577798375) (lf 16577798375)) (lf 734172510832263184)))) (node (node (node (node (lf 1597575) (lf 711652308504789016) (lf 1597575) (lf 1597575)) (node (lf 1302559) (lf 123158188589096) (lf 1302559) (lf 1302559)) (node (lf 15369674949) (lf 118757658394672) (lf 15369674949) (lf 15369674949)) (node (lf 1908905) (lf 114360215797796) (lf 1908905) (lf 1908905))) (node (node (lf 84122371432581) (lf 123156980588590) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339370061833) (lf 936833943771676680) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436416017) (lf 1130537660848177232) (lf 5436416017) (lf 5436416017)) (node (lf 135256306548920) (lf 7969876235535350530084) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 44531361898505) (lf 783705504831881232) (lf 44531361898505) (lf 44531361898505)) (node (lf 11142328842320922066958) (lf 1130522263255973902) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 9076798002144061571222) (lf 747672308155727880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3309863)) (node (node (lf 5838725143) (lf 756690504137375772) (lf 5838725143) (lf 5838725143)) (node (lf 106115288703145) (lf 13154607172) (lf 106115288703145) (lf 106115288703145)) (node (lf 106994141370981130044981282) (lf 972855590743572494) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359067))) (node (node (node (lf 4630683653) (lf 105563585798172) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 1008923975818592300) (lf 1466531) (lf 1466531)) (node (lf 48933703852103) (lf 936849887965347896) (lf 48933703852103) (lf 48933703852103)) (node (lf 909419) (lf 14496235568) (lf 909419) (lf 909419))) (node (node (lf 7453250302387237781643) (lf 117660630409302) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 828755251310133384) (lf 698139315498287116) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933972254741) (lf 1108013062084804712) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293443) (lf 882806686598234160) (lf 3293443) (lf 3293443))) (node (node (lf 936828446616682632) (lf 6346382606463792283672) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1369121227708629008) (lf 137998641790996) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14564384921) (lf 7305793433487435923464) (lf 14564384921) (lf 14564384921)) (lf 3375413)) (node (node (lf 31337759301653) (lf 105563585839132) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056381) (lf 16510050422) (lf 2056381) (lf 2056381)) (node (lf 7852597349) (lf 738671705970737172) (lf 7852597349) (lf 7852597349)) (lf 3457387))) (node (node (node (lf 2617319431) (lf 963857187447791646) (lf 2617319431) (lf 2617319431)) (node (lf 8412490009117514285188) (lf 116561118134344) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135164195684672269221896) (lf 1130522266879852612) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577880275) (lf 114362497499206) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537279629) (lf 5829855753602429288464) (lf 10537279629) (lf 10537279629)) (node (lf 26941055131685) (lf 1130512367516958732) (lf 26941055131685) (lf 26941055131685)) (node (lf 134705007206597) (lf 6789068426640514777096) (lf 134705007206597) (lf 134705007206597)) (node (lf 3162383) (lf 7674728341350577111096) (lf 3162383) (lf 3162383))) (node (node (lf 46732801155093) (lf 864783497632743448) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740181) (lf 1130538756333289492) (lf 101716973740181) (lf 101716973740181)) (node (lf 1826971) (lf 7674512144379207122956) (lf 1826971) (lf 1826971)) (lf 3506491)) (node (node (lf 101715094462601) (lf 7822203200455068467230) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094009373) (lf 1107975678689460260) (lf 4094009373) (lf 4094009373)) (node (lf 15369543845) (lf 127553416003606) (lf 15369543845) (lf 15369543845)) (lf 3441021))) (node (node (node (lf 13356032135) (lf 123158389915688) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663461) (lf 1130485978969063432) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062963874826322060) (lf 1130531063107223622) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 974935) (lf 747687701318516772) (lf 974935) (lf 974935))) (node (node (lf 87420906365063) (lf 711647910793822224) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062952877763674276) (lf 1130485979371716622) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12617969311018801217558) (lf 91268592222216) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3522845) (lf 8781587036667273412678) (lf 3522845) (lf 3522845))) (node (node (lf 99516339626117) (lf 7896017195049270280216) (lf 99516339626117) (lf 99516339626117)) (node (lf 7986421783) (lf 1130522263792844822) (lf 7986421783) (lf 7986421783)) (node (lf 1810589) (lf 7674521152677973508110) (lf 1810589) (lf 1810589)) (lf 3359055)) (node (node (lf 1286299) (lf 6420241649148895789096) (lf 1286299) (lf 1286299)) (node (lf 12953567420) (lf 1130533259983028262) (lf 12953567420) (lf 12953567420)) (node (lf 16040911047) (lf 1071939182068629526) (lf 16040911047) (lf 16040911047)) (lf 774708755769425936)))) (node (node (node (node (lf 1335443) (lf 105564056256536) (lf 1335443) (lf 1335443)) (node (lf 105014031999119) (lf 1008923975550156840) (lf 105014031999119) (lf 105014031999119)) (node (lf 5839069255) (lf 129752774836272) (lf 5839069255) (lf 5839069255)) (node (lf 16040943819) (lf 135250937036836) (lf 16040943819) (lf 16040943819))) (node (node (lf 6198790635083801870468) (lf 98966985834548) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89462576903014139050622984) (lf 1044920334828765192) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 15101206673) (lf 1130531064315183192) (lf 15101206673) (lf 15101206673)) (node (lf 2056435) (lf 828753594659766310) (lf 2056435) (lf 2056435))) (node (node (lf 44533509398541) (lf 7896017190651223769104) (lf 44533509398541) (lf 44533509398541)) (node (lf 855780147877691534) (lf 1071941932995690510) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1777753) (lf 8560036922513145774088) (lf 1777753) (lf 1777753)) (lf 3375405)) (node (node (lf 118208171548823) (lf 6641602571436743295004) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622761) (lf 13959913552) (lf 12416622761) (lf 12416622761)) (node (lf 1876163) (lf 7969669061156398088212) (lf 1876163) (lf 1876163)) (lf 3539291))) (node (node (node (lf 11074084997) (lf 954848888547205148) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414894044227608610) (lf 963875885051199534) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 48933166964745) (lf 1130531062167699512) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407344877742) (lf 107764488110136) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9887652990688889487364) (lf 15033958563) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1044936279962452104) (lf 10403020812) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 102762089264516544363790356) (lf 1130537662727225452) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3449251) (lf 1044936275599491120) (lf 3449251) (lf 3449251))) (node (node (lf 114358941221000) (lf 1008892088638734360) (lf 114358941221000) (lf 114358941221000)) (node (lf 16308936883) (lf 891797948303196180) (lf 16308936883) (lf 16308936883)) (node (lf 1008925627905638552) (lf 7674737322161552801800) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3522869)) (node (node (lf 31337759285257) (lf 963856087936204828) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056383) (lf 90163174998043) (lf 2056383) (lf 2056383)) (node (lf 7315693605) (lf 7674674278363839266836) (lf 7315693605) (lf 7315693605)) (lf 3285391))) (node (node (node (lf 2617434119) (lf 878296496611885096) (lf 2617434119) (lf 2617434119)) (node (lf 3154452519) (lf 123159530963028) (lf 3154452519) (lf 3154452519)) (node (lf 1663115) (lf 1130533261996294212) (lf 1663115) (lf 1663115)) (node (lf 7852564533) (lf 134153707094086) (lf 7852564533) (lf 7852564533))) (node (node (lf 11610988677) (lf 6641512492847125954576) (lf 11610988677) (lf 11610988677)) (node (lf 59926403964941) (lf 1044920335097200652) (lf 59926403964941) (lf 59926403964941)) (node (lf 8117540287063797563540) (lf 9002677715489687502856) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3490065) (lf 8560226100085774745656) (lf 3490065) (lf 3490065))) (node (node (lf 86321931657363) (lf 6420241640352802766872) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025317) (lf 747682760361295894) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056395) (lf 114358605185036) (lf 2056395) (lf 2056395)) (lf 3178821)) (node (node (lf 119307280490633) (lf 7822230222052832739358) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559213) (lf 1130504672680280102) (lf 12953559213) (lf 12953559213)) (node (lf 7047274567) (lf 7305649325995941199894) (lf 7047274567) (lf 7047274567)) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 105564660326444) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339370061863) (lf 1130493675550572552) (lf 31339370061863) (lf 31339370061863)) (node (lf 5436432455) (lf 1130534361642156102) (lf 5436432455) (lf 5436432455)) (node (lf 16577896681) (lf 8560036937906308562980) (lf 16577896681) (lf 16577896681))) (node (node (lf 96217938911367) (lf 6420223621556246741008) (lf 96217938911367) (lf 96217938911367)) (node (lf 1433647) (lf 747682759824424974) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 108860778528776) (lf 119311441748167) (lf 119311441748167)) (node (lf 3473695) (lf 8560262142076933308496) (lf 3473695) (lf 3473695))) (node (node (lf 7822122132367603810436) (lf 123158188458008) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7986274327) (lf 1071941933532561430) (lf 7986274327) (lf 7986274327)) (node (lf 123710025179345) (lf 9529851918) (lf 123710025179345) (lf 123710025179345)) (lf 3391829)) (node (node (lf 1286173) (lf 7895981175048344272936) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 1130537658029604902) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 7305793441184017317910) (lf 15503777959) (lf 15503777959)) (lf 810737552788455440))))))
set_option maxRecDepth 524288 in
private def p30244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fc4367505b8ec2022a825c1dd209514367e980848a131434284503d80ea40f282cc57309c1415e2f88429880e01ac21447b98f9e1ee282ac0410b923f0c29d80a4a0a7170425d86628daf1f3436b505185ce16f482047118e220cca827c01902150cd61178334a09b077c825c03d014941262e4902f89a640ba3a7c7df0e9e0eb2823c143037212dc01b815ca05b08bc140902c8f1b08cc3c6504583a20292273c03d013d138e271854909cd106e202841a9f8b15d4107433584c60cd4388cfc50e21410e1d9831e86af0d6c1ab83cca0831864313503f86c2060281ec5f11f1d40ee2d285a7004540e617f81048a1314242b1503780b240a23d3c7cf0f4e165a35cc23304e1023e35c8766811b0234000808ea06b0ff40168414a067074c7cf502f880a40ba7e6c6df0df51d867e68760a06300b47e0502f8096106a7d3c5f31f4d40b61828262a0570bfc085502987fe179c27684208f6b1eac30447198f6a1c62813c7712047408c30250258aa611ca2d4c5f50cfa16a431f50238f421eca810cfbd0f55407e18382629f830ff42e084b50829146e2038fc08a3314642a8851a9ef301dc7bc501d894a145a80dc6550ba616c280cc4b70829405e2e984d11f851e9620287a48f6b1d6c3da86069acb00ac0138d64a02b179c2798420a0273fec02c87b32023022c366c7a10d99403e0ec87c980ce0292215c5fb00d610aa36cc7c90db140360058007034d10962038424a0170ad4053436f80e210a21b5c36f07620daa804c56d0af2160a3c6c0770f19401e0cf857d0a2d40160b7857509c106be2818424835706bc00981aaa007334c683834b19e94006118804504a53ffe0a2817c9ffb00640658f2a8e471f043914ffb8bbe182a7fcc2c306293fde2eb825a9feb13342b14ff3815e038a139c3ed04e53fc63ad87b4848308b401882e904813fbe0a281829fdb02bc0824feb815e040279cc1f91e72158a7f4c1671fc51fa611985fd04e5162e1d180a88b13162c2a385888eb31fa41d6875d0eb13f9e1c28fe58fc61d163e587449fc715d4786421383ee084a7f0c3a307e1129e25386588f871f3c3e14fdf815e040a7eec2350596008a7edc3e907e13f6600a85b08f8b0ffc03184208f7f1efc3e24fd7876a0f1c17a4fd5846617e42d84fd382121b1a7e8c4c91f853f3e04487078e0e3f363e786c89f971ebc399c7c90e653f2630482631f8f04243d54fc58f9a1cba3b5c76b0f9a1b1a3c0c7cb0f013f0e2028fc18082106a32bc5b10d3e195c2b1441387fa104a7dfc7051f7b1f343b54fbb9f763ef471482771c353ef614782831c1d3eee7088e3904fa38827dcc003017d3ede11682409f6b019c0504fb387fa16e422284129f631b543844faf8b7211243054fad859202cc0804fab828a05fa7d4c19f0afa08aa10dc1f3031a086a27cc1f301de0872113c1f9044d0fee27c81878d7e1bf20c0c1810016061a1fcc231007e17541af82af04b102a61fd83af07f1029e0548007014d1ac636486af800a1ac4357442d80ea10b2374c7cb0dd110b620385110bf610b27d3c233055609c27d1c05902363e8c7194fa58b7609027c7c4071f1d3e8e08d805700a23de471044d78996135c2b14fa18bb618323cac66d0d311ad635a87950a553e7e0a281ac8e9b1efc3a64427880e109a7cec405046201340114f9b894a158a7c4cf890a551f1e7cb860a8dc31f3c37046b98d721f1a7cccb21163e158a7cbcf930f593e563d087669f271f3c38344278a0a109a7c8c5f11f053e3e282842a9f1b12dc4c04f8b828a1c3e024836303051af635e870e816f07f405b4f898f623e1e3df87949f0b101c2134f83880e10a27c0c5f71eff17fc1904f79880e3de27becf4d16053dee1d983249e4b123436086fe8ef73c943bd4f798bfe10a27bbc5fd04e13dd611982729ee705140d34f7182f2059c0114f6f82c605cc01142118aea08427b6c57309bd3dae203842c9ed3101c2ff842c9ebb07dc7ae4f67846617fc1394f6587c20fda3b1c7630dab1f2436a4f5b83ee3d6a3bbc7df0eed3d8e0ae87650dc71efc37147bb8f921eea39fc56f08e91b16362873e9ec31f3c3b0478d8bfe09c23c2c7df0f091b06360877a8f131e8c3c646bf8d7e1e227afc78d0f461d227aec5771eb70f841094f598ece1e843864f5787be1bba7aac52b1ea71d843e787929e2715dc7894f518e761f2c3784f4f8ec21f3c3d64f4d83f207f40814f4b8e761f2c3eb4f4985920c827a3cf110fb13d161ef83f09e870e6478b4f4181ba084a79fc235046e0f32377c2c905f5049e36086dd024d1b7e3ea86ee8d871b0c36f4f3d848a3cee1f182f4845303fc1144f39828e089a39cc7d50e713cde204840b0ac53cd625184f89e670b241f183cc9e6307c42b582049e5f0f940b68f0c9e5b03bc47b4f2b8426083c1f281829e53097c7104f2786760e123d2c5d3083504263e68710820f041c00881088d5b1ab43d285969e4b1f043f24f23862a1f94395c7c10e551c963ef87249e4305140114f1f83f208a278ec4a509c11f4e3ea87d28df31f7c37c4f1b8fce1c063d187008fbb1f7c3ee4f19872e3c5e1ee83f09e2b0f8c17b4f1383ee03841f382129e231b0c37a4f0f83e202ec10381270db71bbc3ea86da842307dc0b782109e1b07dc1084f0b83e6086a784c45d08e53c1e31183c70ac5) (ReplayFast.packedGroup 6 0x1104015915b8b764542169c62105a542de36690b68f8f16ec2ed87c722493fc67f89073804e014c8395159828a0d740c1515785461e328aac5051ed1454e026841aa2a33fc404444ff8a0213fc2b146e38dc6090a8a7c6cd0f663e828a6c5b908251e9602587a4a2970a9c87b501f8bca407a8a4c2b10b96451e1ae8258a28b01dc7c851438bca1e7a89ec3472279450603a8f90a27f17c41b751378bca009c0879136a27b170c121513b8b8a104a311c45d0c451b8e371815ca273179402b8117226f0c3c89ac08922673f4c131513180e643da897c5ff04dd44b63b58086a25701a40525129887218227dac1d91f69449e032812d015e40e2892c03105c63eda891c037068a090a890c03f0566403a88fc505212d44763c08796a237175412c4f979f2e18327e5c3331f96183288cc5470a2d445e2cc8f82a22b0f8c377511381b211da888c19b0291443e14183051409443603381d70149442e159910980d243da883c5cb04ad44168448f910c95440e2a88582a20300e42e290fd068a43fe3b486bd048543f625b8414a1f7017418285e1066943e63e38798a1ef17cc35c50f58bae09620c5c18b0d5543ce49588e3031e23da878c3df07e243be1dd82faa1db175c12b476fa0da13bc35ac6b50edd43ae03381d7013d43a601f8252a1cf16ec3e350e59f261eb430346e38dc61c2a871c0410145438626a8182a1bf05b486ec3e521b715dc78650d9807216ec86bc6090f5a43567b08412a1a716ec30550878072105412184b1210d3f1e2f08fc6a0df1784144826288fb015c144906e88ef11dc2a5847ca1a340e4867c019035940e62f58063021240e413150cd8c66192a865c31b219317e47ba4e9986363a62835d06b2165431e3d68f611f6541b6030906c85a30b442d850c587d60fda3b1c5bd015600cc17380bf0ec6104a861c4dd030543063d686049f8f3f1c81650bf9ec242f63d6860ca17715bc23950b98f563fea85bc7b30c1905a60b48148a16b16dc30550b380663eca858c5c1082942be0c8818d13d942b60c88420a157256450d818f138d42a62dc87caa14f0c1413150a58aa6161a851c3e11e1942861f58222a13f0cf40a44e918a76106a73fce7f1d2239e41418e82a02715dc1074d7b8aa6160a307d0131af51836307858d0c1942762bd8224a137050c01780ab0d5d404e84b9012a1331eac3025013a026385a3d2c4db0f49425e0358f849bc719dc6f1508380d61f7a840c45f016d2f2e5e48bcb0ac51ade35b8716a0d73d3c80d4fc79f8e406a830d01b0b7200dc3d68f61082940b602e83050bc2098a80dc5b90c1140662fb8f6aa02b1a7432a869aa027120c70a4fc98b6e183a7d2c0c300453d062bd8f1e9e5715442704e7f9e563a2413f8e7e9e570a1c14c8e769d3317e41374e959d2a3a642178e969d2b110c21b8e949e1f16e47fd4f078b6a181a002c6e300091f7e2f88f6a8fab110480947cf83ee3caa3e6c3d71e1d1f2e2f08fc88f8316d484147b78bc24202139c1f904e51ea63508f068f4710f483047a180a641aa3cfc05720591e76202901a8f370ffc80a4799845a3e92102c1f1040908760f9821c8ebb15dc7a0423f845a08fa11ec22d0479090e1168242840f07c4103420983e20822100c1f10401080e0f8820288230ff4208421983e60862210c3ff0841098e117826284530fb4114475b889240623a5c75d0e951c0e3ae87028def1d7437b46eb8f461baa35dc75b0d751b3e3ad86ce8d6f1e8435b47718f421dc230dc7c10c3502b63e080ac8e3b1f0438e46dd8f821b7239dc7cb0e751d4e3ea87528d671f5435947558fbe1d523a0c7df0e811b4e3e786d28d571f34355461b8f6e186a2cbc7a90b2d15163cf85448f2f1e6c2a247578f3a15123aac7970a891d4e3cc8544875b1d5c1d647518ea60eb2368c75507591ace3a883ac815b1b4405640058d660012355c6ab00091ade35b80048d771aec0024fc583ee3f1284ac5f7084940262979008a017078c8055037887e40da1b7c40706dd3fde1188ff6894f1a7c25342418b7e09027d4c1f91f513d161f48f44884f01d42134f8f80ea3e3a0a4c1fb0291196634f865885a708d4169426f846609ba136c23304d908360fb820c841f07dc107421583ee085212dc23104b50966118825884ab08c412a42578462095a135c23304d5188e350862284a708c4129422583f20892115c1f90455088e0fc8222a12701cc7bb4fa780e63e9a848c0771ecd423e0cc8022a0ff112483f4f538caa19f217ec5b90ece406217cc2f907660bf2296cfc11ea614b280cc037203142360be801901c53f261418fc8a11701ac844c5f71f0510ae203850308551bd637a83ad0f461d5a138c2330bf209c2843c3430305421603482a91eed420e14c8608a1030a0c3064fc9845e0c1c7e450238082403a3b3d0230ecd41fe01b8faf1e9e406283ecfc70c1541ee04f907980120412139c23304e6088a83bc2330bfa09b27fec5771ff93dde1198f76835f17ec0d7477f8faa1dfa83ac34302b940661fe85b9203141b61ff906c9feb01dc7b444d989b23fd220ac3fd082941ce0878088a0e301cc3f4506f80520704045506d89de108280fc22f203d41ae2f0902c816302c42b1506980e23daa833c5b920cb176c304506382360222830c5b71ff5417e7a78ffa9fe31b3c7f88608a0bb)) (q (ReplayFast.packedGroup 6 0x7f423d8405004608cc1908c1f24d621ec5e98c8f15c52f4e17182e717a549ae9358309060a2fe2935c5610aae153c2ae8aff060e3e6260fc1fd03f2042a551c849076a0f1c17d856103f60ef42a781fd03f2307c5648c2317820ba423d8405004608cc1908bd910f60c3c0858b0290930ed41e382fb0ac207ec2a781fd03f22a8c60f8ac924ca2f04174847908f6101401182330b4e21245ec926b04ea3e0c1208c0f0e0a17ac031810904c60bfc08580ef160549ae1198bd910ba09f43228c1aa4cb15840fd854f03fa4992934cbe1060a2c22647cac515662b0c18282e510f52fd60fd81fd191d2a8e551856103f6153c0fe8bf505ca0b9c56192659f3a11ea89ac1fd03f2042c7a682ff021a44d2655cfd301112fd62b0854f17ea11ea647c2570462167c0114c7998f209dc1468a8298f32ef41408a7c98bb31741478283177931765e7827717e12fd61da83c705f607f40fd840500463e7455192690ac20ef42a7847918f2323c42e8bf5158a191415d8b1d24ae31745594c8f851e09dc3228bf098f307f40fd8f9d17113176182887a97eb07f40fd8405004621740fc88491f3a0ef42df82410e123e4c3dd87ad0c8a0aec58e925710f603bc3138b19169b163c3034b1d82623d32551d2690ac207ec2a781fd15c62fd455180230462169c5e982771f0631e423c8b1d0e263e4c8b19264963b07f40fc85eb00c62c72551c3b5078e0bec9348bf515c607f40fc8405080e317463c80330bd6018c5518bd305c6171413b8fb7191e1c12551cbf5080e31e403185eb080a3174019859f03fa07e412b825b04ea2d3465582b31546046c21a80890d8e323e0848b1da14e098c8158b1c969b09d45fa840718f2101462e8033086616e45a68c8f197b3e542094c8f80c617ac0fe81f90e2e1ecc816826322522c7417f8c8f026204025a6c40518ba101c63c84330c0609d45fa806300662a8c15e811b06ba0d7c0448b4d197a1b247b090b0a4d315840fd854f03fa08cc011840508f5499e2dc9150a4cb191465550f9851e43e243dc1fb03fa21ec43c8022a4c70b945615261821a3d3292fc1fd03f2023422d810d02062aca814c18f04311ad627686b5205149761af8254a4b70e9c30b81eb00920afa92cc6290c5e16c230fc6a10c3e158a92bc23504660c7a92ac1a3034a008a929c363064d4946202840908e5493e2be819f044949362be819f044d492e19880810255492606e8214a46f14cc91b524787ae02ec10352459dce352421a8ef4a487024c09e52418a6a47a291fc5790a6a160a91ec4a30a46130291dc5390b1148e604e813e864f175412d4323864e0eec1914fc582de3f12914c3e5245148de0b784dea46b03bc18ac639062948ce06b820e9e4718e479186a8a46319841a8522f82be12b40a4471f8cee1c7a916c06f04d548ae39d834ea45305b410652278ba2095a7b9c0731ee53c6e7f286a88e3f065c3548f1b04310bb63a7871f05d9489690d8314a4470e6c1fa522180e609aa90fc5d104a9487635987430701486e380872c9e973d2c1a74fe387c23f8a7aec0d71eb91c8639d8720a433175434c5217813a0e9c30b82bea42b18c4909c62b0b61484604b813ea41f14e48f440d1883a144a062c0d10189483629e91e8818b0314011520b8aa611e2904c475240f173c20d52059ebe0e12901c17509c148063a286fca3ff17e413651fd80de0c928fdc4a9029147e613d8ea6a3ef1bdc3c151f581aa083417d82f502d647ce2e88258a3e309141b351ef87be471a8f6c4a50a2947ae12f8382a3d3127c2c44d7b9af611e28f3c17506d147960a58368a3c701bc01151e1874a02a28efc0650215477609d813f05ea01948d9c2af2365476e31980d905f547660778218a3af1cac18951c98cee0cec8e451bd87da46f28eac1510409474e7e68204a3a33d2c1a851cf82f63c328e6c39b015112f63c084bca39715e429a8584a3931d6435451c787d20fda8e2c41f09f5470e2b890a2a3830cec3a751bf82b608228ddc539237546f607d8f40a37715b42c251b984ba0c828dbc5f304d946d68d481c6a36700fc05251b18f121f9a8d7c5fb085146b62ea8254a357035410951a98dbe1b9a8d3c04904a54696360848ca347172c12a51a18ae23d6a8cfc25504a61664003826ea33b01d47c2519b8dba1bfa3b5c057087e17ac045876b084146662e291249eab070c25b80371eaa1052870c8dd01de235a368c5cb0d5f00fc12b445b80a604540424379837e448c383808c85c305140ea804321c1065611683ff0d921b1c7c98fbd1f6e108417082d706f2065436886af08b602b2790c06d1e41465e090808ca32b05147ce51938bd6098a8c8d12502363f3a8c7c6cd0119463603790ca8e1f1354387504f80da413c0d8518b8056046c7e79162a31315f41134fa381163e8c0465187862a1cac36850d38bc2434a8c2c0890d9a1ecc7fd5183815228428c0c0712111416e82d8fc09d23172c0268e90a16312ec858517f9ec245f6016914c9d3301bc74c517b8bc2182a8bcc0f103261aba8bbc029089643f28bac04504ad45ce229860ca2e30d1411e51538bae454a8b7c28d0b860d2c042916d8e0e090a8a4c0492291421e2e29086a2d715f478f516980e61ae28b3c0490baa0d8c12c51658f0e13d28b1c5bb2249458685b808ca2bf42dc044515d8bbe) (ReplayFast.packedGroup 6 0x1b341998fa305fe06cc9418c1f15e9453e85f829b15b6453c9318ac30056497c36687b30536183292fd25f011206cc02a926ea4c70a6c8a7840703f607f411885d11f3a008c568802500922adc931925f166206cc937d2831575498e36486cd1ec21ecc858906720362ba457285dd0bc218745768ac50caa3f528a7c1fb03fa2b5493185df00b23e74568802d24cd42fe090811b15b13d9e53c8b8f1ece42fc08d8abea17f05343218b8f053615842ab854f0aba42fc931914f17961f1c63e514f804e0a6c02c915d0112453c5ea526395862b548aec05922b942fe0a68643171e0a6c0fd81fd1f3a42fc5688ae515aa00b4833805924c542fe0fe81fb1f3a0a6c9378c6118fa177c85f526f83fa07ec7ce829b0bb62e5c85fc02720361ecc36690bd811201645cd4f6794f20534321849d1e9a2e3c1e383bd064a42f448b8f6724d542f608a811b156540fe09f8f4c9f2f2a4c5538481152d2e0e03187ca9557140c7b54361851e458a027cb8f03f607f4027836114d62a3c7ce8a7d051e458c7c987ad03fa07ec7ce8a7d051e18321b0cb8f05360d84568860d0236009c14d87ad0f663e4c36691631f4602245e381c500b2015c6178c4d22ae2f821b0cb8f053607ec0fb81fd1f3a0d8456185bb005618343d687b31f261b34121925f068606cc0de81c115762adc538c04b1ffd0d861b081fd03f63e7414d90b7004e07ec0fc8fa3036606f4937436185363e5c8b1404f809e2e3a0c2c0590841013e0c2829b216e061414d90bd217e0a6c01685b9081a1d6c20a8fc109622e4c1b0811b1f4602240d9804f00ae07dc5fe903f1665013e1b0811b011201647d181bd036607ec0fe823314e20a8c5558b3f009e4a22555c1f703f22aaa1b0c1f7156e2ba41b081810366074c0458055157529c60fb81f902363e8c04481b3037a01645388aab9ee606041b08b8294e31e3459f4185a17a16e45358a8b0066061413a828f050629f454192870eb63f04538916715554a1e7bb8aaf0bba1d9a0c2c1850bb2176c2ee85e1154e2abc5418f771eea463415182ff14de29f408882e31f95061601985b903f607dc305907f0f5a29c47b08f93082a3f048cc84b1155629f41b08049030942f62dc81fb03ee0a6485e860b20fe1eb43d98f611f261b349438a6b14e200cc8cc84151f8229f42588aab00920d8c0c250bd853242f42f085df053207ec0fe8f611f261d6c30687b30d9a4a1c5358a93150629c48cc823314fa0124944c40700454a1e01681c51f46497a942c27d178144b63cd81b522594a0e0fd81f90a0a06a2940c5dd0c1549fe12782f4a0d71114835527b80b20a4493d48cd982e101c60784051816155c2a7855d0d1a1a1c61384dd1856144c25a84ed119949f6142927b838a022a81dc1fb03fa40ea93ccb030912308a93ac489160546168c28c0ea4e7191c0a65265981e120460951859826120c5814ff18e0e02125e9d265048105365c7814d17552cc602a81b5010921260558111017d0536424814d14f2153c2b08bd290f72e6c2198ba6829b2afc43d8849004a046c598927300b205343b18b19183e0bfc18d8bf1050217ac13191350e2610d47c98c59048201345e7476380b216d414d84412309053602c83ff02360b9c01280ab1fe21d8c62c804d00962f3c5a4822d051a090438287090e1a1aac36a86cd017a05340424763823610d43b14ff18b6a0a6c22085df1fe149ce012908902360b9c63a829b24e61c4c398833305fe307c586902d21922f92939c5b50ac207ec2ab854f0aba07f47b08f9304822f2c7ce8c4d089a104a932c70d0d9a3e8a930d26118da11446385261887610fc6434cbd8ec20222647c1fd03f20c6c0854b3190f619142b0854f08f121ee2a785611092155c2ae87a9078e0ef4647832110f609d4598828d05360a5c930847a8f7b32f43de5261801a003c1e1855d009a2f3c9398bc4966321ec13a83c7077a323c190854f0aae15842ae87a91092003400783c3166249842069265051e0a2c54f8a8b24e717cc2e48f770b621a3432c52618ac2153c23d4b31878e0ef46478325175a2cc4098864b1f222e7c2408b9a966307f40fc83c7077a323c081832490f70f1c1de8c8f064a0bfc42481fd03f22cc4939802524c249d45358041007e2b4443d8ac30b7a0ccc7db92779f261cc293ac2e706661cc43dc8f9320a20904932d265009a010453e5265951e00fc5e352618ac2153c5e98aa696630f1c1de8c8f06420c9417f8849004a499443d8b310b7e3edc384873306660f1c1de9261064949ce0868102a4db40345b451518bfe0dba598c0250ac2155c2a7855d10f62b0c5ea811b22a20ccc39887350f721b348288bc700962cc4938808500b249b2938c1fb03f206cc0da926f834e2d72647d265191e2e22936c36f179545462ec85ff0be62f245e780590b6a11048a85263a0ba0222647cc8f24ca498c13a8c79051a0a3c13785f3153d498e9319265175a21ec12087090e662b8c0fe81f902162be2931cc8f109249945d6887b004a2b0c53585bf051a3edc382810924c62b1402b901ea4c72b0c2df8025051a3edc7c987ad24c62b7c2f98f74a4c7176c304844121222b52647c54f0ac221245e9c04108f52b8e184811106652a8e2f9826e90934994424487b97a6498c5714849954621241da83c705f615840fd83bd0a9e))) (q (q (ReplayFast.packedGroup 6 0x1040114735845a013c56a873510fb40ec7c147358ac2153c0208474845b08b45cf848315f108b611683b5078e497c17a8b9f009e2e3c0a685610a9e1cd44fc925308ea07ec0fe8041004621f444182e3171121f61da83c3087210dc9038bcf193a134426982e319662d241b6834b10f927e61e383bd183d1cd620e8ac5158627e456f86410e6927e613b85eb00c607f40fc843921a61eac084902b04c52436863901a8e630b8c5e3422d8ac2153c2028474818308c401f8022809f0f1c1de81fd03f23dfc87280c118da08b4648804f0642042c2448b10809f3dfc0608a9721ca31b402c8731171e42fc56c804f153e0f1c0fd83b503fa08cc4868a9305ea385c17189f9055630dc64a8c9900461014628843514e9326602c903f009610d46284c95986e2d0c8aa89ff9fe245c24fcce1705c631b4486823303f6155c2ae81fd10be008c4fc8fa71eee14745b88c9909e627fa4fcce1705c631b402c83b5078630dc81f92610d1632541b3834713f140fe171808923221b242e28f9318a245c48b14a93971e3dfc02790e5153e17cc11683c7077a0a9c137903f0649243602c81fb03fa09d414682971c2e30dc7ce91491f4e3ddc6288b4316e2326421a912c8e6b432c56a473183f607f43fc8f9d1ac9030606090e5152608b42408aa6845b2e3c0a6804f1efe43943208a9e818305345c7804f1efe439454f856103f6155c2a7855d03fa42fc116843b088e498456a8c4d20923e7459f8bcb051a0b8c06087310c8231f2398c1fd03f22b8c199902b1619030601387310e6a1b4c7c986cd017e030411e800302a20212116cb8f1efe013c8728a9f045a243456a50cb89022b92486c14d0fef1204943422d971e013c7bf90e5153e05340139291045a1fdc626864125251fde9319291080a0ed41e3823905ea2e3c7bf90bf03f607f44868023027e1fda486c3b5078e08e417a8b8f051a009c7bf90bf21ca07dc0258419121a268c517813921962cfc0a9815b011a1c1c11e50cb851a009c02c8481232202242c686c91f2608f489a815b1666432c5a85291971e3dfc02790e5153e05342b085570a9e157494a8bcb09024a4294acf7f24bd4a4e2408c60a4c72e3c1718f7f029a013c8728a9f24c6120492f92918c822f52931c2e30ac207ec2a781fd24c62f22947c5610a9e11d254fc56103f6153c0fe8adf153e0b8c9484a9f95be2a7c6458c75217e15840fd854f03fa4a3c948d263179d4a3e02c843b004e07f40fc828d090202248c88caf0d9216343698849163244d4085831b17e143960278f91174d08b622390e504594a3661781c518a94a2e3438516a513171c1e1855d0c3a16c434686870cb14a1e3208ae4a4df02247e9901ea4a719040a6516380962d0a8aacb43037e30da286c0570a1a407a8a7cc91088e3182872cf5922753ec609a88fe9eff013c9398ba683c307ec0fb804906ba07840be4f6797f22f942448afe983f0c8460f4d65804e00b45684bc5896e1ad254dcb97086a2e6a53ac5c5232129be1468297178929ae7d880be91e723cc21f843518a923ce626844b18e11fe60158027158508b6146919883170124929404f829a29d43218a75009e2e3c0fd81fd151e3e740c58a6b14fa2a5c1718031051e458c21c870915261b548c0884914dd062e1da83c703fa07ec0278a8f1f3a0bd453a8b8f03f2115414d8453088242fc6438ad91aca385c636822d05c6458c8c090190e0a1c3409c8b110a0a1b343fc88f30156014c5b8818b08b529d602781fb03fa29d454d8f9d151f2a3c226845318a12a3e54b8445151d2a6e53a804f171e07f40fc8a9b14d62a9c53e8a9705c60a3c8b1811f0e121ccc571833314de0bfc09f8100953707ec0fe8455053611342298441217e31446438ad91aca324470b8c6d080a0b8c8b187090e1a1ccc3668333060e2fa4119915500462dc40258a8396622d0a53ac04f171e053453a8a83089a110454d846915a12a6e54d8bad15560a6c2348bc716120b8c8b1927715c52a6e14d85610aae153c2ae8bcb18fa16ec8b185db21c92a0e53a8b8f14d62a9c53e85db0b760a3c872916294eb013c0fd81fd1f3a3d9c547843308922a4c54d8407035e109c7c18aaf14ea17fc1bf8a829ecf07f40fd8f9d08aa11342208c5518c2313420381af0d4e31a2555c3c7077a07f40fc810b1efe0dba3e3c05300aa2c547c78af4809f2e3c53c829b009e05340fe81f91ece42fc8a780271556497c3e385df00b2457470b848109062f5457e913502160c6c5de47c7853615842ab854f0aba2f2c8c587c700ae014c63e8be521962c3292fc56103f6153c0fe9262955729e40a68b8f009e3d9c8a7856103f6153c0fe8aab24be2f34931cf9d08e9497e14d918b0f8e015c0298ca317da323c58a4aab829a2e3c0278a791ece453c85f925f17123d9c0a68b8f14f2013c8a79263217e497c203829b03f607f41188f9d004601245558c6116763e8401387ad0f663d843668fa3166206cc941926e9557101c013829b15561eb43d98f610d9a4a1c8598fa3166206cc9418b709557419c80d85d90bba2aac6615263a17e0a6c85b9262a50f07ec0fe82311f3a008c0248b4321662cea937c1fb03fa2d745b88f9d21662da2931c0271f4641cc04481b300ae01549418b5f191e2bd292fc02705360b8c8b1918b0e121c3402980550e66) (ReplayFast.packedGroup 6 0x178401380890d9a1ecc1bf8609164a16dc32a8b22952f01dc0608a6f0d8e04248168b8a94df41cc55f479d809e01c403b8075002a03045d58bd91606306c5648b63182617840138453227241cc61186c90d9a18742fb8f610f6642cc1bf8c0b18561e7485a8c2691e3013c038814d00f6030454b8c1b154e04e453788f0954f2b240278071160601dc5ec805100f603045d58aa7226e29bc6114aa7889a11a46054a97809e0ef403883c700ee0c7c0a6807b018229bc9358fb094df013c03880c11756190c43dc139163921865f48305162103065d5827510c203045c4887b0e6a013c03b827510c2030443d8735009e2e240378a6f05362c6463a8a8b8912120c6578643191529be43080c1171209d443d8735009e01bc6078b030912120c61188cd8c86304a43dc87b18360a545e0487b85360a345e740c1818229e2430c641018229e4430887b18460a5c621487b818209d4466873514f22184027887b00ee2a2c037848914dd2a2e6078297186529be58282971605218634388cd04ea1cd402780c114f229bc61582970502312460088610be62a2a53ec3a1035529be53780c114f217cc2f686a721c929be46682750e6a013c00391070b8e096400b82310786157453e835f14dd2a2e1e383bd00de0c941364a7d84ea171c4668735009e001c12c8017018229e411883c7077a0f0c2ae887b00de09b4192861d0b62199c32c487b94fa21ec5ec4a7d85020a146034a6f8cb2484a39ac0450e69233606088cd150e29f4060828b15161a1c55786410d4e2a9a466c0c1152e155c2ae88cd178229bc7d38b5d0d221a1c28b8bcd17ae13c45e685570a9e191c70b858108a2299a466c27505220a3460388cd165a0f1c1de907723fa3dda596c8cd18461a9c61548cd8be608cc944869111992a5e63c8bd9178209ec5434883a07e2a5a085c10b026d023e04790528e6b174417982568a3b3c3c7f884891921030628e8b8b00d2030413a8b8f009e2f2c39a451d81822e4c13f8b8e818309d42ab855d0a3a06cc0ee81e303ae49dc06082331eee220c28b90f71ed221a45ac8b9b17462cb45cb8bb700c22f12060c51d03ae078c2ab855d179203049459082818349dc5e48407018231725e4d27717924a167a69273825a013a5e4c51d1792075c343864124e549de28e81d700ca01a40358bc910c21a1c939d2731ece49dc641c37f190549de5d6848906fe2c92939caf524e62db228ec51d250a0194034806b00ce2d7c5b18af516da0a0c93b52858a3a07ec0fc81a716b12f2e1798bcaa4ef2de4430927389122dfa28ec51d24d3001c01d804ea4cf05fc1b651dd80ca49a228ed1dd24ce09d405281890aae1574032806900d6317443086870a3a183c934827717d23fc457f526998263fc45814c5d98ba306c9428bd8a3bb499c13a85d104ae0bcc13a83c7076a47740535267a4ce04cc02780690c8e2f22933c275014d1b8e2e1834b0dc5498e3488368a4bf009c83980ab24a703c43635163826600ec0514fcf83f607f4119807700451b5e7e78fb68b2709ec04440c183f607f4060419386ba1382078c22f0dae042413180f10b26064c355515b84f6114c2f0915aa2ab120c5cd512f8b6a0a24304512d951e499c62850e79826324480f8be8a1cb308c1408bf8a19704fc08350c7889a115462a50bf940a03bc4e3503f9fe23c3a815c077225d3fc62428f7f890631f2787c5610aae153c2ae8b111f3212045864cb395fe2fe42428be8992b14940c78b7497932e3c5d3828317152e265c48bd905362fc25c4c2810512306a58ec14d120e155c2a7858691e307e44788561078e155c1de854f0aba0c9447f80ef16062c447cc926b090201dc5864aab86c249dc199487b852e2f72430c015002e17b49444711860e1c4480f4005800a0572116c1bd09de1daa0a6c04f171e2afc088811b15f2019453c404f829a18cc0a6804f045a11a443081fb077a07f443d82310ba200fc159825b0046101c78c8f95115d21ee0a6822d08d22e5c5c7804f045a0534234886104ea2afc0198b8905c6466438486d5109221ea4fec0390b8a32548cc487b963a2be2434c87b10d210cc2248c7090f7313462c843d18a921a67bf8c7490c33c3c659822d009e2e3c1e383b510f608c411982f518ba2174398886905c62c741198ac5077a495c559830510c121a62d382311f062f24434487ba0560ed41e3804f1fe200fc17a8f0f19662e3c81f8abf172e0b8c1b087090e6627f443d908915562eb45718af8a07f00fc5c4502b809e3fc401f8f0f171e0a3c5c44ff19e1e2e3c0fe81fb00463fc4141902a979310cc5e4502ba0761ae45c54ff1880e32cc4358f9590f62e5a7bfc43119393c3e5d38cb3a4e608b264cc4331e1d32567ac8412983f439c1b04a7588721114626422d809e08b41198a7497eb4a4c6264bcb807e2fd2568cadf05c62f3a398c73115a12bf65cf8b9b158712045d64a9382a62cb239acb8905162e4a116c73513f21cd41169181173521e62b085570a9e157456a82e317951cd6116925f173e013c5c7814d0e6a21e49358641152600c41718a9f06c21c2438686d51f2a2b0c859926895872124586804110f92a7e58c830517e12a4e5de830515f921e65c78735077a0f1c18f822d076a497c17a8a930b4e21e41718f8317912a4e0278a75a51e220e0fd81fd080a)) (q (ReplayFast.packedGroup 6 0x2b245e38b3b161216ec02980890d921b347c987b3048618241a585dd0bb631946348abb18c12b260038ab301823ecc0fc87690d9e0224046805300aa06cc8068af4957f055c1214abb8c3a19542e68fd4956707e40868121022e3f7c5814a9791e2001c54b810d0242045c7be4a9781e223c402180070f3a1af40608a970112023402b805503662ccc5af928303822fb254bc0f111e201140218047001a1e7435e80c10d9a1ecc54b8ab300ae456a559c6cd0f661b247b0840701822eac5f08a8f166618742fb90b120362ff42ee85cd180219542d84a97978e2ef4537c5b922f523c63ce86bd080e03c40608bab03f607f47e78471152e29bc55d80890d921b1c7b0810915663ecc5e38be104621e84011807111e12aee0fd81fd00a2015c0118231177929be078879d152e1af42038fcf01822aec5374a97975607dc0fe810d0242038c54b8f5915652aee5d5847101821b243668f610f663ecc8698be094df022443dc05717151e7635e840701e201ec5d58025005a00ac0148fcf08e22f1c59d85d10e6a0bcc12d835d05791af60788bab0f3a21ec35e890d805a11c45cb46bd81822eac0fb81fd121a2aec537810d08da038c55f82d505e61da435e8e1694df2aec0608bab14de01640448ac58d923d8455fd14d155d2aee060812115761b2485e4abb9ec22aec7d98b96957711c45d5490d97560304003804700860114069890d1ec245346268aaf178e04848ae490d921a07ec0fc86c90eda0224045811503662e6c2ef842109d23d340d48af1036a2bd2486c1fd03f2016402b805317ca2c3418d810090f703045d58c0f00b2243443d80890d923d84559c46d08e2304c7d98c0a952f03045d582d505e61e645e0490d975621ec08680c1175607dc0fe890d08da038c2388c1305aa0bcc6058fb317821da435ec6bd0f3124360238c0b0bbe03045d5846d121a304a3cec0f117561e7454b8c2308da499254bcbab02422a5c2368c90952f2eac55780c1005a419c545c7ad1ec24532537cbab08da31b23cec0f1018207ec0fc879d152e29bc63e8a8b20ce1ecc3668089011a014402a81b3034e2db2545ca8b175529be0608bab00b2022436486cd1ec21ecc559914d14dd2ace0608bab0902419c557c46d08e2314254bc233175607ec0fe8025005a29bc545848911e201bc011840508da12046284a8b88e23132537c47118c123c62388b088ff304bc7a6479d81e20f1c1de83210f3a303c61184890ff22c0a43dc02d08e2302a3fcc1f924ca04bc083479d8f3a03c45d6805717561f2c2dc846d08e22fd4628479d81e22eac5f28bf908da12045f440f181822eac027814d00a203c443d806f0ff21e744788ac517ca2fe4013848101122fa436687b308d22a3a478c0c1009e21ec03787f9175603c43ce88f100da29bc0138ac915aa2aec54b8ae517060dcc2db8acd0d062ba2537c5e1009e01440a680c11756022436386cd02121ecc8378a6f060e4994234901b181529be02780510182053404486c9078e0ef4037832100f62eac0fc8107027e11a48bf8c6091e3013c028814d18362b7c5f88caf004e49ba3cec8f10f3a31d2478c44111e11fe65d5804f10f601b403780f100a205340608643155e2acc5378a8b05fe1fe4060814d009e0144078887b00de01b45378abf15be2b1454b85df20de19540848ae90f5642d255fc04f00a20534060802701121b1c084804f10f601bc0288ba720de2e2a559c04f002a005c92c8baa955f17d45578be519062db2557c0c1152e009c5578bf116f20dfc65b4aaf8882457a54bcabb158a0dfc5764a8b90f62eac321807b03f2432a537cc7515aa31b4013845322bd21ee078887b18ea2c340608ad5175623c483986cd0f66030430649f79e5a240c132891691e3114c636844d08d2313243dc87b175623c40138ab30912120c572864315b123c6027844100a20534060915e8f3f17ac3cf487b96322a2c5d547f988821e763ce843b19151e76220843508d23162398d279181d07863218baa81e3013c03d80c100ee01c407882bb10f601ec027807701e20aec1de8071078e0c7c02880c11756190c23481e117e22ef45ec8ac50e622f820f0c04f00a207846118caf17aa2b946308731889a462a0f0c7f91fae013c028814d03c21c5c36680890f3a0c3c4fb88f10e62113456848f19836113460541e18bca407c131830f160503c6027807100ee01d4028814d00f603045d588f1057a03c4321846903c2308c6058bd91606306c564844d226d078606081e114de2c7c58c8aff21522c22537ca6f0d8e1b3408487b3151e1e848a18cae951f2fc45fc906717c107860608bab08d235943ce8a8f089a431c5f08b6903c21e8459d87170d9a2cc2547c79d1aca2b7c5bc8bf1153e3164055844b155d1e7658c844d161103c603d804f00ee23c415e83bd00e20f1c18f807500a2001c0a681390f3a2a5c0788b1908a62c42078c07b01822eac55f8453151e11545b88ad917d2481c643802701560c1426980f116861b1c5984abf95be2de45f88a9f1916009c0558451155f03c464e86c703c22cc45a44a9780e201d403b805101822a5c56f8b7916322fc454f925e952f01dc0388a9724d6245a553cb1116e22b645f48a6f004e02ac1829252952f00545d5861d0ba2005c2fb85b100e201d403b805101822a5c57f8af51566) (ReplayFast.packedGroup 6 0x2dc42e78fc308e208bc81684d315b21c4c84d8b428fef42fc0498f2d122d17a6032918483c31f1c0f08bab078e0ef4234846d0bd2013c0348065063e1fec3fb8b8e8ff7019457c47f780d23e545c5910f060a024c48b47c783c22e9a3d0c1f703fa0bcc071479d80722332398d0b1069643fa36cc861182515860788a788a9f05341e383b5121223fc15982f48a3b00e42e28fb68a2f303c611806524e907863088bab0c82191c07881e1009e147428b833500763e5a28ec9f90e6227e41e383bd0642013c0fd83b503fa3e5c935803b07ee222c44780228a2f3e5c02783c7077a04b4156832504dd07865d586410c8e03c4060800703c20cd428b806900de220a28bc51723ba2a1a28bc3c7077a0c847cb806524d60ed41de809307ee280a19ac1f703fa18cc07141e19756158432380f10a9e29e423a8015002e0f0c2ae90170f424962078cbab0786157407881e10a3a0cd436c8517046617cc323879d080a481c92c84d10f431a1432c4517975603c43208bab0a3a0cd428b86d991e611a493045179756147419a8517078e0ef41908b8f01e201ec0608abf0f3a11c4824804f029a014436c813900da1f1c38b86cd0f42009c0148ab68f8f407c873843b17c91e863d0843b167e2cc45b647a195062dc236cc1f9020e40fc787848918d917a6236814c8a2f31f421a843b18c211a464843358a3a2e3c0f080f100f62eac1e38557077a157420385f11f9e1f1c027814d00a201d4038831f0c821e8409c842519660cd428b85e91922114465145e98d0e17a42428b7106e630da2f4caf506e62c1219ad26b19661fec3fe80c10a0617a438987150db20cd42b085570a9e15745728f9916fe009c55743358182179419a47a1880e07847e787c7009e2eac07880750a3a11a43d08be116be112c5f686850d2230041bb8bdc8f4303040788b8f0a3a101c0f08fcf0f8e0534027807500e22eac1de83c7063e190423487a10be249ac2ab855d0fee21ec3438517084921ee43d844b18c24a34286487b96ea0dcc61d47f7829a01ec1da83bd0d220fcc09a89148f8f03c489f8bab01e2190428e8bab08e22afc8a78b9f088e1214584451d975603c4323851d17361f1c0f080c11756101c7e78471121a1fdc7a6810d10f62e5c2038fcf03fa07ec011823111e200b404486c91ec244d42c684128fef101c0f08fcf0fee015c0298afe8fef101c0f08fcf171e07f40fd890d004608c43e380f1175611c406086410fed24363e380f1175611c420381e11f9e2e3c060805100ea01c454b864124d61fdc39a82b1121a00b404486c90d8e3d84084841321ce16341318aff090a2fe2486cb6917c20dcc61747f7952e1fdc4868c5121ce00b465547f797aa1fdc630490d91e2407c38b86cd011212140168b0891e32ef45f087f7805632f489d47c7818207845c7851d009e05343e38051002e31b47e7807500e22a9a3e3c04f002e05345c781e1175603c403d83c7077a1f1c7e78071063e04e448b864124d51f1e0278051029a14745c780f101822eac56a802701121b1c084864100a231f480f8be500de40fa28ec0f11756147401387a10f8e1fdc56c47c79756243428e47a188d211b46b2451d975627dc23687c713ee10745c781e101e203043d0851d175623c411981fb03fa07e40378fdf004604342028ac300b2030404486c91ec2314489d8e1691e30a9c39a47a180b20f1c1de81f906421e84083810d01121b1c08488f08f431074787903f0f422fa254bc121152d2aee00b8fd8955f02ac8bc49f780b203040a680890d8e04240278b8f01e201ec5d58641157e2abc20e814d009e07e409c8abb13ee3c3a55fcbab0c8e03c255dc41d1ece49ac8c94aaf80de23c65d6901f171523362098f591f6d1fe62ee81bf20221c320f0cbab01e207843e3864715f91f1e078864117551e8602b825d022a02243638109203e3dfc873479d8f3a10d42238c6c8f3b313421d8c508bd3407c13185e919851af60e08f8c86f317141bc45dd8b8a448a0f0c0071f2203c65d580f103c22e9c229844d155d07865d380f1175617740f0802d155d078607885dd03c22abc5d541e18bba1af407880c117561f1c0f0805100e211b460987a117d107863e385dd17561e743218be900ae1fe406085e103c244d43d0cb11022a32ac3d047f9919a2eaa3cec7c70b7210342ee80f101821e74609846d17551e763fc926b0f3a014c4788a8f822a0222478c6c70d9a04243d9906f151d1e7657f879d00ae1f2a3fcc07b01ca3d343ce810d025e176c5f4805722591f1e2ee86bd080e03c403b8fcf008623c40868b8f022a1f1c7a68af08f8f2acc08684071f9e01142ff80770b72030408a879d0ff2176c3d687b320c23e4c36684b7157e022c7a687c6956701dc8444a97822a2c42478c0f10d7a101c7e78045008616e42ee80c117562b244788b4320ce190c5a848f181821af407885dd17562b142038fcf008601142dc8ac90bfe01dc044808d00a607043e38c8f0ff3419c3cec5610aae153c2ae8f990ff232422eec6bd01e203043ce88f1000e011c0218045152e2acc2ee8c8f157616e43068ac9800e07e43d687b31ec23e4c36684150112023402a81b3157e40345944abf957e49c255dc1f9178e2cec2dd8c610bb618243d986cd011a2cc40d9926c8bbb001c0238ab3008a010c20380c11756)))) (q (q (q (ReplayFast.packedGroup 6 0x3cca576c63115d9310e24a90cc9877148c79a4c378e4a1d0418986a7070530ce0c68384985f062411346ad9e7a0f041b246738ce619d435690989857001c1354c27810233ea611c07d00fe287260dc0ed092e04a260bc0a719f10e1e0c88677070d06960d28224982700f41b24c0f80fa02044c24c0b867a05141b2436d87820db2603c0b9040130063128afc97fb19b40ba836a97f319ac126836a97eb18cc17c4bf18946065c1fd4bed9f9a2c525f4c6170c9d15761dc855c97cb15242ac847a97c3185c3244bdd846e2dfa5ecc63305ed2f5e2a3920a97ab06748474bd380ca028a5e7c0e10419049e09386fe8a872f2c20f854309f91f3624b87cc979b06648fd4bcb892e107c2464bc98c6619225e3c617048a0ae25e2c533094a401257cc0eb15f107ee0fd833d1e652f063358698973703fc5cd4bbd82ee49222aec3c10ab92ca678f80af16512eb60b2817700452eae92a8226974f1be427c4ba38172155a1e3c3c107660f1c1684b9f9312065c4a84b9b81fa008a5cbc16100452e4e1138f3903592e2e19f8658811f023c47a4b89910a22242d84b7f867a008a5bcc3e31e663cfc19f85b096db1bec5b689ba96eb097c6c84b71a44a13e25b6c6df1605233613280ff064508a62bb83e5119a1d747868229157e2da60b2802296c70c845ae832485a33cfc16883cc96bf03ac36c4b5d80de1ae25acca41142e0cbc6bf8a17148248b45a8c25f065e38825a4c39f142d2d0e7d68feb1e792cfe08e8d58967702bc79e4b33867e0f32598c0e904392cb616581049653089c78f806d02092c9667c8e21164701a41354b1f86aa0f32434c57510d12c76166862296330f9c07082fa962b03ac10e4b1187ca2332586c1971e152c260ba84e2960b093415f4b038ad6491a57fc5990cf92bf6574864895eb17d433e4af187ca3c32576c3e304a20b2417b4ae98c7618f42d84ae5851a464256fc03522dd0f0e21983c28d7b112c35e450d8502143256ec5e1225d2b6e02b927c95b310fc93d4ad580622f4a568c28f23152b3614190fa9593177c8944ac5854e44c2561c4451f8d2afe0048ffc8ff715d43fd4ab78b6e4a02060c5c301812abe2529236954f03e49214a9f80522cc254bc3d323a92a1e0138fa295070f8c8f8447d88aa11f253ac03522e1281e018913a93f300dc87e41f580ba429a056c1f50159155e1ed855693ef01ac8b1492b807244ea486c063232524262ea925c91ff112c81848f5806e42c2479c1d31ee523c61f391aa919b15d48e7479b850640b20d7c407035d0186030879a91230fac7a0475d83ee1d72114c1f90451220e1f0821088df1744237487d809a43b2368c2b30da121ee0268ff690f30fac92648699e1a084c0578f7090c3159c0a983db04091ff62b784990b011fee0bd87f78cda1382064c2c907ce0bd417b80db0192008c13282b9056e190403283228fab1e842d8869f067e3cca2aec33d0ab91f1e06a92288f43099c31e8f488f3b035c7e2473195ba2b6c2b143fb87f63c2a36cc21d233604a2002c0ab005e00122f4c18f1e15158633692028abb0c8419280af23c5155e2b582068a9f19c41c445178aee084a237c04505e6096a231c46308de158a1e1c02d0b721f542ef85b91ff600b43d687ab1ec23ef420a852303090ef601585bb0fa90cd602b906e84873d847c9908683fb01a41569054829b019c0a281d1035903c60348f7681830d2c1214095a0fa098a028c06d0361013e0788a79012a013c0329272809f01445d5814d009e01ac0fe8bab00a20534027806b018231c458a8c5508d2120c64340c19756014404a814d009e01a4049806700d6030423483348183155c2ae80510a2a0ef41e3831f01820f0c63686d916e213bc50343c3975610dc2278b0d18ea19042428c7c809f49a4027903b08da11c47c183c318e231b42218c4c87870f0c62a843718a10f0e218842f190d0cd65cb81fd974610c45cd414d812a49a402880c1175607ec0fe814d009e11b457c8b9f066a008c2039154866b2e3c57c83bd0466495c4488305171505361e38557077a15740fc806b00d2019c0498091063e145450290ab0ac22d8a04ac05101822eac1e38557077a157419a804f029a01ac034806500ce0c7c28a83c30a2e025460d8c0f16c6305c2a784ef125502560608051066a013c0a683bd00d20f1c032831f0a2e0f0c03585570aba019c28a8bab03f22a7c2a7856112060254879456196be0c1457a454f90d211a436c8439089e31c228bc06b0aae1574033851503f2245c47f891911ea025464a88dc87870cd4027806b0aae157402880670a2a0ef403483c700ca0c7c0a680c11756190428b926b07860acc47f451780d6145a1e1c04f00d601941de8069078e0c7c0a6926b0a9e245c48c841f10f10cd65d5926906690ed62e280390e6101462b0805100d649a443e41e18142028c0f182b880a303c453c81e100a22e6c5cf8483250a2be2028c1e124d21f1c0608bab078e0ed41de83c303f201a4032831f0bd201445f28c6d161a40b418281190e2a1fdc3998a750666173c80b8fc308e20b5443c84d304ae096c157836880a3019457c80c10f8e07842f483bd00d20f1c032831f00ce01449348bab03ee07f40fc87fb217e1fdc049814d023211c407187a118a20b5470b85b90f391fee1ff80c1175610cc21c8c5117d2) (ReplayFast.packedGroup 6 0xf94106855d06d12db6516897f16da086a7ccc0c91f1a3d347b98f979c623e564bf8391142d3e361cb8f7f87ba3f6a7bec3911b9d3dce86f80c91ee63d0c1cb80c907d23dce51689e9180226ea7b4caad0d462a92091c12b090a048a7b3c2cf019642027acc52514c13d367998a2c9e7306440c689f49e6b466c10c4f338662285a5dec33d046e230c5de8b9a9e6308d411983209e5b48041c04f1786ca359412b4e8984ce0c8a60bc6770d5130065f68b0296670e74039831e8cd7185c32d866b0cce300435247cd8d3e2cca1cec32504e20c7a1cbc0c91d120e743e68397073e305a787c5731f35308e6828cf704fa33d260bc10d182e303e6078c2312b90b4e05982d2950725fc03e8a16873b1f341ce8a829d130e6c3e6439796b20e5c64a4bbd8aee0f945de4d9186ee07225b4c6fd15e31ba40e5475d96220f940fb857721be1d7455f8b6915e136060fb85771e6d349e33685751a4d35f66b2917506c935961b285d506d134a62f0860698370f940bb836b008a08323e6cd29019202a464a8a2d0f9a0b0c18a872d0d86316460d8a5a9a5302a45204c95992a29023e6d0df0f990fee29183fa9a4f05ec6364d0d8e020eb2668c63517c1330e37e86e9038d32f63f386a8995f0ae415f80691ee932561968a2c8f9b32543e689ba992b0f7463287cd135e03244d482c3065a264c59886ff0e560c52645c07f0245320e03681a698db14c478e4c698afa08aa62ec39100fa071a3e6c0c901521f3262ccc6912fd1f365208a2d0ad60cb452d80ed0f99314619682c3062b03b418a4c278de21ba40e44c1387d63c5a358c6b101152fc630b865097930a4c75346db81761b6a5e3c55b0a9a137a5d8cc7919f6388c1448e4696b32d64196832f14012d66504833114452d2636e812a95f346a40e7462b8ad218aa541ca4101da2d6218dc31b1d1247e4693431b86360a2414a8e768ddf1eec3d7462b82a608121aaca17065e2902178c3e306aa0bc218dcd0d04fa345a127c153247903c6008826a81930c6c31583e907da27a4064897f04361bec36f83e31986155c05c86330ddd03261d0831b0c560fa41f689e9117e230c1dd83b907c603c41228a8306ca0bd432d80b9176225fc10d86fb0dbe155c4dd8165019103c618d862b07d20fb44f483b9021a285c078897f00fa06341c88dcf182633ea078c62b06360fa41f689e901e22fb45a440f1863618ac1f4824f07da3c4c4dd89e90c66445405c85570dda1be47858189032e298429b878d03d603c4659424f863618ac1f48a1707da27a41dc83e3021a2f1c072821d0df61b7c5a48365049e2f4c57c4bc781d635fc6be827f1b012d4665786fc8c5747343158b51073e290450b91ff245a2c8c65e807d18d92d461f1831b16a209141dd8bd8976309141f1817502da2d2452f89bb0dee159c1ed87db0d4a189417b4b518c56473464a4b49829605b44dd8b3b87b63cc257cc36903de1a2c52d8c79184d18ae8e68a410c562d445a4462ba39a2f1c6458a4087e312ac33c866717150c6e6288bb1117e230c1f88bc913d20c6c628862b17620fc4164810d064a01bc1d0839f12fe285c5b18b3b00fa17cc62e462b98a22f244f48bb1117e230c1f8862b06370c6c57c8c588c572ec41f88c51117e230c3158bc913d20b241928b6300de17f42f98c830d36147c29b853b14c2297c33b8bf087f7128c1fd4cc39e2626ea641ca17021a25fc59d8c82979307e46288bb1117e230c1f882c90c5631645b185f317912ec662883f11e9222fc4618aed18b22ba402786670d462ec265ec3a112fd32de0408a5a98bb29e467c8a7b1a0a3ccc147835519e92cee1f18b3b18b918ae16483e3048a0bdc312804f0c5532ce29b8518995710cc69f4c518736314262ed27f013d31467a283f187e20e6c628839f195531461f88c51073e3172657c6e9039932ae52089e901d22d62628cc5114822d446288a17073e0fc2651c6f904353276197825f1a2d0bc617883cc991f34ac3518d2898a30e6c1f84c0b844e01b478f4b43813e2cec01e820c967700ec04f4b2d8d5a2a3414c8aa08d5b2a24604829d18390fc664e8245191e0f8c1f88a4121221ab415f85f31eea01bc039822313d203a46668d7f1b0a046c0908d531b0e11ac6c1843514b51ab61f183f1193a09146478a41117e230c086806918a225fc35689e9168603a40c68d711816069a356c6ad04463fb45968f3c8d5b1ab412283e318161dfc2be8b3b1e3d1ab612283e3007a00ec3564b3ba4aa3f7459d4c51991e01a43f48c9d055a42441f183f11482043452d8c5113d22d0c0748d851b1e362c6c08377087a35c40ec8d8898a331443f48a41249a298433b86391ce5327664783e307e232565208a17065e38c412e826d164a17cc14e8e38991f0f8c1f88a41178e323a648c03b0141323e1f183f119172d4450b4c8780fa097c67b4c8380fa0e4467d4c7da01a019c04f46db8aae1b6c0914c7998f20a1c1428d0498f338a414e8cf698eb0f6c8da8f3098e3019483d4c1387c6019c609809e98db18e40768cd09827093c6094c6980fe296a3bfc06703591b9e3bf86e698cb0fac1f84c6180d21ae262ccaed0c7618f462c8ae898bb09ac91680730445316634f8b788fab48041c4462b95da18ac3ea4c55857e0ae43f4c0690fd1314603490c8989b1d043724c4987da)) (q (ReplayFast.packedGroup 6 0xa0c5614abf83ee2afa632c3e118c92f360b18bcc818300d406044af868212ba0cac0630329434603690d0a2370f9c8fa51118136496a689d18d05752f766898bdc9a7734ec2228d4e9a3b14dc7b54bfd87422ff20b0c1611a39434e691827b1d45354e2ff85b08227434c0898ccd0236354a87dd0930a2506be0d790fb199a04846c3510f8b323daa68dc277051a346a87ec23121f92c7e18d8b1f183a2a24596c28917b51ab659686ac82d312a40b44e3999f238e41448e20a1ff11347724b2d965a0a5c14d8c3ea1fb08d417b4e7da2a611da68ec4ad21f92dfe2e4841a967f2dfc59f4bdd9d0e3a9413d8d24975b0f945ee836906ce08c45d64d139cfa347413b8d129cfb0a341408e7c867b15dc23940d381a6008a0b4c33d02d11abe2e886aea1fb0cf488850fb835e045408c8d00972f010c5cb4ef39de63bfc2208d46a1e700f45cb80a4822704540888cc6821f43cc0898d5f021e3402089c113022e331a87ac06b007e028a879cd871aa6047466641af9afe06bc71a4e2b807e2f4a58fc359163d2dfe5bf8d5f023634025bfc11f0242331a59fce35167e33e2510c2791c21280e1968a3e93f70f940fb83cd9e7e2dfc1e6491580d604f2485c309060a38aa480c915121624044fd49159442280c1988914a1db0c241828eb48a2f035c28b50cf804e046c3b1490186560cb448040118022433a485c32f0656242a478c57511e1439e6b08fcd16191576332855ca1cb027409e431386560c4a86ec2fb009247ca189c2c306253ce643e921f200211da796c33b02a22d0c796827b21312d0e19d83d302a2086c5a1834c9e5b0634796821a99070cec83047218e420d322e3c5c70b9a1a52557c575155d1fe601687f88e0f022c3838fb68203174412d4051820201425fcc10119052e7e79c8b9e95072a0c50b416b873e2fe206dc0db02d60832869cd5919f2043c6bf50cb8012001c08150c9807e027a080c019002604027f2c677182e3f948f550bd87a642f2863c3a703d942fe11d8a16a17b15a48df50b384d62c8c03981e4a16307c40f98992a11b15dc0b5908ca15719b48f350a9834201940f64bab8afa2eaa5e7c3e7179d3ec60c68fb0938705444e150a78afa4072335d1ad243e400443d91a70cd5426e0098182a1330634661ccc31e15423e11d8e10a11b03741075087a3a2414a840c6710d2541ee33c907aa0fb196c349507b8cf6496283bc301070141ce298866e8caf17ec32b4ff18b323fc2837c6fd0e8a30ca830c2c307a21aca82ac3e121892c663198b1898670cec1c78c32a0a70f54352503f8df61ce41a8503b871e0d42818c3a7205b185c15e50298032004c0824385871e0e127d9c3d303e23eca7a8cf51152d404654b833b0de940161e9815118022a5a7f3c3d31ac23d447c6434f86760d3a257c4af0cb13c6e60b867703223f9a1c4cf1b07113d4e34d8f530d393ff61c7834c816702cc17d49c382ae270a123c24701360afa377c6ef0c4d3fde118823305713fc62cd863e9fdb091c06f82f89fd70f7c7f04fdf87d63f661ef83f68d6f0ffc35b4751a4561d426aac15b1aa90c9e15c832705793f5e07590289f9f0b0412e831e9f8f17c42d84fb38e761d4235bc0630d6e24327d8c7410df20e0410c825d01ca0c7a578caf10de10c66021908c85a70c641694fad8c6a46e2193c03f064d3e8e32d86949f370bdc022c0451f33172c12c44a78cca129a7cbc15118e93e360ad92309ee717cc5ae4f178cd21a726b0c3d30ad2056c1024d5b807a05f265bc5ef0cf9316602690f498031bc439d834c977b004c0be4b6d832e0e149008f0a96871cec37e4a83871a292a466cf5106a11d760058013013d157633485b0872f011488d422980923eaa0d7c11719f1048e00e800f01c5032608683970aba03241f28bbd035e0e7c3ae8b11119a07e446188bf12fe2a0c52f82290afa298433b85231a121a2468140c9819223340d7839f1e9a2ef45a183970aba0fb454189bb16da300405d8b0301ca1f743798f1f0dba15f40918c1714c12ef61d081ae96873164466c39b035d1d761f68b428cd715cc23d855909c906be2ae8397119a2ef40d7875d01fe185c335475d9f1a230c45f875c8cd70f941f68f1f0446151c2be8f0d029a059415e8265035906be0648f8d177a28b445f88c3072e3e3430b83d9137602ec581856b0dda1bdc3ee87db0cd61a5434e86710d5218d4327864908d211b452d81af1ab635742198d60977b23347c680c91e9a3e5a5b6ca830db626ea466cf8d16da233486f89ba919b0e5c7c680c9145a15741f6924d14c219dc05d8b030dda1f7435486350c2e2334324864f08da296c7c2841f1ab92db67c683970aba0fb40648cb71e5e151c78f8bbd07ca2db265bca1701923d341cb855d07da49345308677145a26ec60080bb16061f7437986a90dba32dc0914b43968603fc033822298bb3c5c01f8364983719b48f24c018dda30025b6c16d1afa48a22aec55d18362db47b9839f13d225fc50b818d04361bf43748c5d0296437262cc0c914592db660d8b6d13d1306e1cd855c96db2db44dd4c01960626ea5b6c0c9180228b22aecf8d13d203247b98f8d1f322db451683d912fe22fc461818d0c2e2c441cb821b14be1bec37e87010ace1f4c37487e70cd61a5434e86710a3e1aa431a855d029631640e4455d9836) (ReplayFast.packedGroup 6 0x178481682b104ea407c8f88ab519260484300835f06ba33045a985b700522c86304905d20a1180602b901f0f362c842eb84050d42157c1e585550a9a08c43008cc50cae31fc85b9063011a2b9c2378cbb15ba1eac7de87c503222e040368b3e8c03015c80f879b16423f24338837f0c022e040388b3f15ce42dc8314b3f80ae11bc0578cbb1f3a2b740a287b316a61b340148088956b477413a860d23ba09d481680570f3647c47e485f5232a0cd417f90b723e60dfc83187ab1f7a1f14274839f205a0ac48fc8b3f23ea2ad28fcd1f515792cfe158842b04ea15541df806d209e40cc8fc810d16522cfa8fcc089236a47d62378650a3e7015c8318b2719362bbc0908089011a00a40d98b5706ba11bc7388add0f563ef43e284e903222e1c0368f9ea32b3f242fa85f70f362c3c6428c6f06fe04845b790b700da015c831808915ae00a40579195168147c613a8057203e479c3d986cd20c647c481683c9076e190c23582fb073e21ea8f8c46b15cd479e13a860d23b9479635083c9077e17dc8c0831f0c7d478e23482faa3bb40b41588ba8a3ab0b547e48057183a17dc65891d515c211ac64681210e2147567e485f719620b5402b8c1d02361c427e3c6a10d3e101c7e351d384ea181a8dcc6a10abe0f2c2aa854d18d6313c2038656a36b009c0148ab8a19b009c08e8088a05b10ac8164c4b97d62f8c2348bf6959b31cc62b8ca50bee3f22281c5030cf928e6220844d189d10b661e843d186910ae21582af054a2e545ad8373171910ae51c8427219a10ac51c842d18960abc1528acd08922e62866c3c914723f242fb803f0bae146c157842d05660edc866846908d60bec8da50cda19a46d63ca825a94730a94157842b189609d451c91b91f9215542ad91b523a319ec28951b5807e46e48a98fb509a646d28dccb99230b10cc5ce4a39807e28e40a6918503b23ed40d591b52372473e8e78439088a313a8e7cc6f0866314a8dcc555077e04c478f51b5807e0f241db83c50bae405c1b491db04b546165ce843d159b2fbc61e8375195128e651c90c3159a3f22861d0c3086610f462b50c398e611246274acd807e0f241db854d0ab616645668c730892113c6278c6f029a454c234846b09c20bec336825a959b10f45d24a39807e0f241df8fb5218630445f38acd0bea0c8463f8307186a0edc1df83c50d020fcc640814d16820da451c4acd821a3f24627844518de04c45668b0ea1871a7c21984390cfa166401f8fb5021a0f241db83c5029a1a041b4825b05aa430c8c28c0d182a46ae234846b05f546168c2860723531ebc8c8c733066d430e2da85b71ade325e64b8469197d1cbe199872f0e6604243d7890d0c0e16dc5ff4a39869228e2625c2b3175110ae159842b2186312c63b50c388560acc13a919102120a945f98c1d1f7a018c48687c5203e0bfc8d584e90b5232c2625c42b056609d48c88109055e30fc1528bf3183a0dcc5bd869f18962c6c0fa83750bb2474c65c4c4b85660a94157842b080e30fc5f9837316f600fc35083c90abe0f2c2aa83bf0a9a08c462583212352430c1ba86571971430e2e8864a989710b48da442ba3223ef408482af04ea1a845c890c3239e17843cd842b18961a7c2aa855b16ce2bdc1ba8b8723722dbc28a80630cfa407c2fa8b80a37317ec1b7442ba3722d9c2158375170d10ae2158b6f00c624343e2901f05fe13a42d48b80a37317843508c4b80be0dcc1bf8263203e311462582ff2035430e13a82a50c1a1eb47b091b90bb217848619184a37346445c8869f2372473c8d591d10bf6474e288867ca3a33ef413a8109203e098c17f869f23a219f42fa8baea3a31a84274842123a146ae15791aaa39f0a945c650c3854a101c01f86a10d3e15342ad82311f9216c45f185d5049a2ffc47a8b35029a07440a28505218546e68dc842d239d474680d8c7ea39f0a945ce8063171946fe5f5806318dd46e615282af23562e328dac2af223e101c15986a10d3e08c42fb92190b6146ae5ca8375177146a60338131020e0284926919ca32717dc31f4fef83a23fba8c8c2b304ea1eac3068ba8a03717d431f4fc98d421a7c11884050bae16c2537cfc917be29bc6184fc9880e1a8434f82311f9216c42ec85f720363e84631518b9976419c62f4fc98ba217548c585e11f922ffa8c5c7c1216a32fa8c2c5df0bc22f9a8bfcc7718b610d45504d6f8b7216dc6334d6d85ca3eda6b5cd6b086610f46b64d6b9ad611246b751798e321e6a8bac069007e0a940515171a04e41b28b7c39b1fb545761f0820ca2b717b42fc82ba812b178404a515598460a541448e0e997b13e431c87011979453e0a98af10c55450e24e913b8c66193289cc57b07d6089a5b4c18d04360e3c5b44793805a16f420a470785ca0a34383439786be0e5a3b7c76f09de164429586630f861e4a822c067007a411289bc5910cc521260fa88490daa1c527dccfb9010944d6037914aa0c7009c14090628b2700ac2c95131837a13bc295505180ae0a0404447c58bd61f123dec0330f7a41422acc5590a961372897c57309b914b625a852c9e3b15ac1ed91d29ddf3bbc3518eea97570fac5d542158ae20852297c56d0a5e3c72896c53d0b113f3659d8fcd1e1544a654b8fcd0bd1448e2f88424840b0f4c1024aa380de2a8a1dec29507792b660158ad89587))) (q (q (ReplayFast.packedGroup 6 0x157c1db83c5000a10ac00c87730dde316200cc55f0792004401f80a3000a10ac00c80a504d20edc1e282310c3241340f186b7018a35f412946b7802200fc05282690abe0f240518005085618640f1904d239e0434350869f076e0f1411880b701ea140c9168c5d1aca0b542d886b7173210bc5ce46b7991a305461c8beb237e17b413f8711192510ae8b18131016d0016008803f014a06cc05182690d420f242af869f076e15541df854d078a156c1188023028210ac3b991630262140c1a190f30292075c62e8d65073a0bec2d890b308d2430c0028c73193e30643988c57162e30f45f785ed21da00cc055827f045e1ada002c7c117ce2b5c5878c4f168208bc02e83fd096e00123e0c43115a62c2c5f18c0d167a30c401780ab045e0c1413f86b68ee7004401f80a504d215342ad861918b215848a946198c321dcc639842f19111dce221843118dd18666278c53086e315a281c01107920edc12982590ba20bea215d00f209a0522134c42b173209a4281801121ea0f241db86188ddf405c2fd4619a3b621f2134c42b05c209a462d85b385c208c42eb81d517e6004443e8c1d05024752134c42b08a611542d9826905360a2430c8f7917c5186611885d703aa2f6a134c40700221a842af83cb0aaa1534118826910fa175c7e482d503aa195c2ec85f70c321bbc6528cc506fe109c5c046ef9f9217643038057002221f416a87ad0f561ee40849041083a325c2aa840704621534350855f0796175c32b84691ce232841bf842716f918666258bfb0c321bbc78342698022315c13487718f1a2f8a134c42704d22dac1bf8c6a8b6710ac20e82310b6616d40ea8c4b0ee2315c6b791b90d1e0dd46184771802231648a9866d1569140e21582e100222a845488c5922a6140c2db866d1559140e118842b1522175c0ea8a850aaa101c2a686a10abe0f2c32b8ab1002221f41708aa107920edc28191ab1531140e8a984b11f9217640088c590686113c54e84d1155a194c33187c30f5a181c1418a888857101c350855f079615542a682310856113428181d50cae1dc403a806b14ee2a141bf8ab08ee310ac22682310a06075422484450ee22a1435084070aaa15342af83cb0cae2ac454e842706fe29da3b8c2310d3e1a8420385b10bee075400883c90abe0f142ad803f21ea029412b82d50ee2403c82681e30292008c06280b702622fac5b9837318711dc60868c89194a04c458b8c1917de0a0c340c05d0e2117ee82681e306d1140e2158449089a135688b807500ee01ac53b8a85153a0dfc1348ab088fb101c00883c90abe0edc11889f7014a02dc17d802302c2094a215c2e117510d8e1178343014a06cc1fe83c90abe0f142ad813102662c6c57080b700ba008c879814102922d2c002900f096e327a170c2310b963f1a134c69f0bf6140a008c47d1ef200445ce41d58d421a7c2038d52802310ac53d801108fa0a9c5d4401184ea1104306836308fa0b847e485fd04d2099c350869f0bae10147ea8275172211042ef87ab1f7a061427487b30d9a07540089037177107562408bae802301643b8802700521a040c48011011a06cc0d684d5028a11ac5a24011821a04540088ac1174a11ac0ea8b448d031a04577806115791a06340806108d6326a3b8c08b011206cc0df81bb021a046c08a84d500221a062358b72802300440d68105028a2bca26acab91f3e2af21b1c47d05c21a8434f85d7080a3f541518c09188a120461c846b08d22b3c8678c4085c3110423e82a304ea0b841b18c3085c3110413a82e106c700b45458c9885c32b3463382e1036607140df81bb18ae2cf45b584d51f150b865668c67181a11042ef805904ea0d8c170818486c71dcc3b886cf0f66022c54387c100522b4c62f8b3d06c611ba170c4e9159a319c23e844100b209d43408b6b1a5231ac81b8c571e9e2b4c30687b30d9a022c0148b3d06c60b827a7c441216e2a1a694c69f197f17f433e468189de018462b868118d52b365cc8275159a11048be4acd8b6e110482f47b78092456223ecb8d085611f453d44db886623d223ed1dd09b604243d5847d0882479a23ec4db02121eac38b86cd0e263d848ee85e1205a09d465f8f4f1a5210347ce847d0f6e322456684531f413e76303917315693d3e7a78d299f3a35bc6944f9d8d3e0d7c2ea866f0962406c7ce8c0ca03716e422690349f3b315c3dbc4550f6d3d3e69485b50c1a11542348ca0997f136c08487ab0e2e1b348ee85e1205a09d43478f4f0c0e015c2da85b7156a30a465f845320c611c45754f4fa05a1a3c26d81090f5647742f08d6f23a5136e02b91dd205a09d426d8453089a11041cf8f4e992f30543cd901f192d3d3e7ce8c0d1e9e30527cec79b203e325c7a78c4f23ca318a7a7cb3f10f5325e6498c6f23022c4a59fc3c9076e46aa55ac5b50b6e325a26dd1dd205a09d45c884db156a3d3c3db4ab5805a180226dd1dd09b62ad459f8f4f80ae09d481691dd09b62e443d986cd20c61eac7de901f0f360cd417f8c6316162b4c0578f4f06fe2dac0368f9d189e1f1481c84e9021a40cc044802916793e7635091929e9f318c350901b18d52cfe8ee84db156a00b45454ab59ade09d48bd46018b721a7c1af85d50cde12c420a8f4f22f5136e3008b9088fb175c34f835f0cde136c2688b3708fa3062300c05723ba) (ReplayFast.packedGroup 6 0x18428f855b0a9a137401f800500220f241df85df1ade064c63385e720da2e143028a7717fe0a0c6144605832618122f3c0050eda3d844fc8b550bce18163028c468bcf0044239835d0bce174412891a6832735bc2ef8061000a45c40c9892914722f7c14c8bda94730a1c1418c08925324a45b0828316c924a601f80112219064e0308d6f0a3e156c2a684dd002224a40c98a39096a12e46358b3d06ee3184618859908e528e62778555083a147c2ad8513000a298a0c9c555083a018428f855b0a9a13746b789290a2600fc002801107920efc51c8a77170e064c5b54a7780d243ac098839d164528e6030851f1ade24a400c86989253177c030800500224214849892920da2d9c14c8b649253177c00290268c33186461846ef89d20532030c73100c2001400883b7077e0fd45ca86ef1421201e02c8029037e022a3e0c1090d421a7c43585b10bfa17d45f18c630c722432377c2991721181614c8c2880c301845dc868900c2006464f8ca90bbe1a0c6538c57193e001430286ef168e2a7400280110a9a156c8b3835d09ba329c3e087b79432198450646ef98ae0014008854d0ab600fc1fc84dd194e18145a3904b06ba077484d46058b72201a2f3c03f06ba07743ae81828a07002c00381ac89b70a6c60640618dde136c5cc868f003201840ed850309621edc5d984bb165d140e28185e70c09201e3b388f48c0b0014208c5b90c0a1eb47b084108a07006403081db0022140c34785e7000a15342ad8cb51542201c3af8fbd030a13a451c892909ca11cc2e886a3195924a650c89810a7e01f424f8928947312c425d87b71695201e2e0800511ea40d45a584b10f6d01865d480050bce16e430287ab1f7a01845ad44db8032327c37784db153a001400887c10aaa1074338855b0a2619dc50d47c185363062377c6ef17491dce3de8ae08ddf1bbc398c01917511bbe37785b90e62179c00c80050c0a1eac7de80610d5a00442818b5a8e63001400883b7077e1ada377c019000a00441db83bf18b630c430c86b787e6284230cc2991819136e01f8c570b72179c002854d0ab60fe426e8ca70c0a1eb43d58f611f7a136c0308b4716ee0d747f745fb826238aa281c03f201d11ce024914684d333048b38b528033006413480110b960014350869f0462103430885cb000a0044350869f076e0efc11885b10a06201c022807d104a0e841f988ae881b21ac20642698c8a2ebc13483bf000a004400c812f0a0617cc1e4864506422e445c6830708e5140e2e580110d420f2434f83b7046216c4323800f05f6095a239caa3140a0a045c642698c8a2ebc2448afa8033191c1348019154909a62e580110d421a7c01f86d104a2028c3088aba84a30f241db825080332a442de80191ed1064e25a84ed14c5006654880050022459c3458a73153a1a3433f8a8d156213b47aa4005803211cc0088c5922a60014134819320922e7453d843f174911ce0028269085b2e7453d8435173110ae008855f0a9a11d439a847283270edc2a683c50ab619b493184e0803300645d440c594722a542198a90803309a40028b9d088229ea002c26900220f241db803f000a03147cc825318b209642e8801918ee473c8618193014e094609982fa832701a40338b6f17ce078c1b98c34803300440628c59007e3e64002806700d209a400c85030266029c5cc84330862327c0f182508033473c00c40c5800a019413480c5002e1a8434f82310326473c2158c6f161e31dc2e5842d0b6110ae0028269018a064c8e780170d421a7c11880190b96103630885b08327001403480c5081a004443e8fc90bf6029c0c986b700ca019c30c842a8d6f2fac21b8bef03c61ada215c0a715ee2c4c21b8439162e2ea40f186850bda10aa30cc19300220014062887d1f9217ec053840d00ce120c5b98489192617b45d483730c31064e0088269000a031443e8fc90bf6029c0328c6f161e064c63b842d8bda10b22fdc3c9076e476a216c48518fd0316134801107920edc06280a702662e7421684331732478c43e45ef80222cfc43e442d84d20014032806900ce031400880a702662e741e480170d421a7c1db8231085a2dec36885cb05f616c423485ef0bda2dac21885fb0d222dda216cb9d0d421a7c118842d17e62c042e585b10bda12245fd442d8d421a7c118842d1636172c2d885ef06fe2c9a216cb9d0d421a7c1188ba90b9616c42f68489175d0316002806700d2005c13486a10d3e08c40628be716de064c63b85cb0b6217bc1bf8c8483270014033826916de01a45f38373186a078c0c940c5800a019c03480c5087a10cc30c838b0d6e0dcc1db83c516ee10b45b546b7876e0f145f78be3085b077c2164619876e0f140c981e303be30c4216d01706d1064e134854d0ab6430c216915307f2064a062c00500ca019c03480c5175217bc2f683a10bf710ac5c0848915ed10ae2158b0106e62c1a215c42b17be0ddc601442b89120dcc622425196f62fcc1b98c3e818b0efc1e4800500ca01a418f8091002e0044350869f046216c42e58251183a3d0c4804005807e09a400883c9076e029400284050b3e095c12c80c522c60bec21590c30c8e327c63b843118b510ae05283b7078a17ec3458ba9230a10145cc40c5876e0f1430c91cf0bf61a2c63b801998b610bc6464005802200fc05180a50792)) (q (ReplayFast.packedGroup 6 0x3f540088003188621f2030c0031f920184114801110fa06142f68633195906161148003002221f424086331975018617e82690c06000c114801118b2001402c8095216e0474044802700c21cd40c2411d84520044090811d18421cd456542fd8c0608a40018fc90022316400285f505fa016404a836317ee2f6c39a81210652457a1b1c0110006316430180951f9217d4114839717220014090836320a10e5e00185d7002200a419487351ce22d3c1ba847318810d8e00290b68653000c2eb8011004e46d4239825085fb000c7e485f50c6a0ffc11485d9002231641a1887d05aa175c0028aa514d22a245428ab10e6a08bc1418a6d06ea047c546835f08e62ab45398653156e16dc39787ad06021f0c3d386630ace12cc23f861b0ead09a62408aa8845318941144251958e2bbc1ba8ace8453000c7e4861103d7125432840bd88e6416204ac07b07920f2c1df86ad05362c7a019c2890bc204845904025860e1642001c003092a10aa00cc1e30149000e00c800500222e840018625004a02540198c7718b62a842de8b9113ee1dcc134403385c22a54368864504a200cc63f4095804a2e840018019012a31dc05e8019186a172c0028011046207ac00c829718210256012822905c2307404a8cb1000a00441e483bf08220f0c5f9422985c23074140841117e5025601282e11742000c20386a10d3e08c42fb85b10baa1a8c65a40259742000c00c80050d4216d40128229189e318c13485f7152218fc17f809508222f8a114c025045200645ce826909b62aa2134d08b175d08a65d08003003208a413480bd817a1a8c64042698032001400883b7077e30d414e86b6845300945d080030b6a00140088229005a1e345fd8a8b15b90256144809484531a842fb863f05fe1044114829b165908a60028b8d012b015c04a4025804a2e4205ec0110d3e17548b382fc806700fc31a800500220f242aa83bf22ea2f4c0518be7161e0ca4033830f122e08ac07589d4804b2e84001862500220094019803f00d643d4098825108fa443c12b4033974200942ed80030b6a0014008803315220a6c30487ab02121dc4183833480672e8401285db000616d400280110f7a00cc05e8a6d072e2ab43b38005002223d4539847309aa3f0400087cb0f1a2a1205ec0050b6a1ef431280110536419c3d68f610f2612c405e83971766001447a8b2f000a00441ae87b6817b001400883c9076e0bec4848aeb11ea2ae41ae91a68067180c3568032811f0bfc183902b150900ce0088005004a0f241df86350c723de41908a04804b00645ce4003803200140088269189e31ec2e88c110c8e31dc0018a95007e09641a18025053230d41fc835d1902023c5a0402580221cd456b864718ee30443218c7f00062a5435782d5000a419c3d7873315c617ec587400380221cd456b864718ee3044002829b0236000c833864318fd000e2dc80110e6a2b5c01980050f5a1ecc7b086d30d9a009420a8a8701120b5425881b30006015405e8b6f03fe054c1148b4084d3001400886a10d3e08c420382e104d2316c65687350ba22b840ea85b1183a00cc5f985d90bee32c41838591154200fc03590f506c609622c8c2810236015c899905084d309a426dcf7923c909a61348f79172210361418b8c84d309a42064025800a0044913802522991036002801107920efc1188c5f18c630342e881d517c60f0e19083c284d3101c00280110d42157c1e585550a9a08c4134840d2316419c39a85d115ce075432b803317f629bc6628601156e3302206c5b9000a41946124269880e1a842af83cb0aaa15341188269184a30842e886570d4e30b2134c7ad1ec2101c00280110d42157c1e585550a9a08c42068cbb0e6a174457381d50cae00cc5fd8cc506fe2e042138ca50eb63f04134440d881a1046008878c881b0f241df8321000a00445c683c3860e281217ec68f0821023e2dc88f5011e3d842c890c08033006421541eb8d421a7c20641938066104a0c2c481197501862408ae680330014008869f00c2147c00c87310bbe06142ea9167178e19bc1af8b990b723ebc83f87ab167204247de906d1656064c5ab9093166a018c13187c505fe13a42d4863916a5064e28f841d07fe1a8434f85550ab619c427683750a2621c44378b351faa2d4c31b8672830b1cc42ef801900c2147c00280110d3e15342ad823109ba35bc0f58c670c161eac7de906d16d6064c25c8b3d0bce2a4481b818518d613a457f87c08327147c2ad854d09ba064a0f5c731003201841e1851f0ab6153426e85df000a07ac25a84b7155a2d542f38faf170a1eac7de906c83d7018428f855b0a9a137400c8193800a004450c401980c2147c00c800500221a7c0c982fd18b62a8402c84db0baa459c5e38b4b0cde1af40e084b706be07ac35a8c3f19720a148498bf289b7006417e8c5b03262a840308005002232d425a88ff0ebe1d947de8f87206e44c465c8b7b21262fcc1408c1c85fb064c17e84db15210bf600c80610a3e064c008869f0d5a0bf42ea916708230d7c5e3866e85fb01840c985df000a0bf4556829b18510bf625a841083270064008819322ce0fe45d4860505fa2ce414c8b368c0b00640c983f90c322ea217ec005003201845d485df05f9064e00c81931751179e033803f00220edc2a681d121923eac09982128327) (ReplayFast.packedGroup 6 0x9bc1d2817c84df02a48e688a906760e94054838b09ca226c8e688a907a6102c2d28017001e17ec1a683a310ee09bc12f8db9051a029466a45fb81524734454859f001e1cf478883a304b217ec1608fb28bf717ec1ef91cd11520f4c2058c0705e917ee05484e5239a0e8c2cf800f04b6222444d88a90b4a005c43b826f0ba308ec278c32b04be39da272c3e9239a22a40ff840b0b3e008400b800f23de02a41fb888904b60e2c1d283a3076620bc0be8877073a3cb411d885b1b6e03ec198881089730f74278440b8ba220bc25c884702a2102c45444b9897215342a38d808973052c85188c2881717440a58405081612e4336857309c9023e1f983b9011d17be2bb92328bcf10d468245d1a3c2230a2cace8d1d020a0468a44f187d6488a25cc8d102a620ba25bc2b304b112ce24c8588878719bc34e42e985d212cc8f08017001e162c052435f87d645aa174c8c305d20d7c17484b7097210f421883c30966101c00b800f080a102c00e8515093e028c0508803033e214408180eb0c2e366225bc57906bf107c45d42e9878613c432382e909e20f0c25b80a885d312cc278835f0ba21b442f3840711020ba430b886705163852174cecb1d0a0ba46b3435f896613c41e1835f0b2a0be21afc3c309e212dc2cf84b3080e005c00782b304b2028c8b18645222a04c4878835f111e38cc4858d848bcf0f0c27884b7080e39022e8c3c309e212cc2cac0170c2e458a278c405080e392c25c84490b290f0e25c84f1080e174425c8437078517661d380a08ba3101472544b789660ad425980172096003c88680a30972101c202868d0d0e127c2718519096d16562038e5a8b0b15ec2afc5710b09156e2df8d6c89e3101c21884431cad12e625c861709e11476172851c89b70fb492644d58a8e3c3225cc4db0b3e003c25c8259002e12cc05284f10742135412b80a30ab6157c8b181310c8a0d7c2ca85b384fe39122caceb50912364a2afc55b001e005c25980a3021a029425c84d509e2167c12c85a50742157c2178edd0d7209fc759455b801e005c259855b0145157e2cf800f04ae169416a8017080a3b6435c8eaf00c609fc3888eed06ea1904778867f1ddd13c62028e4f09b610cc73544db880e396226ac407080a135426d8ec889ab003c00b84b30146101c2028ec909aa04c43228d9709123b4a25cc4070972396226dced108663b1a25cc4b9080a13c426acecd085e3b1a25cc00f002e12cc05184b909aa191c26d855ba3d221da26ac4051cd610cc72744b9802e12cc202855b0972458c17c855f10be1354735455f880e10142af84331ad60b9c775455f9d3a0b94782455b8ab6191426d855f085e398a2afc00f002e12cc05184051d2e3bac172911310bd136e00b85a5080e10142af842f1d2a09dc26d455f8b4a005c70b82770d723aca2adc64d09e3003c00b84b3093a028a26dc6b91d5d1356219828f1d2d12e625c8ee508663bfa25cc439085e3ba225bc8d50a422342259c405096612dc21f843119f912de25984b7080e10142258e4a896f101c67f44b3880e10147278e59086a340a23ec3ed1e3d10ae2408e72882b15bc928441183ee20f21e5c407080a0f2c72584391ca10f2e21784451cb50db62268caa848b0f8c122836d1e790f161ee916e87871014726439787ba0fda1b1c5bf0e0d0d7e885864705f10ca62db82e70c0e1eb43dc87c30c4e165433142fd82ae05444cc42e180d2412a134c053022e114c04441d580aa0752128cfbd215908a602c802b0dad075601581bb0522022a0c9c4bb11ea0d247b1418587c2471a08ec57b0b0902562de819280c301846e884f11cc1018627784ed1bb100960128da7096a36c2012c4b9096e394a008c4831b1d00162df82e505163eda001c003000a2e82001c5ef0005001600280030022316443e915300c20f241db809502ea009204ac3b7078a023e336836880c3000c8a980050022175c43e83c9076e156c1fc847320b2078c012d1db014d001611480030bae0044030818508e6023c04a85b300063f242ec8005002231ec63b8b410e6a17b42f9802915ae304463f802517cd025604780110006175c0c2847318b20d7c03082291f92176443e82d5080a0014350869f012a31ec6408b410e6a16dc0148ad7023a304414d80330c0e2f9c3d78fd50e6631fc1998ae305fe48b458740958462000c2eb81d5171a000c7e4801118b2023c11885d703aa180c04a811d0aaa10142a686a10abe0f2c32b818506be08a42ec800500ae0e5c04486cd0f663e72047c01100060184114887d05aa3f242eb800504622a9454a873505c207542fb8a6d15122a845428aa9023e0a0c0478fca830b018400185d7080a1a842af83cb0aaa15341188185152a2a340ea8657150a0dd4558418580c2000c7e481850bfe2e720c2c11d00c20044001887d05aa3f240c285b318ee304461a8be70bda0a5c02b871118fd061608e80610452000c7e485d9000a004430186ad030a1cd41288ad7182230d45f380270b220dd41838c850bea31fa128c11d00063f242ec801110fa0b542eb8405000a1a842af83cb0aaa153411886570bee09441948269181231140128bde84d309a45ed91a90c1909a602b8375185a1c4466241858022000c43e82d51f9231ec6108bf70bee015c3888cba80c3000c7e485d7080a1a8434f80610be6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x472a1b3c8090ff21b442d0800d002a007c2d780a1096614e429a866f0306106c41181ad0976234489c91a10fe601fc1b3881c8ff3227c40443678466003400a823110260d9c19d838b07463f9c04f8819104e27e42b6868d0ff11fce36887ff0fd6202c3f9489f87be18cc87e48098da2227c400920f103e22742d0800d003e16bc3378183143222c23f7c7ff0fde20240a885ac913f168400686d1096614e420d801f030616bc337810d002a028441184bb00fe207a25dc23119fa334c8018d0709762282411c00d003e060c2d085af0cde208c44f88c51433055c2d64a078af6005400d909d044e0fb40824a058d1a27e24fdc56f1af527e68aa8c231c5209ec70d4867874e219a4eac3a70145266633b8b6c9017202c3f7856b225124b62d380151f0523364668b3a870b19dc1c246198a461862494c56d0a72160248bcca30dd9242e1c98f2c9213018472c8e6d09e6375246ac6171fed0d9e054881e86cb003400f823704620d9c1b2866d02fd2346006801b21b6038a464c8c911a117ee11d85fa91a308cc1188e131c4609dc71848c9846608c45108e209187204c05d881a870b0cec1c248bb917633bc6fe81bf1b3922ee45d8cdb037636fa45dc1b7036a34c245ac0c9125922be1928f310f4d22a61528c609137159c3a9488f8af6200a444c3ed1e81220624b841f092121de5d386ec90e30fb407d822290df3c7c605877290bf48f442f85e890d70e840f44869883e13da26ec4e114e21372433c09d03dd13062b4815b09810fee0c783fa90bf1e0437e485b86ee0dcc75548519bf20dd46f248478502407a173c5cf1fa2118a05fc2e7017d010e0578043001d20f678f8839875e084a417c053151d20960388f8490431e6c7e9845a902339a46c781171a11200e2b7849b0b0d1fe68dd85391e551f3e21d9196801f003c79047c3801e2eaa3e0c00f17590f3600783cc8f7b003c4fd47b9801e2e5a2aec00f0ab91ede0078bd48f5f003c83d47a7801e2e6a3c9c00f16f10b4600782d0878f003c1e34773801e21a23b8c00f24291d860078ae88e63003c57e4707801e495236bc00f1edd1ade00792588d5b003c7b84673801e3f72329c00f1fa916c600785b08047003c011459f888e24aa285cf850a1e142c231459382622f4a2bfc5b7226e42d22a6c12122c112de01f84b688fb1eb47b0892a848705140e8803d0485105603482ad209910462f982ad18c1101e50387612199101602b859287970a3c13b8bf2845310ec114433d8b7a00e417290f885d309dc1468a8484df04cc648425b8222034e14782e31555031600780c701a5008600780cf1f49007671c80171a0a0a04714401785360a0c67b400f84de1b441378021002e003c00e854d0aaa02841e58404803b00742b7825a803b12cc0108017003a15fc2bd81030189096e0108f3703ee167c3b383cb067a23242088a93104906a62be847c804309bc0d4840505d214e412d8021001e208420a82e90a72096c45a857b03f214d4203833d1072054c2b78f370ce62d020d4c40505d214e429a825b0042005c0d48821117622d4428818f0ca60cf435688388ca7101417480210a72003c20ac57101ae1f3a202c25b115d031620a80c5080916ae14887f885eb035417a45a580fa0cc436c459f802e003c050442d9cfe10b4145828f04ee3ab2216c70704f22f22202c4051cce12246c34415818a101424084831b19096e12d826e881310e42298d3684b7126412d4405818a101c72b8d85090a397212dc0c504b612ca1e5c407080a10b43298f36867b12cc010800f0a7a14e40bf425b8c9e1a4405441239c2e346c86940c58b56169409186b704de048c2b8825b0b0e09bc091857103ee096c79b86d7018a22ba12dc25b04de15e436b8021002e15ec0d484b30afe048c2038405115e21444108673031e37fc7028445067a381a12dc26f0af222ea062c26f080e005c00784050c8a127c05080c4824709bc259853d04b609bc24c84150c660f2c20284090ade11d40918731080a10242b784750172155c37686f90966214441085e90a6a22ea1e5c83904b709bc24c84150c66003c2cf85a50b5618fc8e383dd04b602a4320801707461ae41e547678a7212ca397c28d04ee0a3c68f43cb87961cba398c26f0b5616948de863e8e5f3eec43547119cf23a0c1408d0e8e0f3a7c13e8ebe8daf09bc368c53d09651af604e90308d6f061431f447d81f611f2329c407080a194a062c0c522fd081e1eb82e7040d1ad600183c9076e0bda1e5c3cb080e10147268e5708663992356c1531b3519ce45d841f115d198e2208d38867b102420286450c820cf232bc62b02a62be2329ca9b14f118de19780ed16e9186e3308dc88c3306448a7460d872208ec27246058cda14ec584460181aa04ea260cd6123ee13022d6c6611b61139619d900484df09bc461440b858603bc5b8426f84de211c1f085ab0b4a167c010800f0b5a47342c584e51712102c8f0860101aa23c40c1820c8c03204443b85a5002e003c417809f00fa33e413b86b919ed102e2d285ab0b5a167c2728b89001e47342c5825910ee09bc42380170c02220c478882f08162042300c8a90b3e16b4468866f0bf7198470e44e58b1621dc8e688a904de211c2cf800f05aa096c11d8e1106623d74408440b813e01f467a426f815247340ff8021001e) (ReplayFast.packedGroup 6 0x39542e2802b00ae1784226833d0f9600cc7388e73066b190c734410580ae03047308277020a39bc19a901f0f3639cc8c08d8e866b00ac3898f93056b0d842ad82639ac611c473841058056015c13b8105056a363c182882f0d921b1c7c981090ab6098c738858d08e244946b142b58182090689f8e60820b09047368451020a39a2120c0c11cc217c47c78dd9032b0dcc3488e48825f0c1413b812f0ab639c40ca8e6f0c82191c7398e69088e23420cac2770bc2113419a81090f6904ce3488e6c825f015c382870d02121b3480f879b105e39cc73784470227191473441058182398489f8d8f04ee415c23581131ac60b8c340812e8183041412080c11a1200ac21d8435087e39a472a8e6d08d641246b18db302361a446848e49037e19142868e728183090408285eb00c609dc0608e55007210bc2188e691cda04cc8058e49032a1c4c128cf93227a07d63458e74832b098c0fa837305fe363c6ec806520f23ed2060c241020a17ac13b8195021a04cc73484371cda405c8248e751b660304382870902121ccc0fa8d8f025a358c1718336832b04142e482410082106c2588277032a39a421b8e6d1f6a402c80b90491bb2392473a8db3006a050c0db86e2832b0414031827703290906082806304ee0944684892b1cd20ad472a819588d211ac7388d630482065438242b5820a0944684892b1cd204cc20e8277140e1bbc72482b503ae029a128c40504a239a2202c02b020a09dc24081211ce610143648f9310910946015810504ee0944382855b112f191c738425180c60656084901f025f1914739410580c639bc2dd8195025e34240158033104e0414734412f9cde06542f5892b1cd2225c09741959cde17ac13b823904ba110421c8433087a34247348e551cda04cc097804103c20d8403287051b1e04240fa412f9cde358c082843308d63952082cd630b7617ac0318277176a2884684802b0f6a04243cf83351b1e0bfc09780af020a01b46ec8251032a022a3dac5bb0f6928862dd8277217224b608491270f36363a495c5eb04ee120c6c7892b1cde16ec56488970f56449c6b1492b84ee120c6c78065125a358c893812d0e0a1d7c4958e5508e2438c73882b50b7e156c1728e49006a08fc6d9834714331e9473a492d84ee1204739811f05c624b48c88708925b00c4424c55b0c8239c2099c5eb04ee04cc0988d631b1e0b8c01888488ddf1bbc6d983b5220239d43458e6c8ddf090c3b686ef0f89074613b9057140e019c7da80a3014239b415a81d1125a3922503c27713f60ad48058e6d140b14640308a1a93f737644fcc3731c9124b68808db280bf01ac11c825d20ae39bc05180a10b761f2c15c81d700be3762468c4051fa6172a462cfbd0f89230e8368dd8880f101c2d58d63008636ca41cc1c1037a36cc0218dd88ac7184c78b44c9844a088c2a3883888cf106c23384610992158a452c02d0896416a450c03f225502f61fc82af0179225e1478c1e910b0be4436cc5908ed1f1e3e3911a90c707e4624436d888a0db2423c05720c5176e2ed8f068b97015c42342e185520b821e3c3bb078d12de2e584b68c5b18b458e485d800629fa0cac2770329216e6058b9290a30e3c5a1483387b63e32178c00305e1209e0188ae486f30a441bc45618a7615821e4c3a121550f1e1e483c690470b2458c460597fa21f4302481d81b22fd240dc56b046a08c42ab8a9701723cec44e48198c663c5217ac3e705e9204e1cf80e2901700c45358fb69013017c80f837f1ce51fe611982310cbf1c4413b828d1a311976432833110fd165e32f865d0b2d1fbe0d3892d0a311fae8f48a0686cb0d94006801f046e08c429c868f24cd19be24d89fa8bf7062427b45ad846608d41f685ac8ba3367c705834b1bc1080605d8200842b0f9410a42b7a39a0ada1dbc3b7081a21446f7440d86fe216c74f43b79d8a216c6fc42b781c6221407182b707d2225c07183b7081a22921dbc0e3076d103611982310ba10f2e31c80ef0e3d0ede2c58872856f0adc1db83f686cf08cc1188367183a2f0c13e8bda86cf08cc118840d07962f4215bc367056d1656006801501490ade15b83f701520f841ee83a30d4647842fd859510b917ee1198231140a040a2cac01f001a05f4118883310c620640a88da305ca3682081c1030b2916b607d831e856f013c15b8f3e85fb111486b42b785fa0ada2d0cd2104f63a7a17ec23304ea003400a82fd0b423884464827b074a029467c45a184ea08cc006801504ee0a2c1468cf71c460e9405242fd846208cc13a800d002a383c708828105fa33d225dc233046238b471d82771c390ade15b83678b16003400a82fda3c2029215bc23304620bf41d182b685fb0f7407188728307128c26041039c5a09ec68340e390121b44006801f01c6040c2b890a3241e060a081c80901c6162c3fc86d10b4216bc118920f0cde040c40e881b104e17ec40c4103803e00340be85a10b5e19bc08188230b42003400a8083014a106c25d41038b4216bc337886d10c60bf42d640e38ff2202436885a1001a005400f85af06ce0f840be81030a7219bc0508823083612ec071807f0fdd038e006801b01c6007c0be881d0fd6204c4618d55104d040e08187f38af61ff2081c0150da220243fc800d00360d9c1f080e301520e8c04f87ff0fe6040c08947ff8ade)) (q (ReplayFast.packedGroup 6 0x1a6a046c79504b1018e01a8e1f22a612c402f8e61002239bc736843d00ea363c01480650bae01342658e750b6e1a64157910d04b202946ec834303661dba02fc029006a387c2eb80751b1e00447378db3176e2ee48c0851b085239cc2ff8e2f0506018c734805f1cda113c84b8e6d096213a425280bd1c92070c7c48fa080bf175c21485ff1c5e146c032804d00be20940528505055e27ea031c5d70a36019402685930262118415780a1212e017c0f4850f094a135c82c4029806a387c03a8d8f002239bc6d98bb717723424014806301563984046845308aa454c7348e6d099e118427f8824811b38bc6848e6f06de02342fb8e72815734240318e2f00ae0044737829b1b6600a422080ab1cd204848af40ab802239bc6d9802908d239c43b1811b015502362f08057060e1f2c2c885b504c5018e0088e6f1b6600a40318e71011a39843b18121023639a4055c46b1ac5023603a91511b1d018e01a8e1f00ea363c0088e6f1b66018c7398e99054639240df8643053639a4229854c80c70044737829b00c61b343d9846922e639a2031c0111cde00d470f8db300c60a6c22981210902023473081bf22ae392201ac0751b1e00446d98035006638bc737828f01563e4c3d69151017e3982055c28f056901d603a8e1f006638bc0088e6f051e36cc01a80ab1ce2156c7c987ad002239bc05980bf8b76177c30340ab80ea387c0088e6f051e16ec2388d63022202ac171880a81673de47304075802239bc6d98075005e00a46b18d09016638bc3cd81090f56034c730848308d639a203ac0751a1202fc059c2a500d21e3405940bf80ea34240088e6f1c5e1e6c38981090da61eac0698e61090639a4234846b1ce2358c08880ab017d034e0088e6f1c5e0a0c2eb804d176e2ee428d842900d617dc73980d3025e176c2858e70825f3924717811386e63762069c06b055e443412b825921ea05a4339835923b501d62eb804d002239bc6d98bb71772045414d8075037e06d40e08e491bb239b40698e2f0f361c5c366826920a239a422084671cc214048ce40d38546455c03980b38d7239842fc808480eb0a6c4108e2f022a3de47308763090639c4031c4691cd100466d980631b1e38f40088e6120ae34240148115228a38bc01982811c3e01347c8915300ea12c46ec81b502860dcc54f8e490d920ac437090751f3100460318d8f002202b4734401180c60042056c645010b122473940639b66018c036806500e201bc6ec8d091cc238bc71e8029050208b40ca8e6c80c736cc0978e1f229638bc7c88e61015a018c736915309a239d471e80b304ea0acc1588d091c9200a40698349010a39a408987ce810b034c2358d6302360214089c6cb0e9a0e52059c12f1c3e02b47368e3d229638bc0268e910d22029472480a91a1209fc06989568033006472440ad9f22398471e812f1c3e04cc6848bb7229638bc1408db3038200a402b851f176a2ee4116876b087e376427484eb01161b1c08485cb1ce6044c140805701161b1c084890d05fe413c110821f0c820c041ff822f009a039424a847f01660ac40f781ad21a2050409f86b101721194056885b0aca1d5a059c109121a0bfc8838f9907c6074481c8b29016507461f1813f01e60bbc1e641338a3e013415980a5096e454c1d0866d0d2d04be6d980c11c5e38f40978e6908d644fc6b18e61026639b40e88d09055a01042c941d185c600d4146811b0382016456f80851cea1b247c98a750d1a3922099c2e3006a07f4684828d0236016487b82ab1c92034c4ff412f9b6603047178e3d006a172409781331cda07f4684828d024243dc1558e4901a60d140e884d10836011c6b182e3047a1c2438686d50d9a3ee20e8cdb31c920d1468482391cea0dac56f88df00b2079481e8e60826736cc0608e2f025e38f40998d09055a438a099c51f00f60a3409084510382240c47182ab03dd04be0978e6d1c7a04cc68482ad20ae3a642158e608267043424a803500f60a3422881c1027e023423886c91ce23e4c2ad412f821a125471e81fd1a1204fc1468471228a39c473085bf05ca08a208cc1331c91034e0e281bf1cda41246d940c1806638f202fc533104900ce0608e610066342482b8e6f0232363c8c08e73060e017c086812d01a6358a02fc12f1caa00cc68480c11cc204646c791811ce6074473490571cde0104035823904ba078402f844f1cd904660198d09018239840978e5520ae39bc0e88e6904ee0c143cd825b02321c546b1873308e20ccc19ec2e51ce107460198d090182398482b8e6f0bc216ec13b81d122f2363a0e8c0331a120304730812f1caa415c020806b047209742c981310bb20ae2097c12f06c239a2097c12f1b1e030473081d1230239ca0e8c12f1b1e00cc68482770bca0cf44fe8d63007604b486c81d11cdd0cf60608e6100663424035844506790d860978d8f007200cc68480c11cc209dc89f908b1cde39cc1b087990e0a3e4c08487ad1012419c6ec8449223e39b21b0c2e505c639c42368d62825f00cc684803901823984035812f1cd22b0c19ecf911cdd04be0198d09025e358c02e80c11cc209dc8458e73203e1c4c7c9855b08da39c2097c05d006634240608e6104ee46643828109203e04168458e72806700cc73781051caa00ac0608e61025e0cde89f8d8e825f04540974033820a) (ReplayFast.packedGroup 6 0x46201cce3d0072225c8848d091ee6363c029802b002236cc0078e550b7a45dc736868b1cea23d456f84351c3e398403b914a80734424684800f1caa00446d98e69088e015401c8e4906f2387c89a8e692212015401c8e491a1238f414b800f1caa111c03a40559cd234240908e3c807344246848fa71bb201540078e55088e00ac0088db3006e021c3648f6111ea02b2015d1091a1200446d981bf036a39247d38dd8802317cc0088c611a1100460158e69001e395403d802d088e00446ec80550072387c8a4914b22ce39240378e75037620442e0808721aa1b2201cc0111bb200ac734808500723922042c00f1caa111c0ea86c91ec200be007859f1ca9004600884e90be601cc0178f6b1cc100be039914b1c3e3e9c72480bd001e39540158e69088e08cc02c8407005e363a01ac0851b1d00ae0158e6d0d1639d4323808c805702cc684800f1caa00442748ff51cc210d43238e71046601847d380731c92452c01580bd038a387c6c78ad5006902ce00884e9082a420c736904500c1004600880b3001e39547d38dd9016a1d947c386910d1a39b473a844b037a12d429540bf801e39543238e3d1ce20a3428e40b5801e3954348868d1cda23fc73a40b385c23422056c68d1ce900e60078e55088e00e47d38dd90d221a347368e75037a14b2017ce69022e03940078e55088e01ec03a4011801e395472491091a1200440178e691022111c05e8075827a240a017c0111b1e00ae05680b2802344246848e49001e39540378e99229638f473980bd1c3e0044734913f0c8e3984738843500b2178c28e8fbf0841004674c8e73090202ca007c00f1a1200bc7378011082238ba008ce3d002200bc737800f1a1200ac8228dd90066387c036d14913f100ae0178e6f001e3424013c2b300c5003e0178e6f00ea376400791411cc1003e008802f1cde00ac70f91491c922edc02580751bb22b147178285028a412473681c504622ee405f8d8f00da010c0078d63016a009c3b584e90362088426c9152817f00ac70f802f1cde004403a8dd9158a38bc8248e6d087e45247248285038a38f43cf8115231e1c5a03ac011005e39bc8248e6d0056387c8a48e49038a01ec0c481ed00ea146403083731c5e0a9c4ad80bd852e38f203ac011005e39bc0158e1f229239248a283731c5d00ae0178e6f005639848a2804c805702f4008802f1cde4124736843f00b200ac03a8dd9037a022c36486c71f263ef483685e31ce6212471e4075818238bc008802f1cde41247368fa71c9201d450c40bd851a38f203ac5c300562b641a3829122d9017e6ec80431b1d00d60218d6280630a6c71e402f8022012c3d28e750b6e00bc01a805f0062342403a8e1f005644f47c987ad017a481c73885db1ce6034c7fd80be81a7110405fcab31cc102f603a8e1f006a00443d28e75005e00c4684802b227a3e4c3d6870b0f7e0d1c25884d30afe1154736407580221e9401a838b0c06454c26986988063017c008804b00d200c470f85d722a60a9412c8175014900c603a8e6d00be00d401780110f4a39d42db80bd00221e9473a8347227a08fc0188d6308e20cf471e40bd9f261eb43d180b280eb00443d28e75006a00bc2db804b09a6454c9038e3d1c3e39c41728347047e1c247c987bb0f5a2d34313405f9c5e004402f84d322a6018e0608e1e80bf00d41c5860300221e9434c4035805e00443d28e750b6e392402f8e1f0462454c01a84b109a60abc1518e6d1c7a3424717845500ae45ec3e587ab0f621ecc73981091f0e1b343cd88471b1e358c8c0804310720184295405f9c9200bc00887a51cea16dc025805f00c6030471782a91c7a3424015807509a6481c738855b05ca1c247c987bb0f5a189c2c7860880eb017c1548d09005638f403180111cda01d46ec8055037a2b441b1826280eb08cc025814511e6074c03981ad004615f403a84cd01573de4289407580962afc7d5406380be01341548d09088202ca02fc0c11c5e017c68480110f4a39d4025807500c6134c903808d8d4639c2031c02f0022012c73680631bb21e34479916900e61664819841b0afa13348e8407583660ef43c68e6080c711540de895880bf0044170804d818238ba017c01104ea00bc72480351c3e0a5413e8d0905c238ba01ac5d708e500be13a801100960a7414982871a12387c71788a10bae454c0ba82588023004471e40299ef238ba008c05f1cc2004473780751cda10f401784e9005200d470f85d7009a36cc8a98063096202f472481c3011a14ac1528791118a38ba03ac02f09d2017c73080751b1e00a403280351c3e175c02680111cde405c7e18533003239d405285b7017e0a947348e2f08722b2481087c4805f017c7308029006a387c02680751b1e004473780ab017e39a421c802e817f164c09882af054a3ed4097402f802239bc01a8e1f009a00a403a8d8f00ca02ac00c90171cea16dc02f8e610bbe00bc304401984ea0a6400c402f806a387c2eb802901563f0c25880751b1e01940268db30f5a1eac37080bf04b202940519023068606cc0968dd91ac6050c017815c817f004473780290156405c73a80351c3e175c7e184b100be39842ef80751b1e36cc5db8bb904ea0abc1528e491c5e0d241b9892d1bb2358c0ec8329035639c411082e68157004401480351c3e175c8a98063017a))) (q (q (ReplayFast.packedGroup 6 0x1a442ca831a80ab038c1ad83a106ca1faa01ac015009a40cc2be8035117d013645f804d002a007c07180550742069c0d6857b00690156071804d006208cc00a801f046210b41b5868b0ffa15ec2bc81b0809b00c411882331f7608cc02686910d0a0eda026c031046608c402a8dbd1d0e3a9413d82791a4a013475e40559b4608c402a8ddb00ae1a1c11882331cee0dfc747405784623a0c02c836b1d1a0d2444e405580aa0164118836b00ae0d2c44e4059846619fc1db4057806208cc75482791d85015601882330462013402a80570d1a040a02bc34b0093012440f405583720704673404d806209d40068015014a1a341d0889d069612ea018c0310b1600c402688be80a70cec1d6404d90262352018c87310ca00c405440498742227201cc00d002a006c071868b0d221f0201bc3e50a2d00d629a87fc80670cec35940318736038a017c57b005b12642c3402b846608c438887f90b4100a643e804909c5009e2ba86ad18d900963c690fa8023193c30e8650801f0af401f82b8800b050c02d86aa800338f400880051cde003c72a8001089a34242198e6100d611240138e6c80230014737800f1caa00042198e61002216e438c80051cde003c72a8001089a34242198e61004a387c71e908b089239b401485051bb2202471785ff115100a60028e6f001e3954000844d1a1210cc84b8e60804b00ac7248001001e39540028e6f086639842248e6d089a342401281d91bb20dcc01440258002003c72a80051cde111473484331cc21134684806b04de358c71e80051cde003c72a8001089a34242198e61211639cc2dc802480570014737800f1caa00042268d09088a39a42198e61211639cc03584491cda16e40f1826f1c7a358c8d98e1f004b449401982e30e1238bc39985ff15c60dbc6c7401989aa089a000c0051cde00046848031001e39540008d09005a00147378a8b001e39540028e6f0b723fec3058e610023001473785e10051000601280011c5e01a4015904d1b6600640088e61000a39bc0078e5519321eb47b088f51cea1a3c8c1402b8032004473080011c5e0a9470f80051cde003c72a847d1931009600c80051cde004473085df000238bc0078e551cda009415282a91c3e39248808c991b661eb43d582431f7a230a012ce6d0032001473780111cc2177c0078e55140a411483f8db28033001473780191c3e0a3c71e401984ea00440008e2f00d20014737800f007e38f414c80191c9239b41fc910d05c2018427180250a32298a013c28f003200fc70f4011805200060028e6f00020a0c71e4001802239c40028e6f001e39542dc8e3d000239845c18e73066a001473785e1001e39542dc8ac90f5641ac4968d62800338f401380011b1d009e0078e55000a39bc2dc805d0f960412000ce3d000a39bc2f0800f1caa16e48c08e730f96000486b40118182387c01f8231000a39bc2f0800f1caa16e430487ad0f563d8408480951ac600447308027055e38f4724879b06e6363c6ec812d00863ed46d9875b1cd9009e0028e6f001e395487a89f7025a39a471e8ac31b1d00460078e55000a39bc2f085b90c121eb47b080951ac61eac4968e3c800b00147178063004e39b4348802b1a12009c73691211bb200bc6d98143001e395401b80111c9206dc0c981f4805f00ac68480271cda44846ec800500da38ba013c0051c5e00ac68490571cc217ac25b83430022003c72a802700ce3764836876d0dc2411c0368db2804f00ac68484b7007e004401380051c5e02948f083a11c7a392413f8a108023009c0158d09001e39540088e6d0862415c73040278056342400280271c5d00460158d090022387c01f802f1cc201ac2f88d1d014900be0158d090022387c01f800f1caa10bc73486450b2600d2015c0051c5e00e40158e49001e39540028e2f005e01346d981c100ae2294056404d805639240028e2f2292018a01cc2811c7900be08c802b800a38bc02b800f1caa00b414280111c3e00bc01587130e2e3d843668adb011639b40d981bf037636cc6ec81450e1e39d42e08412805f003c72a80051c5e10d42258e611cda40f4089402b800a38bc1428057001e3954016802b0ebe1da47de86cf15b6022c0448e6d036606ec086802f1bb240f473087c509d24342017cd8f022a38f2015c0051c5e00ac73886411ce6172c71e402b801e395401685bd082500460268005801e39540088275055a0a9c1558d091c3e38f4724802d000a10d42258e611cda40f489f8dd91b1e06ec22d82510d9100160158db3001e395400882a71c3e17141568d09005a0aac7248e3d04ea08cc0178e6100b2209c6b180530d923e4c00280391ce239a4320842a80a7003c72a802d105e075402f4039801e395400882a71c3e38f41568d09005a0aac7248005112d00be00882ad1a120a9c70f80390d923d847c980bf00220a9c70f82ad1a1200bc7344039801e395400882ad1a1200b471e8275105e0cda015c00f1caa00441568d09005a0aac7248e3d054e387c13a81bf00721c34366845b1b1e090421a8806802338f40298e1f00564424684800f1caa00446d98115051a363c89f8e61086a01642d583b5015a3922029c02b2212342471e8115226a363a01cc2910bb900ae01591091a12003c72a80111b6600dc71e8f731b1e014c01c87690d9e116c04382970896) (ReplayFast.packedGroup 6 0x2be1fe8403028501b605988c10afa0ff41ff835f07d64574057822700da011c72785051c9502360468779092504460cf853702da21aa084c4ad0346059484f4095812a040e059884481a72f3404f80610445030604f84c8816b02cc46780b5114d027e07b80f30045025604f8094817f0fb402e8222813f02cc2bb809f118102d61fe84030802159c33080b4813f02cc1fe840307fe0f844418f2f1e1a233c453814b07aa198419d809f0efa1e0c3c286c509ee13d41bb8350812b0254059882c812b02cc42280b3012a044442c40bd8cee0644060838f0676481204ac0b3012a2302018c0f7006102560598f13110e3d741f5880f02661e2c39583e101663f840c28875113203b4161809480eb0f841f58074816702cc08180bd03e215a405f80d30a420422069c08d0f0e034c42991390312030205fc103016602f42b481f1011a04ba05ec10301a602cc0ae80bd1076148405f821723c2045205fc83b01a6100441881411122223c3c580e50fe21b045e540bd8ade057408180d30166415405e88530a42046205ec0d30ade428c0a58f5d02ba040c05f80b307fa100c0f981450efa12fc29080bd1009050606980b308060ffc41d88310a4217ec89c410381661ffc08188410ace1ffc069905510ae07cc2b890a3029602cc1fe840308021e5c3c084bf0a3e12ca081c0bf01a602cc3ff83ff080207c42b4808d0ef2123424580e50c6a18e444a83e91ef6471a05fc0b30ace12542b785870af6040c05f411981a602cc1fe840307fe0462081c5870af6162428f80d301660ff420183ff225a040c08a8119a146052c25f877d0f0a050208ac831102a07cc08c410383e2042205fc4950ffe215c05f8102821319dc08a4103a25a20aa069c0b30ffe100c1ff8401115a22e42908103109e15ec33b84f50f0e05d424a80d30b0e20dc2b2810882eb1ffc45c8103109e02cc456852108060ffc33b84f50d7e1f8c60b878b0d821004246863901ca2224446410383e61ffc45c80b3115a1484081815d8ace02ca081c1970205051620184010ea9050e2b384be8267100c1ff819109ed04660c78102822b100c1ff8114816702cc3b388b281670464059857b20aa46ec41f40b38266046420183ff0166214c42a88311622220c42588170a4a06441c28f5f09ed02ce8f084990266050c0c785890a3e14e4059878f0d7e19dc3a587e30d520e1431c88a3078a224a0a1d23b105104ce08c87ff1082232c82a853910ae162424a80c523d2203208cc11923c204ca08cc13303e21ffc0a188cb118e20a408c811110aa44e40c4856b0205050e29c91bb0af647a42b581f10ffe0ff420183ff0802050c42b8853102e1fd403f85250ea61dd424b845682871ffc20184010ea61bec58a880d0bd21fb2099c1331165050633b84f48267048442787ff117207c420184010ad604c63a9812f8df62c32090c5390fe502fe0c680be817b100c1ff840101d602f2081c40307fe040a018c0f3006217ba08ec0390046106426f401fa11a007a08dc18709ed046608c85270a4a232a08cc8290a4220aa08bd0070a2a19ec1b740c581d6031208ac08d22c9044e020806b0141044605981870bd104260f88752820b19dc0004103811a1e1c27b40e38ade00ba069c57b0ae2161a062c3ff08023c9410e40c188060ffc33b84fc817f07cc20184010a8a1c0c78540bda34a1d5a05ac4bd0f2d02ce20183ff031e13da056c57d23d9028e03e8393039d027e2618541098d025612f832f0621023620084030ea5022e03887de811318cc7ab40878a064432042c8b514a101de29e811c804f009c03b893b02b6260203bc15102ae26f2013c9b112ea054c526400d801a009a021c00d008501d6006886e80430034010406f801a0312036c00d0f8501a600687b880c700342ae4061801a1eda02fc00d0f5d017600687a680b700343b94059801a1dc202bc00d0ec101360068730809300343834039801a1b5a01ac00d0d6d00c600686ac805700342d84023801a008a00fc56f0b06154c3ce80d7241219ba00dc639081500566da828f1b750036006889f056d003645f8233006208c40068035002a207c02b88ab0056020c13f828b1a15005601a88bf241a00c413a82350462200432e881901c5003645f80350072038c1d083430092003400d801f1069003601882750466003400a82370b5a027c400865d00fa218c174885c803f038c2d38015003e16bc118884d034e063410d8fcd0df6052c0a986df1162206c2ab866d0a5e21fc17188b70cfa378a00dc0e307ca0d0c02483a1007200d400a801f00360fb442681a7031a145c01882750466003400a8231013e200403e8ce504ee338a00dc57101c600c413a85a7001a08d400a801b0f7a2d8c2aa83670d2219142c04039806a00c4445832f100200e490688be807300d445f823500620cbc4008231065621fc17a80e3093e0f8c1b28588806b00d401c83a101c622fa01ac039009a00c413a8233002a08c401a904b063500d601c8059006a005400f86870d221fba02cc8b7007200d445f80e314fa169c00a8f6b109a065c6f888ab083e22da02bc03104ea003400a80a5241a028a01cc8c9006100d645f804d006a00c41198231085a003400f857b00aa46ec0bf80390b0901562bd853d0ff900d6026803104ea08cc1188035117e038c1d080550b0a)) (q (ReplayFast.packedGroup 6 0xbc4be8053030a038c49e894f162a1bec36f8557160602e4044896480a700bc4be811512de0234071894f01d2014c49e821d0df61b7c581807912c9014e82a894f03e603a431c8f1312ca0f64161832d1e46461c18a872d0e020df410c402f805e05b408a80cd093205ec071808d00a60f140c386ed0de61be436e8b15011a27b44e880bb092e492c2c589ca830f15ac54b8b03144d05a6045864e819b045402980e3011a15ac03c80cd01d6087437d86df152e2c0c4308b3b144e28cc0a581138cda46ec29c855120b101e624c80e30ade01e2066c9d913da274408980ed00fe1b6a03cc10707be18cc3268651035617b430b863f084a09b405386211e1201e408782f701be0334022915302d2008a0bac64f0c222d8a029c115011a038c24c899102ea0f144d983d502f6269c02989be82ff159c330905280a72c5438080eb03e601fc24b86d902860b64029417b878a0fa41ef8633059202247f58f9b0ca105d604680e3132212642b789ad09f21bfc36e86c102ea006c4d341758c6626fc03f849702e905e634480a882db00bc08a808d137212642c4851f0a72297452c886102a601fc37686f30de21be436e86e9039205b40c4877714b226e4046857b02f228ac05d8497024a04ac0728a0307da08aa0bcc4990ade162452c853914ba0234319849702ea28fc0b2865114920604345861a82eb03b431c8125091e02e422c847882db2c544f3416587da07e431983e305922bb488a87cd0d6a037c02b81fb115d05760c680e182a63f32017c115011a00bc07091a1017206140838f1302ba27644e8811301da0b0c18a872d0d86322c4f6415d81d606ac0a2c18d1ae1050e10e919b0249049e093821c81c300bc08a89e701c2023458a87010fce1bfc36086dd0df603ac4118a2b07b212640f9857114b201fc24b86d90b4a049416c8a1501720b8c3598e170672185c5f486510c6a18f4354848f006a19c422c84a722a611d2070c115093200bc4f38107147e02340748a5900fe125c66786d9014e280c515863301c205061598650805f00bc08ac11514c104e62b58a96826701747b340e181c22fd2098c6170f2904560988115026641544e24133931202342b580c914aa04cc1ef82c91e8a0e2c19d900504722f62099c08d1312032452a8a3701520e8c3068a1e826304545228131131202347898a3705860cb41f083eb09723f8452a8c65143e0e2c03e823b0676097c14f8c370e3504c61f5808d131227140648a550ad62a5c378873b0dd21bcc38e86ed0e821c940a883db18a228dc7f580a9143e0e2c03e832f0146097c19d91eb0542147c1a886710c0641f2097ccbf064d0456530808d022a04bc0c289c4825f27d44c480c914aa05445cf8fcc822b023452289f5019229541ea81151661006e196801a822b1bf43a289f503e626240d58b9f071e0cec04783811bde097c1d18a1e8227274419689d8818b48b413580732141023e37d86fd0d661d1483b408d924a031448883df23c2239408988ed011e2cec37686f904360232047c14b02a2054c48f892f0736023a089c8e520aa061447d81ab020e24640c680ef1ae1031649280c511da045447d811312320f148f0891f11ca04660a8818d1f990456071893282270314476856b07b2249431c84f9197a102c37d867106561b7c3e98905040e0e8c30b8fa30d4903161ec892520aa061447d891903e603bc27c82c3197a18e437f8701075a0dec3958316817b41bc10d40778ae201da017c571005d02ce02b8324811b3f7c47d402984a646b4014406d8cf619e4015405b8166230405980bd016601b446980b300b607c420184010ad6151438185e910b20fac0598397022901b6059806d00b607c420184010ad61514046870304362162036c0b300b6203c2b580b30802100c02d81f10eaa1bb4923888700da3f7c42c406d8802100c059805b03e201b409888d280db02cc200840300b607c43aa86ed00da20b42a2870310f22c5442c406d80b602cc064806c811b02cc02d81f107fe10041af81a901ca226431c808c817b4784416406d952e229a02dc0b300b620b405991e11181016e059806d10b2016c46780bd114e473446040bd8ace0ff420181570cc213143be81f3028901b605988c101664154422405b816621142ba805b2146230202dc0b3108a01b41ff816f105a046405e820b0086016c03880651ba206f467f40bd816602f442c8845023205bc059884507fa0ffc06b880f01d603146c18d85092a044c0d740bd8166211408c817b114e05bc416806d0a3e04bc05e88d2825f082c0bc80950086016c03880ac823302cc42285751eb6230208ac0bd114d040e2be80490455037606580dd0045034e2ac8474816b1bec10d40b184223f141d883af019e030c06940af82da05849148021034202440f340958afa12942ba81f7044a3c7c41e8049077e02c203ac49d027101b608180950166234c0368075015e21648f0882d03e602cc201840104360e3c37d88a71136349c46740af8716319203ac0b3118101b605988c1016601b442c81f300ea20b444180b5073214dc7224075816601b442c80af119e01d40ab88a701923d7440740af9fc602cc0368859029601d4467817b16d2229a03ac1f3080610042b3911d015d01b6059857d00da052c460887907d601d44168227119e062405786e70395) (ReplayFast.packedGroup 6 0xb0c11d838d0ea10f361ea82ed865608ec161833b071a0bb43518750819f0f7c06742778726379c6f782771bb90b96172895e80e33e148ce807104450ac625182b087931bec8ec40318a2e0ebc2f780d7006109f62c5827c85cb0b944a94141893a0364319881d06ce050409f43c381ee4284033813c877f1e345d843bd8c6620741b080d92229057e19d815e862715cc189424f8ad2093a0fac51f03e90d861b38360803f126c00f4043a472010c87243b586623842147c3d104760ed2146c28f051a352213fc27f05d50ed61c6834e86970274863428186763434586411d97ca3db201cc6a108ba1422005c2270446154407f80fd007204740f381e90016275212bc0bf02c607a2099c5330265057e1c68fe48267129412b40f983e2083200cd08d00320664099806080330fb405f822702be00642a8834a80eb025c43880fb033a066403a40b3850202ca03ac06f00e9024605b809101f201bc908802286d7185458242998f1a0ed435c409790e206740cc80fb07da025c04e8298816705ac18f80b3054a199c1b543b79d5234ac1448ed4859f0f1c31140f59b22073a063c5310f2902de16780f508be031c05b43b58bfa14621cec05706dd0e6621d8efa872b1a2c1b5438587da2ccc111424b8132092a14cc29907390dfe20c8f6c86fb167457f42e985d243821bdc63505050de67ae802e812304f409d809100dd0bf604b82fc86ef185c34e436f8c9a193c18bc611006908ae848822a859b0dec18b4251a4360942165c49d0599059e03280a4826f0b2c09d91df027d02be29b80ae806300c40b382230efe04da080c4591e1d003e15c800f020108de8c6823686d3127406c923906cd0b3606c86331cfa20720b8c3e306d1033e319849d23b6450c32882cd0c2218fa061c537013d01a67979229019e030c034409f813e05c404f819f012e079a01dc03b1fe50da61d0853b0cda0f2434b869d067e32da047c1f3031a023c10c83050606487202dc49d00b50d9e24e80d90c6621b440e4365893a04f21b1c49d01ae04ea08ec573023909f61f583f7076609f21b0c49d1e710d7e12a8ff1243e468c324435b8c4a2f5a1acc14b041d02560188094821707d4085434b876205220fac34b03ea0a9a1a5c443089e114469e43499a923bcc21e8d3e821734ec6a340098012001c085432793a60c9c4f04345850e46c460b433d9eb2296a19cc5f500550cde2818ffe82fb001c0be42b781de0ada04fd24f02c2027a034c0610a92151c1138225077203dc04f8069029108361e882c30419062e0c584de832704240c8852303250c4e0378312866b0cec5074333832e1f545864329a3ae1f92193c23b13990c4e23b84790832117c011431188ba1ea2177c523229d095e08b924e841b18e48e440db85921f1c1f380db01aa0834177815f04ad0bf6048802285df027409a42e981da03ac4a242e78c26015a024c57d00910b9631c833b1fc90b860138b3a856f0eac18b42b592fa0a0e1418b0c8567184c318865085631984260429f853e1092156c02104250a9e7738eff08963522151cf8306de245214fc8250bee3de4191429d87aa00ca14dc5350b110a5e14b8a9684df31341374299859e008a14bc15115e10a4e19d81b0851706440174287832219dc61d4193989a064a142c1ab1ba90a0e38087e7182d0a061e083b306d109fe1d5834c83630e440d8427d81f62ccc43842798aa21962137c07d07220732134c5110a0a1a4a131c6350c761aa4031908083270e3c0c9424b84960afa12dc63d1d11095e07a80f90045094612f8312847f3d941dd91cd047d091e195908e847f162c11f424383e21bd492342418d4e000211fc3e101aa0bd486e915c847b0cac794423788de192a115c22b0a25021e0eb8086846b19c420641f787a607da0e0c2a9164505de2dc82fc821306441c2410382a23f32068c6390d52122c33880d08093012411340958aea15f404a80cf107903062be81090182033c061809f00920892060c57d021205dc0608049013e040a0bbc3e502ee0832081cf1f0776070441e40f1a45a03c408142338ae6105c26f423184da47fc2f98648845f389c2d98e36845b151c81241039856040a050c4a5045e08b4050422f808200f426f422d80ce01ac8f6422ba0e214520e5c1cb09c107f634d81fd0d3908a60768f2284434504289421f80fa308a105c64f002218fa103d015078507f62ea806c8247029c09141fb9e96414a0fbc33b02a240ea0fac455089234e20f6c5490a8e19ec8e8869308463e420f2c0570c6618b43248611005504c61cf8130838b07140f0c531214e070e298867b03850756308864516c5045e0cf857d022d037e06f8fed1109074e01c84e083a307440e984330bcd074e72d844d19fd07467258e51088233f20e5c549223102b629880ac839349141b686631dc1071630f862c83871294031806d082e44ba0e0c54b016d06f62558658833706840cd41b98afa0fb478f8227034601720d8c25f070106b625285730ac1066e0cd8022832b066c0af81e88327055c0e5412f8c2e0e9c80a869d025e1a6a0c3c617074e091a08ac49917e100660cc815f003100be08a86d1005d05ce0b981e881b70f9c06d416d874a319208ac02f23c22982066c3e1074a3f6a02dc63317e1001602d800480f3016c2cb405380b61aea017c115011a)))) (q (q (q (ReplayFast.packedGroup 6 0x1184232d1e1124d118647e88ef11ce249c08c8921073611847bf891a88c30e6c17f858b120e097c1c8818d1c4648846e7445f83563df222ec0eb064d116e74586a31d19116612f89ae889700dc225445787b228b2225c0c9124d110e4cd832f135d10ae52583d3137510a607580ed13b5108e4f48a4b1376439c52f41cb894a19e433281ca834b03b452040f78afa03dc0d2441d9ea207da15bc9d320aa066a0d8c2b70361102634a85070d39005600a8a28826b07cc3a782c11f610086010813487ef33e420e8da286db054405d8da3063235620e9c3ed249a298429d81d302e61a0c082400b8a760fb4005433d94c2296c19e91c481bb15dc1b689bb0a92249c0648a4b067615cc52f8fe71ac22a0c37686f70fba1f6c1c7817f12fe189406e8a610a6e401c3388cd10d51037652f8a4b01ba296a1b6c92713d215cc0648349949626ec1a1ca5f17da358219bc33706920d0c1b68d4084f302a41f483f70762127c8f486890d221a3c32786510c7a200c13c803485a300ac168425384a6400401f813e84ff0f4413f820882230064088802e87f33fac507439982a6294a199ca43066628c2144c355124d063e52c818f136d09ee1448eb104f63a6a144c295051239ea1b6c3490872353a1a4c3370686113c21b8d428687114c2288398866f0d247798455087e3bd2134c549220507d61c68972801314e47e18009083507260fa81c906da10220fac1c903ea111c2178d4283eb34f421d8ee28147152c8524029873e1a6a00ac0150146066c01484b30a3e14d429c89d10562273a014c767033605441a181b3030207d4517818d071e366c0d592410051063e0c78fcc83eb245c6b040a3802a066c08c89d2802b066c00a851f014607d451a8337145a162c13e80a91402288c1c5825f067628c42928a370afa12941fc81890c720e041c487430ce21ce428981f72282196c1344337922628c40cd81510a4a01fc51b857d145a0e3c63a83eb185d07d619d838f1fcd028e2bd80150a3e1ff2014c90f00fe31d200ac0e303ea00a40cd8151068628b42c58a010146244c13e80a914460314348825f06be00546dc41f580520d0c0d9819b030214e42988a31146e28b41f5858b1402028c489827d1446031419b807104be064420f8de8814705440518b3a8053066c0a88343036636ac0c08121033605446d58a2d068606cc0c0819b02a2162c0148a01072607d4489807d15f22cea0fac58b04fa02a40628bdd007b00f45de904a833726840cd81f5131604844d441f59342108c10b81f523c224da0fac98b134e063c0cd89a90a7247a44748fd701d61bfc37e86c10d7e07d44d1419b9352066c071898a833726948f0819b085226720cdc9371352268c2b791cb134e063c0cd91d88853269449b8423134e0f140c9899e8847108c24c89a888470a6c4d4427f8de61bc4391873b04fd10866d28cfb083b1d746ad43e389321942175c3d105860cac11d872105d5084682a88fd03e624841f083d5083a239c7898211122624c433091c70b16246c1f18906883b415447e83e1124206348e3891b0b16241c1fec2930e921c048ec430b861608621e3c38f0676198484343ab8cee18e479183ab1e350d2e0df8dae868b0f7c5ec4325867605447fe430d8b92173c32842a784be2902140ca4110ee2cea109ce6b09de396a106c639068903860c780e083eb19dc2a141eb8ae23cbc01141e780ae0f1c192419b8dfa1afc0cd402b8d3e1a8401541a1875e43ba0cdc4a30a4221a20cad0571c81060e530812713d20f2c520416f8cee0a041868282824f298403a8a4106d2292c4dd81f1041a28b206ec6610a42060a066c49d0085032e74f878d1d71010e43380430695008e00c802f0a6e008c06680ca804714dc01140cb9e26292c5168577003200bc29b80cb249e493426d9029075e08a4520821307fa03741d390a881973c4c093402382de2f141088fc5155e0ec402380cb0342008c0cd806b032a1a0c659412794be27a45258a2d0cc207cc1ec8b150df61ce43e9817f0c4a0cec14786b3142e0b7c30b82db01d607ac09341a1a11a079c80980cb033506560b78fc50a6606540f481a101b9042e08581f5083a0a9c2238ee8883b114c87f4417945a42fc5254229992a249a0b6ca2d1e66249a066c5790abd00ce52583d5067607ea00cc6d1006603340198927003227a40cb80eb043a1bfc37e86c10d7e19dc2a18a5a80ef0e9c1bb40338da2478486f8a4b006601dc1148a4102da00ca114c03302da249c33b8f13145a0cb4161822880671b448f089e9124e290407481f307aa3c4c51682c300661bec10e44158d7e121c27e4413865a095e1618f2283a70fb4111822701fa03fc2a8854703a5036601a802b0c26192a044c0d9011105ce0b98256812b03f47b34031812a00c21ffc3ff11f104ae198812a87fb0f441a18a17041e08ec1fe440d81d6050a205c5310746185c34e869b202a19a402f804c880f086c0c68b50880b3154657869b0d2a168c2cc907288072a048748bba88033ce4708433385864702186c30d0665028e37886e901450ffe07689d684870b0c121428183e60a02199c33b066509be13781b087fb2efc176420fa002469c10743f987d646221ced00d0f9108ce11990590cca0e72011c19b245e008a1f2c2db1c2107f600881fc840b300410243e38676) (ReplayFast.packedGroup 6 0x64e293801e80ff01fc00f40d78932064c0c78f132342035c82a8571030a472c08382e9005e06ac6bb8677032e250c20989448327468406b90550ae2235c0c291cb11ba0f2c017418f892e007a0bcc881003d05be1f382fa82d7044c8c0864e82cf04ec12281668217042c00f4033949619842b3838b02fe00cc3eb84170e763c4c41989ba829b173c7e141479fea41a418f4127883e007a08ac115024203240938fdf13c104560648a29022a007a093c121162a1bec36f80c9024e2c0c51441278c66155c05c81a11fb104860648a4a822b032403f81b3021a292c2c580a702f2283a07dcd1105c63322041c083003d02ce1be8bc080eb0cdc00f4067861a106a010c27d00ea00840d480fb10e2140c033409783a2007a033c365029a019a010c021237a02cc4bf4021835221c48de80fb012e06640ce8021024d02ce8de8871031206a45258a61021219dc3a487890679019e07d83ed00ce0e7c12d816b03ce199c059406790e2019c04b80a48227072400f40e18192021649391cd0422249a013c99b136a08ec1e882ff00f62c8c22c840305d9007e0138a5b01c214e4089865b01c2009c042892314b6007c0c991bb0aa215ec82c83d702963c72089c01f032615ac1ed80e1004e02144918a5b237612642bd83d70df61b7c3e985570d4a02e41ad40e1804e038412089e281c3009c0708a59004e1042070c02714ae128c00f81930ad207c433b8b0d032e0a0c37d86fd082a1d4a042c0270226278c070808514b1044e0138a5b0af6127c089892914ad044e0138a5b237a28f40708a59241a08344bd40e1804e490452d408589d2007c0c9856b004e296c24f920d12f6063c89480e10296291c0e08a56804f0214089802723c2007c0c984b90242051a089d1cd004e02148f0801f0326044c0a385390aae02e408a8a2502de12640424115810a007c0c980bb23d22472089c113004e007c09c81928227473408991e112ea478408a88e3003e064c0138d611302021424c8557160602e44b1816f8c662f5c4944115a3c2007c0c980271ac226041e9808504f2126c4b6900902de260a089c027010a478400f8193129604e459d886113ba052c08989ea804f045437686f923c2009c4ba91e1097207ac4a54027810a045437887810dda1be48f0801f03260bac58681f713ba0f6c1f59139024206240138181149a0ca4177824f07161a8c1fa834b07be162c506921f052236820fbc0850dda1be41758b0d0f0a12e40fb8539050e27aa0fbc6f10f0212e40fb839b0d3a12e48f091e911ee185c05389c700fa13a40c882e083ef007c0c9865b0cda07da175c1150622293c25c82ea86231ffc04242eba3c2293c1cd858b143642bc22f41f7849e27aa0f5c1eb12962c5447141eb810a478413c84f912d9045604286f10e761bb437c91e1022a07ac090853923d21d0437c87ff005e2c34084894a822b0cec04291e1003e064c3308fe708ce07dc1c68625022a25620f5c08501c61ffc4f58b0d14c502168f0801f032607c44c2808514a20f4c0f586ed0de23c4437c873b064a07dc19d821b0472196c33083ad13de299416091e1130a29443a0810914ce14c4252857d003e064c1e981f10ae60d1426e833303c218ec314831083d7007c0c9808514a2478409c898482f30cc467c4085a3c2261400f819307ba43144f7818d07360e5c0ae8fcd0772306c532401f803e15dc851814b1eb602e40bc8f1314623d7404281850b16290c50e838d06760baa0bcc01f0aee472c1bc8677000212640bc8588803f007c22d8a56803f09044f18a5b03d6126c2bb923f14b217bc0a58037148e159c330885f07f6007c4bd445b94b6483c0f543fb94b614e429e8a5712f6159c42f424181c6296a0f5ca5b01c610440178a5b124607ac4bd89e307ae1bf43a282410ce20fec52b91bb0a7215443fd8109148d09064f18411005e090414144118ffe296a1ebcb1513c50e661d48cfa870718cc1f140278296470c01343298a46054c613862a85c306ac1c88ce8838315b429c82690fed069e0d3893f12f2056c4c341a793860e644da41939382069c4df81c113620b8449d832923d214e40c989bc8653270425982e1127626dc2c5899711d601f405381c113620e4c4e08539137a009c0c0866119ae1a3c66f42e1a3c226da0e0c9b707ba069c4df84b907363f6c4c683cb1355069e4e08535138215e43fe408788220c8a012c0251f4e021c7bc8336828f07fc170408780e6021c35c83a30b12296a043cfa70bf2193a012c08703ae0aa40a380250afa4034886414780e60aa404381c103ae051c0d381a9014d023609e81af0119021e7fa8fa7010e01cc2c48a5b07460c86138864e810f3e9c19b82a9010d0846108808c80b314ec30b80770f424054334805900990b7e1e988cc811b02342308fdf124d02364938461097211844898465065219dc046857d11de239c2b5867107d60f5c0f8892102a20cec1c7858b120e08ec19287370e7a1cec11387410e9e3c443eb818907020b04161820904ba246c16c82df0642471c1e386a50c7a0ec4498865b037a19ac01a845a865311841f5891308ca239c477832912360f14490846b071e0cec1eb823b064a1cdc8e387dd0e820ecc3548fad07050ca62c58913120e0cac161825f065111ae2c58906865318e419486a888cf35847a3817e88c3)) (q (ReplayFast.packedGroup 6 0xae82a8217135e0cb415b4017813602fc00b810d0056303c0708398805b01d40898539083500ae05f8499035e00ac8c087ff02d100ae3b3810d0ffe00bc05f802b120212640d780cf005a026c02880bf035e168c5ae869f0c4a013c08689010136005c1d4833f0cce022c327811305a60c74238887d0f9a0d5c10a83cf020a0cc410f8960820b284c4ab86191329022e348868704d21962016c0bf093204340d7865101c6432c016822d0ece2dfa015c0bf093206bc04d801700560ea43ff8383011601467208e43044233ea015c499227618d41c185ed017e06bc00b810d0ffe0acc017810500fe014453c802a80a304343ff802f04fa01fc05f8499035e026c028819119d21a44678402b863a00aa082c957065e25ac0b282831291026e00b810d013603f40828957065e0cc44b5896109321ffc0b2913b005e0dec4a44105817e026c00b810d020a14d4017807f005a15ec0d5819119c1033e1b782e7019d00b62b7802c820b12cc04d40518ffe038c02840fd82fa0e441c78a0a819f05ac327830d00ad02fe0868017014d026e02c8f94802f016400b84b2812f066c198899a80b34784005c05906aa0e9c08680e100b2292c005801706aa025c0a58023067629044f480e9216210ac0f4818904321bec37e86b30e8a185c180854f0d35025e02c800b021a038401189e9050226ea02cc00b021a038401189e91376292c1a1810d01c2008c4dd800b13d2005c58a86fb0dbe2c0c2ab8b3b145a02e40a5863305f204740d08c59074e016200bd1e1002d01c6238816a80c3399400f8e4c80bb0af415f8ff522a6025a02ac2bd057e00d67fa819c802f14f429d810d0016038401180170a6e00ba00bc10d01c2108a005c05523c2005c31c810d001608a41448f13034a26ec0648617074e00d401785370266081c1248404806b305c3f087e50dbe1b042ab811f024e124200bca4100171b44005400f87da067c7d485372222045c256805c801704341f684db001e478401780351e9a0b240678061070a03fc00586870209002e00291e10016005c8498104802f007450b400b800a24240058f77002e285a030c4db23c200d47a6810d01c200bc00784db07da0b2406791e11506390472284ef09da373c00090931e920184322820d1c85018672282411c8d00d600784db0c2e0e9c01a825b1ea500d61d3861709b60434017800f07da03f401a82c9030e033c030817312120df400c4035821a038426d800f025d006620d8032801f136c08680e107da00bc8f0853b00e20ba40078a8305d6076c34481e3000233842798cfe801f043426d802f003214ec1f6807105d247840708617074e0bac0c7812719fe395c0ec81df0136088c11380bf1ba215440a483b106820a942a38553001e11ec80b91531496397c1a38e14801f18cc007826700690a962368ff305920dcc17b82a51c490bae0938e4085d347840408a17074e081603d8617057e454c1748e51040a396a174c24f003e392a14dc007083509fe84b88250279084e6a58f01049e3bda004c56f09361cfc23c85cf001107de12f808319c9046e13184a3032e049c08d821c83cb07940fb8309060a37b20fbcd73060e35e20f2cde51bee0c3c6ba41dd8586476490d923483af21f485d87350e7d074e00a896681bb1a7434d80dd0c9d057e1ed86a50fa21f6437c8f1110c2086c0af402b8c7600aa0b6c1930106195a0afc9e50b162794088c9f31392044447c8499225a253403e81590c6605ec11880a7193a275a0acc11111f227cc24c912d129a01f43ff89f1139e0cc41c8815f131e02ec58186f302b22d220afc111030a275c1ff83aa82b304440c788f88223044405489e4822304441cd89e4822327944ef89f3093e09e42c489d70b160a6c34889c913e2193c31a815e81cf0f6c1ec819a81bb195419c40338066396c73581f71ca100ce019824105d2392a019ce5903f6393a005c2131bad00161d283a1000a02141b38005010a0e2c0058021074243a45168a4b082e27a422b833b1c2207cc06e8a5f0cc200cc16d875081bb078c0ee80b7093a0bf4254823280170bac1d08b2321d228b4520841709e1001617583a501ba28b40028b2314820e8420b90e909e100161d083a501ba28b40b681d703c60e2c03d80231496105c87489bb017622f408681b30ad609fc0ac815b14be002c4f486db1c32372c0738005032e1e4429440dd82da0e94175807b01ba0a9c59240dd82da0e940eb81e303ba03240118a4b137604346d18dcd02b6297c0e989e9032e00bc08884a501ba137c27085d303c905b61d2810d03ae07741c5828902da037478989bb0192292c19d8fe714be074c4f48999005e0444636866903c90bae1d28a16803f113400f42e98892007a040c081003d0b8e207801e85c3111c00f4291888a007a143c451003d09f6292801e84c7148400f424f8882007a122c43f003d090621e801e844310ec00f42118872007a106c437003d081621a801e83f710cc00f41f78862007a0fac42f003d07ae22a801e83cf114c00f41cb889e007a0a3c3d30409033e7c081468113022406741118a62072a034c069022100c63ce8030807704b401d4023821a008a0e8c5c91f85072631e826283830f540fd402b80561e4a0bec1f512ad004e009817c835327a4525897f023226ea0ced1530225066680e84a50441) (ReplayFast.packedGroup 6 0x6c4a8897f20aa24fc4b380bb07b607c44bc833b01be048c4c381a70cc205fc85e86ed0de21d3c39d82dd06a5048e00d895112f20cec4bf9055127e259c05d856b07b603b492382430de625c436e840b031e2574607812a81bf006c4a8833b12fe415449f80bb0ad60f6c0f880ed0fa21f643a78f11058642f41048971130e052c252853106fe06e200dc97f020a05e44b8810d0036259c8e686330566063c5f880df04620964091895c82f305ec2c583c512ce257479c8178832701fc13e81ce82af147c0ab415b87460dda0a1c047027d037600880dc820b478424e80e1010a07cc10b8495032601fc58a86fb0dbe04140cd82c107760b2421486d9053a28ec19783f8820b12740428193162a1bec36f807f01c212540828a29027210341c79099004e02e40a5915c820b0f6424e8085032601fc07081f3092a1b7c0ad83e1020a1acc5af8331065a0cd40a183e91fc1050e19d8a3a820b064c24e808507b21b7c0ad83e100fe085c24a810505b2471c2148142820b1274042807f01c2085c24a86d908520fa41f983a30209064e24e80e1010a07cc24a897901d62c541ea833b0df61b7c35982c10336259c0c986d90b16303a0cdc63307be2c6417d8ba3004d064e04283310b1625720c8c2b713a607fc25c8014830f101c4f441818c7229020bec18d13d105e60b583b482b7009c05e820082af01fc0e7400f81c2292c070800f02f2297c33080fb07aa25fc0ab833b06a21cf437587370fba159c1e38625010a3f9c4dd815517c218d4354807f032603d2007c0e102f20214011802702b6292c52f833b1fce2a0c0be800f005d056e0708a4b01c20214011842b004e297c6b0815b0cc20cec3788fe70e760e2c54183530c2e05f411c8405005d05f613182b082f303840428179069227a20bcca4b14be19841ea8085004625fc0ab89e901f6086c19d903e82e72e7c142415581c605540b2c03701c1055607181651e2605520b5c95d02d325e411d896682cb15dc789820f20aa038c042801702c7105c70841598aea3fa41564155a0aa00842258a17145a29041958a4b082e38448d1820f235a43a48cf8575076e198452f40bd817a009a04bc191012d053e71b8e35041a38ca0a4ccfd0522341208fccdd0422336208ecda91b5a079c669410f823a043c17082911a65047676b8d31003e3b7a07cccfb01f2390a087cd2d03ce3b6a07cc2e11c7d03c61708e5081d338241708e0281cf1a441ca40cf9aba357c1108cc680c30184680402d805a033c72881f51cb5033e14882111c9503165208a2d0656285a05ec151022902d6093827d09f5009e01389ba812f09f403f81cc81233de403a408f894a14dc24e809102c608ca03cc19700f21e3c3818b0c80f3128c08f405383e61f843f187e70d661d14380830b070100ae343868d0c2606f402b4027811e26bc01383c51369009e19d8027010a023c4d78021132642c41f4802b01ce066c42191e1127e0e3c0c680bd043604d437d86fd0e6e1acc3a282c7058a0e0433a80530b16266a029c38f067608ec1478261069a01e40aa814f00a5023e015819b05fe023c4da91e1127e025c0878992812f0cec0f990610169023e0478993216200ac0cd82c301ce478449f821b0df61bfc359872b01de18e41668cbc811f0bfc015819b07d63c644cd80c5047900ae8e691e1127e3f7c4c989b506760f541c791ef135e00ac047899b074638c2015c99301f20ff2013c02723de032405483a5127e066c4da83a31336025c03e823b019e3842013c027019226d48f0893f01d2264c1f589af067604347f5899b0886116403e802b005e03c468b8c710c6d00ae0c8827d04dd009e0748993135e03240cd802b0586478449f8315136a0e3c015819b07d626bc19d810d0e4e1ca48308745180a04241d1802f1336009c0788c8681d303244da83d523c226bc0748217019226d419d810d127e03e41c7808f1b9a2fe46bf410f87d626bc16a83970b1626d44cd835f048d03ee05f897e81f306344c940d7822a26d201dc11d12c100b672b8e4d03f63992004c00901da12642c480a901c6035c4a78935239a162c34885390d12049c4a389410706193c0ac81810cee42540ad8dc4801307cc00480ed005e09e4044858b239a25bc4b2895b079a25da004d1cd01da00b413c8009079625a2016c0ed0932162405180a901c6162c3488127014e0e0c1f1864f03ae18bc84a8113005a11c400390cb021e09c446d88d904f603ec18d40098112162c076827900120f2c4aa400981da126405181d704f202a41c5858901c6035c348800904fe0b941f184710476044c01d860e81db03b44b3898901f225c41e2814881f30f2c4a883eb20aa0e5c49f80f912f105260b280850292415449f80bb0b1625e44b3895d04760cc470890011ab105260b280ed029225420b2c3e9072e25e419d89890cee03b44b383d91eba0084858895103562e7c0b286350e3e47241c480e51f9d059624e897912ce26243278127053e185c8d1895d0476377a076c98907be47340a0808501da471c4b840ed8c7203b460b877b02f105260428967042e2e7c0d5858b1b9a0cc44ae412f831e1b6208fc263024e13da08ec9390176238208bc3af208504160678e1108ba0c9c094818d1e69033e90f91ad21d2323a05fc38f1495026e08384291afd022e4ed832f1399))) (q (q (ReplayFast.packedGroup 6 0x16a434a4001801a001400180850002005c01380c100d214fa000c003010a00148e6800d00421a44308861704da0004011cf95001e388a000c003010a00343428001000a4734061867714c1005e0018085000a473424e8017018609fc0168a610032106c33b837d0001005e00291cd12fe00148e68a5f0006021400291cd002e3e541c5800d0a7e03dc010851f093a054c43086ed0de21f7437481810d5203d432790890409005e0068003010a0f6c00291cd0a3e12744bf8a5f02da195c0a98a1700f604741cf80f906d640ba006c005001a12e400b40198082050a006c00d0742001200bc00d071600140018085093a008400b8155004e003c4bf80230cda00643f087e30dbe1d1459d8387029629842be8c6d03da082c3438198804725fc0068017142e055401383db071605b452f4019800a19b400180850042060460b86a914c219c42be81990d25005e1cf8004801b00140018085093a008400680170496008c848807501261fa47ba859902620062011c003010a001400b800d0572093424e80dc802f00340018085000a127400b800d00060214010849d0036008c0fe842c804700146098a16803742445918074802f02cc06e400d8006021401080051826185c0aa91b7004e07c41ed800d1f2a027c530801704c608bc71b8e2714120c1c18083710eb2305a00bc00518263e5400aca5f02e21812007c003142e021401082a6801b003c0068e44801f000c042849d1c8500361068287032a33ea002c0050006021430b849d001e003409e813f057a08dc15f400d801e000c042800d01ee00142c58617093a027404c80fb1c8e390c0e582910422391471f8e410a62481c882400f8006021400680f70afa127400782250276068c037400f80060214002800d001e0264079812d00920ebc28b8014801f185c24e813d027e01c45f8400d80060214002858b0c2e1274006801701f6003a00bc00d00060214002858b0c2e008404e818301620172007ce471c86079c1088cfb212e3902006c00d000602140028617093a09fc016800f083600c400a84710ca100560018085004e15ac0f880050b1610ac1d3849d004204fc157881d03a6290452582c3202225fa007c0990285003600285990006021430b849d0042082a002c00500060d9c04240058006021424e8021000a03141298162800b47840018085093a094c01083c304d60554054838b03a600145078a3b1f760cac7c8800b8d22053a002c155004e001400180850ad60084123823b09ca25c2002c003010a0554013856b07b607c40108a011412257416190108007001400a8fdf0192002c00680590036035c0018014801b001400791e10019005600291e10192002c002810d003602f4007801507be471c00b89cd011601f41fb40178192002c00d80d7004e2fb409c4015801e002c01380c90036035c1e98005001a2d641f481390dda00541c78331139a0cd409a400f8b160012006c00b003602f406480d7004e04341b683f700fa2802005c00520aa002c214810d020e47842c5801b001a04140d78c7d02890036002858b20aa002c214810d020e022c6bf400b830a00160068a170102002c00d80c9001a2a0c00b8e31000a33e2005c00b13d200340648a8302aa285c08681b300fa02f41d484208017003450b80eb001e002c040812e801f006c58a86fb0dbe03245258139004e03ac0068a171e2628b40c785a4801b003400780c900060482007c10d001a038400d80bf001e147c03f8186801f04340068617001e00bc2cd86690d26070c011402f821a003c2b9800d01c2006c05f8617005e1a4c32d803300fe27a40c7818d081a330c05c835880670434070801b004e035c2b5841c805f185c011805f0cf2013401c402380360434017827d02e5003630b810d001e14ec1d380770d36158c32d866d0046009c215800d0c4a15ac35287d91e222cec0a581ef235e00cc23480dc801b0434007853b074e158c0064039821a041c2148d8b1b1209040f58d85235e3332006c10d001e14ec30b83a7202a0134005809b0a76185c1d390150d3619240998af48007003437280a7004e043482a800f0aea055430b80fb03f2006c04b802f0afa14c425280390142052c6368bcf000602aa006c0a7004e043482a800f0e82006c084802f094a14c42be857502aa185c0fc818f014202b44118095000602ac15d82650019000e252800310f63c3c0c58558815b12943bb87dd0456290415d80d100060402055c2bf05761a0c05540398a6215d40fc807f038e06240f090a7007202b2053c01b021a07c40ff811502a20f6c2b5813906760e3c16f81470dda1bcc3788fe70dba1ba406f80a7145a1d3c16b836c814f196c00d8115071e0cec0a881f1021a0fac069849500fe064c0e381cf005e062428f8c6902b603940538129024a2d6405d874f01fe2804160829903aa1cba069c18f0e82196c00d8115071e05440ff81f9021a04ac09180bb146a04242b9802f0afa055c63684a50142034c00984dd00fe2a642319105015904ae08683191b51048e0868d691aae0e8c00984e700fe332a06fc01b022a04e437886e9071e05440fc810d01be003c2b9807f0326071c01781890afa12940e240df8036045409c856b071e0cec0a8814704721bb41ed81f1068a0b048e0401b803625444bf8fdf003625444bf83eb072e) (ReplayFast.packedGroup 6 0x8ec42889da8023002c007897112ba25e41e689668017003c0018085093a00040088015000a47841e2818501da25744bc83610ca2050401390b106760e3400e896702d215ac33c84ab1c22002c32d86a30cc212bc74989870d220c4c0099058802b001400a80110006021424e86510c9a02a48e383b10055005e00089cd0232283a00ac1b3001e00040028b9f078a061400a8027071e15ac7cb8297010609f450f40118006021424e800523c20044076800103562e7c0c280270ad60f1400a838f052e3e5c14f8287048a381200ac00523c203b40008b9f14aa003433b86fd0d7e02d2008c003010a12740028185004e0f148f08625002e006c346864f002218f400a401b802e0e2c0018085093a003c00283e90c4a013c00d802102ea193c1e083b30c26184434384a705a1008600b838b003614c40018085093a003c0028185078a478430e86410d2601b418684e3007a042a00dc00f000a0f148f08185034e009c59d86ed0df2189437b87db003600342b583db07d2000419d83c7026a044200dc97902fe261a00bc0a9000900562b580010cb6018c0af898708ce25e2007c58b00090036000821b13c1002e1ea875105b60702002c003010a127400089e9000a003c005800d002e12c400a821d01ca02340028a61000227a40cb8003010a002c00680170962005424e821d01ca04ec05c853b142e0f2c5208677001e009c2b59097024e006c60b87e10fc61b7c39c86bf040613f40a584a10ae60ef482c8561145a196c1478a4a802b00044f4800514c2065c33b800b0dfa1d1400a8a4b15063c9a00dc63501ca12141918e0521263be200bc00113d20014530807914bd003624e809d0c2e1af40069216800b002c00180850a6e033400180850016003c00d8a5f093a009c2b5800514960da4541833b0cc2005a002ca170006021424e8537074205841f882cb000a02dc17e801d077e01d200ec6130c220c5c02b82cf01b10016516800113d20314520800503ba03bc11a8256803714dc0018085019a06b4001808506d2127479c84171c22023c062400f8016000c042800f0f3a297a007c00f0016000400180850ace127405785370086292c541833b0cc2005c06d87c701aa04da00bc00314960f5400089e903e60214516841704a607041f28750801f003c52f800113d2298400180850046046a007c003010a1e74005c00f0006021424e800b0c2e193c5f8813b027a11c404990890059003e0018085093a002c30b864f0c6a25fc00d800113d2039410c87010fce1aa4338871f14c24604007802703520574016802914be106400b400f8006021424e800b0c2e193c31a897f003600044f482190e021f9c38f8a610df62fc4312800f145a007401b8a4a803b1f4c0018085093a193c00089e903e605fc6418a5f00422902007c00300b60212005c003010a127400089e903e625fc00d800b1f2a285c007801d005e193401880e51d32059410c8a4b07521bec14e80250582468c022816e8063000c1b18084805f000c00e800f010a12740058641005e180409e8087018900be00e80030c82189450b897f0106003c7ca8085003600044f4800b01ca3dcc10c86fb0dfa1f4c3a2816514960ea40bf8c3314be1a9c01288f121d234d2012c00104ee0e7432f401d801e285c0018085093a19443178003010a25fc00d800113d2007410c802381ca0d8a00ec7010fce1bf43a286ff0e561bec3e98003010a12744bf801b000227a4328864f0c4a18d460b8a61003a297c0bf8a4b07e2015c52082a703610076693853107520372007cf950006021424e897f003600044f48027035205747e6821b14be052c37d866d0dbe155c05c813b027e01ec03281870a3e138c00c80a48017000c042849d001600040078bf10c2e25fc00d801d1d763afc6f7900d035610242e680dd002e0a4475b401d800227a44bf8003010a002c30b864f0c6a00445f8800f04ea03ec125821b05061c0453087e707e21aa4338867506ea00a42e380c7002e194c52f8ea11d463a9c1718176801f003c1c5800b00060004042839f14962fc430b83d506761894327863512fe27a40d4801b1e3607cc530801d0d5219c401182190df61bfc39c87d3053a1cac0bf82c114be14c434981c90cb629041a78ff904720bd4516402392fe185c327863506763c6c530800113d22fc431280ef1482086c37d87d302fe297c010c5310391007600089e90676000c1ea80850fc21f9c02987d30e0229040bf821914be039408b8aa702b1006e000817c801f002c00082ab0552003c80681ab004a141408980178a62019a007c00b05520aac000897f001e05f46f9400f800227a44bf818d1bea079c673400b92fe285c005878d1f2a00044f4800f031a005c6f88df30902120c6fb8e991ae9005e0398fa70641003e12e8ebb019612042418ec11d323652005cf951c620ea40018085171e002c7dd800f0002000c042864f0ca20bc417983ef063a04ea005c6110546002a007c651003a1abc7dd400d812214ec01a4005a36e006a000c0050972003c000800d0006021401086910c22185c1368022801f000400b800e8003000429d800c802f12e4002400f800a00043368003010a1274010864f0ca2005c7ca8a17001e47fc7dd801d1c460d7401f873502ce1aba00bc003010a127432780050cda00342988021073e)) (q (ReplayFast.packedGroup 5 0x5c00f89570576344c00e915b04e5007e1468d23052a3b3a00dc14d0ca1006600180010d22194400b800b240e000c00a80190516374a008c06100660522007c00300590006001801b002a448c342868b001e0004054800d002215441168617062e2e2c07e802b1c85006e00080230226109c00d8021002a000401181131fea0af400680010046043c00a81131fea007c0308c79031e236200fc0150002008c0898ff50152003400580291762007c4ab80210035008e0008015212e00b2010c10f0376052468040018006002c0008067008e012c8094001804a002c8a980a9001a00040e8904901ce185c07e80508003008c00b8001001a02a4012802f008e010402580cf0042003c23c8633007500be00580668047002c00c80668043008401188bb036a06fc1108dfa8047008401788bb036e33cc1088cec8043008c0108dc30442371a010c0230042079c6e04005800a3c0c6a882211df9005e00a800d002e06aa00fc4270059006e00d80e9003e079c700403380c2079c07840319a0a084467f402f9a6234bc1088d32805738fc0fa8e408053127402a4027a032193a012c01500163e1421285990535008e08f8cda800b00146a281e71df10086127821119b5007615a8948803733bc675829119e500060518000802f038c00040158a6a0002009c589000100462c38000801f15bc000400d8a7a0002005c53900010016108824f1a99000e24c8001800a473400180850112000c04291e1093a0034326864f0026005400780010016005c0088a3b02063d7401340118006021424e800d0c9e47843268013002a003c00b800100220cac0ee40118006021424e800d0c9e47843268013002a003c00b81f3010600043018a2907aa0e4c12f833b05261d0c3a387490d661c7438082a106060862007c00b001e000c042849d12e218cc18b896707e20cac0b584008003004c0018085093a0034327864d23c2000400d895103e618cc18b83f10021006e0018085031a473404480178002278400589db002a000c042849d001a193c309800f04aa091c0c84015a3c2003c00089cd12ba06348e6800f000227340f9800b1412000c04291e112ba005c5078027047e280464183c88027000c042800d23c203b4009827d093a193c0008b9f035619dc05486870d223832009c003010a4784076849d0c9e002c0078001143e29145cf81ab236e07dc0f2825f0722420c0328deb1bce37a482591b3239a1a34348820d0ba22952006c635239a000c0428f5d23c2002c0078361011200344b8895d12f2091c4b3400d804e002c0078017001a06444858a28801b009c0098a3b04a20032009c001048e) (ReplayFast.packedGroup 2 0x300260054002800300021a44003801100d6009a003c0010d22003c002c00300021a44005801b000a0094018822103ce396a002c0010d22000c328800300021a44012800b0036003400c8689000a1a9c10980150012454c70b9207000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30244 : (runProg 6 (evenMask 217) (s30244,get4 s30244 0) p30244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h27 h39 h62 h63 h64 h80 h88 h91 h100 h102 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have u32 := (R u64 (R u63 (R u62 Z3268 62) 63) 64)
  have good : Claims4 f s30244 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4006 u32 32),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z692 u16 16),(R Z5322 u48 48),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6442,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2626,Z7354,Z2626,Z2626⟩⟩,⟨⟨Z160,(R Z4328 u32 32),Z160,Z160⟩,⟨Z995,Z5977,Z995,Z995⟩,⟨(R u39 Z1983 39),Z6592,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z3081 124),Z7498,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z347,(R Z4788 u32 32),Z347,Z347⟩,⟨Z1149,Z6120,Z1149,Z1149⟩,⟨Z2220,(R (R Z6785 u16 16) u80 80),Z2220,Z2220⟩,⟨Z3465,Z7804,Z3465,Z3465⟩⟩,⟨⟨Z508,(R Z5014 u100 100),Z508,Z508⟩,⟨(R (R u27 Z1381 27) u31 31),Z6280,(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨(R Z2482 u128 128),(R (R Z7071 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4080 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z768,(R Z5420 u32 32),Z768,Z768⟩,⟨Z1789,(R Z6476 u88 88),Z1789,Z1789⟩,⟨(R u113 Z2720 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z189 u100 100),Z4442,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1014,Z6008,Z1014,Z1014⟩,⟨Z2083,Z6636,Z2083,Z2083⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7568 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z372,(R Z4833 u48 48),Z372,Z372⟩,⟨(R Z1196 u88 88),Z6156,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2244,(R Z6818 u88 88),Z2244,Z2244⟩,Z3530⟩,⟨⟨Z547,(R Z5091 u32 32),Z547,Z547⟩,⟨(R u124 Z1455 124),(R (R Z6320 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2510 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4167,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z906,(R (R Z5537 u32 32) u48 48),Z906,Z906⟩,⟨Z1828,Z6516,Z1828,Z1828⟩,⟨(R u120 Z2867 120),(R (R Z7435 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4535 u32 32) u48 48),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1042,(R (R Z6044 u16 16) u80 80),Z1042,Z1042⟩,⟨Z2159,Z6692,Z2159,Z2159⟩,⟨Z3335,(R Z7639 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z406,Z4921,Z406,Z406⟩,⟨(R u93 Z1299 93),Z6200,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2298 45),Z6849,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3572⟩,⟨⟨Z580,(R (R Z5152 u48 48) u100 100),Z580,Z580⟩,⟨(R u93 Z1493 93),(R Z6354 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2530 49),Z7257,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4258,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u27 Z944 27),(R (R Z5738 u32 32) u48 48),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u102 Z1951 102),Z6554,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u62 Z2965 62),(R (R Z7459 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4740 u32 32),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1106,Z6080,Z1106,Z1106⟩,⟨Z2185,(R (R Z6764 u16 16) u80 80),Z2185,Z2185⟩,⟨Z3413,Z7733,Z3413,Z3413⟩⟩,⟨⟨Z488,(R Z4955 u32 32),Z488,Z488⟩,⟨Z1349,Z6244,Z1349,Z1349⟩,⟨(R u109 Z2326 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3633⟩,⟨⟨Z607,(R Z5242 u48 48),Z607,Z607⟩,⟨(R u93 Z1529 93),Z6410,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2579 49),Z7313,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4022,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z696,(R Z5335 u48 48),Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6452 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2651 u56 56),Z7371,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z164,(R Z4352 u48 48),Z164,Z164⟩,⟨Z999,(R Z5984 u88 88),Z999,Z999⟩,⟨(R u39 Z1996 39),Z6604,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z3088 124),(R Z7506 u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z351 u103 103),Z4799,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1158,Z6130,Z1158,Z1158⟩,⟨Z2229,(R (R Z6791 u16 16) u80 80),Z2229,Z2229⟩,Z3491⟩,⟨⟨Z512,(R Z5042 u48 48),Z512,Z512⟩,⟨(R (R u27 Z1386 27) u31 31),(R (R Z6294 u16 16) u80 80),(R (R u27 Z1386 27) u31 31),(R (R u27 Z1386 27) u31 31)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z7075 u16 16) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4095,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z774 u80 80),(R Z5438 u48 48),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6484 u88 88),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 (R u102 Z2763 102) 120),(R (R Z7417 u16 16) u80 80),(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩⟩,⟨⟨(R Z193 u100 100),(R Z4452 u48 48),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1023,Z6016,Z1023,Z1023⟩,⟨(R u109 Z2116 109),Z6648,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R Z7575 u88 88),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4861 u100 100),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1200,Z6170,Z1200,Z1200⟩,⟨(R (R Z2265 u48 48) u60 60),(R Z6824 u88 88),(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,Z3539⟩,⟨⟨Z560,(R Z5097 u48 48),Z560,Z560⟩,⟨(R Z1460 u91 91),(R (R Z6328 u16 16) u80 80),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u113 Z2515 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4194,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z922,(R Z5602 u32 32),Z922,Z922⟩,⟨Z1832,Z6526,Z1832,Z1832⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R Z7442 u16 16) u80 80),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z281,(R Z4564 u100 100),Z281,Z281⟩,⟨(R u93 Z1070 93),(R Z6054 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2164,Z6722,Z2164,Z2164⟩,⟨Z3352,(R Z7653 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z455,(R Z4926 u32 32),Z455,Z455⟩,⟨Z1323,Z6210,Z1323,Z1323⟩,⟨(R u109 Z2314 109),Z6857,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3578⟩,⟨⟨(R Z587 u16 16),Z5201,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1497 93),Z6366,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2551 113),Z7269,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4274 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z972,Z5874,Z972,Z972⟩,⟨(R u102 Z1962 102),Z6562,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u124 Z2986 124),(R (R Z7466 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z308,Z4753,Z308,Z308⟩,⟨Z1114,Z6090,Z1114,Z1114⟩,⟨Z2189,Z6768,Z2189,Z2189⟩,⟨Z3434,Z7748,Z3434,Z3434⟩⟩,⟨⟨Z495,Z4966,Z495,Z495⟩,⟨Z1356,Z6254,Z1356,Z1356⟩,⟨(R u45 Z2336 45),Z6984,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3641⟩,⟨⟨(R Z614 u80 80),(R (R Z5263 u32 32) u48 48),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1581 93),Z6418,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2590 49),Z7323,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4032 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z720 u80 80),(R (R Z5363 u32 32) u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1733 u38 38),(R Z6460 u88 88),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z172,(R Z4382 u100 100),Z172,Z172⟩,⟨Z1003,Z5992,Z1003,Z1003⟩,⟨(R (R u39 Z2002 39) u47 47),Z6614,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u124 Z3098 124),Z7516,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z356,Z4807,Z356,Z356⟩,⟨(R Z1169 u31 31),Z6138,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2235,Z6797,Z2235,Z2235⟩,Z3498⟩,⟨⟨(R u27 Z522 27),Z5067,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1421 27),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u49 Z2496 49),(R Z7095 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4123,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5468 u48 48) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1820,Z6496,Z1820,Z1820⟩,⟨(R u120 Z2773 120),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4526 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1030,Z6024,Z1030,Z1030⟩,⟨Z2136,Z6660,Z2136,Z2136⟩,⟨Z3320,Z7599,Z3320,Z3320⟩⟩,⟨⟨Z386,(R Z4884 u48 48),Z386,Z386⟩,⟨Z1213,Z6178,Z1213,Z1213⟩,⟨(R u124 Z2271 124),Z6831,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3546⟩,⟨⟨(R Z564 u91 91),(R Z5117 u100 100),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1485 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2521 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3797⟩⟩,⟨⟨⟨Z88,(R Z4212 u32 32),Z88,Z88⟩,⟨Z927,(R (R Z5612 u48 48) u100 100),Z927,Z927⟩,⟨Z1836,Z6538,Z1836,Z1836⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R Z7447 u16 16) u80 80),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z285,(R Z4656 u48 48),Z285,Z285⟩,⟨(R u93 Z1083 93),Z6062,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2176,Z6744,Z2176,Z2176⟩,⟨Z3366,(R Z7667 u88 88),Z3366,Z3366⟩⟩,⟨⟨Z471,(R Z4932 u48 48),Z471,Z471⟩,⟨Z1330,Z6218,Z1330,Z1330⟩,⟨(R u109 Z2318 109),Z6872,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3591⟩,⟨⟨Z593,Z5216,Z593,Z593⟩,⟨(R u29 Z1505 29),Z6380,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2555 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4292,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z986 u91 91),Z5962,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u102 Z1969 102),Z6574,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2999,(R (R Z7481 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z321,Z4768,Z321,Z321⟩,⟨Z1128,Z6102,Z1128,Z1128⟩,⟨Z2199,Z6772,Z2199,Z2199⟩,⟨Z3454,Z7752,Z3454,Z3454⟩⟩,⟨⟨Z499,(R Z4974 u48 48),Z499,Z499⟩,⟨(R u27 Z1362 27),Z6262,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2359 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3649⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5292,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6426,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),(R Z7334 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4058,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z746 u16 16) u47 47),(R Z5375 u100 100),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u102 Z1756 102),(R Z6468 u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2682 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z179,(R Z4403 u48 48),Z179,Z179⟩,⟨Z1007,Z6000,Z1007,Z1007⟩,⟨(R u120 (R u102 Z2070 102) 120),Z6622,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R u124 Z3102 124),Z7532,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z363,Z4820,Z363,Z363⟩,⟨Z1190,Z6146,Z1190,Z1190⟩,⟨Z2239,Z6807,Z2239,Z2239⟩,Z3506⟩,⟨⟨Z539,Z5081,Z539,Z539⟩,⟨Z1451,(R (R Z6312 u16 16) u80 80),Z1451,Z1451⟩,⟨(R u113 Z2506 113),Z7131,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4148 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,(R Z5510 u32 32),Z883,Z883⟩,⟨Z1824,Z6504,Z1824,Z1824⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z247,(R Z4531 u32 32),Z247,Z247⟩,⟨(R Z1037 u88 88),Z6036,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2152,Z6668,Z2152,Z2152⟩,⟨Z3326,(R Z7634 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R Z402 u88 88),(R Z4910 u32 32),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1254,Z6192,Z1254,Z1254⟩,⟨(R u124 Z2280 124),Z6840,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3564⟩,⟨⟨Z569,(R Z5142 u32 32),Z569,Z569⟩,⟨(R u93 Z1489 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2525 49),(R Z7215 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4235 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z933,(R (R Z5711 u32 32) u100 100),Z933,Z933⟩,⟨Z1871,Z6546,Z1871,Z1871⟩,⟨Z2942,(R (R Z7454 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u102 Z289 102),Z4735,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1098,Z6070,Z1098,Z1098⟩,⟨Z2180,Z6755,Z2180,Z2180⟩,⟨Z3385,Z7690,Z3385,Z3385⟩⟩,⟨⟨Z476,(R Z4942 u100 100),Z476,Z476⟩,⟨Z1344,(R (R Z6234 u16 16) u80 80),Z1344,Z1344⟩,⟨(R u109 Z2322 109),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3596⟩,⟨⟨Z600,Z5229,Z600,Z600⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6402 u88 88),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2575,(R (R Z7305 u16 16) u80 80),Z2575,Z2575⟩,Z3878⟩⟩,⟨⟨⟨Z139,Z4314,Z139,Z139⟩,⟨Z991,(R (R Z5970 u16 16) u80 80),Z991,Z991⟩,⟨(R u102 Z1974 102),Z6582,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u124 Z3028 124),Z7490,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z332,Z4777,Z332,Z332⟩,⟨(R Z1144 u88 88),(R (R Z6110 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2212 u47 47),(R (R (R Z6781 u16 16) u80 80) u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3460,Z7774,Z3460,Z3460⟩⟩,⟨⟨Z503,(R Z4986 u48 48),Z503,Z503⟩,⟨(R u27 Z1374 27),Z6270,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u109 Z2409 109),Z7064,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3682⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5314,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6434,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2614 113),(R Z7341 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4008 u32 32),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z693 u16 16),(R Z5329 u32 32),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6444,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2628,Z7356,Z2628,Z2628⟩⟩,⟨⟨Z161,(R Z4330 u100 100),Z161,Z161⟩,⟨Z996,Z5978,Z996,Z996⟩,⟨(R u39 Z1984 39),Z6594,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z3082 124),(R Z7501 u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4789 u100 100),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1151,(R Z6122 u88 88),Z1151,Z1151⟩,⟨Z2223,(R (R Z6786 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3467,Z7806,Z3467,Z3467⟩⟩,⟨⟨Z509,(R Z5015 u100 100),Z509,Z509⟩,⟨(R (R u27 Z1382 27) u31 31),Z6282,(R (R u27 Z1382 27) u31 31),(R (R u27 Z1382 27) u31 31)⟩,⟨(R Z2483 u80 80),(R (R Z7072 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4082 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z771 u80 80),(R Z5426 u48 48),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1811,(R Z6478 u88 88),Z1811,Z1811⟩,⟨Z2731,(R (R Z7412 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z190 u100 100),Z4443,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1017,Z6010,Z1017,Z1017⟩,⟨(R u45 Z2084 45),Z6638,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R Z7570 u88 88),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4849 u32 32) u100 100),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1197 u88 88),Z6158,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2246,(R Z6821 u88 88),Z2246,Z2246⟩,Z3531⟩,⟨⟨Z551,(R Z5092 u100 100),Z551,Z551⟩,⟨(R u124 Z1457 124),(R (R Z6322 u16 16) u80 80),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u113 Z2512 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4169 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,(R (R Z5546 u48 48) u100 100),Z907,Z907⟩,⟨Z1829,Z6518,Z1829,Z1829⟩,⟨(R u120 Z2869 120),(R (R Z7436 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z275,(R (R Z4536 u32 32) u48 48),Z275,Z275⟩,⟨(R u29 Z1044 29),Z6046,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2160,Z6694,Z2160,Z2160⟩,⟨Z3337,(R Z7640 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z408 1),Z4922,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,Z6202,Z1307,Z1307⟩,⟨(R u45 Z2306 45),Z6850,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3574⟩,⟨⟨Z581,(R Z5173 u48 48),Z581,Z581⟩,⟨(R u93 Z1494 93),(R Z6356 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2531 49),Z7259,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4262,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z959,(R Z5768 u100 100),Z959,Z959⟩,⟨(R u102 Z1956 102),Z6556,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2970 u60 60),(R (R Z7461 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z294,(R Z4741 u100 100),Z294,Z294⟩,⟨Z1107,Z6082,Z1107,Z1107⟩,⟨Z2186,Z6765,Z2186,Z2186⟩,⟨Z3417,Z7735,Z3417,Z3417⟩⟩,⟨⟨Z489,(R Z4956 u100 100),Z489,Z489⟩,⟨Z1353,(R Z6246 u88 88),Z1353,Z1353⟩,⟨(R u109 Z2328 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3635⟩,⟨⟨Z611,(R (R Z5258 u32 32) u100 100),Z611,Z611⟩,⟨(R u93 Z1531 93),Z6412,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2587 49),Z7318,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4026,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z714,(R Z5341 u32 32),Z714,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6454 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2652 u60 60),Z7380,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z165,(R Z4378 u32 32),Z165,Z165⟩,⟨Z1000,Z5986,Z1000,Z1000⟩,⟨(R (R u39 Z1998 39) u47 47),Z6606,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u124 Z3092 124),(R Z7507 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4802 u32 32),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1160,Z6132,Z1160,Z1160⟩,⟨Z2230,Z6793,Z2230,Z2230⟩,Z3493⟩,⟨⟨Z513,Z5058,Z513,Z513⟩,⟨Z1413,(R (R Z6298 u16 16) u80 80),Z1413,Z1413⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z7076 u16 16) u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4099,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z776,(R Z5458 u32 32),Z776,Z776⟩,⟨(R Z1815 u100 100),(R Z6486 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 Z2764 120),(R (R Z7419 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4514 u32 32) u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1024,Z6018,Z1024,Z1024⟩,⟨(R u109 Z2121 109),Z6654,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3317,(R Z7576 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z379 u16 16),(R Z4862 u100 100),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1202,Z6172,Z1202,Z1202⟩,⟨(R Z2266 u60 60),(R Z6826 u88 88),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3540⟩,⟨⟨(R Z561 u91 91),(R Z5105 u100 100),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1477 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2516 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4203,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z923,(R (R Z5603 u32 32) u48 48),Z923,Z923⟩,⟨Z1833,Z6528,Z1833,Z1833⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7444 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u102 Z282 102),Z4651,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u93 Z1076 93),(R Z6056 u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2170,Z6723,Z2170,Z2170⟩,⟨Z3355,(R Z7655 u88 88),Z3355,Z3355⟩⟩,⟨⟨Z459,(R Z4927 u100 100),Z459,Z459⟩,⟨Z1327,Z6212,Z1327,Z1327⟩,⟨(R u109 Z2315 109),Z6859,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3579⟩,⟨⟨(R Z588 u16 16),Z5202,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1498 93),Z6368,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2552 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4276 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z983 u91 91),Z5954,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u102 Z1963 102),Z6564,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u124 Z2987 124),(R (R Z7468 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4758 u100 100),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1116,Z6092,Z1116,Z1116⟩,⟨Z2191,Z6769,Z2191,Z2191⟩,⟨Z3437,Z7749,Z3437,Z3437⟩⟩,⟨⟨Z496,(R Z4968 u32 32),Z496,Z496⟩,⟨Z1357,Z6256,Z1357,Z1357⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6992,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3642⟩,⟨⟨Z615,(R Z5270 u100 100),Z615,Z615⟩,⟨(R u93 Z1582 93),Z6420,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2591 49),Z7324,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4050,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z721 u80 80),(R Z5366 u32 32),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1735 u38 38),(R Z6462 u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7400 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z173,Z4395,Z173,Z173⟩,⟨Z1004,Z5994,Z1004,Z1004⟩,⟨(R (R u39 Z2003 39) u47 47),Z6616,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R (R u124 Z3099 124) u128 128),Z7517,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z357,(R Z4808 u48 48),Z357,Z357⟩,⟨(R Z1170 u31 31),Z6140,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2236,Z6799,Z2236,Z2236⟩,Z3500⟩,⟨⟨(R u27 Z524 27),(R Z5068 u48 48),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1427,(R (R Z6306 u16 16) u80 80),Z1427,Z1427⟩,⟨(R u49 Z2497 49),Z7100,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4126,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5488,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,Z6498,Z1821,Z1821⟩,⟨(R u120 (R u102 Z2776 102) 120),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4527 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1031,Z6030,Z1031,Z1031⟩,⟨Z2146,Z6662,Z2146,Z2146⟩,⟨Z3323,Z7605,Z3323,Z3323⟩⟩,⟨⟨Z392,(R Z4889 u48 48),Z392,Z392⟩,⟨(R Z1224 u56 56),Z6182,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2272,Z6833,Z2272,Z2272⟩,Z3547⟩,⟨⟨Z565,Z5121,Z565,Z565⟩,⟨(R u93 Z1486 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2522,(R (R Z7200 u16 16) u80 80),Z2522,Z2522⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4215 u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z930,(R Z5633 u48 48),Z930,Z930⟩,⟨Z1837,Z6540,Z1837,Z1837⟩,⟨(R u49 Z2895 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4675 u48 48),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1091,Z6064,Z1091,Z1091⟩,⟨Z2177,(R (R Z6749 u16 16) u80 80),Z2177,Z2177⟩,⟨Z3373,(R Z7669 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z472,Z4937,Z472,Z472⟩,⟨Z1332,Z6220,Z1332,Z1332⟩,⟨(R u109 Z2319 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3593⟩,⟨⟨Z594,(R Z5217 u48 48),Z594,Z594⟩,⟨(R u29 Z1506 29),Z6382,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2556 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4294 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z988 u91 91),Z5964,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u102 Z1971 102),Z6576,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u63 (R u27 Z3012 27) 63),(R (R Z7484 u16 16) u80 80),(R u63 (R u27 Z3012 27) 63),(R u63 (R u27 Z3012 27) 63)⟩⟩,⟨⟨Z328,Z4769,Z328,Z328⟩,⟨Z1140,Z6104,Z1140,Z1140⟩,⟨Z2209,Z6773,Z2209,Z2209⟩,⟨Z3455,Z7769,Z3455,Z3455⟩⟩,⟨⟨Z500,(R Z4980 u32 32),Z500,Z500⟩,⟨(R u27 Z1368 27),Z6264,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7055,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3651⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5293 u48 48),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6428,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2605 113),(R Z7335 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R Z5376 u100 100),(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R Z1762 u100 100),(R Z6470 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2705 u61 61),(R (R Z7405 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z181,(R Z4404 u48 48),Z181,Z181⟩,⟨Z1008,Z6002,Z1008,Z1008⟩,⟨(R u102 Z2071 102),Z6624,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7533,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z365,(R Z4821 u48 48),Z365,Z365⟩,⟨Z1193,Z6148,Z1193,Z1193⟩,⟨Z2240,Z6810,Z2240,Z2240⟩,Z3508⟩,⟨⟨Z542,(R Z5083 u48 48),Z542,Z542⟩,⟨(R u124 Z1452 124),(R (R Z6314 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2507 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4151 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z894,(R Z5516 u48 48),Z894,Z894⟩,⟨Z1825,Z6506,Z1825,Z1825⟩,⟨(R u120 Z2817 120),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z261,(R Z4532 u32 32),Z261,Z261⟩,⟨(R Z1038 u88 88),Z6038,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2156,Z6676,Z2156,Z2156⟩,⟨Z3327,(R Z7635 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4911 u100 100),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z6194,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u124 Z2284 124),Z6841,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3566⟩,⟨⟨Z573,(R (R Z5143 u32 32) u48 48),Z573,Z573⟩,⟨(R u93 Z1490 93),Z6349,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2526 49),Z7221,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4236 u48 48),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z934,(R (R (R Z5712 u32 32) u48 48) u100 100),Z934,Z934⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6548,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2946,(R (R Z7455 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z290,Z4736,Z290,Z290⟩,⟨Z1099,Z6074,Z1099,Z1099⟩,⟨Z2182,Z6756,Z2182,Z2182⟩,⟨Z3393,Z7691,Z3393,Z3393⟩⟩,⟨⟨Z478,Z4946,Z478,Z478⟩,⟨Z1345,(R (R Z6236 u16 16) u80 80),Z1345,Z1345⟩,⟨(R u109 Z2323 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3613⟩,⟨⟨Z601,(R Z5230 u48 48),Z601,Z601⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z6404 u88 88),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2576 49),(R Z7308 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3879⟩⟩,⟨⟨⟨Z141,Z4316,Z141,Z141⟩,⟨Z992,(R (R Z5972 u16 16) u80 80),Z992,Z992⟩,⟨(R u102 Z1975 102),Z6584,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u124 Z3033 124),Z7492,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z334,Z4778,Z334,Z334⟩,⟨(R Z1145 u88 88),(R (R Z6112 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2214 u47 47),(R (R Z6782 u16 16) u80 80),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3462,Z7776,Z3462,Z3462⟩⟩,⟨⟨Z504,(R (R Z5002 u32 32) u100 100),Z504,Z504⟩,⟨(R u27 Z1375 27),Z6272,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u109 Z2412 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3684⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5316 u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6436,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2615 113),Z7344,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4011 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z694 u16 16),(R Z5330 u100 100),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6449 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7362,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z162,(R Z4350 u48 48),Z162,Z162⟩,⟨Z997,Z5980,Z997,Z997⟩,⟨(R u39 Z1987 39),Z6596,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z3086 124),(R Z7503 u88 88),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z349 u103 103),Z4793,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1154,Z6126,Z1154,Z1154⟩,⟨Z2224,(R (R Z6787 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3488,Z7818,Z3488,Z3488⟩⟩,⟨⟨Z510,(R (R Z5016 u48 48) u100 100),Z510,Z510⟩,⟨(R (R u27 Z1383 27) u31 31),Z6284,(R (R u27 Z1383 27) u31 31),(R (R u27 Z1383 27) u31 31)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z7073 u16 16) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3716⟩⟩,⟨⟨⟨Z35,(R Z4084 u100 100),Z35,Z35⟩,⟨(R Z772 u80 80),(R Z5433 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6480 u88 88),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2734,(R (R Z7414 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z191 u100 100),(R Z4450 u48 48),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1018,Z6012,Z1018,Z1018⟩,⟨(R u109 Z2110 109),Z6640,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7571 u88 88),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4853 u32 32),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1198 u88 88),Z6162,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2251,(R Z6822 u88 88),Z2251,Z2251⟩,Z3536⟩,⟨⟨Z556,Z5095,Z556,Z556⟩,⟨(R u124 Z1458 124),(R (R Z6324 u16 16) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2513 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4171 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z920,(R Z5572 u48 48),Z920,Z920⟩,⟨Z1830,Z6520,Z1830,Z1830⟩,⟨(R u120 Z2872 120),(R (R Z7437 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z276,(R Z4562 u100 100),Z276,Z276⟩,⟨(R u29 Z1050 29),Z6050,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2161,Z6696,Z2161,Z2161⟩,⟨Z3339,(R Z7641 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z434 65),Z4923,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,Z6204,Z1321,Z1321⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6854,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3575⟩,⟨⟨Z585,(R Z5178 u48 48),Z585,Z585⟩,⟨(R u93 Z1495 93),Z6358,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2532 49),Z7263,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4270 u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z968,(R (R Z5769 u48 48) u100 100),Z968,Z968⟩,⟨(R u102 Z1957 102),Z6558,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u124 Z2975 124),(R (R Z7462 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z300,Z4745,Z300,Z300⟩,⟨Z1108,Z6086,Z1108,Z1108⟩,⟨Z2187,Z6766,Z2187,Z2187⟩,⟨Z3432,Z7741,Z3432,Z3432⟩⟩,⟨⟨Z491,Z4960,Z491,Z491⟩,⟨Z1354,(R Z6248 u88 88),Z1354,Z1354⟩,⟨Z2329,Z6951,Z2329,Z2329⟩,Z3637⟩,⟨⟨(R Z612 u80 80),(R Z5261 u32 32),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1532 93),Z6414,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2588 49),(R Z7320 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4027,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z718 u80 80),(R Z5342 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1712,(R Z6456 u88 88),Z1712,Z1712⟩,⟨(R (R Z2653 u56 56) u60 60),Z7381,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z166,(R Z4379 u32 32),Z166,Z166⟩,⟨Z1001,Z5988,Z1001,Z1001⟩,⟨(R (R u39 Z1999 39) u47 47),Z6608,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u124 Z3093 124),(R Z7509 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z353,(R Z4803 u100 100),Z353,Z353⟩,⟨Z1161,Z6134,Z1161,Z1161⟩,⟨Z2232,(R Z6794 u88 88),Z2232,Z2232⟩,Z3495⟩,⟨⟨(R u27 Z518 27),(R Z5063 u100 100),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1415 27),(R (R Z6300 u16 16) u80 80),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u49 Z2490 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4103 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5459 u32 32) u48 48),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1817 u103 103),(R Z6488 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u102 Z2770 102),(R (R Z7420 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z218,(R (R Z4515 u32 32) u100 100),Z218,Z218⟩,⟨Z1025,Z6020,Z1025,Z1025⟩,⟨(R u109 Z2122 109),Z6656,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3318,Z7582,Z3318,Z3318⟩⟩,⟨⟨Z380,(R (R Z4863 u48 48) u100 100),Z380,Z380⟩,⟨Z1204,(R (R Z6174 u16 16) u80 80),Z1204,Z1204⟩,⟨(R (R Z2268 u48 48) u60 60),Z6829,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3542⟩,⟨⟨(R Z562 u91 91),Z5109,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R Z6334 u16 16) u80 80),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u113 Z2518 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4210 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z924,(R Z5610 u100 100),Z924,Z924⟩,⟨Z1834,Z6534,Z1834,Z1834⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R Z7445 u16 16) u80 80),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u102 Z283 102),Z4652,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u93 Z1077 93),Z6058,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2171,(R (R Z6733 u16 16) u80 80),Z2171,Z2171⟩,⟨Z3357,(R Z7660 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z460,Z4930,Z460,Z460⟩,⟨Z1328,Z6214,Z1328,Z1328⟩,⟨(R u109 Z2316 109),Z6861,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3585⟩,⟨⟨(R Z590 u16 16),(R Z5203 u48 48),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1499 93),Z6374,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4286,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z984 u91 91),Z5956,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u102 Z1966 102),Z6570,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u124 Z2988 124),(R (R Z7472 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u39 Z310 39),Z4762,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1117,Z6094,Z1117,Z1117⟩,⟨Z2197,Z6770,Z2197,Z2197⟩,⟨Z3451,Z7750,Z3451,Z3451⟩⟩,⟨⟨Z497,(R Z4969 u100 100),Z497,Z497⟩,⟨Z1358,Z6258,Z1358,Z1358⟩,⟨(R u109 Z2356 109),Z6994,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3644⟩,⟨⟨(R Z616 u80 80),(R Z5271 u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1593 93),Z6422,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2602 113),Z7328,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4051,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z722,(R Z5367 u32 32),Z722,Z722⟩,⟨Z1736,(R Z6464 u88 88),Z1736,Z1736⟩,⟨(R u124 Z2669 124),(R (R Z7402 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z175,Z4399,Z175,Z175⟩,⟨Z1005,Z5996,Z1005,Z1005⟩,⟨Z2030,Z6618,Z2030,Z2030⟩,⟨(R (R u124 Z3100 124) u128 128),Z7522,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z359,(R Z4815 u32 32),Z359,Z359⟩,⟨(R Z1172 u31 31),Z6142,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2237,Z6803,Z2237,Z2237⟩,Z3501⟩,⟨⟨(R u27 Z528 27),(R Z5077 u32 32),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R (R Z1439 u32 32) u60 60),(R (R Z6308 u16 16) u80 80),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u49 Z2499 49),(R Z7107 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4146 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5489 u48 48),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1822,Z6500,Z1822,Z1822⟩,⟨Z2787,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z233 65),(R Z4528 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1035,Z6032,Z1035,Z1035⟩,⟨Z2150,Z6664,Z2150,Z2150⟩,⟨Z3324,Z7614,Z3324,Z3324⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4904,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R Z1226 u32 32) u56 56),Z6184,(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨(R u124 Z2274 124),Z6835,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3550⟩,⟨⟨Z567,(R Z5122 u48 48),Z567,Z567⟩,⟨(R u93 Z1487 93),(R (R Z6341 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2523 49),Z7202,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4227,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z931,(R Z5638 u48 48),Z931,Z931⟩,⟨Z1838,Z6542,Z1838,Z1838⟩,⟨(R u113 Z2921 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z287,(R Z4676 u48 48),Z287,Z287⟩,⟨Z1095,Z6066,Z1095,Z1095⟩,⟨Z2178,Z6751,Z2178,Z2178⟩,⟨Z3375,(R Z7675 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z473,Z4938,Z473,Z473⟩,⟨Z1335,Z6224,Z1335,Z1335⟩,⟨(R u109 Z2320 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3594⟩,⟨⟨Z595,(R Z5225 u100 100),Z595,Z595⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6386,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2557 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4295 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z989,Z5966,Z989,Z989⟩,⟨(R u102 Z1972 102),Z6578,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u63 (R u27 Z3017 27) 63),(R (R Z7486 u16 16) u80 80),(R u63 (R u27 Z3017 27) 63),(R u63 (R u27 Z3017 27) 63)⟩⟩,⟨⟨Z329,Z4770,Z329,Z329⟩,⟨(R Z1142 u88 88),Z6106,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2210 u47 47),(R (R Z6779 u16 16) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3456,Z7770,Z3456,Z3456⟩⟩,⟨⟨Z501,(R Z4981 u100 100),Z501,Z501⟩,⟨(R u27 Z1369 27),Z6266,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u109 Z2362 109),(R Z7056 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3653⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5298 u48 48),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6430,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2612 113),(R Z7337 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4070,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R Z5377 u48 48) u100 100),(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1765,(R Z6472 u88 88),Z1765,Z1765⟩,⟨(R u113 Z2708 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z184,(R Z4426 u32 32),Z184,Z184⟩,⟨Z1009,Z6004,Z1009,Z1009⟩,⟨(R u120 (R u102 Z2072 102) 120),Z6630,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7546,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z366,(R Z4828 u100 100),Z366,Z366⟩,⟨Z1194,Z6150,Z1194,Z1194⟩,⟨Z2241,Z6811,Z2241,Z2241⟩,Z3512⟩,⟨⟨Z543,Z5088,Z543,Z543⟩,⟨Z1453,(R (R Z6316 u16 16) u80 80),Z1453,Z1453⟩,⟨(R u113 Z2508 113),Z7180,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4152 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z904,(R (R Z5532 u32 32) u100 100),Z904,Z904⟩,⟨Z1826,Z6508,Z1826,Z1826⟩,⟨(R u120 Z2820 120),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z268,(R (R Z4533 u32 32) u48 48),Z268,Z268⟩,⟨(R Z1040 u88 88),Z6040,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2157,Z6678,Z2157,Z2157⟩,⟨Z3328,(R Z7636 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4915,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1286 93),Z6196,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u124 Z2287 124),Z6842,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3569⟩,⟨⟨Z574,(R Z5150 u100 100),Z574,Z574⟩,⟨(R u93 Z1491 93),Z6350,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2528 49),(R Z7231 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4254,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z936,(R Z5732 u32 32),Z936,Z936⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6550,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u62 Z2953 62),(R (R Z7457 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u102 Z291 102),Z4737,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1102,Z6076,Z1102,Z1102⟩,⟨Z2183,Z6758,Z2183,Z2183⟩,⟨Z3395,Z7705,Z3395,Z3395⟩⟩,⟨⟨Z483,(R Z4947 u48 48),Z483,Z483⟩,⟨Z1347,Z6238,Z1347,Z1347⟩,⟨(R u109 Z2324 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3620⟩,⟨⟨Z605,(R Z5237 u100 100),Z605,Z605⟩,⟨(R u93 Z1527 93),Z6406,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2577 49),Z7309,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3880⟩⟩,⟨⟨⟨Z158,Z4318,Z158,Z158⟩,⟨Z993,Z5974,Z993,Z993⟩,⟨(R u102 Z1976 102),Z6586,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R (R Z3051 u91 91) u127 127),Z7494,(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z340,(R Z4779 u48 48),Z340,Z340⟩,⟨(R Z1147 u88 88),Z6114,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2215 u47 47),(R (R Z6783 u16 16) u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3463,Z7785,Z3463,Z3463⟩⟩,⟨⟨Z506,(R Z5006 u32 32),Z506,Z506⟩,⟨(R u27 Z1376 27),Z6276,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u109 Z2421 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3707⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5317 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6438,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2616 113),Z7345,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4012 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z695 u16 16),Z5334,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6450 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2650 u56 56) u60 60),Z7364,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z163,(R Z4351 u48 48),Z163,Z163⟩,⟨Z998,(R Z5982 u88 88),Z998,Z998⟩,⟨(R u39 Z1989 39),Z6602,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z3087 124),(R Z7505 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4794 u48 48),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1155,Z6128,Z1155,Z1155⟩,⟨Z2225,(R (R Z6790 u16 16) u80 80),Z2225,Z2225⟩,Z3489⟩,⟨⟨Z511,(R Z5037 u48 48),Z511,Z511⟩,⟨(R (R u27 Z1385 27) u31 31),Z6288,(R (R u27 Z1385 27) u31 31),(R (R u27 Z1385 27) u31 31)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7074 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4094,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z773 u80 80),Z5437,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6482 u88 88),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z7416 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R Z192 u100 100),(R Z4451 u48 48),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1019,Z6014,Z1019,Z1019⟩,⟨(R u109 Z2115 109),Z6644,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 (R u63 Z3216 63) 64),(R Z7572 u88 88),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4854 u32 32) u48 48),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1199 u88 88),Z6164,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2257,(R Z6823 u88 88),Z2257,Z2257⟩,Z3538⟩,⟨⟨(R Z559 u91 91),Z5096,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u124 Z1459 124),(R (R Z6326 u16 16) u80 80),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u113 Z2514 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4172 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z921,(R (R Z5598 u32 32) u100 100),Z921,Z921⟩,⟨Z1831,Z6524,Z1831,Z1831⟩,⟨(R u120 Z2878 120),(R (R Z7438 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4563 u100 100),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u29 Z1051 29),Z6052,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2162,(R (R Z6716 u16 16) u80 80),Z2162,Z2162⟩,⟨Z3351,(R Z7645 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z447 65),Z4924,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,Z6208,Z1322,Z1322⟩,⟨(R u109 Z2313 109),Z6856,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3577⟩,⟨⟨(R Z586 u16 16),(R Z5198 u100 100),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1496 93),Z6362,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2549 113),Z7266,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4272 u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z969,(R (R Z5774 u48 48) u100 100),Z969,Z969⟩,⟨(R u102 Z1961 102),Z6560,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u124 Z2976 124),(R (R Z7464 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z302,(R Z4746 u48 48),Z302,Z302⟩,⟨Z1111,Z6088,Z1111,Z1111⟩,⟨Z2188,(R Z6767 u88 88),Z2188,Z2188⟩,⟨Z3433,Z7742,Z3433,Z3433⟩⟩,⟨⟨Z492,(R Z4961 u48 48),Z492,Z492⟩,⟨Z1355,Z6252,Z1355,Z1355⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6973 u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3639⟩,⟨⟨(R Z613 u80 80),(R Z5262 u32 32),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1534 93),Z6416,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2589 49),Z7321,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4031 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z719 u80 80),(R Z5347 u48 48),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1727,(R Z6458 u88 88),Z1727,Z1727⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7398 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z167,(R Z4380 u32 32),Z167,Z167⟩,⟨Z1002,Z5990,Z1002,Z1002⟩,⟨(R (R u39 Z2001 39) u47 47),Z6610,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u124 Z3094 124),(R Z7510 u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z354,Z4806,Z354,Z354⟩,⟨Z1167,Z6136,Z1167,Z1167⟩,⟨Z2233,Z6795,Z2233,Z2233⟩,Z3496⟩,⟨⟨Z519,Z5066,Z519,Z519⟩,⟨(R u27 Z1416 27),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u49 Z2495 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4104 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5466 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1819,Z6494,Z1819,Z1819⟩,⟨(R u120 (R u102 Z2772 102) 120),(R (R Z7421 u16 16) u80 80),(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4516 u32 32) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1029,Z6022,Z1029,Z1029⟩,⟨(R u109 Z2128 109),Z6658,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3319,Z7590,Z3319,Z3319⟩⟩,⟨⟨Z383,Z4883,Z383,Z383⟩,⟨Z1207,(R (R Z6176 u16 16) u80 80),Z1207,Z1207⟩,⟨Z2269,Z6830,Z2269,Z2269⟩,Z3545⟩,⟨⟨(R Z563 u91 91),(R Z5110 u48 48),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1484 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2519 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3795⟩⟩,⟨⟨⟨Z87,(R Z4211 u32 32),Z87,Z87⟩,⟨Z926,(R Z5611 u100 100),Z926,Z926⟩,⟨Z1835,Z6536,Z1835,Z1835⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R Z7446 u16 16) u80 80),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z284,(R Z4655 u48 48),Z284,Z284⟩,⟨(R u93 Z1082 93),Z6060,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2173,Z6740,Z2173,Z2173⟩,⟨Z3359,(R Z7661 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z462,Z4931,Z462,Z462⟩,⟨Z1329,Z6216,Z1329,Z1329⟩,⟨(R u109 Z2317 109),Z6863,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3589⟩,⟨⟨(R Z591 u16 16),Z5215,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1500,Z6378,Z1500,Z1500⟩,⟨(R u113 Z2554 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4289,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z985,Z5958,Z985,Z985⟩,⟨(R u102 Z1967 102),Z6572,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2997 u126 126),(R (R Z7477 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4763 u48 48),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1127,Z6096,Z1127,Z1127⟩,⟨Z2198,Z6771,Z2198,Z2198⟩,⟨Z3452,Z7751,Z3452,Z3452⟩⟩,⟨⟨Z498,Z4973,Z498,Z498⟩,⟨Z1359,Z6260,Z1359,Z1359⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7002,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3647⟩,⟨⟨(R Z617 u80 80),(R (R Z5272 u48 48) u100 100),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6424,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2603 113),(R Z7332 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4055,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z724,(R (R Z5368 u32 32) u48 48),Z724,Z724⟩,⟨(R u102 Z1755 102),(R Z6466 u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z7403 u16 16) u80 80),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z178,(R Z4402 u48 48),Z178,Z178⟩,⟨Z1006,Z5998,Z1006,Z1006⟩,⟨(R u39 Z2037 39),Z6620,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7524,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z360,(R Z4816 u100 100),Z360,Z360⟩,⟨(R Z1174 u31 31),Z6144,(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨Z2238,(R Z6806 u88 88),Z2238,Z2238⟩,Z3505⟩,⟨⟨(R u27 Z531 27),(R Z5078 u100 100),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1450,(R (R Z6310 u16 16) u80 80),Z1450,Z1450⟩,⟨(R u49 Z2505 49),(R Z7111 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4147 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5494 u48 48),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1823,Z6502,Z1823,Z1823⟩,⟨(R u63 (R u39 Z2801 39) 63),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z244,(R Z4530 u32 32),Z244,Z244⟩,⟨(R Z1036 u88 88),Z6034,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2151,Z6666,Z2151,Z2151⟩,⟨Z3325,(R Z7633 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z401 u80 80),Z4906,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1227 u32 32) u56 56),(R Z6188 u88 88),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨(R u124 Z2278 124),Z6839,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3563⟩,⟨⟨Z568,(R (R Z5138 u32 32) u100 100),Z568,Z568⟩,⟨(R u93 Z1488 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2524 49),(R Z7203 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4231,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z932,(R (R Z5710 u32 32) u100 100),Z932,Z932⟩,⟨Z1840,Z6544,Z1840,Z1840⟩,⟨(R u113 Z2933 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4734,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1096,Z6068,Z1096,Z1096⟩,⟨Z2179,Z6753,Z2179,Z2179⟩,⟨Z3382,Z7689,Z3382,Z3382⟩⟩,⟨⟨Z475,(R Z4941 u32 32),Z475,Z475⟩,⟨Z1336,Z6228,Z1336,Z1336⟩,⟨(R u109 Z2321 109),Z6909,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3595⟩,⟨⟨Z599,Z5228,Z599,Z599⟩,⟨(R u29 Z1508 29),Z6394,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2558 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4296 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z990,Z5968,Z990,Z990⟩,⟨(R u102 Z1973 102),Z6580,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u63 (R u27 Z3018 27) 63),(R Z7489 u88 88),(R u63 (R u27 Z3018 27) 63),(R u63 (R u27 Z3018 27) 63)⟩⟩,⟨⟨Z331,(R Z4774 u100 100),Z331,Z331⟩,⟨(R Z1143 u88 88),Z6108,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2211 u47 47),(R (R Z6780 u16 16) u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3458,Z7772,Z3458,Z3458⟩⟩,⟨⟨Z502,Z4985,Z502,Z502⟩,⟨(R u27 Z1370 27),Z6268,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z7060,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3680⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5313,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6432,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2613 113),(R Z7339 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4078 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z767,(R Z5403 u48 48),Z767,Z767⟩,⟨(R u39 Z1770 39),(R Z6474 u88 88),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2719 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z188,(R Z4430 u100 100),Z188,Z188⟩,⟨Z1010,Z6006,Z1010,Z1010⟩,⟨(R u120 Z2076 120),Z6632,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7567 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z369,Z4832,Z369,Z369⟩,⟨(R Z1195 u88 88),Z6154,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2242,Z6812,Z2242,Z2242⟩,Z3527⟩,⟨⟨Z545,Z5089,Z545,Z545⟩,⟨(R u124 Z1454 124),(R (R Z6318 u16 16) u80 80),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2509 113),Z7181,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4163,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z905,(R Z5536 u32 32),Z905,Z905⟩,⟨Z1827,Z6512,Z1827,Z1827⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7434 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4534 u32 32) u48 48),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1041 u88 88),(R (R Z6042 u16 16) u80 80),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2158,Z6680,Z2158,Z2158⟩,⟨Z3333,(R Z7637 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4916 u48 48),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1287 93),Z6198,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2290 u100 100),Z6848,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3570⟩,⟨⟨Z579,(R Z5151 u100 100),Z579,Z579⟩,⟨(R u93 Z1492 93),(R Z6353 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2529 49),Z7240,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4256,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u27 Z941 27),(R (R Z5733 u32 32) u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6552,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u62 Z2964 62),(R (R Z7458 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u102 Z292 102),Z4738,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1105,Z6078,Z1105,Z1105⟩,⟨Z2184,Z6761,Z2184,Z2184⟩,⟨Z3397,Z7706,Z3397,Z3397⟩⟩,⟨⟨Z486,Z4952,Z486,Z486⟩,⟨Z1348,Z6242,Z1348,Z1348⟩,⟨(R u109 Z2325 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3632⟩,⟨⟨Z606,Z5240,Z606,Z606⟩,⟨(R u93 Z1528 93),Z6408,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2578 49),Z7311,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3881⟩⟩,⟨⟨⟨Z159,(R Z4326 u32 32),Z159,Z159⟩,⟨Z994,Z5976,Z994,Z994⟩,⟨(R u39 Z1978 39),Z6588,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u124 Z3080 124),Z7495,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z343,Z4785,Z343,Z343⟩,⟨Z1148,Z6118,Z1148,Z1148⟩,⟨Z2217,(R (R Z6784 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3464,Z7797,Z3464,Z3464⟩⟩,⟨⟨Z507,(R (R Z5007 u32 32) u48 48),Z507,Z507⟩,⟨(R u27 Z1380 27),Z6278,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨Z2466,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2466,Z2466⟩,Z3708⟩,⟨⟨Z671,Z5321,Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6440,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2617 113),Z7353,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3998⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30244 ok30244)
