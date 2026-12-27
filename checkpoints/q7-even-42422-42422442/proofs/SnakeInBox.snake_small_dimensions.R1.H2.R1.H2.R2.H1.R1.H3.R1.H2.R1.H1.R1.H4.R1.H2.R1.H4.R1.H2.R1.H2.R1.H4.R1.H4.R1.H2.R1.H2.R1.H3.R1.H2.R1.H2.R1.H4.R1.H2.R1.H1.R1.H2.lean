import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s37013 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 7674728331454972461094) (lf 57349)) (node (lf 1990835) (lf 1135019269370642508) (lf 1990835) (lf 1990835)) (node (lf 14295916691) (lf 8855256906177794457646) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662138960) (lf 1130533259983028262) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 42334217707533) (lf 3473789) (lf 1153049061244076102) (lf 42334217707533)) (node (lf 4362575917) (lf 7895981161854204739600) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 8855401025763917086774) (lf 15101305037) (lf 15101305037)) (node (lf 113039213253971786519593014) (lf 1044943975603830854) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 5838659591) (lf 1080956280485314600) (lf 5838659591) (lf 5838659591)) (node (lf 5839069255) (lf 9372026932528314974224) (lf 5839069255) (lf 5839069255)) (node (lf 16443547845) (lf 9372081006510169096264) (lf 16443547845) (lf 16443547845)) (node (lf 1720444884832141422) (lf 13153894408) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 57728185999399) (lf 1008913531129298998) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306960629957) (lf 9371954888128416448552) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722712109) (lf 10403020812) (lf 62129722712109) (lf 62129722712109)) (node (lf 3195157) (lf 108861181181966) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 114362497499206) (lf 7158066364012550996100)) (node (lf 65424767508519) (lf 1117010363385823299) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364932) (lf 9150485876150976970798) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153054011731804368) (lf 16846028880) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 918828891648401546) (lf 774698303698001936) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8523358271) (lf 9371729694952907980816) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 8265042170506912530496) (lf 1843423) (lf 1843423)) (node (lf 135805189939383) (lf 1107999867945271376) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1843393) (lf 918841537910636588) (lf 1843393) (lf 1843393)) (node (lf 57729796874309) (lf 8264925063722461151272) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 9298167936022699835476) (lf 15638257863) (lf 15638257863)) (node (lf 141304359002305) (lf 1044942872669356040) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11611234443) (lf 918841539252813888) (lf 11611234443) (lf 11611234443)) (node (lf 7449698319) (lf 7527091331768779194412) (lf 7449698319) (lf 7449698319)) (node (lf 139104127639725) (lf 738675560569667598) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195173) (lf 8781587005880947834894) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3309923) (lf 17181802604) (lf 1105927)) (node (lf 35737953558569) (lf 1144037461594194016) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101255881) (lf 8855446057362144362542) (lf 15101255881) (lf 15101255881)) (node (lf 66528306159701) (lf 108859906113592) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 783705509597364358) (lf 963849490866135056) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1441187619047702584) (lf 8855301925681393827856) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 9298113881832055013440) (lf 1990885) (lf 1990885)) (node (lf 1693419988130267192) (lf 1130538762373087342) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 11611218085) (lf 1144021519279570988) (lf 11611218085) (lf 11611218085)) (node (lf 15638012101) (lf 7896071247040891846696) (lf 15638012101) (lf 15638012101)) (node (lf 108807751488355205487820840) (lf 9372063005305799114848) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 9482770506747171700960) (lf 140753326931976) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 130303739125925) (lf 1116999922857476160) (lf 130303739125925) (lf 130303739125925)) (node (lf 7583965201) (lf 9371810775139363586092) (lf 7583965201) (lf 7583965201)) (node (lf 9298226494919463764140) (lf 90170355646486) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3359023) (lf 108856349229078) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79791760605864921497911300) (lf 3178869) (lf 8707755023276515573828) (lf 79791760605864921497911300)) (node (lf 1548467) (lf 6715371526736136437776) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 9150449851752004452406) (lf 1827037) (lf 1827037)) (node (lf 16980549861) (lf 936856485035114564) (lf 16980549861) (lf 16980549861))) (node (node (lf 114908697059469) (lf 1143993478645571600) (lf 114908697059469) (lf 114908697059469)) (node (lf 1728707) (lf 9371864802941729341456) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 9372081002112122585152) (lf 7852597349) (lf 7852597349)) (node (lf 1007723) (lf 9529573384) (lf 1007723) (lf 1007723))) (node (node (lf 100616656707719) (lf 1135002771930857507) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162573) (lf 9150503887250951602216) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789159081) (lf 16844783624) (lf 132506789159081) (lf 132506789159081)) (node (lf 3482023) (lf 936825693676175372) (lf 3482023) (lf 3482023))) (node (node (lf 11142328850567594819598) (lf 1080973869248479299) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 132505178579089) (lf 9298122878036193493036) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773485231) (lf 138005219033110) (lf 140203773485231) (lf 140203773485231)) (node (lf 3375425) (lf 130852890460196) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 13288128568) (lf 548883)) (node (lf 16443138213) (lf 963886881576763476) (lf 16443138213) (lf 16443138213)) (node (lf 8929188018558074372242) (lf 7379562416274619760686) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107217) (lf 1107976778201088038) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5167751181) (lf 3383707) (lf 9076843033735778336848) (lf 5167751181)) (node (lf 8389107757) (lf 9297933711458680799248) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 9150593966940080570422) (lf 16980353229) (lf 16980353229)) (node (lf 136905775538359) (lf 1107994370387132486) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1269899) (lf 1144021519011135528) (lf 1269899) (lf 1269899)) (node (lf 1035945575462789314) (lf 6715389554328785485864) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449944167) (lf 8855401037858544992332) (lf 7449944167) (lf 7449944167)) (node (lf 141304358953199) (lf 15972810760) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 57727112224777) (lf 1116992774085738550) (lf 57727112224777) (lf 57727112224777)) (node (lf 8117504253868195217548) (lf 9372062974519473537064) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722662989) (lf 1130511268005314572) (lf 62129722662989) (lf 62129722662989)) (node (lf 3375389) (lf 130851414065166) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 127557308317776) (lf 2483101701)) (node (lf 93696104730989123407855654) (lf 1144031966183538774) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 8265060175009817395246) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852679251) (lf 15838961772) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973579) (lf 783705504496336912) (lf 1140973579) (lf 1140973579)) (node (lf 516143) (lf 7822239221555506102288) (lf 516143) (lf 516143)) (node (lf 1843421) (lf 9371846814931498893376) (lf 1843421) (lf 1843421)) (node (lf 9150697582724241866934) (lf 1130533264412213352) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 319523) (lf 1008900880973791267) (lf 319523) (lf 319523)) (node (lf 12101532530700077023300) (lf 9371729708147047514152) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040911015) (lf 9150593984532266614870) (lf 16040911015) (lf 16040911015)) (node (lf 141304358904033) (lf 140750642249736) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15771984011) (lf 954870336271843392) (lf 15771984011) (lf 15771984011)) (node (lf 1504262754050588686) (lf 8855256905078282829868) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 132507057823917) (lf 16845488142) (lf 132507057823917) (lf 132507057823917)) (node (lf 3162407) (lf 458772) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3228009) (lf 936856480001851448) (lf 4764803079)) (node (lf 1405158271937331240) (lf 1117024659922944112) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 15101239497) (lf 9150666020136072118318) (lf 15101239497) (lf 15101239497)) (node (lf 139104933028083) (lf 138004279394360) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 95667176464518) (lf 1008885487811190800) (lf 95667176464518) (lf 95667176464518)) (node (lf 175926223011896) (lf 7527172381168909221904) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990887) (lf 9150548936441364922432) (lf 1990887) (lf 1990887)) (node (lf 141303956300009) (lf 140753864188020) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 15369314469) (lf 900815587818102830) (lf 15369314469) (lf 15369314469)) (node (lf 630859) (lf 7527172394363048755240) (lf 630859) (lf 630859)) (node (lf 108807751488355205353373736) (lf 9372081032898448162936) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 9482761497348356702400) (lf 78074720927756) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1062952877763674276) (lf 1135014321366990912) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62128917192781) (lf 9150485875051465343020) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211047) (lf 2056214) (lf 7584211047) (lf 7584211047)) (node (lf 3195187) (lf 1044949469739221014) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1006739467) (lf 3252619) (lf 9002947964452679057476) (lf 1006739467)) (node (lf 1564851) (lf 7895963147455695224848) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 8855337975369133785142) (lf 1810587) (lf 1810587)) (node (lf 2023543) (lf 1130533261996294212) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 783718697226534947) (lf 1543675923) (lf 1543675923)) (node (lf 46734412128261) (lf 9298113855443775946768) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 9371864833728054919240) (lf 7315693637) (lf 7315693637)) (node (lf 2056427) (lf 180232) (lf 2056427) (lf 2056427))) (node (node (lf 127005875364007) (lf 864791194952532022) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124497688531386380) (lf 8265096200508301541416) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8855486620552901755048) (lf 127553751547912) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178761) (lf 1153029266142167052) (lf 3178761) (lf 3178761))) (node (node (lf 855780147877691534) (lf 1135017065582231619) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1080987069898653896) (lf 9298167914032467279916) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1080995317913796782) (lf 16845668388) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3506497) (lf 1062939679261130788) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3162451) (lf 15972810808) (lf 1335429)) (node (lf 16376103090) (lf 1117009263874179139) (lf 16376103090) (lf 16376103090)) (node (lf 64327135043605) (lf 8265006131814288850990) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347177) (lf 1269816) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 112711552835723) (lf 3506559) (lf 1153052362060709992) (lf 112711552835723)) (node (lf 16980123837) (lf 7379481334988652527632) (lf 16980123837) (lf 16980123837)) (node (lf 17114587351) (lf 9298239977124063477814) (lf 17114587351) (lf 17114587351)) (node (lf 136905775440055) (lf 140754334302278) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 4228046863) (lf 819749693805658147) (lf 4228046863) (lf 4228046863)) (node (lf 1035945575395639430) (lf 7822194198753371848744) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986864231) (lf 9298167931624653324364) (lf 7986864231) (lf 7986864231)) (node (lf 9445881521099734106334) (lf 107756703383560) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11342758052) (lf 1135007172595253302) (lf 11342758052) (lf 11342758052)) (node (lf 8707854109071898083468) (lf 7822203208151649861676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722466349) (lf 1044920335097200652) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522845) (lf 882783596854050830) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 135253889826896) (lf 4630618117)) (node (lf 135801968418983) (lf 1080987068958376032) (lf 135801968418983) (lf 135801968418983)) (node (lf 1540295949585793046) (lf 9150539919346505515054) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16577896691) (lf 16375832692) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 878307490117713936) (lf 3154255887) (lf 3154255887)) (node (lf 12953575599) (lf 9150404794865009737744) (lf 12953575599) (lf 12953575599)) (node (lf 17248821457) (lf 8855355995265201438784) (lf 17248821457) (lf 17248821457)) (node (lf 66528440393833) (lf 1130538761970434152) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1368227) (lf 1080971124496269356) (lf 1368227) (lf 1368227)) (node (lf 114912455614661) (lf 7822239234749645635624) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 9298239994716249522262) (lf 1908841) (lf 1908841)) (node (lf 141304224751841) (lf 140750776483848) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 59926403964941) (lf 1008911876090232867) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223437) (lf 7379562415175108132908) (lf 6510223437) (lf 6510223437)) (node (lf 139104127590605) (lf 16844783636) (lf 139104127590605) (lf 139104127590605)) (node (lf 3326247) (lf 936839987327189014) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3195245) (lf 1044949469739221048) (lf 4765048839)) (node (lf 499755) (lf 1135043456478969976) (lf 499755) (lf 499755)) (node (lf 1745097) (lf 9372062977818008420398) (lf 1745097) (lf 1745097)) (node (lf 16980549875) (lf 138005084799032) (lf 16980549875) (lf 16980549875))) (node (node (lf 44531361898509) (lf 1080971122617221136) (lf 44531361898509) (lf 44531361898509)) (node (lf 1597507) (lf 9150485859658302554128) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 9150593972437638709312) (lf 1925315) (lf 1925315)) (node (lf 17249018101) (lf 140754334695542) (lf 17249018101) (lf 17249018101))) (node (node (lf 8412490009117514285188) (lf 963865983540641827) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980235) (lf 8855337967672552390696) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 16844488712) (lf 136904835915977) (lf 136904835915977)) (node (lf 3219847) (lf 9395699724) (lf 3219847) (lf 3219847))) (node (node (lf 1062952877763625100) (lf 918844288233209928) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750363153) (lf 8265060173910305767468) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523735147) (lf 114359611818006) (lf 8523735147) (lf 8523735147)) (node (lf 3424567) (lf 91270471270436) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7453250302387237781643) (lf 3449251) (lf 1153049061109858372) (lf 7453250302387237781643)) (node (lf 1466539) (lf 9297915697060171284496) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 7896125297933001785398) (lf 1826971) (lf 1826971)) (node (lf 69827109511223) (lf 1130537660042870852) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 115460667555987) (lf 900812295390167080) (lf 115460667555987) (lf 115460667555987)) (node (lf 125908377247941) (lf 9298122862643030704144) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 9150593976835685220424) (lf 6778560549) (lf 6778560549)) (node (lf 1711436586065690684) (lf 127550328324104) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 8486285992611741450374) (lf 900827140072210486) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082829) (lf 8265105207707556298792) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 138005219033096) (lf 7449976939) (lf 7449976939)) (node (lf 3326217) (lf 9076842996352382992396) (lf 3326217) (lf 3326217))) (node (node (lf 1071961176664227982) (lf 954875284275494988) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1080987069898621072) (lf 9298276000423524368428) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1974385) (lf 16845684774) (lf 1974385) (lf 1974385)) (node (lf 3195205) (lf 114360350015526) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 108864805060676) (lf 1597575)) (node (lf 1499191) (lf 1008923977362178134) (lf 1499191) (lf 1499191)) (node (lf 16443416787) (lf 9371810776238875213870) (lf 16443416787) (lf 16443416787)) (node (lf 9445818464107210014928) (lf 16845930564) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 112711552835717) (lf 116561319460899) (lf 1153056760912593012) (lf 112711552835717)) (node (lf 1564735) (lf 8264925050528321617936) (lf 1564735) (lf 1564735)) (node (lf 23623114832) (lf 9372080996614564446262) (lf 23623114832) (lf 23623114832)) (node (lf 135805995245751) (lf 1071971070926241872) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 19193643022) (lf 878307491996762156) (lf 19193643022) (lf 19193643022)) (node (lf 40136939708425) (lf 9371720700947792756776) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 9298276018015710412876) (lf 7986798631) (lf 7986798631)) (node (lf 9408965512754617893054) (lf 129749620293640) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1400875) (lf 1144021519950659638) (lf 1400875) (lf 1400875)) (node (lf 5436399631) (lf 9297942734051098345516) (lf 5436399631) (lf 5436399631)) (node (lf 139104396091627) (lf 1130537656284774412) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473695) (lf 7674728318260832927758) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 135255500439656) (lf 11074117765)) (node (lf 135252682399922) (lf 1135030262339436640) (lf 135252682399922) (lf 135252682399922)) (node (lf 1108007568553951430) (lf 8855401021365870575662) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880243) (lf 2097307) (lf 16577880243) (lf 16577880243))) (node (node (lf 122887) (lf 918813493921603600) (lf 122887) (lf 122887)) (node (lf 17114325167) (lf 7527136352371890192400) (lf 17114325167) (lf 17114325167)) (node (lf 942147) (lf 7896161332227578953792) (lf 942147) (lf 942147)) (node (lf 1693419988264583272) (lf 140754334613612) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10773096719422698307588) (lf 1116999921515298860) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128107132035271) (lf 9150404808059149271080) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642281) (lf 9150666047623862812768) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304224555201) (lf 140751447654408) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 11068532857727317475340) (lf 1080971125838446656) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7583965257) (lf 8265006130714777223212) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007368016167116) (lf 138004547862548) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3375405) (lf 15570108438) (lf 3375405) (lf 3375405)))) (node (node (node (lf 108862792384647) (lf 3408241) (lf 140753863868472) (lf 108862792384647)) (node (lf 1007679) (lf 1144050657881211000) (lf 1007679) (lf 1007679)) (node (lf 2040009) (lf 7822284278442500816950) (lf 2040009) (lf 2040009)) (node (lf 16980582645) (lf 17180876856) (lf 16980582645) (lf 16980582645))) (node (node (lf 1225023080250851340) (lf 1134996725959720976) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 680003) (lf 7896125277042280857616) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 9298239982621621616704) (lf 1597603) (lf 1597603)) (node (lf 2056315) (lf 891789696731021320) (lf 2056315) (lf 2056315))) (node (node (lf 88859811120682653817520134) (lf 1080959575597105187) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710789) (lf 7822338313941447966760) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835899561) (lf 1269768) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326211) (lf 129751768203276) (lf 3326211) (lf 3326211))) (node (node (lf 11142112669538808283150) (lf 1008916274136809507) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 132505178579145) (lf 9371900847131911159852) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192090799) (lf 130852286480406) (lf 132507192090799) (lf 132507192090799)) (node (lf 3391803) (lf 108862657576996) (lf 3391803) (lf 3391803)))) (node (node (node (lf 5167489035) (lf 3375485) (lf 9002947965552190685254) (lf 5167489035)) (node (lf 2056363) (lf 7084324422609508073488) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 8265096208204882935862) (lf 2056395) (lf 2056395)) (node (lf 69826975260759) (lf 140750642700356) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3691175955) (lf 954870334661230632) (lf 3691175955) (lf 3691175955)) (node (lf 8412634141899923931268) (lf 9298167898639304491024) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 9298239987019668127816) (lf 15638241445) (lf 15638241445)) (node (lf 9445872513900345000124) (lf 11140382728) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 31338833174565) (lf 963870381587324982) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323589) (lf 9371909852132142661672) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 698136016963354636) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375377) (lf 90169483231246) (lf 3375377) (lf 3375377))) (node (node (lf 7717969971) (lf 1008918473160097859) (lf 7717969971) (lf 7717969971)) (node (lf 7718215763) (lf 7527091332868290822190) (lf 7718215763) (lf 7718215763)) (node (lf 62129722695761) (lf 1130512369261789222) (lf 62129722695761) (lf 62129722695761)) (node (lf 3211591) (lf 17181229094) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548869) (lf 3375437) (lf 1153035864956862502) (lf 548869)) (node (lf 12282388627) (lf 1144026466477916236) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 9150404811357684154414) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792527921232) (lf 1071947981182058534) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 3020005381) (lf 3506557) (lf 9076870049835984470086) (lf 3020005381)) (node (lf 532541) (lf 8264916043329066860560) (lf 532541) (lf 532541)) (node (lf 16980386013) (lf 9298122883533751631926) (lf 16980386013) (lf 16980386013)) (node (lf 113038991888536552793096246) (lf 1130531063107223622) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5838921751) (lf 1080971124227833896) (lf 5838921751) (lf 5838921751)) (node (lf 4899528711) (lf 9298275985030361579536) (lf 4899528711) (lf 4899528711)) (node (lf 16443547813) (lf 8265096220299510841420) (lf 16443547813) (lf 16443547813)) (node (lf 1720444884832141374) (lf 13288128520) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 57727112241161) (lf 1080963973643681827) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886822541) (lf 9150666016837537234984) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 16845471756) (lf 68726792478797) (lf 68726792478797)) (node (lf 3277077) (lf 114358739402766) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3391835) (lf 127556637229126) (lf 1089541)) (node (lf 65424767508503) (lf 1135024766928781398) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 9298059828740921819182) (lf 1761367) (lf 1761367)) (node (lf 1153054011597586640) (lf 15570526312) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 918828891447050372) (lf 774698305241579536) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228309039) (lf 7084369458605781860368) (lf 4228309039) (lf 4228309039)) (node (lf 15101321425) (lf 8855337980866691924032) (lf 15101321425) (lf 15101321425)) (node (lf 9372063017957968363734) (lf 140751448268880) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 15101075601) (lf 954857689941966892) (lf 15101075601) (lf 15101075601)) (node (lf 44535120437257) (lf 8855220874082240544808) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 9371954912317672259668) (lf 15638257831) (lf 15638257831)) (node (lf 141304358969585) (lf 1062957271447273480) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 15772000427) (lf 954868679756480547) (lf 15772000427) (lf 15772000427)) (node (lf 7449665551) (lf 7822239236948668891180) (lf 7449665551) (lf 7449665551)) (node (lf 130307900154029) (lf 747682759824424974) (lf 130307900154029) (lf 130307900154029)) (node (lf 3227941) (lf 1153035863346249742) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1006706695) (lf 3342691) (lf 17181818990) (lf 1006706695)) (node (lf 66524816023607) (lf 1144037459110920259) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843415) (lf 9150593962542034059310) (lf 1843415) (lf 1843415)) (node (lf 68727597867093) (lf 138001997414456) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 79174434898054) (lf 963849490866397200) (lf 79174434898054) (lf 79174434898054)) (node (lf 1441187619047702584) (lf 9150449830861283524624) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 9371900858127027437632) (lf 1876163) (lf 1876163)) (node (lf 141303956300021) (lf 140753461534830) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 95119098552453) (lf 819750793317302307) (lf 95119098552453) (lf 95119098552453)) (node (lf 15638077641) (lf 8265006128515753967656) (lf 15638077641) (lf 15638077641)) (node (lf 108807456308923179341512744) (lf 9372081019704308629600) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 9482770506747171569856) (lf 140753461166088) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 130304812884133) (lf 1135012667535654947) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395977) (lf 7527172396562072010796) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007367613317292) (lf 91269867290646) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3408175) (lf 891820483057057814) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9740205152082650513412) (lf 3195253) (lf 8781541999571487998020) (lf 9740205152082650513412)) (node (lf 1548459) (lf 7379454313390888255504) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 9298023804341949300790) (lf 1810643) (lf 1810643)) (node (lf 16980549845) (lf 1130517868833275972) (lf 16980549845) (lf 16980549845))) (node (node (lf 14026940559) (lf 1144021517400522768) (lf 14026940559) (lf 14026940559)) (node (lf 1613893) (lf 8265096187314162008080) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 8265060189303468556360) (lf 7047258181) (lf 7047258181)) (node (lf 2072827) (lf 78069083783176) (lf 2072827) (lf 2072827))) (node (node (lf 127005875314855) (lf 1135014320159031342) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928551661581) (lf 9298077839840896450600) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835670185) (lf 138001863180296) (lf 136904835670185) (lf 136904835670185)) (node (lf 3514795) (lf 1044912086343680012) (lf 3514795) (lf 3514795))) (node (node (lf 96218744414351) (lf 1080973874818842696) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353737) (lf 9371909854331165917228) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452463) (lf 17181138966) (lf 140203773452463) (lf 140203773452463)) (node (lf 3408193) (lf 134151425392676) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539277) (lf 13959299128) (lf 77978150488493595035746308)) (node (lf 16443220133) (lf 1008922871206674499) (lf 16443220133) (lf 16443220133)) (node (lf 1744981) (lf 7527136368864564609070) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 1130538757541249062) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 1153049061915164752) (lf 81000834017446539126980612)) (node (lf 1024061) (lf 9371720687753653223440) (lf 1024061) (lf 1024061)) (node (lf 1135030266232471756) (lf 9298167919530025418806) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 140204444672231) (lf 1130538759688732742) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 19059081228) (lf 783720896249823267) (lf 19059081228) (lf 19059081228)) (node (lf 963880284776317062) (lf 7084324435803647606824) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986815079) (lf 9371909871923351961676) (lf 7986815079) (lf 7986815079)) (node (lf 141304358887647) (lf 16375513096) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 57728185999369) (lf 1116992771199623222) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707800064226900869260) (lf 9372080988917983051816) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722662957) (lf 891797947766325260) (lf 62129722662957) (lf 62129722662957)) (node (lf 3391773) (lf 134149948997646) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 129756331606096) (lf 4630585349)) (node (lf 93696104730989123407855638) (lf 1080987063388209187) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1540295949585891398) (lf 8855355985369596788782) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 7852679219) (lf 16846258284) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973575) (lf 878297594512916496) (lf 1140973575) (lf 1140973575)) (node (lf 8523341871) (lf 7896026197850478526480) (lf 8523341871) (lf 8523341871)) (node (lf 17248821457) (lf 7822338327135587500096) (lf 17248821457) (lf 17248821457)) (node (lf 9372063017957162926262) (lf 1130534363923857512) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 352291) (lf 1008900885470511148) (lf 352291) (lf 352291)) (node (lf 12101424440460528091144) (lf 7084369471799921393704) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577781959) (lf 9298167937122211463254) (lf 16577781959) (lf 16577781959)) (node (lf 141304358904001) (lf 936857579513495560) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 8633859947400709554314) (lf 963875879145439267) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1504262754050555918) (lf 9150404810258172526636) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 139104396091597) (lf 140747891392526) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211559) (lf 140751447654420) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543626759) (lf 3309929) (lf 1044942872669356088) (lf 1543626759)) (node (lf 1405189058262908968) (lf 1117024662070427760) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 16711950549) (lf 9298239972726016966702) (lf 16711950549) (lf 16711950549)) (node (lf 136905641320661) (lf 138004547862584) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 95667109314694) (lf 1008913528579162128) (lf 95667109314694) (lf 95667109314694)) (node (lf 17248559295) (lf 7822320286348798918672) (lf 17248559295) (lf 17248559295)) (node (lf 1892547) (lf 9298122889031309770816) (lf 1892547) (lf 1892547)) (node (lf 17249018103) (lf 140754334679156) (lf 17249018103) (lf 17249018103))) (node (node (lf 11611185285) (lf 918829992434565166) (lf 11611185285) (lf 11611185285)) (node (lf 876619) (lf 7822320299542938452008) (lf 876619) (lf 876619)) (node (lf 136905372803303) (lf 85221547401228) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162371) (lf 90169349013516) (lf 3162371) (lf 3162371))) (node (node (lf 1062944631225090188) (lf 1144019866924613667) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395921) (lf 9298059827641410191404) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523751535) (lf 16844783638) (lf 8523751535) (lf 8523751535)) (node (lf 3277107) (lf 1098992666072973334) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9597722763) (lf 3342711) (lf 9076734940747651481668) (lf 9597722763)) (node (lf 1564843) (lf 8264898028930557345808) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 9150485880549023481910) (lf 1827027) (lf 1827027)) (node (lf 69827109511283) (lf 1071964473856475204) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 5570207763) (lf 783718705078321192) (lf 5570207763) (lf 5570207763)) (node (lf 97926681079912863791333380) (lf 9371900831738748370960) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 8265096218100487585864) (lf 7315693605) (lf 7315693605)) (node (lf 2072701) (lf 3758276616) (lf 2072701) (lf 2072701))) (node (node (lf 127005338427527) (lf 864791188510081078) (lf 127005338427527) (lf 127005338427527)) (node (lf 12249124496039062568972) (lf 8855392010868080934952) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9150634525732254580904) (lf 138004279394312) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211529) (lf 9002947933666353479692) (lf 3211529) (lf 3211529))) (node (node (lf 1071961176664260774) (lf 1135017070347386952) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1008921229187940496) (lf 9371954890327439704108) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1144046262788374702) (lf 1130533259848810532) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3522881) (lf 1153029267752779812) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 16375513144) (lf 1597573)) (node (lf 16376021156) (lf 1135023667417153620) (lf 16376021156) (lf 16376021156)) (node (lf 1531287650685304900) (lf 8855301942174068244526) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 132507057856721) (lf 1007672) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 95117487743109) (lf 3539327) (lf 1153055660595642472) (lf 95117487743109)) (node (lf 1548461) (lf 7527055287578597376016) (lf 1548461) (lf 1548461)) (node (lf 139653010940118) (lf 9372026953419035902006) (lf 139653010940118) (lf 139653010940118)) (node (lf 136905775308983) (lf 1044949473161969744) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 157234323701774) (lf 819749701120606252) (lf 157234323701774) (lf 157234323701774)) (node (lf 1646665) (lf 8264916056523206393896) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 9371954907919625748556) (lf 7449927751) (lf 7449927751)) (node (lf 9445881521099734106302) (lf 108856349229064) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 127554691580068) (lf 1135014320695902262) (lf 127554691580068) (lf 127554691580068)) (node (lf 5436432455) (lf 7895990184446622285868) (lf 5436432455) (lf 5436432455)) (node (lf 68726792429613) (lf 1130531059214909452) (lf 68726792429613) (lf 68726792429613)) (node (lf 3359007) (lf 891790796243009550) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 17181573200) (lf 2483200005)) (node (lf 135802505322663) (lf 1117015860944044067) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134471) (lf 9298113871936450363438) (lf 14430134471) (lf 14430134471)) (node (lf 16443662547) (lf 16846323828) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154239499) (lf 900799095143424016) (lf 3154239499) (lf 3154239499)) (node (lf 17114341567) (lf 9297978747454954586128) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 9150503900445091135552) (lf 843877) (lf 843877)) (node (lf 66528440393785) (lf 140753058881640) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1400995) (lf 1116987273641295907) (lf 1400995) (lf 1400995)) (node (lf 13490512069) (lf 7896026211044618059816) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642343) (lf 9372026971011221946454) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304224751809) (lf 1044949469739221000) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 59926403915789) (lf 1008911876090257472) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965261) (lf 7527136367765052981292) (lf 7583965261) (lf 7583965261)) (node (lf 139104127590573) (lf 107762541953044) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424553) (lf 458774) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 140751447654456) (lf 11208351879)) (node (lf 1007677) (lf 1135043458626453624) (lf 1007677) (lf 1007677)) (node (lf 2040021) (lf 9372080992216517935150) (lf 2040021) (lf 2040021)) (node (lf 16443662549) (lf 135250333057080) (lf 16443662549) (lf 16443662549))) (node (node (lf 44531361898505) (lf 1116971880478695440) (lf 44531361898505) (lf 44531361898505)) (node (lf 565315) (lf 9298059812248247402512) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 9298167925027583557696) (lf 1925283) (lf 1925283)) (node (lf 16712114409) (lf 9395339272) (lf 16712114409) (lf 16712114409))) (node (node (lf 1368103) (lf 1008901980485435427) (lf 1368103) (lf 1368103)) (node (lf 15772246155) (lf 9150485872852442087464) (lf 15772246155) (lf 15772246155)) (node (lf 136904835915945) (lf 16844505096) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260675) (lf 107761535320076) (lf 3260675) (lf 3260675))) (node (node (lf 1433647) (lf 954873077803057219) (lf 1433647) (lf 1433647)) (node (lf 62127843385361) (lf 9298077842039919706156) (lf 62127843385361) (lf 62127843385361)) (node (lf 8523735143) (lf 127553751547926) (lf 8523735143) (lf 8523735143)) (node (lf 3178809) (lf 8707610890496253411364) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1155085) (lf 3539321) (lf 1153051260133146692) (lf 1155085)) (node (lf 1466523) (lf 9371702673355143708688) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 8265060179407863906358) (lf 1728715) (lf 1728715)) (node (lf 66528440279127) (lf 1107993270875504708) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 5704425491) (lf 918826688060915747) (lf 5704425491) (lf 5704425491)) (node (lf 117111747289221) (lf 9371909838938003128336) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 9298167929425630068808) (lf 15906709733) (lf 15906709733)) (node (lf 141304224719085) (lf 11006148616) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8486322021408760414342) (lf 954863182198366262) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886871749) (lf 8855401018067335692328) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 17181138952) (lf 16040960235) (lf 16040960235)) (node (lf 3178765) (lf 1153051256375050252) (lf 3178765) (lf 3178765))) (node (node (lf 8781505959233624260750) (lf 963882483530252364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8855446076609772716176) (lf 9372062976718496792620) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856946281) (lf 137999849816102) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293509) (lf 127554489745446) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 114362363281476) (lf 1335435)) (node (lf 31339772796967) (lf 1080981569252753494) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832804037) (lf 7527172397661583638574) (lf 14832804037) (lf 14832804037)) (node (lf 1153054011731837160) (lf 13288824902) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 774698310208405636) (lf 123158389325859) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362592311) (lf 8855220860888101011472) (lf 4362592311) (lf 4362592311)) (node (lf 2883681) (lf 7527172407557188288576) (lf 2883681) (lf 2883681)) (node (lf 140204310323415) (lf 1071971068778758224) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 157234323701774) (lf 900814488306475052) (lf 157234323701774) (lf 157234323701774)) (node (lf 57729796874311) (lf 6715398561528040243240) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 8265105231896812109908) (lf 6912794663) (lf 6912794663)) (node (lf 141304359002361) (lf 17180327944) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 3154485291) (lf 900825483422752832) (lf 3154485291) (lf 3154485291)) (node (lf 7449747471) (lf 9371729710346070769708) (lf 7449747471) (lf 7449747471)) (node (lf 132507057873101) (lf 1107970729880502284) (lf 132507057873101) (lf 132507057873101)) (node (lf 3490079) (lf 8707745986390446866446) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 17181769832) (lf 13221601413)) (node (lf 135252212596902) (lf 1135030259721961539) (lf 135252212596902) (lf 135252212596902)) (node (lf 15101255893) (lf 9150548926545760272430) (lf 15101255893) (lf 15101255893)) (node (lf 9224480056519836713138) (lf 2097403) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 385039) (lf 918841536031588368) (lf 385039) (lf 385039)) (node (lf 1144019871287656622) (lf 7822284257551779889168) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 106994141370981130044981282) (lf 8265096213702441074752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 13872496543863466164280) (lf 1099009161364930670) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88255274378863047984037892) (lf 1135001675037114412) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012103) (lf 9297978760649094119464) (lf 15638012103) (lf 15638012103)) (node (lf 62129453998121) (lf 9298240000213807661152) (lf 62129453998121) (lf 62129453998121)) (node (lf 141303956250817) (lf 1062977062656868360) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 11068532865973856059404) (lf 1116998268757737507) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5436416017) (lf 8855301941074556616748) (lf 5436416017) (lf 5436416017)) (node (lf 9298240007368016167084) (lf 138004682096660) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3391789) (lf 16509747222) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926016521) (lf 3457393) (lf 140753998102584) (lf 40134926016521)) (node (lf 417835) (lf 1144052856904466556) (lf 417835) (lf 417835)) (node (lf 1117015867253227720) (lf 7896071254737473241142) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16712114405) (lf 17181925432) (lf 16712114405) (lf 16712114405))) (node (node (lf 1225023080250851336) (lf 1134986279256612880) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1614019) (lf 8265060158517142978576) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 9372026958916594040896) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1024123) (lf 936825693675814920) (lf 1024123) (lf 1024123))) (node (node (lf 100617059377319) (lf 1080971124630487086) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710733) (lf 7896125290236420390952) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108474212521) (lf 2056200) (lf 128108474212521) (lf 128108474212521)) (node (lf 3350935) (lf 130851279847436) (lf 3350935) (lf 3350935))) (node (node (lf 11142328850567594852390) (lf 1008916274136809539) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912724066449) (lf 8265105209906579554348) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203907735783) (lf 138004682096662) (lf 140203907735783) (lf 140203907735783)) (node (lf 3506491) (lf 114360215797796) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1140957189) (lf 3391869) (lf 9076734941847163109446) (lf 1140957189)) (node (lf 2056347) (lf 7379472327789397770256) (lf 2056347) (lf 2056347)) (node (lf 1663131) (lf 8855392018564662329398) (lf 1663131) (lf 1663131)) (node (lf 69826975260727) (lf 140754334285892) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5838659603) (lf 1008898681950502947) (lf 5838659603) (lf 5838659603)) (node (lf 8412670170696942895236) (lf 9371954874934276915216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 9372026963314640552008) (lf 16443613413) (lf 16443613413)) (node (lf 9445872513899808129212) (lf 1062940778772611080) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 22542605918217) (lf 963877534855512118) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 8855446054063609479208) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 85221546573836) (lf 1941613) (lf 1941613)) (node (lf 3408145) (lf 91268994875406) (lf 3408145) (lf 3408145))) (node (node (lf 11289920813158002606098) (lf 1008918479804039244) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102158438002440724053245970) (lf 7822239238048180518958) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577312605488510992464) (lf 1130517866820010022) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3293511) (lf 1044926379994841126) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90119) (lf 3391821) (lf 1153049059096592422) (lf 90119)) (node (lf 16308953267) (lf 1144026468625399884) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 9297978763947629002798) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 1130534359494672422) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5167489029) (lf 3539325) (lf 1153055658313941062) (lf 5167489029)) (node (lf 8389140541) (lf 8855211853688846254096) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 9371909859828724056118) (lf 14832804045) (lf 14832804045)) (node (lf 140204444672243) (lf 1130533262130511942) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10256777044238822162438) (lf 1134999476013858856) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5839052807) (lf 9372062961325334003728) (lf 5839052807) (lf 5839052807)) (node (lf 15369543845) (lf 8855392030659290234956) (lf 15369543845) (lf 15369543845)) (node (lf 1720444884832075838) (lf 13959299080) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 31338833158153) (lf 1080963977066709046) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306960629901) (lf 9298239969427482083368) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792478765) (lf 85221546852364) (lf 68726792478765) (lf 68726792478765)) (node (lf 3211543) (lf 127552879132686) (lf 3211543) (lf 3211543)))) (node (node (node (lf 872488965) (lf 3440987) (lf 129755660517446) (lf 872488965)) (node (lf 65424633258007) (lf 1144031964036055126) (lf 65424633258007) (lf 65424633258007)) (node (lf 47834326425623) (lf 9371846805035894243374) (lf 47834326425623) (lf 47834326425623)) (node (lf 1990771) (lf 15570264168) (lf 1990771) (lf 1990771))) (node (node (lf 918828891648401540) (lf 878296495001272336) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 516151) (lf 7379517363785671557136) (lf 516151) (lf 516151)) (node (lf 15101305041) (lf 9150485886046581620800) (lf 15101305041) (lf 15101305041)) (node (lf 9372063017957968363702) (lf 140751448006736) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15033958544) (lf 954870334929666092) (lf 15033958544) (lf 15033958544)) (node (lf 57729259970569) (lf 9150368779262130241576) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 9372081013107238862932) (lf 16577847527) (lf 16577847527)) (node (lf 141304358969569) (lf 1071964470836232200) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 11745452171) (lf 954868685058244672) (lf 11745452171) (lf 11745452171)) (node (lf 1504262754050588742) (lf 7896026213243641315372) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 139104396091621) (lf 10403037198) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309861) (lf 1153049057485979662) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543577607) (lf 3178857) (lf 17181868148) (lf 1543577607)) (node (lf 66524279136297) (lf 1144037463741677664) (lf 66524279136297) (lf 66524279136297)) (node (lf 1761481) (lf 9298167915131978907694) (lf 1761481) (lf 1761481)) (node (lf 13724936103172250681444) (lf 114359611818040) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 783705509597364358) (lf 963877532305375248) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 175926223028284) (lf 9298023783451228373008) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876131) (lf 8265105220901695832128) (lf 1876131) (lf 1876131)) (node (lf 136905775554793) (lf 1108019659154571380) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125905692598437) (lf 864786790262095907) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044949476249747652) (lf 9298023796645367906344) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108807751456828358694338600) (lf 9298276037806919712880) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 9482770506746634698944) (lf 140753863868424) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 130303739076749) (lf 1135012670153392192) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 8265042159511796252716) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 137999849668630) (lf 1957999) (lf 1957999)) (node (lf 3457327) (lf 936856480001851414) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740205152083120300038) (lf 3309941) (lf 1153030369411907652) (lf 9740205152083120300038)) (node (lf 1548443) (lf 7527028265980833103888) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 9371810780636921724982) (lf 1810635) (lf 1810635)) (node (lf 16443547861) (lf 1044942876092203076) (lf 16443547861) (lf 16443547861))) (node (node (lf 14026940557) (lf 774711505823563816) (lf 14026940557) (lf 14026940557)) (node (lf 46734412161093) (lf 8855391997673941401616) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 8855355999663247949896) (lf 7047258149) (lf 7047258149)) (node (lf 2089211) (lf 936826793187459080) (lf 2089211) (lf 2089211))) (node (node (lf 127004935774343) (lf 1144021519413788718) (lf 127004935774343) (lf 127004935774343)) (node (lf 12249124497688531386436) (lf 9371864816135868874792) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9150666052579048063176) (lf 138001997414408) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3547567) (lf 1107962482066391052) (lf 3547567) (lf 3547567))) (node (node (lf 131403384971431) (lf 1117002666804314179) (lf 131403384971431) (lf 131403384971431)) (node (lf 132505178546321) (lf 8855446056262632734764) (lf 132505178546321) (lf 132505178546321)) (node (lf 1144046262788374758) (lf 747687708499165220) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3440961) (lf 135250937036836) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 15570108472) (lf 1106053)) (node (lf 12617924772) (lf 1008922877850550356) (lf 12617924772) (lf 12617924772)) (node (lf 46734814781461) (lf 7822284274044454305838) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192074449) (lf 140748629696550) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 95117487743115) (lf 3441023) (lf 1153055658985029712) (lf 95117487743115)) (node (lf 1581245) (lf 6715398548333900709904) (lf 1581245) (lf 1581245)) (node (lf 15101321431) (lf 9371954895824997842998) (lf 15101321431) (lf 15101321431)) (node (lf 140204444672215) (lf 140750777180230) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 19059408916) (lf 783720904101576748) (lf 19059408916) (lf 19059408916)) (node (lf 1035937878814244998) (lf 7379472340983537303592) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274567) (lf 8855446073854818779212) (lf 7047274567) (lf 7047274567)) (node (lf 140204310388959) (lf 16509747208) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10920940896786378440740) (lf 1116999922186387510) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8707854109071898132620) (lf 6715398563727063498796) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930637) (lf 936833944040112140) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473693) (lf 135249460641806) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 130855843250256) (lf 1409392645)) (node (lf 93696104703966975552176150) (lf 1080987066810892384) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1540278906820018198) (lf 9371864819434403758126) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 7986896947) (lf 15973179502) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154255887) (lf 878301992559493136) (lf 3154255887) (lf 3154255887)) (node (lf 1040447) (lf 8264961079325340647440) (lf 1040447) (lf 1040447)) (node (lf 1843409) (lf 7896125303430559924288) (lf 1843409) (lf 1843409)) (node (lf 9372058511608756486326) (lf 1130537662458789992) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 417827) (lf 1008900880973979692) (lf 417827) (lf 417827)) (node (lf 12101532526851584983048) (lf 7379517376979811090472) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16577781927) (lf 9371954913417183887446) (lf 16577781927) (lf 16577781927)) (node (lf 141304358772929) (lf 1044943972181000200) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1417261) (lf 963875879145463872) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 9297978762848117375020) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 1269780) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260711) (lf 11006148630) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617434119) (lf 3342697) (lf 140750642249784) (lf 2617434119)) (node (lf 516157) (lf 1135039058432458864) (lf 516157) (lf 516157)) (node (lf 1843413) (lf 9372026949020989390894) (lf 1843413) (lf 1843413)) (node (lf 16712114419) (lf 130852286480440) (lf 16712114419) (lf 16712114419))) (node (node (lf 1187857) (lf 1080943082922598416) (lf 1187857) (lf 1187857)) (node (lf 17248559293) (lf 8265042144118633463824) (lf 17248559293) (lf 17248559293)) (node (lf 1892515) (lf 9371909865326282195008) (lf 1892515) (lf 1892515)) (node (lf 16712130793) (lf 140753998405750) (lf 16712130793) (lf 16712130793))) (node (node (lf 15369347237) (lf 918841538044854318) (lf 15369347237) (lf 15369347237)) (node (lf 614411) (lf 7896107275837910876200) (lf 614411) (lf 614411)) (node (lf 132506789404873) (lf 1269883) (lf 132506789404873) (lf 132506789404873)) (node (lf 3187075) (lf 91268860657676) (lf 3187075) (lf 3187075))) (node (node (lf 1062952877763674252) (lf 1144019866924638272) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62127843418129) (lf 7822338316140471222316) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574767) (lf 138001863180310) (lf 69826572574767) (lf 69826572574767)) (node (lf 3326259) (lf 140751447654422) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11476787339) (lf 3408249) (lf 1153035866970128452) (lf 11476787339)) (node (lf 1564827) (lf 8855193839290336739344) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 9298059833138968330294) (lf 1827019) (lf 1827019)) (node (lf 66528440377399) (lf 1130534361507938372) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 3422740499) (lf 819747494782369827) (lf 3422740499) (lf 3422740499)) (node (lf 97926681115941660810297348) (lf 8265105194513416765456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 8265105225299742343240) (lf 7852564549) (lf 7852564549)) (node (lf 14020088513050675347516) (lf 107756703105032) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6715398561535624495238) (lf 878307492667850806) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249124497688531337228) (lf 9298113868637915480104) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9150666052579047833768) (lf 138004682096648) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260681) (lf 9076734909961325903884) (lf 3260681) (lf 3260681))) (node (node (lf 1071952929991475342) (lf 1144024264971190339) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1080978823225868432) (lf 9150666019036560490540) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1144046262788341934) (lf 140748495216676) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3547567) (lf 11140530214) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 16509747256) (lf 1138823)) (node (lf 134153036513444) (lf 1144030862041055299) (lf 134153036513444) (lf 134153036513444)) (node (lf 1531270608053633044) (lf 9150449847353957941294) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 141303419347153) (lf 2056248) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 112709673787525) (lf 107213926793251) (lf 1153056760107286632) (lf 112709673787525)) (node (lf 2072765) (lf 7822203192758487072784) (lf 2072765) (lf 2072765)) (node (lf 1843297) (lf 9298276005921082507318) (lf 1843297) (lf 1843297)) (node (lf 140204310421719) (lf 1130531063778312272) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 19193315342) (lf 878301994438541356) (lf 19193315342) (lf 19193315342)) (node (lf 44535120453701) (lf 9150359772062875484200) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 9150666036628746534988) (lf 7449927719) (lf 7449927719)) (node (lf 9445881521099733975230) (lf 114354578456584) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15570641062) (lf 1144014371850010678) (lf 15570641062) (lf 15570641062)) (node (lf 5436432399) (lf 8264925065921484406828) (lf 5436432399) (lf 5436432399)) (node (lf 68726792233005) (lf 1130533258238197772) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408159) (lf 1107963581578018830) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 129757942218856) (lf 4630683653)) (node (lf 104465887019174) (lf 1117015860944044099) (lf 104465887019174) (lf 104465887019174)) (node (lf 14967038151) (lf 9371900848231422787630) (lf 14967038151) (lf 14967038151)) (node (lf 16443662515) (lf 16510050422) (lf 16443662515) (lf 16443662515))) (node (node (lf 122891) (lf 900799095143686160) (lf 122891) (lf 122891)) (node (lf 12819292335) (lf 9371765723749927010320) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 9298077853035035983936) (lf 827459) (lf 827459)) (node (lf 66528440295481) (lf 140754334580840) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1466531) (lf 1116987276527599660) (lf 1466531) (lf 1466531)) (node (lf 128106595147973) (lf 8264961092519480180776) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642341) (lf 9372062999808240975958) (lf 66528037642341) (lf 66528037642341)) (node (lf 141304224686305) (lf 1071971067906097160) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 11068316684945203691532) (lf 1008913531800387648) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5436448785) (lf 7822284272944942678060) (lf 5436448785) (lf 5436448785)) (node (lf 130307497500845) (lf 138001863180308) (lf 130307497500845) (lf 130307497500845)) (node (lf 3457321) (lf 13288128534) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 140753058463800) (lf 13355835527)) (node (lf 516147) (lf 1144050655733727352) (lf 516147) (lf 516147)) (node (lf 1843401) (lf 7379562420672666271798) (lf 1843401) (lf 1843401)) (node (lf 139104933028069) (lf 138005219033144) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 44531361882121) (lf 1116999919636250640) (lf 44531361882121) (lf 44531361882121)) (node (lf 581699) (lf 9371846788543219826704) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 9371954901322555981888) (lf 1990851) (lf 1990851)) (node (lf 17249018089) (lf 76969572139016) (lf 17249018089) (lf 17249018089))) (node (node (lf 30239724216359) (lf 1008901980485607470) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053954476615417994) (lf 9298059825442386935848) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905372803301) (lf 91269867290632) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293443) (lf 114358605185036) (lf 3293443) (lf 3293443))) (node (node (lf 61026049810447) (lf 954873085252239432) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192721) (lf 9371864818334892130348) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523735087) (lf 138004279394326) (lf 8523735087) (lf 8523735087)) (node (lf 3309881) (lf 11006312484) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1140957195) (lf 3187075) (lf 1153055658179723332) (lf 1140957195)) (node (lf 2056371) (lf 6420241635954756255760) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 8855355989767643299894) (lf 2056403) (lf 2056403)) (node (lf 66528440279095) (lf 1130538759554515012) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 5704425477) (lf 918826693899681832) (lf 5704425477) (lf 5704425477)) (node (lf 8412670172896167502018) (lf 8855446040869469945872) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 9371954905720602493000) (lf 16443580645) (lf 16443580645)) (node (lf 9445872513900345131228) (lf 1062939679260966920) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8486322024707295297670) (lf 954870335600754742) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871693) (lf 9150548923247225389096) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 17180876808) (lf 15906726059) (lf 15906726059)) (node (lf 3195149) (lf 9529622542) (lf 3195149) (lf 3195149))) (node (node (lf 1466419) (lf 1008918473160097827) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 9372080991117006307372) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 1130511269750145062) (lf 62129856946257) (lf 62129856946257)) (node (lf 3342661) (lf 134151559610406) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597579) (lf 3490135) (lf 127556503011396) (lf 1597579)) (node (lf 31339772796951) (lf 1080981571400237142) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443482325) (lf 8265042160611307880494) (lf 16443482325) (lf 16443482325)) (node (lf 1085498367919587536) (lf 16845946950) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 918813498284261508) (lf 756694357259911184) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362592303) (lf 9150368766067990708240) (lf 4362592303) (lf 4362592303)) (node (lf 23623114832) (lf 7822320312737077985344) (lf 23623114832) (lf 23623114832)) (node (lf 140204310323383) (lf 1098992668690514000) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1581201) (lf 900827139401121836) (lf 1581201) (lf 1581201)) (node (lf 44535120453641) (lf 7084333443002902364200) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 8855446078252865290324) (lf 16040927463) (lf 16040927463)) (node (lf 141304359002353) (lf 891820483057057800) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 90068884478223274941366282) (lf 900827140743299136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449698375) (lf 7084369473998944649260) (lf 7449698375) (lf 7449698375)) (node (lf 132507057873069) (lf 140747891376140) (lf 132507057873069) (lf 132507057873069)) (node (lf 3522847) (lf 8781532962685419290638) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 130857722298476) (lf 13221798021)) (node (lf 135252682399910) (lf 1135030264486920288) (lf 135252682399910) (lf 135252682399910)) (node (lf 14430150857) (lf 9298122879135705120814) (lf 14430150857) (lf 14430150857)) (node (lf 2007157) (lf 107760394469432) (lf 2007157) (lf 2007157))) (node (node (lf 96216999387275) (lf 954842291477438480) (lf 96216999387275) (lf 96216999387275)) (node (lf 1581121) (lf 7896071233846752313360) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 8855392024062220468288) (lf 1892581) (lf 1892581)) (node (lf 1693419988264583224) (lf 1130537662861443182) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10773348921001831055364) (lf 1135014320024813612) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027399365) (lf 9371765736944066543656) (lf 14027399365) (lf 14027399365)) (node (lf 66527500509225) (lf 9372026976508780085344) (lf 66527500509225) (lf 66527500509225)) (node (lf 141303956119745) (lf 1108013059601661960) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 11068532865973856010252) (lf 1116998271643877440) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7584096337) (lf 9150449846254446313516) (lf 7584096337) (lf 7584096337)) (node (lf 8855504637150434525356) (lf 17181138964) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3457325) (lf 2097174) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740061023700435124228) (lf 3482023) (lf 7674737355146901635140) (lf 9740061023700435124228)) (node (lf 11585104751533025017898) (lf 6346436645261274316816) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 680011) (lf 8265006136212335362102) (lf 680011) (lf 680011)) (node (lf 16712114389) (lf 891820488761327684) (lf 16712114389) (lf 16712114389))) (node (node (lf 1225023080250834952) (lf 1135014318145765392) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1630403) (lf 8855355968876922372112) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 9298276011418640646208) (lf 1876069) (lf 1876069)) (node (lf 1040507) (lf 1044912086343319560) (lf 1040507) (lf 1040507))) (node (node (lf 96218610196615) (lf 1116988373152940067) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928820162629) (lf 8265060171711282511912) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803273) (lf 10402332680) (lf 136905372803273) (lf 136905372803273)) (node (lf 3416479) (lf 134149814779916) (lf 3416479) (lf 3416479))) (node (node (lf 11142328842320922066958) (lf 1008916280780783688) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 132506252353741) (lf 8855401020266358947884) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192058031) (lf 138005084798998) (lf 132507192058031) (lf 132507192058031)) (node (lf 3522875) (lf 127554355527716) (lf 3522875) (lf 3522875)))) (node (node (node (lf 3020038157) (lf 3416479) (lf 1153035867104346182) (lf 3020038157)) (node (lf 9224227824150015983770) (lf 7527046280379342618640) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9224371956932425629850) (lf 9298113876334496874550) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975162455) (lf 936857584546742342) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 47832446984211) (lf 1008898686447255592) (lf 47832446984211) (lf 47832446984211)) (node (lf 8412670172895966150788) (lf 9150666003643397701648) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 9298276015816687157320) (lf 15906676933) (lf 15906676933)) (node (lf 9335178535360133824700) (lf 140748628738056) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 57727112241189) (lf 1008906378532012067) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510062301325) (lf 9150593959243499175976) (lf 121510062301325) (lf 121510062301325)) (node (lf 68727060930667) (lf 738675560435449868) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457297) (lf 9529917454) (lf 3457297) (lf 3457297))) (node (node (lf 1499315) (lf 1080976073842098252) (lf 1499315) (lf 1499315)) (node (lf 14430150867) (lf 7896026214343152943150) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662171752) (lf 1044926383417786406) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3375433) (lf 1062940778772758566) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 548871) (lf 3457357) (lf 13153894456) (lf 548871)) (node (lf 16308920467) (lf 963886874261880899) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 9371765740242601426990) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363565) (lf 1130537658029604902) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 42334217674757) (lf 3359103) (lf 1153056757825585222) (lf 42334217674757)) (node (lf 499757) (lf 9150359758868735950864) (lf 499757) (lf 499757)) (node (lf 16980353237) (lf 8855446061760190873654) (lf 16980353237) (lf 16980353237)) (node (lf 136905775538391) (lf 1130537660177088582) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1269907) (lf 1135014319756378152) (lf 1269907) (lf 1269907)) (node (lf 98531217821732469624815622) (lf 9372080975723843518480) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 8265105227498765598796) (lf 1892455) (lf 1892455)) (node (lf 14093884496544902529086) (lf 15570108424) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 57728185999397) (lf 1080971125167358006) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854109071898132676) (lf 9372026945722454507560) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930661) (lf 882790748511567884) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277079) (lf 129751902421006) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 17181491270) (lf 1409359877)) (node (lf 65424633159703) (lf 1144031961552699459) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 7896125293534955274286) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986913395) (lf 16846225512) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171471) (lf 783715955024183312) (lf 1171471) (lf 1171471)) (node (lf 8523341879) (lf 7527091316375616405520) (lf 8523341879) (lf 8523341879)) (node (lf 17248821469) (lf 9298059838636526469184) (lf 17248821469) (lf 17248821469)) (node (lf 9372063017957968232630) (lf 140754334384208) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 303139) (lf 963864884028997667) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 9297942731852075089960) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 8855446079352376918102) (lf 16040911047) (lf 16040911047)) (node (lf 141304358969537) (lf 1107993268392067080) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 15772016811) (lf 954868679756505152) (lf 15772016811) (lf 15772016811)) (node (lf 1504246260973486094) (lf 8264961094718503436332) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 132507057823949) (lf 9530466318) (lf 132507057823949) (lf 132507057823949)) (node (lf 3326245) (lf 11006148628) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 891820483057057848) (lf 2617319431)) (node (lf 66524816023593) (lf 1117024657037197347) (lf 66524816023593) (lf 66524816023593)) (node (lf 2040023) (lf 9371954891426951331886) (lf 2040023) (lf 2040023)) (node (lf 13724918087124272316500) (lf 127553751547960) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 95667176464522) (lf 1008885487810928656) (lf 95667176464522) (lf 95667176464522)) (node (lf 175926223028280) (lf 9371810759746200797200) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925351) (lf 8855401031261475225664) (lf 1925351) (lf 1925351)) (node (lf 16712130805) (lf 1130538762775740532) (lf 16712130805) (lf 16712130805))) (node (node (lf 11342749829) (lf 878307492130979886) (lf 11342749829) (lf 11342749829)) (node (lf 1663051) (lf 9371810772940340330536) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 9372063014101892137072) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 9482770504547611443392) (lf 140753998102536) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 846771849111306380) (lf 1135012667535679552) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388905489) (lf 8855337969871575646252) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826572574827) (lf 1269782) (lf 69826572574827) (lf 69826572574827)) (node (lf 3506479) (lf 1044942872669356054) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740205152083120300036) (lf 3211639) (lf 8560226106682844512324) (lf 9740205152083120300036)) (node (lf 2056381) (lf 7822176171160722800656) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 8265042165009354391606) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513108) (lf 1130531062973005892) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 114358941237388) (lf 878296496611885096) (lf 114358941237388) (lf 114358941237388)) (node (lf 55531042086981) (lf 9150539902853831098384) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 9150503904843137646664) (lf 7852630117) (lf 7852630117)) (node (lf 2056435) (lf 140747017928712) (lf 2056435) (lf 2056435))) (node (node (lf 100617059360903) (lf 864791188308672547) (lf 100617059360903) (lf 100617059360903)) (node (lf 12248998395249496195084) (lf 7896161319033439420456) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9150666052579048063144) (lf 138002668584968) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3383707) (lf 140746884055052) (lf 3383707) (lf 3383707))) (node (node (lf 131403384938639) (lf 1117002671837872200) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353681) (lf 9150593961442522431532) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372026984762366017710) (lf 11007123492) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3473729) (lf 17181212708) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 15838576696) (lf 1138821)) (node (lf 134153036513444) (lf 1080980471888609364) (lf 134153036513444) (lf 134153036513444)) (node (lf 64327135158293) (lf 7896071250339426730030) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303419363537) (lf 140754334040102) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 112709673787531) (lf 3473791) (lf 1153056758496673872) (lf 112709673787531)) (node (lf 12953559213) (lf 7084333429808762830864) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 9150666024534118629430) (lf 17114603743) (lf 17114603743)) (node (lf 140204444672183) (lf 140750776918086) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 19059408908) (lf 878297596391964716) (lf 19059408908) (lf 19059408908)) (node (lf 8486466154191170060422) (lf 7527046293573482151976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 9150593979034708475980) (lf 7047274535) (lf 7047274535)) (node (lf 140204310388927) (lf 2097160) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 128104447402149) (lf 1135007169977434147) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854107422429315212) (lf 7084333445201925619756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930605) (lf 1130517865075179532) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490077) (lf 17181032462) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 134154378182736) (lf 2483134469)) (node (lf 93696104730989123407757334) (lf 1080987063388209219) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1540295949585891350) (lf 8265096203806836424750) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 111830139851395719213236274) (lf 16846274670) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 139279) (lf 864770297789153296) (lf 139279) (lf 139279)) (node (lf 12953575607) (lf 8855256889685120040976) (lf 12953575607) (lf 12953575607)) (node (lf 2105569) (lf 8265060184905422045248) (lf 2105569) (lf 2105569)) (node (lf 2039929) (lf 1108013062084804712) (lf 2039929) (lf 2039929))) (node (node (lf 1351843) (lf 1008913530458210348) (lf 1351843) (lf 1351843)) (node (lf 12101532530700077006856) (lf 7527091329569755938856) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15503777959) (lf 9150666042126304673878) (lf 15503777959) (lf 15503777959)) (node (lf 141304224751857) (lf 1107994367903711240) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 59926403964965) (lf 963877535526600768) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436448841) (lf 9371765739143089799212) (lf 5436448841) (lf 5436448841)) (node (lf 132507057627309) (lf 2056212) (lf 132507057627309) (lf 132507057627309)) (node (lf 3309863) (lf 11140382742) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3178861) (lf 140750776483896) (lf 4764917767)) (node (lf 499763) (lf 1135039060579942512) (lf 499763) (lf 499763)) (node (lf 16711852233) (lf 9298276001523035996206) (lf 16711852233) (lf 16711852233)) (node (lf 139104664576213) (lf 138004682096696) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9346855575561) (lf 1080943082922860560) (lf 9346855575561) (lf 9346855575561)) (node (lf 140750441922748) (lf 8855337954478412857360) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 8855446067257749012544) (lf 1990891) (lf 1990891)) (node (lf 141303956283625) (lf 140753998143606) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15369281669) (lf 954870335063883822) (lf 15369281669) (lf 15369281669)) (node (lf 15772262603) (lf 8265042157312772997160) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404841) (lf 135250333098102) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195139) (lf 7674593209172499939340) (lf 3195139) (lf 3195139))) (node (node (lf 8707709974640019669132) (lf 1144021520621748288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192777) (lf 7896125292435443646508) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584210991) (lf 108862053597206) (lf 7584210991) (lf 7584210991)) (node (lf 3359031) (lf 140753058463766) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13624270987) (lf 3424633) (lf 9076843027138708570180) (lf 13624270987)) (node (lf 2056383) (lf 9150341744470226436112) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 9371846809433940754486) (lf 2056415) (lf 2056415)) (node (lf 69827109511255) (lf 1098986071620747332) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5570224147) (lf 864783498371137576) (lf 5570224147) (lf 5570224147)) (node (lf 117111747322053) (lf 8855401004873196158992) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 8855446071655795523656) (lf 7852564517) (lf 7852564517)) (node (lf 1711436586065756220) (lf 114354578178056) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 8486322024707362447522) (lf 900819985864613942) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912724082885) (lf 9371900844932887904296) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052578913616040) (lf 138005084798984) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3293449) (lf 1153035863212032012) (lf 3293449) (lf 3293449))) (node (node (lf 1071961176664260750) (lf 1144024269602144328) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1080987069898653840) (lf 9372026947921477763116) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1144045712696983726) (lf 11141341222) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3178821) (lf 107763280150566) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 2097208) (lf 1335431)) (node (lf 16376103076) (lf 1008923970718318659) (lf 16376103076) (lf 16376103076)) (node (lf 14295916741) (lf 9298023799943902789678) (lf 14295916741) (lf 14295916741)) (node (lf 141303419314385) (lf 13154607172) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 112711552868493) (lf 107215269134371) (lf 1153055660864077932) (lf 112711552868493)) (node (lf 16980091053) (lf 7895990169053459496976) (lf 16980091053) (lf 16980091053)) (node (lf 23623114832) (lf 9372062982216054931510) (lf 23623114832) (lf 23623114832)) (node (lf 140204310421687) (lf 1130533262801600592) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 19193643030) (lf 864785690750451747) (lf 19193643030) (lf 19193643030)) (node (lf 57729259987013) (lf 9297933724652820332584) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 9298239989218691383372) (lf 7986798663) (lf 7986798663)) (node (lf 9445881521099197104318) (lf 127550328602632) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15570641060) (lf 1144014369366499382) (lf 15570641060) (lf 15570641060)) (node (lf 7449747527) (lf 9150368781461153497132) (lf 7449747527) (lf 7449747527)) (node (lf 110016382146554406048989228) (lf 1098963530625744908) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3440927) (lf 140747018272782) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 130857453863016) (lf 4630814725)) (node (lf 1107989974220161190) (lf 1117015865977405536) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16577650887) (lf 8265105211006091182126) (lf 16577650887) (lf 16577650887)) (node (lf 16577880275) (lf 16846340214) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239495) (lf 900827137522073616) (lf 3154239495) (lf 3154239495)) (node (lf 17114325175) (lf 7379562399781945344016) (lf 17114325175) (lf 17114325175)) (node (lf 843843) (lf 9371864829330008408128) (lf 843843) (lf 843843)) (node (lf 66528306077753) (lf 1130537662727225452) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1351717) (lf 1116987273641484332) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 8855256902879259574312) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642313) (lf 9372081014206750490710) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304224686273) (lf 1107999865461932040) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 11068532865973856059428) (lf 1080969471201927232) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 6510223433) (lf 7896071249239915102252) (lf 6510223433) (lf 6510223433)) (node (lf 139104127393965) (lf 138004279394324) (lf 139104127393965) (lf 139104127393965)) (node (lf 3162411) (lf 13959299094) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3375473) (lf 1099008059235991608) (lf 13356032135)) (node (lf 516139) (lf 1144050653250650179) (lf 516139) (lf 516139)) (node (lf 2040033) (lf 7527136373262611120182) (lf 2040033) (lf 2040033)) (node (lf 139104933028053) (lf 17181139000) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1224988445433233416) (lf 1134986279256350736) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 614467) (lf 7822338300747308433424) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 9150666030031676768320) (lf 1990819) (lf 1990819)) (node (lf 1153058410315284712) (lf 882782497342062600) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88859811084653856798556166) (lf 1008913530592428078) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 9371846801737359360040) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 137999849668616) (lf 132506789388457) (lf 132506789388457)) (node (lf 3318163) (lf 127552744914956) (lf 3318163) (lf 3318163))) (node (node (lf 61026049777679) (lf 963880284506996808) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085556937) (lf 8265096202707324796972) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735787) (lf 138004547862550) (lf 140203907735787) (lf 140203907735787)) (node (lf 3359035) (lf 107763145932836) (lf 3359035) (lf 3359035)))) (node (node (node (lf 3020005387) (lf 3219847) (lf 8560226107782356140102) (lf 3020005387)) (node (lf 1400987) (lf 6715389541134645952528) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 9371864823832450269238) (lf 1728667) (lf 1728667)) (node (lf 66528440148023) (lf 140750642962500) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1243039678052057092) (lf 918841537642201128) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 7822338331541218279556) (lf 9150593946049359642640) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 9150666034429723279432) (lf 15638241477) (lf 15638241477)) (node (lf 9445872513900345131196) (lf 140748494503944) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1384489) (lf 963870386754863158) (lf 1384489) (lf 1384489)) (node (lf 121510062301381) (lf 9298122875837170237480) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943787) (lf 17181925384) (lf 16040943787) (lf 16040943787)) (node (lf 3244301) (lf 9529638926) (lf 3244301) (lf 3244301))) (node (node (lf 3691405331) (lf 1008918477656555596) (lf 3691405331) (lf 3691405331)) (node (lf 5839167571) (lf 7084369475098456277038) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 891803996086911014) (lf 62129856913489) (lf 62129856913489)) (node (lf 3162439) (lf 135251071254566) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597587) (lf 3539287) (lf 17181474884) (lf 1597587)) (node (lf 31339772698647) (lf 1117010366271782998) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416773) (lf 8855337970971087274030) (lf 16443416773) (lf 16443416773)) (node (lf 1153054011731837136) (lf 13959913552) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7527046280383705464964) (lf 878294295977984016) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 532543) (lf 9297942718657935556624) (lf 532543) (lf 532543)) (node (lf 23623114832) (lf 7896107289032050409536) (lf 23623114832) (lf 23623114832)) (node (lf 140204310192311) (lf 1130537660848177232) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1843345) (lf 918828892922937388) (lf 1843345) (lf 1843345)) (node (lf 57729259986953) (lf 7379481348182792060968) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 9150593983432754987092) (lf 16577798375) (lf 16577798375)) (node (lf 141304359002337) (lf 936856480001851400) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 11745468587) (lf 918839882200645667) (lf 11745468587) (lf 11745468587)) (node (lf 5033746447) (lf 7379517379178834346028) (lf 5033746447) (lf 5033746447)) (node (lf 139104127639757) (lf 140754333827084) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178789) (lf 7674737325460087685134) (lf 3178789) (lf 3178789)))) (node (node (node (lf 107763146522757) (lf 3260771) (lf 135255768875116) (lf 107763146522757)) (node (lf 1107989974220161190) (lf 1144037459110920227) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1761493) (lf 9371909855430677545006) (lf 1761493) (lf 1761493)) (node (lf 68727597867123) (lf 138001863180344) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 96216999387271) (lf 954870333050617872) (lf 96216999387271) (lf 96216999387271)) (node (lf 1441187619047702584) (lf 8265006115321614434320) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 9150539929242110165056) (lf 1925349) (lf 1925349)) (node (lf 1693419988264484920) (lf 1108016360619688046) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10773348923200854310916) (lf 1144008871808172067) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107132035269) (lf 7527136365566029725736) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820872) (lf 9298276029010826690656) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141303419248833) (lf 140753058463752) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 95119232770189) (lf 1116998268757762112) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223377) (lf 9298023798844391161900) (lf 6510223377) (lf 6510223377)) (node (lf 9298240007368015970476) (lf 17181925396) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3506477) (lf 107756703383574) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9740205138888510980100) (lf 3391859) (lf 8560181070686570725444) (lf 9740205138888510980100)) (node (lf 1564861) (lf 6420223621556246741008) (lf 1564861) (lf 1564861)) (node (lf 190223699558474) (lf 8855301946572114755638) (lf 190223699558474) (lf 190223699558474)) (node (lf 139104664461525) (lf 1130512371275055172) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731956877) (lf 1143993478645309456) (lf 9731956877) (lf 9731956877)) (node (lf 1663171) (lf 9298077826646756917264) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 9372062987713613070400) (lf 7315726437) (lf 7315726437)) (node (lf 1007731) (lf 140746883694600) (lf 1007731) (lf 1007731))) (node (node (lf 127005338443943) (lf 1116999921649516590) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388872717) (lf 8855355982071061905448) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 8254849032) (lf 136905372803241) (lf 136905372803241)) (node (lf 3449251) (lf 135249326424076) (lf 3449251) (lf 3449251))) (node (node (lf 11142328850567594852366) (lf 1080973869248479267) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123709085556881) (lf 9150548925446248644652) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203907735727) (lf 135250333057046) (lf 140203907735727) (lf 140203907735727)) (node (lf 3350935) (lf 129753378816036) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5167521805) (lf 3441021) (lf 9076843028238220197958) (lf 5167521805)) (node (lf 1548349) (lf 7822194185559232315408) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 8265105215404137693238) (lf 15101305045) (lf 15101305045)) (node (lf 69826975031351) (lf 1130517868967493702) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3691175943) (lf 1008913530189774888) (lf 3691175943) (lf 3691175943)) (node (lf 1630279) (lf 9298239956233342550032) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 9372062992111659581512) (lf 15906676901) (lf 15906676901)) (node (lf 2089087) (lf 458760) (lf 2089087) (lf 2089087))) (node (node (lf 31338833174537) (lf 1008906378532118582) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306155323533) (lf 9298167911833444024360) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722712141) (lf 747682759690207244) (lf 62129722712141) (lf 62129722712141)) (node (lf 3178773) (lf 107761669537806) (lf 3178773) (lf 3178773))) (node (node (lf 1466515) (lf 1117004870861127756) (lf 1466515) (lf 1466515)) (node (lf 16309199059) (lf 8264961095818015064110) (lf 16309199059) (lf 16309199059)) (node (lf 1657386792662171728) (lf 1130531060959739942) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3424585) (lf 140748628885542) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p37013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x87c0ac91f90f5147ee16a81290a360564183821908461aa28fcc8750ed201928eec21f0d6e092c8ee51f7801a0064280841f05f547d63f887f8a3e720b43d742eb80560baa8f8c4df0a8947be26785eea3db16ec2678666901f015c40751eb8c62140426d50d585b643528f4c22723b9479e28b8429060d479643d804923c7212c3b7c063047b20b43b7423b847609a411e51e189ea1b4c2b5518f824e463a8efc2010ccd4776094850f009a0562184c2dd0611476e09480e9043e05643d6c1050f5a476642a8786861b01541864217828e084e10b82610425475e85c8116a243015c89051d5886e0c228e9c33f09ee15928e8c46708c20adc38a51cf8d1e3ec22e1c29f230116fe2e184bf0b7d1ef642e87bc90f714342a247c383be21ec43e87c2a39b01ac04d51cb856a08d28e4c4d7004121363ef884c8277049c01781b30275471e31891c08d571b9437187428d4f1a9c26486aaa05740ac81685f3205147161589134a387224c3eec25d0fda1f723e8c8710fa1470629287090d4946fe035809ca37b042404e51bb87fe18ea431c87710c546e603580c2a05f40bc81451b78266068401051b5844205628d9c01709b546c60fe827ca35f099413b81c6a35b04c429484daa35717b43b451a5863a46928d4c0610f431e8443b876aa34f17b442251a5a34a469c03047f78fee469e43a8768a19b104c43f881790e2205a818c6db219940be81786b1206118de26d86e70c6e11f28d2c2d502521ea43fb81590cee0c1a8d1c3410ac9468628e8566a33f0a74160475d90f61d748cec831093521be43f86bd0ebf1d7c437519b85a60baa8ccc8750fed465e234847b071146561108b2ca327049c09d46ed8db61bb2319c6e70c65464616984e306420baa319c63308f9463e27280330279092e12587a910ea1f4a8c6c6630df102961a483668143028400780a4a303460424d518b8dca124434f8714a3130aa405d8118a30f0a748ac464f8cbe193c26d5185851216543785183893a4606162917f906e20e43f446fb8dca0acc247872d0e2a149414884830df615cc8b9517d891e1b94396917b85661c5a8bcc42f22ef444c3cb517589121bea8b9c6e30df21bec31884fb09b51d4600587510e9d45c637286850e2a11ac31d516f893a1c148b6d0b7105d45ae15c8718a2d313dc17a516789f2063c2b44fb589ca04ea188c04500920c447da4fb1856e1c4a188c0d5008a011c02082dd22ce3ec42978311088a45228b2c52722c9459e0239167008a3eba8b3c0410a5e459619b9148a2c710dc1875161892a0492036c06d03c603028afc20504f94576242838ca2b707f411b5159850a0b128abc28121651c663728718a2ab0af4092515385b604bc01e8020a2a313f41c082f48f0321dc3c04865851a04923abc75710c9453e88a8846a29b141401e82f8a29720b43f9511590ee1e823d3c52122911d6e3ad87a680e30424038406f80de030a3c9d1150f250c2e16e830aa2930b7418651418a5e07aa407c2dd22811d863b0880f074d44de89b8792a28f17140f75145874e450e88d87988ecf1d9c3c950cfa19e203a0bac6e502ea14a42968718a28314bc186513f826205d289ec64322771d7443d86eea27303340925137911220ba89ac19f03dd20361d38767101944ce16e8310a263445c24e512f85ba14bc188512d826214bc0ba512b851e0b3a894c5c50bfd21a639287270e36334a1fec3fd08411dde4348776a24f2224406478390aa1e0a429c86910a544963188666a2471b8c37d47f190ee1fc2890c52f02e5447e41788199112206288ed0e910610eae1d5911b8ec2203a3ddc87d0f751d9e3b39119905e127288bd0c9106144564448878903b20e440e51138ebe206a888c7f3105a1e92887c489071d443614790f2a21715ec301478b8eba1e2c08647138dca1c4a884c7f110ee211a883c109018544162b985ba8e0319c43805103833e07aa880c51f0ac915be25e86a48adb15b425e856e8e0314e438050ff897a12fc2f250fd8ec6220a87dc0730af643ca443c5250d49215e42c86028e03172c3808601110e222442b50f9a1be163c44085ff10b71d8442d50df850e437a87bd0b710f11c0636e85cb0e0108fe11f827103e543d6099813504f943ce0cf81cca1671b742e590b2a1e31b8c14b85b70df943be29c86008ddf1b6c37750ed8ec21df406c50eb8fc643a643e878a8f6f435c160474d8526067c0a090e706fe07220cec74d0f6e0672873c1410526071a872c28505022f2a871c2df05c211f2870c3f7085d432e8658602a1bf163c37850dd83fa436286dc0af218d43660cf829304f9435e86487e2a1ab140417d45ed90ea1ea22f5c5eb098e17b2064c0af2179031e06380150191434e3f082c0a1a3224c3f5c2c10ecb1d943f5483d8e9a20f425d50cf90ba223a3e2c85d0f891f0644487c0a19b17fc37890cb90b2432643e887aa17b1b7485e50c7853e431616290c3823243063f090bf91121e4a85ec5cb055a1c1485dc119217322443cdc8390f3542de4448886a16b0a4c0e450b385421c14858c2c5215f221c44487e0a15b0a74855c2830f1f0b1403e87e9021e1d8e3b1878ea15301f408790a781b242963c5887d0ef50b261de849c858f0b2412682c6a1470a0c08650a1853e045a84fc34f070d42761de83b11a29426e2bc827708f9) (ReplayFast.packedGroup 6 0x445409e52a983ce4aa2955c7a5047a0c461888062a553037c06252a7819a031a952c51d0c161b3c2b352a380aa48d2950c60d0ad14a7e2229132a40b1044902529d808e04a40158751069a0ea488d8810a153014c854529b8072054294cc7e105892136282884ca52f00ec17b52958a0a00f417e44358a1a0c7c01484e50869488e012804324450c461888000909b00f417d4435909a0182219c435086611f2949c0df2371210e1988842a51f138c9475291804a0172421c03b10854a3e176919b07ee0da4946c807102149860c79260a51713d43678564a51308f402e528789e2466a19cc521067149ee28a8025019e49ea942c4ef02794a0e19f8568a5030d3c2bc527f83fa08e293ec515008e034c93dc1d724f301848d5815686730ce418652778a5e05c23fbc7f700bd49d63a592738ee6022a938d19b2212150a937c03502790136026821f2451453e01b8317027a453c43d526d83fa0ad411c526b897a4522934c4bd02a1499e14990f2a4cb025c1c5526389f205428fcc51d23f1498629184f924bf05cc0b890dd02a1497613581cca4b714140a843918a1e060c0ab438b871611941c852598b5e187290ec4e3243a461292bc1e70a5244fa854c1e72151495642387f1076a4642929c64909b54946417849aa49f1e44087524d855e0b3a925c49b0f9a20c2924c5f71fc1491e0fe820ca48b14b40b85243834e136a920c51d09e618142b3523f89e6159a91ec35d232148ee15b827ca44b18c43619224a46312041c3521989c21adc2a2518580624612902c4ed05d947ee27b82f8a3f3182c2b251eb8a3e1b148904549955e040c577454788e60e22259c5490966151a8f3c35100e147968ec800a847f0ad411f51a7a34a138c01a88470fe20bb28d2c4e30a85468e293830ea31b12bc7f3518586be464287cc4fd05f115662ac90df8d9a1b4c31d84daa15314a40b8509b8f06002a7dac52f061d2226290830e90fb01448fd45198a32469243bc31f23c921d60bf91f890e31b6c87c485f850e42a242ec50f2461092e023824a82eb04c40ba48558dd2426a421c2db234d1a0e11086829083011c90c483f85b647aa3fdc0510ff520e616a91e6906f049c7da482d8db64612415c6e323191bee37d917c814b0ec4052482989ee468a09fc127027d04e60938138827b049c09e430785aa0c1a0abc12902ad1c1e36e87068e071b7438148278db6437a378c6db0de11c1636e87048fdb1b0c902479d8fda1e723c8c7ed0f211f6641c87d8901320e441b47df907220223e5c7df0f951d663ef87588ee31f7c3b84755905a1d52403c85d100d200642e88008f6b21743da477d90ba1df23ffc8710ffd1ece43887b28c5f21f431747cd90fa1f323e4c87d0f91201643e88048fb722243ed47cf91121f3a3a9c8550ea507ee43b81fa8eeb21dc3ba43fb90ea0fea3a5c8750e9518be42f862e8977210c25d4823908212ea410c83f0975117e415845e9023209c22f47db9042117a3ecc82908bd1f36411845e87f720441fd425d8fb609723e4c7d904b907ee3e481fa8f971f340fd47538f9607ea005c75300151d2e3a5800a8eab1d5400547598eb2002a8f6c6f309f647b2267c4cf0b7548e62938308a3ff01448ff430d85ba0c328ddc6e7237504ee275813aa2eb1b8c8ba518f830e463a8bdc6e522f5454616d9150a2d30b6c8b451678a46459a036c05300d903c608380f08c771b9c31d41ab826606aa388c6e50e211c5637287148e2f1b9438b4171826205c20b7c13102dd0d5616f835482a304bc0a8416d826205b217bc2db05ed0bf616d82fc8af31ba42bc46f98dc61be237bc6e30ded1bd637186f4861f0b74187440985c2102237ec6e30df948de14586ee85f30b6c17c42f585b60bd28c5c2b7231544b602b912ca29b0b6c8a650f1891243c28d3c37b05f10746138826b046d05662878129234e05620e5c1cb04c6074291ac5272291483627e920ca1bb0ad486e52258a4a4892919c49122d54776292857309b5206e0c091dc885f117c40d842ea463060435a8067234f469c2a251d58a564752917c4131062205643e8814a45b00ac031522ba1d60afa176c2d305d948a60948158a44f0a5413e52258e121a8a911c0cf00c1481627d9204a443009c031482588be206e40d887110490bae16984e305d5487e2b987090bc944be02b912ea43b442443d521b8ae61bcc2dc484d8ee221342a151db809a476a341c17f008e14643598682a4331acc125485190ee214290bc4ed0822191a125c17f0442092c03347ad809203a411384290f5a47fa3ebc8890fae09723c3c78710aa1db2905c5212415448631886a28fe713cc2b986050b791ec609891208d07019c31386830fe61ec290ac28f038d0bee16d82faa42712fc2f4520d85b600ec90640678252019a3a7c8770e9e01d400551f38996133401047fb85aa089c8f391ff23e61fea908c04900c5483e16e84f300760cd4906c38305f1482e27b920aa2c70b7428f833b22c51ea63d488750ed200028dac5e50c6b1a1426d42338c6a09f2118c231046609f2435c605240d1fce3ef886a82e704c40b947578eae1fca033c519236901962b985bc800301940008066a4170cd42b2520985a600ac17652078ae617a2902c6310de6199a901d0e90f2948060d3827ca3ff04a428d8158a3fb20c424c51f98252)) (q (ReplayFast.packedGroup 6 0x184471c4005866a1e9c70b803d1bce356400284eb830a384209dc5230ad500161328277039a0cd47148d810f4e385c01e8de703663564011813b0f461e943bb823d0a26388c2758e1f06c20354193808b000a0182275ce231bce04ec3d2823d1ab20cf42758bcd1c360c7c5874bcd861a2f32275ce231bce04ec88a88470f3e17b40d984eb1ab211c4136850723a60c7c70d91650a5e14ac7168def032638d438c85f3008e48a458c86710a81474e6f38b0f1ab1144e01e8de71c52360409d87a5047a36b46ac80230022004c8e992ab0a26386c291851f1bde1eb671a87ad1b8d474e1a0826508f611a4139838d22d2215620f82148a2713dc6f38e2902761e9411e879f09d6049c9558e1b0a2618348e986258daa38e2289c2d51c5211ec238846908ee215471684db0ae2144c31252ab86722f366e38da5019e4f4a587d2ab02751e9e6c08e29066a13a41b18b0f1ab2008c5e68313064a0c643d38e22979b466c3fa877100fa017c5e1c0451b8d2c3e234847b05c60e3c6c08e2906c613a419a802304ca09dc0e693d51ab22f347088147161e062c0bf8e231bde148c9eb8bc323361fd43b8833b0686386c70f804901aa017a9ebc31323c12f366d682e308d211dc718842117994f56171803f06691e9e3d38e1aa7a7011402e53d1862600029e7c4f50da61592944d2890f494f36189832725463a025e6c41117991896312883ca78b030c0f75153819a030a48fc52302e1243621b8238866b454c19a826504ee073423d810704da11a40848e291b0238b46f3891f03660e3c16d8021026207ac6f7890d03ae4a0e0658da4866b099413b81cd08f6041c23481091c5236048a98de70366247c1c6838f05b6008409884cd1bde4a0c0bb83350276386c3cf851b00a217b40ab81d301964f0605d8da4a50704c46f784cd098a23940be8e230c1a4a0a48fcde70366041c084891f06c20d8c70f8e1705b6008409884c51bde0be419f8d59032605ec47251539b0238a41328277039a11ec0838469021204bc8a993c500420e3c70b817705ba0d8c27480311c36248403e93cb23361fd46ac877127814f2e18c8d58a78b041c08493c4a79315841a253c78212032c88381d3019a49e28d5d1ab00c14f160a8812f098600829e1c29f0585247e0838109123e24840105149a2920d841ae8d86a29336341b18e60866b452419a8192a783012403053bf923a0f94498490d820e0424487890d004120ae243829510554ef6044810ea777056c0ca45a78b36169c26d53b98762022495d810ea76f04cc09881e8a76b06940f753b385b60b7c1c353b18b4a166426d53af8ca2198426d53ada5864eae8b6849aa75319b432086bca74f16ac1c7511da23a126a9d2c3bf2747419c9d0d11d09394e7e05783bf273b1d9c08c539b823206f689b849a837306f412881b8a0cf0a1c03e810e9e67419c799831920ed01963048064a733056c0f653858db64e129cbc28126b54c26131825f02ba4c229cac15d03214e4e15c81f18d1a124438a41ed83e209ac0f65391a26220b295dc34925754e3e2d58386a71b0fdc3ed538b82b608ea9c4c729270f177c9be53858fb21bc29c1c69f04714e060ad937f83a207aa9bec2b90e2d4dee1609379a15e1c0a9b5c48326d54dde296816ea6eb0a448915369855a19fc9b4537380a605b29b8c5cd26df0ab4382536d8a7240ea9b5c739224521be4379236a6d3040c38390b90235451e0539146a6cf4d8c0ef53658d1e1c529b1c79b0f8d4d8633486bea6bf1734383535d91021ef49adc19b03754d662ca86eca6af1c8c2ef91cea6ab157c0cb436986920da2398c73126a7196437c535182ce472a9a7c75510454d362d4859d09b54d2e1509302a69318f491b534785421c0a9a2c88525a14d0e0a081ff04194afe156866f257e4b42983c297260d4ce60499338a683067c15c81eea67f0ab4982533d8282083299dc5230ac94ce60468020a66f05040c8533583fa0842999c46d07194cc640b834708260b8c1c4532f8a7240323ecc7d911054cb63db86eea65719a411d532985824c9e86b86f0a64b1634991c3490de24c8695b8364a63f0d241b2531d8a721afa98dc443089a327c64e9319820619dc8705317854a040c33b811b04564c563e88796a60f120c98353138a5205ba967c5df057207ac02981ee8d7719c438192cf0d754c4685b8704a61f080c200c40101e14c360bd8ff2a617059c984c0bf03d121ce3b28872a60f1cd497753058b961c12981c66f0e054c0629c8602a5ff0a2c2bd86f0a5fb050497c92fb8de6072297cc141041d4bde31e8210a5eb055411452f386920ea2978c05300414bbe2d69122a5db16bc975c09703994ba68a183a8a5cf1f140ed52e5855a42ec38152e38a560c22867d0cf07494b862bd81cca5bf175438252dd8ce219fc69752db8e0a433c1d452d9842a4b5e13881c8a5ab171460080a723894b4e32186eea5a3190c91b52c7904a4b1a967c75f11194b363ec8890a5970ac40f74419883211f2964c30108614b1e180867f07ee10aa962c67f0e054b0e15386710e054b0695c8366a57f43dc38152bd8a4605ba95dc3692573201c3c6481d903a224295bc7df11054ad60e381a30b714ace3348238a563056c0f452af8efa1e62952c4f525491e8693787a10001489e33381fd244d495e0299256a55b) (q (ReplayFast.packedGroup 6 0x7a400b83351c5237bc6d28e231b02371c70f850f004a0c9c93e92231c5a1dac3b4823d0ae6149c3f885ed109646148f48e171c6a20fc71884e10a8617c42f387091c7146d689886f09ad30de48a643359c520cd43a7cd5909d74724711433582ee13cc275812f1aba001400c83350a3e1d3c2b98605236a49023a7ce2d02ee13ac6ae8d59000a1d3c02b8e1b00a60e8c6d243359ab24f5419a474f9bde05fc708433589d605dc6ae8005001a498c27980190e9e0cd42b3474f825e13cc13984770da618ec26d859d08b21d3a6aec03927f913ae6ac84eb1bcd35569ee8d691aaa06046ae47578eae485a9ffc45907e148a69148e92a7fb13fc0e28150a7f70dfc8de5229a4523a029fcc26508d216fc2de84fb0df14fde083810909a2134c01053f58a4a17a29f9c1d30bda055a75fc5011d7d4fc613b826502120274050803903914fbe08381090262015c01051a989e200dc8d49192a7db11ec23481090142026c01d83868003062c00053eb88a24a529f4c45508860c229e6c31d27994f9e295830ea7cb137c0c18542a7c70a2c37853e1820619fc6ef53df9c460c7c70d527780ae49da9eecdef0306388a9edc791110a1bc29ecc28327af0a7c869d189217e434a9e0d3c114bd3aee75d8d908ab313cc00b801904e611dc28e8558a137038c06347aba13603da3a7c4f30ad101360028d81009a36940678d58809b010402a80531ab2386c6f78dc70a3604a416a80251b5a3844074817f009a1d3c3d553cb89a2130c1f283db0b79397618d83211cb94ab638d86f8a5070e646d05229862a39923d3c7a70ac9486e324863aa3e7063c2b3518f871216f275fc33d1d7d454e8bf82c8a28313cc13284690ad215b426386d30daa1be42dc4ecd804a00ac6c347a784ca11a43d34ec5805200946be40cb84ee09b408480cb22820c32761c76b00b9380e27e8e029d7f107c17a4ebb9afa362c21ac0490869395e3038525243d380e1bc8064979b2f3429485251c112f3675f852d1c0523d6024830691e33934729921f1cad215642a8ebb1d8a487c764485589f6215475f921b1d99215627d86310fda3b0c70687f78ae646b2289ce171c3e0c4627e8854800b144c711800523923562017c7f7107100162898e23005e139447880231b02001413b826508d20c441898d59064a0c9c18f8e171c3e386c01e8379038e379c17a841f027a1e9411e8bcd098e17042de86150df10c462898e23005e008c6c080051ab20c4447a8e1089cb138c2728e17007a379a86fc14b038d23d611e884b0ed644543f8802311ea385c27182ed230a102c70f91530a8a437c35a8e34a2a714242868e2d22ca386a86fd2191c621fb471c48f5807a379c8c78dac91e300bc00284fd09fe00fa017c107021223c401084c30212041c478802105ba386c01785131c4600144a58e17062e356402484e31b0200c447a840b05da1fd43b891c90212488c03091531b4923d601785131c4600144a58e170212041c47880211ab2280c6c090df1c6223d48e4c18b1c2123d616e8e1b062e35640188dad25064812478c005005e252c70b85131c46360413b8265025e071c47883251ab123c6711812f1bce04c46f7817d032623c4472807d011222741ed88f4a1bf388c4a58e1709c6360401882dd1c36437c3578e111ab2062c43b50dfa452199a501c107021213548e4494b89fa0cf442ac37905f100be2898e231b02041c0848e1f10aa008409781311bce37bc01784e50a1e05f44a58a030a864ab44234a03864e35624a5c0050212041c42a8021098a134c1328277025e071c13985f10b7638e4379821490ab387c2898e231b0211ec23482db05ba385c1c4832106be0d144e84513800a11ec08384690212144c42a802105b60b7470d894b1c3e0e24501860521bd280e6c082db1c2e0d7c71c89fd095e0ef44fd494b8212041c289885500421e8c002861305ba386c16d8e1709a213cc13b826504da11a4139834323a64f3c36a86cd0df238d470885bb038e459c9e58def046e08844b848558a261e8c00284f304ee0994234812f09a6071c42a86130686474c2dd87a7a79e1e9a42ac26504ee04bc0e384d30262144c00284f31b0211ec238826d08d2387c42a8e1707120d7c2de86110c0a38b40f58717129617545014855825e0994139834110aa0bea3d1c107021247ca289cd590f4605dc0088013000a4f5c70f85130676386c3bb851d21bf0e5c716477789e609cc23b83971c5a15cc86f92408a2735643bb8e17000a1e8c9eb8e1f064636041af80d5232e05dc2798ac901ce144c13b826d0212147429181eb01954f5e0bb84f30c260d0c2b493d59c22148c0bf8deea557131c2e052838fea1dc418852298de638e23d1c7771c2e360413b826d0f46147429185211c5a37bc0f58e1b1ab20144084831924f64a0a587c33b06861eb670d83971c3d1e8e3bb800509e61e8c30285730f5a0d0c8cb803f029616f23d1cdad004600142798d811c5a2c3c6ac862523a6387c06a83971c360cec2b587a3031e37ba8e9c4f30c26458e1a18564961f00fc3bbc00509e600f46f38d5909d60d043bb83350c4a15923d6c011002613cc13984770ab318142b985650ab215a23d3c6d50df11e8e023888922c6371c2118e3501d24f4c113878702091dde6d68d590a46148428f8def0f5a386a289c569066b) (ReplayFast.packedGroup 6 0x4021800d00761d6c01c83351bce385c27287a11b591d6e06680d323723692021c75b004a0b7400083351c524fbc41b877500861ea442a80608f53041c0848041008e00840978de4808700043ad88370eea009416e93ef066a04dc0c9887500c2010c41f47759c520424066809b0eea44443d4483f907e018243ace2910ab1dac3f887a8907f041c0848041008e00846d180df113920de01282dd27de1d6c00083350212028c8de81ad019a20fc41b87a5047a0184023804301be368a41fce290212028c0e28de68eb700040328e28804b000471480250ae60cd471481091c360124286875b00ca01843b5823d0fe2445442587750f52028c01d84e51c2e36b42a1887b05da48142f886af081638c48f693f88f530d5c1bf83831c3e464470b4775866a38a40d681c5106e379a032c10900c91d6e0248e29021203343ad8023005602741c18e168eb7033419a8e2902121dd404e93fb01360d5c1c18e1f035a071470b91911bce1fd43ad88368eeb03342868d4d00e60cd401d803909ca385c6f38775014206b441b879f0f4a46648a5830723360d241da928e8eeb00ec70b850d066a38a41bf8e1f24aa0f048d245e7835a028a28cc37f07063982012c025000238b41c88e0280cb008c032439180a61eb407ec0e1220d0096000827704da07ac70d8e2d074600946d24065805600a470b8de70706071405140258f5a03840634001800a00040298def004a179c9ef8e231afa143c0028041001a013419a8e2900c21da411e85ed10960e4403287ad0b9e252c8d28e1680cb0014020850f009a376443a8e4c804b179c9ef800100ca38a42b9800500a6179c020804d066a1ea407e8d8b1bee373c01280610ed217b41c891e903a64fd474440fd866a013400280410bce00040298e290ae6019428c87a9001a143407e8d7b0eea35fa07ec0a7066a0094030876b0ed217b48cc80fd1b860e440e9909a81fb143418382d5075a38a42b985c5066a20e4212883f072247fc0e980fd27ea353c94e894b1ce520fe2e28e29179a382490f8e0c8f533a046c88dfd1ba6009428d87fb00c23abc3b493f327e914660328e290ae6001400080530bce0cd428c88550f523a046fe8dd30ff64fd475747a98bce000428c804d066a1ea419a85e70002019428c88551c5215cc002805327ea20fc6fb8dcf23d23a2241fc0050002014c020804d066a20fc01288ed80c21da48cc8dc7107238d242ac00500a601040e988ed1d0237dc42a839091db0014020804d11da36446fe80250a3649e2476c005008223b442ac04d0f5114669e68e93063e39f2032ce290ae6001400080530bce0104006804d0c12181c28c88551d1a01940e99185066a001402085e70002014c2f88e8d11e236446bf883f0a1a0e4431885ed1b2e2114270854291e3001400080530082013419a802500c21da42f68e2311db0e446f748558be2001400080530bce005c00c804d066a38a42d384db09fa13fc2d4834527be064c75d8b0d01122d2228cce290c1217c419a85250a323a046c58df71b9e39f47448025064e46ac8f44519866a38a441f80250a3239946fe8dd30ff63aba28cc31f00c21da411e9199109612cc42a8dc31ba214646ef48558a0e20e470488751ca520fe6c88d7b1afe366c18f87fa80cb38a430380050002014c2f38041009a3a3403280251b2235ec6bf831f0a1a1dd643a8d8480cb013400280410bce00040298e290c0e3a3400680651cca37f46e9851b10ea391a032c4c91c52181c2f88573000a0104026833508e209b418f850d00c208f442585ef0a861c5427086311d9100062f38e1b00ca179c0028041001a013419a8e23063e23b4000802500c21dac3b4823d0fe21dd48cc884b1b4a001471484ff002e003400c804d04e611dc0348399074620fc6e88dd90ae614a430491ad0bd217940ae8151035a022c1ab85b91bc64ebc384863a907f010400b883910aa23c40a98bcd0a1a0cd47148e611d323a842b9883f1d3a486472248f182a62f340068e29129639ac7398609243e39da42ac153179a14347148019066a138c8d2919b05da17c41ab840b11e22f3419a8e2924322152478c5f111e10006286831f1c52352c6bc80010ed61da43f89199060e0e7c1cc8d8d12963b349478d86800300046c24d7d804a3602476c059000910d6271919a80cb179c002827704da4f7c70d806503d2059c0ae8e2305aa01340028041066a3b1403087692332143418384351b4235f46e0806901f6040c476874a886b01340028041066a01843b491990a1a0c1c16a876b024e36946c08dc700d203ec3a84065800a01940c98165009a179c7118e03066a38a42b985e90be2182421a92831fb5461618f8e659cca0c7474940658bce01947014e65863e0c644a58e649c07386c6d283a31c5901962f391851d8a46bc0028041009a0cd471485730c12380c9ef8e231c2e0184271876b0fe2466c2f48357097a01928c2c04d066a039c9e045e78bce001402b918504da015413b81e9001a0cd47148e39242e47246f7521786620c428e4ce2d1d8a0014020804d02ae1ebc11e80610a2b388c1928e1682af14540ab81d783ae36928c2c26d000a015413b805703d2010419a8e290bce38e46b48e2d1c2e37bc6d28e231b020c9493d4d69866235a271cc5730a4e18242f445e784da001402a827700ae)))) (q (q (ReplayFast.packedGroup 6 0x3aee8c482a926cd3abe14493db20cd3a864038e029d3b0a242ca86f111061d8c9de4e0d8d3a383274cc1eb1cca07ba749c2b90dca1a7434b8e89a1ea490c13e4e8183ea09c4114815303e539f68168f0901aa3d6a739c0c71cd702bc7c74e5d853a3972732c05302e5397614d8bfe9ca7008c26d801d01893936100827c9c8f02b408c41138206044a6d0cda10429391613e90f50346136a71cc38116b938c60a681ca9c5b1f8c8748d4e9c3f00ec17e425b87de40ca0edc25b03b5386e05781189c2f178c26d4e0d8d2e136a704c5c50c01380e1da83689bfb068c9404df780e6353a6f7c29f023137962f092809bc7177c30d4ddf8eca0b126ecc6570419374e2b08d9a9ba3040c08b4dcf83fa20fa6e3c58d0de1370e87490669b8305240cb4db3a0ce2faa6d6c82721fa419a6d1c4db0fbe05a411b4da184e2073a3efc6890d22136a3dfc7df0f7d366e0a081969b2f0a4c0a68d91833e07226c5c5d90bba136a35dc2a70d75361e36e916e86231b44188450f8a1e4f926c2c28727713606278914e9aff0c6c90e406780ce48a26bec2b7270535ee24493a68dbf0a4c97c43fb85b20fea317c6df0c5d1f2e09687ca8ea704b43a941fb825a07ea0cec12b033935e614393bc9ab30a9c96246e1852a1b826a7c28b021d353601a92049a970a249ac4bcd85ba475241cc04f107100f601e925a97870a449b54b0f80ae3ed2586c2b322f6477438a4a03a67e45b4164494b8572178c0af910291e30f2424e48ed858643ac9de487da29a48340e34875855a1c0a435d0c925ee48da42ac6c30471210e14a8663042120fe0ad91ca906f11cc21047f3891e0adc38a47af85020afa3d6d0bf216e045c11187028f571cac8bd47a9a2f2045a3d3c26b04be07223d1c119255e036a3d0c069005a1eaa3bbc49b0eeb45b4381476f856a4ac23adc34908bd1b8632c86f68caf09c4130863582820722035c1eb03de01ac978462585264b622f3c29302824b5c97c4559850a4b4a272c2b309ca328415c8c0923121e5c88982b718aa4c6c22b8ca48a3309ac12f85158b5e0732289d0bf023113961599160872316dc8ba438180fe043a1bfc2b90bbe1c4a1b9c68b0c69086e14d819b057e097410d81d884ab0dcc1c0847c845f13ec3fb422d845e0954116433f8dbe1b8441e4043820e042402143118de6075e255874082b3087c0ac41578cae1be207ec3790b7100060008d5880cf397473e83171cc1019601b84f12325018602980c0804700648d940019c52000427980611c5a147401186050aca15cc238826d0bca1b3436a871480c3055c03287ac8047055c70f8e290046019470d80fd00020cd41a08e170056018428f81d70f45018603380010682385c01581571c52008c0328e1b01fa0c44030833f002e006471484f3066a099423485730c0a487c26d91730c6216e42dd8e3106ae06b40e284ed1bce466c888919280c3000418886cd00ce0d0470b802b02ae387c714802300ca386c07e8049066a280c1bf80610ed217b48cc887d1bde0e441cc8da48723019427283911c59139608492a886ff1d6c70f431182ae0194188833f8f5a38b2188c33500ca386c714802301fa055c70f8001062215cc30283990bd2079c6d24311862238d20ebce3503ae034c6d28053062337bc3fd8dc683af0124476406780020d0470b802b02ae387c714802300ca386c07e804909e60cd423d827704ca11a4002804d1b020e2400c801700c22c3c1af876b0ed238b43f885ed0ae614743f9919b09b61ddc0e384ed031e38c47088def0c62019c71a415780020d0c71480010046055c70b802b0c26019470d80fd00920cd413b826d03ae0d5c1bf8005009a01843b587f10ab24a1c7168de70746459c6d281eb2135075e71480010c2612b41f44157867e0c4207ec31306320c74289406580ca0c4c07e805505ba008c9f78def008e000419a8e290ab238b40ab87af047a075c02692911b01075e18982dd27de04249078e170646387c309837f2282028c0e2819080cb03f402a8da504da0b7401193ef04ee07a46f780470002148419a8e2900ca360493d81d680cb03f413682dd00464fbc13b805503d237bc02380010a4238a419a806500c61da42f6815703af21ac71640fd85ba008c9f78def008e000429083351c52041c084800500424fdc032920f025e385c6f384f101fa018c3b587f1222a4a1c8c983570bcd03f627983130646387c309837f0f4e16e2011c0011c520034002803b1c2e008c18c83231c36387c290862523a5008e00680051b5a00e46f3803b1c2e008c19a8bc3004b00943b787a4819716e404c85ba804b13c493740019c5200040128313241a1452012c0251c45010e0978039004100960008e290212009402180cb004600ac01480270a3236cc05180fd038a3f6a065c001004a010c0658e291c2e387c07ec4fd1085032e0218001066a38a408480cb001a010470f837f27f6028c06681ad038a1392065c0fd0086009406583351c5209dc1368def1c3e011c2878e39278e07a2065c0fd0086009416e8001066a09dc13681eb1bde387c71680470eea00e40c983370196075c58f47759c520dfc19a810702124fec01080a3019a04bc0d684e5a352379a07ec0250002015c02180fd22ca387a07ec05705ba4fbc01c827704da03f40f7819724ed03f607e8e1e8087) (ReplayFast.packedGroup 6 0x3b8476980d11e0936060c38d80a957356c6d480d31c4152a677092d9294f062c7c252a7a66e4a9aa02c1410526083414582710cae439c2bd9404a94b153c26d52a7a8364a9aa4dce151be205fc6ad5433a4f250ca953ca3929362ffc5908293059e52946218245015e4a9c7be54a5854a1c9c62394a3217e42dc3d6811710ea089c7f654a385160a4c3c488791a9e4d243788073042215eca4ec2710399526ea4d8b35015a4a9ca4e54a1a342159ca4fc51f0e31526e05792a7293552767bd8ee102fe3df2a4dcf7d1eee087c7bd54998ce24b92a4bc155048a3fb26d5c271038d36760a684f5041d35ce6b98daa8fbf07f43ef4d739ae6033c6ce5495815e3b9c7d2818b1f2d515ea2b8f66a9270ab49ee54918ace468428f8712a68b0a2c086879126895236a468bfe8813102423e50a59a9e429406b548f855a356408191d6a91b321c6469479855251e2a45cb2116f62cd45c082a328f152161559302a88f13042b35423888e33123efd3f90fbd4f76381886b111538460a685669b4b02b472385cd27ba1e6251cca3d147251ec66982931c2207f415782cf288e36940b3816927e21b9413d86e70dd2517c26d8d970e814fc606690dd26360424000804d004215ec04c93f09b4b0abc62280ad1b4a4acc9724da5819a311405680610552054ca11827d033207643e3879b2561018608480611b49511e70881fd28f6334c1578234a83707f411a4e11a88e51ec669829328360ac41678e110e4e1cec6a18d3b290a4714a44c0a72179032e0a581c90196071aa42cc8b288e0a94a3d8cd328360ac414982cf1c221c9c6a185c529034dbc448879b1c3551de0cf81e92206029c2e2947702313846a3d8cd3288e506c6458d3f1c2252146a14e1199162dfc69f824505260ac4167819f147a1cac69d85391c224034a408e99290f148c0f554818dca51449529241029a1892a0dcc8b054a2dfc622941b015a520496c82451a7e1c9c39d8d4328f234eaa40cff926e63e3aa3ed31326ee1c4a2eccd970bb21774a448d8aa88f0504149924719165204a239487028251f2a44c6e71d89521e6a18d3f290b19c405792e4a88f52040a0947b19a628f414980cd0dca1cac69d8191032e148ca23819f02ba0724873857b09e60004a2891b92389511e6458c45227e511c05680531eee088c7c687092907173c7c45447988a44fc0569446a9030504a3d8cd305260b3ca3fc269041951f60cb86cf8d9e084aa3dc2bd227151e62e68e4728ef42e49b75451857251426cbc5a91b2d51d616287e1216e4b7a1b0c3610de1517e0fe93f921ba1b9ca2f541ba836322aa39c2850ddd51c634f8718a8df391c5ca546d8dba31e4639840d06b2117aa35d0b710e951a61c0906717a1519e32c9465852a4cd2a31c5ad0e5e1b823c5c78b0fc551869018e46a6bf19c49af545f83fa437415a86e91b45166e2cd9280a8bb11ec2bc545b8cba084aa2cc78920cd4b163f087e30fae1eec0fa92c4a8af033c78d54558282072a9bdc2a1048619c49bd54538bc645aaa28c5e30bc23b12a27c659289b0a54108544b8e361a3c8e886f8a8930adc3478238a88f014c7be465b8cb651160a48212a88716bc0e55441878250f2a1fc3cd1a0d50f670d80af21d950ee90687e0a87342fc7235437a4660e02a1ad203070150ce9588b20a863480c70d52c5a58a06d2a17c147041950b6039810ea85707d442154298de6084aa13c3c101b15096138820ca8471b943718d42a843090c476c28311d9507e2d59174a83b0a0c1c0541b96fe05546225419853e386aa0bc28521b550566d68c86a7ef4fdc5d35413a56621d2a08c55f0c35503e0ff8400a81b06d4a05c1370425502609a8f5aa80f067c15c85df06fe3a642969102a7eb0a849fa5147a6de451c08c540580e6500e37890fd1a9d500686490e91a9e1bc49fec0730af6499a999c461266548169028c40a7f71ba40d1827ca7f30a4c0a6865b041d4fde9618be6a7eb21e444287eb8f5a1faa9f9c28524514fbe31e8212a7cb163c0cd81b6a7bf090c80b53dd8f8a07829e3d3c705894f6e0568c40a7ab1f8c16253cd8c9a084284dc14d21354f1e43587e2a7831c8c8e750eda1da1e629ded06717294ee68338ba6a74f0fac30f539782064e0e15f936ba182045a9b3c1f50fad4d6686486f0a637041c0ff90d8a5f30a2c957810ca5e3052c10952d99efa4dcc7f651a9815a0aa48d48118a58b04dc10652b1815a0aa408c52afa1fa48da954d397253b1ef43c65291a17e386a92ad29124aa2df2948c24704823222947c38118e54a1e1c08c28a50743a414991dca4b30f6492c527d829646fa93dc3b501b149e64358794a4df199c108525b8af60e1a92ac2431669490e13881eaa46743ac16250c5815e4312914d0bf2531488e177838aa43f02bc42f521d8ae6072290bc45117ad483e0a08212a41b42fc8c452059b5a2e528eed1dd23db09c443551dd9bee07328eac1fd10d5474e0cc827ca39309c413182771d1146f61e080daa36709c4131820ea35f3a648d5c27104c608428d4cdc30f294616100863a8eaf1d5c6a65179925624bc26d4a2d945a28c426d516f8b1e2f428a7c2010c9a45c28a5c38f067a0e328a0c6f12223377c442509b8cb6084a7dac68d24653d6e0ff80209e13260412088fe9d9b13d41094ec58526436487a820109b5)) (q (ReplayFast.packedGroup 6 0x504a148dd982820a4c6ec4e11828238e26d2c2a326bd35567878ff902f63f9a0becef302fa3be2518c2fd252a00ec0e34171899613442f2406181960a4c03082b1059e1c8439b81711cfa2e020b8c0cb00c2067c14982b1059e1cdc39986e31b4a07f486e80010af60724097814d1aaa05c40b393f1146e28c429c8e229b4b032c030819f05260ac416791d30e421cdc39986e3019a36947bd82011f0e38442948173002a0064a6087f724ce072404e820921e138468e280a71c2249047ca9287a5ca19c49485241a4823502708ce1125220914920d0bd1a71474e149814b25f64bc27c3c19f0a463e1c74c4f7b833e440c7bd8f8728ee35047cad32f1a793e1e14991a1248205340e44f7ba8ee38466a08245191936960cf829304fa00042bd81c9029a35540b8874e9aab440c8d08d5480c3032c14980610566367639082ce94830a4c33085b30ded221e85f92b082e3148c6ce406d8a46159a030c8871b4a01845908b8128f22dea030c8871b4a032c1498f7b0e660b2ca4681fd00c2311c5208a451a8234f4056853928364b640b88f8700a6083c70894a680c307f406586e305260334156941b02a63e540568e4700c21e6413e87c500da474a7cac13103fa0a4c06689571882310c29c92d902e23e1c00a800d21e2083c04e8c29029a01fc2b38f569f0f198414993af0ace388c9fd4f7b87220b3c14c82af17fe31cc64380ad1c8e01fc1e690ec9b4b032c14980cd0e6e16b4415941f059e09ac14c82af039207345ff8c8d02964a540568e47237e3dd43ce8f8728da3dfa443c0cb019a0864152888716422e04723879b1122522c47e88ff05261cdc2d69463283e0b3c37b937516fa09ac328866108ca19c438385c51ef5221e10c888702a605bc9b985232959221e10c80cb110e3e549438da5048a19c480a92e527b614e4806851f288e1a92943cc47292e35026d2c2a51a72310c0aa8da49f2b032c14986590e6628e616782690421221e10c8293019a1cdc2d6946322ea448c16786f708ca09ac328866103920734097814b013a46fc00e8a39188609147bd88871f293dee30f861b0af2136c2a683ea947305547bd40cb819628e41589138a3af0a2c1c050398b8a4dba51cc0cb14720acc89c4f0d9e1a062c81c51bd8516043271cc29328fd28e689c80cb04d20a4c99e8a3901960abc8de948b02de4dcc29182cb292928e6065826905264cf406582af237a054c51c829302de4dcc29182af053209ac94380af2952518471c51bda37a032c157829904d628e414991d717fe391c3ca90e90516353c953928ea50f50c4943468788061a1c3269184a50f0a2c6a792a7250d38e61458d4f1c724a9e0398514a3af032c16591d71f1e4a9c0568c46a54f032c1658ff901960a641348a3905264f7443582272961475e06582991472029c42b51bda66e032c157948b0596429680b8ff902fe3c3a42bd4a302311f7e15691d726dd032e06591388bb302bc8de40cb9472501406544eb991219bc63f40cb85264a9c16794b3026228e4065816702d213ac6cb872b0bb22914156940089d74a9ca5980cb02ce1f7c14982cf026228e406687410dca43749f8804d220e130c47f80732682468427580af214917669f886e70dd2136a065d2a705260b3c51c85d901961caca5e8c8c819728e49538293059e52fc3ef94b3033e03343a086e5019605cc74c8019298251448d0874e81974a9c14982cf0e821b9498d94b30262067c51c84cb0bc6032c8e2806b014e43cc2bd949302320a946448c87296a14e41e088568bb328e49538293059e52fc3ef94b30262067c37f87412972006402981ef0c161d3c2ec54b982e617748e280a7055a0464a49d4b50f2939f60648b7a8fbf0a4c95382cf0e4e52cc0988a391cfa059c3ef86e909a24fc23efc1fd047207f414986690fbe524c5224e7da54e0a4c1678727033e28e473e81ef0b8a111ca5c8c8d1a5a02bc0818f76a52303246434e7da9660a4c16787270e7628e402990a91cfa4a42a51d0bf294539f606691b9014e033422c844707e252ec2e58e7ca977349c972867f190d032e26384bd0526032a795c3171e5552ce99b8293254e0b3c0cf81e9220628e406694bb28ee52cc00c801729861cac30585d91aaa2e02a61c0cd254e440c0cf81e928ee52cc51c87410dca17842f1819f2836006488180cd297e53048d08d551d8953060068015052605340e481c70b6a0272a5fcb35297b0a94a00c28b1c3650043ca54b3a97a441ca5954bd833e0a4c37280c3220e46e400e81c7029a5142a3bc2ad28ed52ee14982cf28361c9ca5d9291991a0a9494894a2a977440c2e294b9a94642dc9b754b7854e4c12a5ac28b280152ce3a08a45148217627bdc0af1ef5500e1459402a957221437652d98a5a08e2953d2a722713fce7f9818b1df14a9e51c9405254e4b6451c54339dc23d2406a8f82a3a736a48e981d89b3b36742b352d985260b3c06692d903fa08e4a19852d02e2014c00c8131296652d46ce85670c2e52ac05780611dc23df47c1827d030a03547bc81bf1e9136761498d9ca96b02bca53cee1294e3df2a19c1fd286552ce0fe82930fbe1b249fd874f286552c63ca8116a95f356c70a818b1c4d4b660a9816f26ee4dcc29192d89f2b311c33880af1f294b66a568b35015e3ddc96c82231f1952b605794a881a3) (q (ReplayFast.packedGroup 6 0x17142ee860f0c16181c10882010d4a084c068803d014e0e2ca3480d31ec503668338eaf0f1a15ec3be80d89d43511ca1340d980fa0eac108827103d607bc74c80a70a4603641d6861c90ab01841d58ea1242e373c5898be505620a3416781fd125e033442a874117ce14e4106927902a2003c0068039009a3a4c11b80c300da4d260578f8490ab07f414688550421485e1d582b1051a01845f48ea125f62fac0fe92d926920842750d43300c22e9c5f483ab05620a3416794390e8251fc10982110402485c0a48ea10bc2178c8bc4ea1819a01841d582b1051a50cca1c947f17d22e9c90b821302920844100827304e207ac0f7815f02ba029c8bc806f1d4216fc2bc521797ce2f945898539048a4034809856d0c86485aa3fc06117d22e9c31e923710f242fc997543980c20eac158828d059e50cc3939438a86701841d582b1051a0b3c39d92fb2865518613881eea5ef0a3497b92aea6cf0a949b3532f854a386a750c06117d20a2c5d3892f07560ac414682cf0e821b9487a82a5265e08441098271040205240f5815f09b6379470d857b1d414cbe5d382a5265e2fa27b2c2a710ea089408b4f639eca3d8c8338d4128f64d8e98887889ecb3d94a30936320cd51866a0947b0e0d4fde05793f69ee31714026828d07560ac4167946128da39348e08f631ecb3d9435b8f709ec71acc3588f62a8c33504a309066a8f735041538c88a8df0a3415881ef28db09c41085469a55e4fde9fb8c8aa8c34d8c9b75445a88a362a726c6e71c9950ce0579432a88f00e4109543997d603245f2543397d62f9ca4c8ba6a827504c0f75427a39a026c00a81a5276a504e0f4852902e5503603e8be6a55b0a5432c92ac81a701f403f8bd081a30344a1980cf01a63d522b7c6310ade199aa05c81d085542be85793f185020b129b2c6690d714b7e10892790c6718cc33349f793ee27ec010529ba4f24a6c10652d9a16e504a94ec2b726c949e6106850304211f2e3e584baa3a7201440a836708ba104a7c6c19b24f53a869ac879494732244383492b882611741b247b989121ee21d5c3ab22711ee62d586fc87570eac14a892b1d423e3451c872124f20a1c03e819b0f7208440fa81fd23a61f5c36e8d3d20ce1e343de935b0af6164437e84891a2549e651c8ea11f1a01845f283ab0e4251e45f54f5d9ea23d747aa86b707e60d0c7ab4f8d87563e343908c471d4203246204f8d80c22e5403e83ab052a24ac37b857b0373419c3c687bd281606e2750c3ab052a24ac39b86f70af63a8493c92fb1f1949e6143807d0336419c902d29d03753e36750892b07560a5439b86f70af6507c0308beb05563e343ca946e9f1b01845e8807f100a380a750c92b07560a5439b86f70af6507c0308b95185201f48338ea10f193e2e0a982369f1315840ca43aba8f60eaa7bec2a1058936ce15592de910f066c0da43ab925601841d58cd318222ee4144906700fa066c3c687bd28190eae0308db3240a24ac15483ab033650e493c43ab80c236cc1d5920525b202b4443892b019a2f945f380c70b9e3df47c58f890d661c247c652d99b66221c947c2b31ff30a34167488780c24a3a1d5cdb3051a24ac03092d905661c9c7fc84590756066c4439278875707c45f28bdb178a02b48c483d30f32173c18083aaa5b301846d9928fa5b248169028c449b670a3497d8db29ff324ac0309335251d36ce1468ff9284e36ca93cc07d0f730a1c3dc940c9b6724ac03082a924f208440fa8db303360a1c36e87c90f2a391a93cc06124f207f49f854278e7628e6146892b147136cea308db29ff301847fc492b925644e2a0ac485070d474e15182ab191924ae49591d2a4f7173c75d51a9a41a1e22495c92b235224ac146807d20ce1e343be94150e4249ec62080af284d49eea0f80af24f630a2a0ad0670f1242fc62393dd855a386a495c6610ca2198c32c86e3051a0184497892b172a2f9c5eb80ad05524f745f2947917d60acc08c87950f321e5c87487c522265054238849117b64c642e78ebb174e066491354158e420acc38b8b0d0b8a45d40ef825128d14f7614692fb00c20a3439b8b950552196416782af27e14d8e3b18890a3a718f403091d326c64f74030863d26c602b4a008d3b254e221ca0a4d7d83fa35f2a0ac779284d500631e92aea7bb01845f482a928014cbe31e932ea5b301848d492d8a65f48dc2898878a5b32faca3c8be4a3a70a3499792fb055202bc8e981fd055e49e40cd941b1c8e054c96c52afa55e419a8e9d32f051a018415491d3015e4f74167873b27ee5006a1c934990f24d229fbcd43293234fa9f8cbeb28de42e49fb53dd819a031c05782cb1f1d4f6e94e81b4a4f301845f4927928dd4cbe31e8061265d4ef6a0a8ba6a6c731145ca8c41277a0a2c2c7935f8f2252aa997cc45255e4ef2986cee11efa06147bc52fb85661cac16752d9a6c60762953c07d17d14a5603e8beaa523176c389459b8bae166a947cbff277a490615294309ff3311c1568ff8a3a74ee46468789055650e27fcd43127793e5628e949e9f0f14b436b4f7b8cee3be61fb87a890a702c406c417d82fa3f749868f0682fb05f40c181891fa1212642988489cfb09c410481c89c23391c3cd889125bd01860309138819750a40e44061819638440304e39a022403c2f9900c9c230a4c70882cf1c47) (ReplayFast.packedGroup 6 0x53b614b86490df13d8e00d80171ec553ae1f89032a9c312141c794e1071952962ab94a4a9d3071c2b994e789fe16e2060c01b002e0302a72c5330c01538e31e86690d79538617783f0a9bf1c84a6ec2b32255536e2bd81ca9ea30a2c7a854d985661c9c16754d79d5e1f8a90bc2b1051e485aa6ac205046d534e0ad94d1856a51daa67c15b056a440a868c2a121a12156203863a89d7215427554cd850642caa65c1430321532685f90b71eb1531e14182c4a98b48a47234e1185523842a61c57b0c7a1bb2a1bc283286d4cb6874932ca98311641f554bf8286065a424c8490b2d52f62f5904282af121c0ab54b386920ed41d45459a966516462354bb8e660b3aa5cc1430132072aa59c5d50b963102a37d46f0fc152b614d82a1191907ce85f90b728d24dbc05381f29af70b6c16f86bb1af5524e2449492a957157c0ca41f38b8a07caa54c66f014e4b92a53c29128f5527e14892faa92b1c8409254938b62523632a86f4a8e30adca385253891245d437c859f0b62494aa45c2ad217e42dc08b930310ea19c4082547f8a42136aa2cc5cf1a7951161308238a7170ad40ad938b0f36224443a936f0cd217149bf538ba8d2029c9afd35f0edd490e9c5883f0e12490aa18c7952311509e85f93dca81b111c61b53b983d64d7e138883ea65b1f8c7be5315840620fa94dc29d0f5d4a560b381e8a50f080c13e464b840a192c8dd5223a17e42dc96c82711eb1485e0cf8eaf11161e547ac51b9a0ce0786156943083bb078412b81dca35f15ec1c5514787b2488a732c5231cc93abe14590e921923aba7aec57b26013d6615691469ea3475c87e8dc69ba30a946e84eaf9a9e43ec378422b820608ac98a81169d430a149964e1785164d7c6a74d298072083242ac6710cfe34a23d6d46b0fc11de615093048e030a040db43ab8bc2385a0ddc5290bc9036614081ba80c30a6c3389379058d013689c83ab0562036414a8d9d075601346e783ab01b20a541589445059e1ccc0308eaf019234e405792868d770074009809a837306bc3c440d7854e1eb43c4404d81ae01341d582b101b20a540fe82110de60b3a069c2ad022d013603083ab01b20a5415880d70e0207f40dc80d309121bf43288661283601340b4825d00fa45e20dcc0610756036414a82b101ae1c040fe81b9288a1aec24486fd0ca219840268f511da609743bc8f59242e51623bcd17902d2506a380c1fd25351aee03080cd01423d4406680610142036414a80d703fa06e4a2283ab05621b8c0268ed304fa066435d828720ce1e243c692170f7a06140da46bb8756036414a81fd009a097437190f500c203344978be517ce2f44a0d83cd02d24ebc7ae40d780c25114757947f03720184a2283ab0562036435d86f301ae01f438040d780c2036406683ab1d423d443bc85b100c24a5406b8f5927711de603083ab042613fc2de84c70ae646ba35dc1b900c251141d582b101b20a543bc84890dfa18f442a940d237201f45f28ba70d762c4a8dcc07d2529215606c829500c20eac15891b910aa3d428dcc0d9052a122437e866100c251141d582b1252a4ee442a8ed31eb305fc0c58f4d00da3d5a42ac0cd284e003494d82712372504a3bcc0610756033405080d31eb23d4494a828720ce1e2442a8591290231ca06ec2950cc6121c37e40d780c21de406b80dd014e0eb40685295974e2c4c1228be69d5f34f464692951d5d4ee659a82a70f5a516235dc5390d751de63bc877b21d24ee4a40c2ad0f5951fe06c8295075651ee15882ce81af035c3bc946fa17e51a615681188373018406c8733052a196437c848901a608440fe86e10af651140dc806117ca3abc5d3544587560ac406c82950e6e0b3a380cbe517d62e9c5898be707821c0241bc485106e0e3aa1cd0b725854ade1b692b710593bf60c08efca867165468642bf85360afaa00c4f329214fdea488ecd89f23b329f6c03d07154ef62e280a703d9053e0a78212a5ef4df43898491254f14b43544f878a963e1a868d0d10e0944ee89d8794a48304cc09881eaa42f4b645c05201a1721c0a8e6c85b0bf9441e2488718a177403c7ea81b31ea140e69b782ad21753dc60c48efe9ec7030c9db4f5f841a49e40a84855990e06bc69e40d9819a0364092425d8dd248020f1c1e32395036606c81fd10aa0eac158828d059e09747b88f631ebe1d0438482389ebf171497d8f5f1a853d8e1d582b1051a0b3c42a80d904ba3dc47b187410dca40e413b8a3d03fa49e47498238a07307f4158828d019a07ac0f7827d02ce441a7b1c1fd07560ac414692fb1ec53dc60fe83ab05621c9c7b1cd4325b251627afc2ad2901097606c81fd25ee215206cc06101b2097464592a71a763abe05783c121da4cba12ec06101b24ef442a924120cd06be85b90390dba0a9485f90b702323d9405387d7033207ba06cc3ab05620a34167873b25f64fdc14692fb07560ac4167873b019a215403080d9255e18f410b81af0c1651b412e807d1ee10976158828d059e181c30791cd01364fb49db801d1c9a51120d7c28d07560ac4167873b25f64abc31e821700c20334a3780a7239a18f414486db075601f48338eaf1ea21d8c42f857b04220eb40fa8271040218740f5854f031e1a947a58f5f035e1acca3d825c81b30a3497d83ab05620b3c39d80cd10aa0184a008ea101b2))))) (q (q (q (ReplayFast.packedGroup 6 0x10a46428c8123b6172c6dd47fb9d221a0e73d83191aed158e097827504de08d40ca84f92bbe1ba4373846f08ea575c26d82dd08721fec36986d50ac6382c7078e8b1d2225ec18c8dcd1c7e39c4214868292f735846a98221085225ea3fdc19508de11d416e843904ea09bc11a87fb1c16383c4c68e8b9ae23a2c18c8e74931b1b944c68221044e372a707cd571bf20c646fa47fb85ba09d4137823502ee0c4c2b087fb1c86383c237847505ba10e43728ed1044226364cc897b0cde2632721c6e30dca12bc3a047fb9be6372c72187fb1ca9382e237847505ba10e413a826f046a1b944b889d713de19fc72a8e0b043e3782aefc6e70dca147c36686a4abbb396c35a8ed099cb33bc1d88ce4abb7149c71755d98a4a17baaebc6e90dce04bc16d850509b557567418e67063235aaae9c4e309c239c2ae8c73b28f5573e1e4858d23695736ae68aff0b2a2b72ae6c5910b1e2b7aae5c4e3062e21eaae4c51d0a52064a2a3c4850a8e108251cc2ab231217543cd8a38a8e70a84a3941df853a0b1412881deab8f17346c355c587aa02b49ce55c387c216bc30f5183853e460a7c6c0bb1f195706144858f236951463729450aa730a3c7575379856a54e28f1c0af077e549a398c29509061cc28b6c7e91012126a7fec243057d00ce01984ef027d3fa6015818b0a1a478c8d24fd3a466428a78cc2a126f23df277dc485071d3bd624e916d10e90f461e88acf07862b721e8c3d1079633920bccfd31dea3c640bc8efa9fa73fa40c2817f1fa53fa67f4817b1ff956fe1e783d5159156f614981411b41445e24b9117246d46be41890e92192353c9f18073235d51bea3782c6ab7714e412286c0a8e70a1424d8777106220ec864876528e61acc1615327850a163c99393f0ab731964ac145ff8bfe56de42d8834ab6b0a4439b941ea9f31ccca7c55b385721c4aad8c521061156be2cf92808cbf16c432f86fcab170ab4981557d81764ba28e1c6dd0336470c9b8527b817649eaa83c2ab0eed4906ac58325063e4062188c6150621471e141957c9bcb0a5ca834113854a044a361c6c3238d21560d38de4840f081c42a47c784ee00042bd82650399086e3e3821a80d749040355385850a4e1297ec29325f948ae141922aab5b553c3ca55ab854a0ab46035311a622126a319c48b0c6556a614486eeab4f0a1c08755a583fa0844ad1c25f047155f6143957cab432f049d68b9cab3f35e45ce522ba456043aabbc4f72aed3fbe7808fef02fe401aaced01b1e0a0c64810559b8666116aaccc41f0421565e0569522ab2b0ab43bb559397ee3064a478c0eab230054006809aa26f44dc24e558f8a5e136a70fc2ad1b0d0e0e1c18e1e835306a42bc4f139e220c5c789558dab16062c1929006ab17407418c9022ab133c1c78083171e055586ab08420ab0f12f41875585850e0432ac1c2950df91dd63ba849ca6234c444175573825e55ca93ec293039249f40e655818542361aabfc27103fa3a62abec28b177d55ee04e814b25ae34a2aa9c2012aa555e62d680dcaaef00ec17d52f18526052c9788e7d041955d6141810eaae704cc0e44f7d850a3df2aadc84d0715477e2bd80008a0314048ef4405880a556aab8d2c317e954ce156939aaa3b148c30e4a63aa665474531556fa29a0bd428082129fe33c140bf8ff0aadb153c89f556b89ea13e4107556989ee0beaab3c6710cfe3322860d0c127e139f61498e7caacb0a549d786fca5bf102496f556389120e1a204c1ff04ea08042045549825e5522ab0d14d0425557e0a3803e812b0254010555d83fa0adc11a555b83fe03c2955c4bd255504560de8114aab30a7c1625557951a374454b55558cca083aaa9c6532375106620e84189c8b0a4c7225551902a104aaa7d0e9021d55366598d791779552e6308dd1199155260988190aa8f43a46bc5149a29238a2aa2c4fd05e9387e27e8e1eaa870adc34b94d4aa8309a4a9fc25f041954f6081953aa26f44dc08b553b837a045a861c29f218554e67068718a4771b940fe923aaa6f2e74a9ad3a5154554ce1e883c314c954c62848542aa5f053427a86249fe754bc7f98fecaa5f54bc78381811dfd54be0c1817f201954b6029941aaa57303c6e88bf69eb743d47ad827caa53132425e8666a2230a1488894728f6f156414287b6aa4f0a7c9ce5525a26e0462a91c2a9273554861238baaaa3f0f441e58c1aaa3b0f2c5a4551b853e4e6aa8cc2110c6249be93c926eaa2f14c430e551589aa132c3544f59a16e42fc0cf82b51eb1544e9018dd0aa2335e4875d0eb27e147368e6888e87eb0fd421c550f890e193c37c54db851643a48648d4f0de201cca6d550da1ee1bc2a85c247202d542627984fb0dad44162799104804b0c6401580248183030472954578bf240ca7cbd4571f2d54167f695051fa9003e007800d0185524627c9490aa0f16cc32a86f6aa0b05ec77f550380fa0a7ca20550189224df297ac147032108ae152822a83b7055412281db25e953fe32e8210a9fb0fdc3ad4e478556391aa7dc2b5244553e61488156a9ef0a1437846378a5618daa7ac2a5055a3232a79c4ff032d47be26491eea86743246e34f8b8f2a1e643e487c503ea3e2c0ec516fa2de34445f485911a7545bea19858d22dd50cea198be4a9e30a0c86d4391852e0e42a77cc871ba2349aa1ad4351c35) (ReplayFast.packedGroup 6 0x147c11b8e071d8e08845974181830218f40ddc2670d59060634186e50302138c26f8310830306ec07e86d905d6211c422884b0fe2466411e81811ca239c428a8d6f0a1a00ac9048dcd11ea466c1fb8349085d06060dd80fd0302145c6da8d630092488228bc50301fa1b9c37185170cce102c1768e43006a354228bc6d10d8e3b42175c50d01fa1b9c37182eb0a0606042a185450be21abc0eb8667081639ec6df803505da1fd43b88d77009232120c0c5030a1a06ec07e86e70dc6060472a8e3f1b621b1c01a866708160bb43f791990a2e476c6e58423009e0c1a28bcdf3030635820c0c18b0302355c28186e70dc635c43638667087e476a175c0fd1ca20bac28ac18b1add0bae2a185450be21abc0eb8eca83771a0c70c81bb0a2a52bc2f8851701fa469442291991072372c07e8d5b0be201247f441bb81fa1ba4372853f1c7621ec1758e6d131a574c0dd885c85d721ec4ef8e3b0a7e14541d680fd0966240c25586e50dc652bc5a895cb16ae2d545a788470fe2361c12695cf05d521ee4ef853f0a2a03f42598eab1c9219a413782751ad621ec6ff823702fe46524efce3b08b2075a42ecdf510ba38fa43dc6e90dca06ea42ec05110b914fe71d86830a2a14fc25e81d7131a1abcae9887b13be03f425994af08b22d424efc5f31c5521ee28a80fd0dd21b8c2dc8357295e21ec42387f105d7356c1758e188d071454713453f8dd21b9c097853f0d06136a4c6c6d103ad240e33487fb9bc25772341c4b30a2a1a0a356c27504211a0e37294af1206172c484453f8a2a13fc29f8e2b0be6389a29fc5150a061ab427f84dd0a2e03f43418ea91cd23adc29f88470fe23a2c6dc46838a2a140c34186ad8d5e075c75a86b11d95075e37186e503ad1a0e28184dd0cd2145407e8db70ae2145c16a853f108a466441c8683107a189c6ee4683948e11644ef451586861a0c25984f90ff603f413c826f0dca14548b381eb29362d5c5a885cd163d1a0e25984f90ff638ba28ac6171c7503f618986ad0a2a453407e898d10a21a0a4c6c98d063a0c64731498d9ace0c546b140fd862614548a680fd0d5a359472f83231cfe25ee7488851895621423fdc51d2541145635680fd062614544268861095a1fec428c6e30dca2142430c4b308f2119c1c48d5d070d214636a86170e81145613382752b321ab4259831310a215b428a8d5d01fa11e423383870c2e1fea28ac4b308f2119c28a803d0712184c1c7485184ce09d4a7f451584f2099c28a46ad8d5a03f4189826704ea3714aea46ad81fa0c4c323884d10a2191e4c68d65062e358a07ecd5b0d5a2ccc18983271baa191c07e818b030621844078df490c304bc2828dfb1be5191e323884d10a3099c424c2752b31191e35786e70dca191c7438e748c8f1ad471f45419c16015c8b240fd85ba0bfc25986e908f209ec2378467025e386401e85052bae453442681ad1bf618dc283852706ae102c42480fd1d82107c75e86270c8e21842f691e91bb503f6aeb85070a0a21442a0897b0be203f2428d14d06ae12cc01e81ad108e211442885ed1aa615c42f985969aa7388423782dd025e119c374847904f6141431b8d69207e47a46eb48499aa638142b885f3109225ea6eacb3305fe0c4c37284df1baa398c188d5d31cd20c4473d4dd5909a107c7074b338d5a0c946ad46ad921a1ab46b5490d825e13e470046ad8626092e72484b30dce09bc37186e504ea37542b18dff046a05fc10f8b3d0d5a3ac412586af0d6619bc7568b330a0610fc33346ad8dce1b9435645638f62243458744b38ac612cc189880f28fd21de9df88a4896721dc70e8e671ab6158c0c78177025e14bc6fd84ff0a06389c8f884b29b9b011464244b39c2a38cc6e486b7008a373425951f19c561ba437285f10be617947174e679c3221dc2b1812f23e136de7568e671d6236dc3138756a8ff21dc70e522d805648f28f8c50523e1486627f8e2aa3e338746fdc6e90dce0b74ac74df98bca183c6bb48779ab6158c0c78e270ac605dc37486e70a1a0c7c43b82db0a0a575c8d6852d1c2a37e490c91f10d6a37ec76351f1a3e212cc2f8922d01fb1ba43718e2b01fa3882916c5f71c5d37e62b188772bae14b418f8845233238dc41c8dc890ef37e470c8e3309c600ac02481770dce1b8c2818c8510ee1dac35787f10cce102c7214df99c3205dc18f80491b9a37e28edc6e70dca476a6fcc4e10a1a21ec8d292190d5e17c46fc51db8a5a1a8a745c3171a993a1e29584370d45390e27183252411383e26f84e11d6e3a7c6b48e869c171ba413c826f0dca149c95181e90bdd380637486e705ba51fa6fdc5050dce1b8c20f86670da23b426fcce431cb5378637186e50d5e075a6e6c84b047a32126e2d599109936ee1b1919a9aa737ec6fa8df91ad23802023c04710b91ab629586ac990b0c949164159808e0b7437486e70dca04bcaeb84db09ba140c6428d530d5a378476386b702b1354e37386e51aa5321637386e5190a354e3568eb0990b1b9c37283251cea1ab621b86ac931b0c7c1928e5e92f7137c2f985408ac709d4137823502ee11bc23a81952bbe158c28385530a9e1474290843912f6390c768497b84de09d411a8e151c3a09e413781eb0dca25ec6e28e05044610a44c68c850b9a32024bdc97b1b9126366018bfd0cde301a4bdc2210dca)) (q (ReplayFast.packedGroup 6 0x4f8c039857b0716154414592d308b227fa1afc4a506be0eb42a0853d09be126c41890c927c60b6c8748d4f00e6158e2bd838b0aa311444f8453d875a112429e89f089bf28344fd848509bd15061af84a5095620c4436845908aa102c37584c309aa199c2a0849b146d150622a83ad05160b6c96988830ec6353c039854109be465c23384450a8b190c1d682dd0032004c16d849b14320d1429886b90cd219bc33b8213148a260493082b722b5150600f80190026007424d89f68a7f0a84161453d8902137a28bc4d10996130c26a88cb1ea228b228ac04d1195143e14590e921920d846a7450987620ef44fe435f86be0d74a014507a1fa4f8a255d0e9219246f42089236894b0a2c009801d094a274425588b7013a01fc1c090e90f2220c4442849b27c6277425782db1ed20d742568f6e8957047c25545038dca123c87144ab894a27444ee849b106243a48648d7927c624742bd9282894b12ac1d684a5095a277424d91170a0620c424290e913aa10448de450385b60b8424d9117106218f487491bd082210844ea44a5894a12ae16d84df090227748d7849a894b140c4ee84a3895612942514503875a0a2c16d849f222e20bc418863d217e43a48648d4f27c601cc2bd883713aa190c4f3844713ae37444b881fd04220a342e1899c89bf0b7c16d93b3071215ec259c0732805128e16d8e771cf6128c87144798ae615d40f744758262136c011801324bd00be022802e886b4904ac4442f8cc64cd2188c4e9085d0bb68a6809700790bae1758b7d1a7214ec67842eb85d62dec29b8b4e85d714e429e8cee84970134535418190620b220acc28b265103f61e58d14808f38bc1cb8e1c806303f422c803101fa011c23c827b04ce11bc23386e302b20bbc96f415980624fac07ec2670062212442640478062111421f884c8063011c01880570a5e4a7c40740319c3200c40ac80fd1ab6011c4868e270bf248b43f88847086905667158159006212cc6ae82eb1c31056670c8047121a389c6ad802b008e00c41d6886101fa138c8c887f50fe21dc4423818104960bb40ac85f12a61092e0c083111ab50606023890d1ab604bc7138e2b030613fc6fd8df082b30b7437486e7025e13fcaed84da8063060401881591ad624346b24159806238840c081591d0606044bd4159806238844868337049500c623a8e21006206046b286e90dca35b42938df8806300c4023c1811c3900c623a8e210062137c19b8541066e14c407e84b304de09d4727818b008e158c11a8ddb1c0a2cb41118158808f14bc2958e05008e3b0223ace210062137c29880fd0be6142470c8d5b295e150c425823d1b9a372221ac50f1be100c60c08e1d121a389c16e86e90dce1b9409780310a4e136c2f284ff0c1e3ae2018c12f006211d490c8dfa806300c470c43119b9a375a018c03109c60b7407e86e908f209ec2378467025e38bc715850909fe15148d286370be21fea018c0fd0966211c3f88e2b1aba360c018843506ae0bb430a8e3a830314fc37486e50622060428e85e50c1638ea0c0c31103020e642598e271b5242a423acdf10306356a188c3971c5d0bb637486e329cd0bae1af8d82830338640c0886105aa03f425986e90dce1b8c372812f1b5e00d417584e9062213e4176835d16922d8c47b88f316ca466c26d87ef0a0e154428e851f0a9a2d845af85f50afa3b04335883c85db0c4427c82eb09d236bc01a818110c203f4259812f08ea140c20582ed0fea1dc49088d668a071b9c37186d30ccd11d637486e708ce1b8c23a84211d3e1454208851716da23e42c684db0a9a2daa188c2eb1b5e00d40c0886101fa12cc23386e308ea0c4428184210bda143433d8e9f08222db45ac858d234d19ee91e91090d0517b674a8ead06ba10445ac431185d613a46d780350302218416a80fd09661ba437386e30dca04bc18886ad1d2a0d745b188f711e62d948cd8b5f0afa136c3f785f50a0e17b4755883d235a14946ff8eb10cf647fa356c31105d6060443084b30a7e0d742fc8b5e8a7f0604710431185d613a42bd8daf006a060407e86e70dc617c4188850d0a86469c423840b08221fc4311923d1d3e1b44333431185d6060443082ff01fa12cc74a835d068a2d22175cdaf0302218407e86e90dce1b8c1758e9709fe16e42f883111d2a14348d3840b08223a7c33386d11d4d0bae6d7818110c203f425986ad0db22114175853f08222d2c47c8e2b09661ba437386e3025e357427f8d9309b615342dc42eb89660d7c5ac841105d63ab2422c18110c21ab436c8daf096621141af8b59082238ca422cdaf03021ab436c853105fe03f4259853f08220d145a546d98dce1b8c28186670d5e1b443698eb51afe3ae42598d5d1b3d1ab66d7818110c203f4259846708ea108428186ad108a1b6442e8b49089e2d8242ec4b301fa211436c83b110ba2d4c2258b4e90bb113c2248b7c908b10f421d8b4907622d3a36cc0fd09661b9436c884510ba2d3422483b116e12176372866f16ae11241d88b80908b2d943378b5a8db338dc37291eb1c4d1ab620586e90dc614348d385f10b7238aa341c50d0bf2469229fc4b31d6e35746cc451796c623dc5ac84db0c8615445b045158dc62d2c5aa864316a61b54753442f806236ea188c6111d4d0bae72884b311ee1ba4373826f04ea04bc27c84db0a46) (q (ReplayFast.packedGroup 6 0x7400c89f711fe0c4c37584d10996130c26a8a2d0ad216e42c6853b1e7512ae18984cb09860b7416d8ed91dbe3b5c18b8edd0c2e15a2252c013003e007400c89f700660b7416d88cb0a2e027403f805b1db23b7c76b83170c2e3b720cec34d01b600cc28a83130996130c16e82db07c206721adc5072379036e094834d141a0b6c17080db06b627ec242842086b7036c1a6835b146e134426584c309aa12949f1882d0af645e428a80e528a912961a6828b09a2132c26184d5110622143b1876523ae35e44659179023a26d47fe898105264cd206dc34d051618f491b88850a2a1d9406d44a383fa1076149933c86b704a41a6845314190d361d6812906b6127c41890e91a9e01cc86493e30af60b6c91b863d106e0d3445f9067083911d614794d886b70d34019831307d50d360198313069a0fa41a683fb106243249f1857b02520394874835b05be0b6c1c78485083b4a0c492435ba46e18f437584d109860b6c0d685bb1af2209c1ad43fb875a127a1adc9fd106e283a1a6c3e101ca04a41d68019000a047424e882f106242fc8748d4f237a0a2c36d90e905a246241ad811901720d321adc2ad054a0a7c4e7896d1342251c37290dd1af224621a6c11701d21e84188c12b025a1f220eec2a92b8904a61d6803303ba127c41890e9237a432491b840f01e60a2c969882f02520c4c36d87db06920d34188835b07e20494874828d2a72574449c906711a90d7e14695d086b703341d6849f106243249f1857b21d2353c8de802d00660a2c16e82db023a0d6c4138435203e185c8c189b886b701cc045877324ce0b4444a89190e9602e4a8d4311875a077424f883121d246f48649237081e20bc36d87db06924f8c2bd8311129a0d6c1f0928312b65704487435b875a127c41890c927c615ec45593a52506243a188c3ad03ba0c1629e849e83bb04a41d684d10996130c00f80190026135416d801d0a2a039400281dd13ee0d24182857b0b2a45e4a2a81cb11fe00c423a8fee860b4c849f141dd81c603941d680330dd6134426584c305ba135416d83e1145a077418291790b76163c4138f2320c23e6c440831f0746216c2fd430589aa130c26584d107c228b41d6803305ba0b6c3a6814128aa255c2f494db0af6173c83188590bf60c7c79241dd8986132c18982dd05b606762b4843482530eb414584ab0fc620c424f851501b70474aac89b4806702c409480db141a145401984a505161b6c26884cb0986007c00c801309aa00740ee83db07ca27dc51683491b8e21e44418763033a46f20eec03301b602c40948a0d095621b41af84a50dd6130c16e84d505b607742088459088a0d143338a3714323f2c298907908521ae20eec0b10252036c50684a5268a116451b419d881a1f6a094c35f024f12b425784a109523a8c75390e281b7114425240b186be1274094812700660d7c25282df05b620bc418883510761f0487490c909561df442d91bd1a9e48dc9f18073062218f4276857b0fde20dc1c5838f07b20f6c2338469141e22fc6d6857d00ea249418287570c5656f447c819d0162173c0ee80db030618020cec92505161b6c4a7819d2a7243743ee89a9053625d2182ca0f11320b4431f883d0b925392094c033025220c487490c91a9e0d8c9f1412986be1272093c35f093e00cc252883109561542028c07f258100ce0198459094900ce1af84df0c6e0d7c26f841d00e600cc02882db094a0a2c24e883121924f8c969856280a30b6c4ff8541071500ce1af84df0db6021404480790cf601445258349093a20bc41887db21d2201486491bd06ca48dc2c1840f0c5200ca028c35f09be127c26f867b00f20224042828b105e20c4864923727c64b4c31f835b0b06128c019d0c927c648dc27390e9237a0d7c20e84a50db6136416e82db20ba398473184d10996130c16884d50fb603ac0198fdb08ea400409480510a364d3a019c0eb024e00cc3cf874b060a0fea26cc2dd05b64f22251d0c927c615ec9418930883b0d7c25184df094a1bac28785ed0d0601cc26c83e507b61d2420e80890cf624c414790f3093a256c29ed20d105d10761af86eb093e14f44fe89ff106220d4245885b2b82107449095392b7a25342f288f68d070d7c26f8637a742353a26cc35f0946137c2f684a500e6136446a8637117619ec24e883125064e4443b467b8516573a31bc2df07b253842a288be89b301cc26f85ed00fe01f426c45ed86be15062bd913127c51366287835f0946137c25286eb09b2134426584c309aa0b6c29e8541090a0f6433387490bda292c49c82c9106254e4729895f0bd202c42e78f9c8bdb127c1458831106a432442d92d3124a283ca9c95bd129e23e42f2c5cf21dd151632191168a830d7c25184df0a7a12943758451091514f616f82db071e27fc898828b05b60b8491b92d30c7a10844f8450f85b6407a26fc35f094a128c26f85150516134426584c3003e006400984d5003a0f941ed8a2d264a27da26fc4a506be128c2288a370dd6130c26a82db141a199c321906889470b6c25184af20d90d7e252835f08aa0a2c29e84590a1e0eb426f8a37227a1502287c50f0a7a150422884551419150629e84450dd6130c26a840b0cce150422a8a368a8321b441882db0c8641d47388e6f095e151229ec53d0a1e467229ed19d075a0b6c87490c91a9e) (ReplayFast.packedGroup 6 0x52521d4c17109a2132c0938515075223440ce8a4f052e17a424c8831100a283c1c8872123c626e2507c19f11a2004c00e809d13fa01fc9708e02875305c409385150b8a134426585e9141e0ae40ce8499149e20bc4188877224e43a44fe83490752029c0738073021e0a0c4ee89b8941f067c15c86e50996130c00c8013141a067407180e5149e07a414b81c721ce497a506c0190bd927ee24786e5003200144fd45ff8bfe127a504d54f106127fe01881c893f712a487149f7855a4c4243dc29526a5106616f82db05c2106443d46478c8e57524f9c01f13d527c69d08d7893c7067452d49df806209e413381c893bb0a446ce49d58b2236124dac4d109860b7c16d86bb07120e2c4c6c4890b75158e2b188d093030a7ca63497b850a371a4b8c28523011fee1de87fa916350cc3f14849833a25c4012845908a6111c24a82db130222c450489d7144627cc1e7871b05ca2122458c459004a22c44b8811d12f625c42238459116204744c083cf093220bc85f8dd1079e21b4363896c930f0fa44624981804a28744f189fd0786126441790bf1ba221b44c3497b93c627444ce897587921b1e141918284db1c6c37290e304da099438a86c70df125c622c8971077a00941db89e292e3111c4b8819d0a36288a4b1c19d12c525c624c882f217e3744436819d0a36264a4afc19d11b90f461e883c92b7d231616e82db12be3ccc18b831f1e3d22c622c8025092a0fc422382dd00320b6c00e80c31162287446289d7077a02bc7cf8f9906323b92458c971003a00640618459004a12541f8845905ba25ec1de89810e4e26744ba88b093030b747d1907d015e0c0445b497b804a26e44688727015e0efc7d14975815e0c047cf4971888e25c422c8025092a0fc422c82dd23c6234445b83bd060241f436a895e92e3478c462495f85ba0b6c82e84a520ed255e4038834917f0ae445f4025804a0a0c2e18024929f45fc161494d91ba24be833893c924b44746bc490d91ea0e446bd490384860b1a423c3b1093900ce0ce8a52804b009408e80330a790c1685f8dd08067009438e88f5052a26840198461224615ec2d68d85123100ce0199387060a251a027c9af06022672012c8471206458400c801d018602bc261801325f60a3c0a882dd05b63dfc7c08f791eea3ddc770930d009e0092481c8470066006400e850701861d9c8c4932f128e25b42ef9398908f22c40ce949f11b900ce4818033121a56d40ce8846923b0adc3479445249900ce48188f5023a00cc4e4490d877e22c2019c3b70065240e48183b1077e047445d49038762268247fc2970b5a1bda47cc29725dd23d61f0868389121a0a479c19b01763aea1b4c3b306d11d5e2bd838e8a2b1d5c4da82830a2a0a7c7e948cb8e6e16b49ba48bf8bbe07ba44dc7371055226643986c0912b054410947a9851a4cd228dc489255914563ab82dd05b61454223845908a628644ee8a0d07ee1ea428d898102063efc77583191f81146e0fe944f0a351ea64da87a90a3521b60fe94488f530a7c32c8295042608440fe89811e12040c6e881410f521e54497867f21d229146bc886d255914563ab89b50506145451b829f0486091c4c088ff03fa20fc4ab86bda8760b1228aca370a2a27743ab89b5003e28f414f828305ba0b6c17093c324561f943af86bd141a121c210863d0d823c4c18f8325208d1af63ab89b505064f0c3f2875f0fc242fc0168a370a2a277414f889b05a203cc35e8a4528d2045c025806923ca522a43dc48708411af616e82db05c2102c22d8491087219a435f86bd1e260c7c20890468a2b1d5c4da8515003e28f414f8283088a286414a887b27861f843f290bf216e1d7c6e89303130229140fe82b70422538c93f487b852a090c123898111fe07f41068141125e0a0c16f82db2a220b144fd87e307b612241c490e9285921de16f82db0b6e025c887486d891227ea430c19d14021344261801305b6007405185c1127a02246bc8f691ee643a41ae91fc90bb1654839484987d241b2423c3bf11b906ee0dd90e304ca1be416d8e7705c236f42108411108b0674509447d85be0b847648ecb08f920f6a5991270f111fee1df88d08eaf047428a474d8796127236cc5f107dd1ab63c8875a8d070b7c16d938e8cf727444f184d109860b7c17089eb0b7216347148eb908f918fe156807f288118de1e083b3117518a6502882d128117b607280048bcb06744f54583a1ee15622b1c0ad12b5154605689648a8315044fe8595126115062c6858f124114f60ce89c88a37067451e43ed87da0fc424085028a2f268417289a88a1f038c0f64507851a4bea276c8d111ba163c45244df854a44da26cc9ef07320e5c81c44ab89024eca0cec033003e036e06d82dd05be0b8409384af094212a418a8e8d1d2211f206dc2db095e12842548e7b1cee438a00fc03305ba036c00f8323062a3c0a00fc033003e0672252c3251e550d360a08293284a439a0cec2dd05b6567206dc2db003e036c80d4129864e3c7206dc2dd05b6406401982db063a3ca4019831b063a0b6c7908033063a0c4c26182db0daa47e41cb8f24803f00cc094834d141a036c47f819d094a039400f83130996130c16e82db08a615acac6401f8026007c00e801913ee0b6c25584d909be185c3098f2906c63d0226fc2dd05b610d226cc013003e)))) (q (q (ReplayFast.packedGroup 6 0x267422f8441084e26ba062c5bd018917fe00c800521c6099c13c8031038d17b600f8515094212a4017801900260074371930721c6028c00245bd803e047c28a4541833a280228bc8f7120e165447340c58a2e007c28a80db018a11544f740c5803e145406d801d0026027401780190bbe1ca406284a90a0611546b988b68a2f007c28a851701b6115445b4517803e14542e284550a2e0a0c15093630701145e06d89d0894f007c50c444b895a36346c784a90942438a170c5171339007e00f85c513ed05c61df83b11175007e0178171004a007c50282e10c16009416e82db08960d144f7444b85ba0b6c1e183fba052129480d42e1805e009400f8a05076240cc0b8c02f004a007c0b882e1139e183c30483fb106220ec874876508960a7c4e789e30dc20a0c0878a59058601cc12394551211112e5028d7912810b86017860f0c120eb401285c51c3e0f7c26584d505c2278c37086a485c30f7c4cc82dd05c2137c4f1810326ea28a4230843887bf0a3492641718b8a0eb470f401f805e007c341860f1219007e0178025003e17140b840359e5200d479841719c3e278a058d50d26dd007e01783ad0d0600942e2801f13ee296a00fc495003d00ce4f1936f033a222c49e90e92b4d00be16f82db005e0eb4019851502e20f7c2449563071216dc03980b087bf00cc28a802f033a0ef4527417180661454284802e8163126c41890e9021e0a1c1de8930806700bc1d681710066120425591df0a0500ce019802e80cf037c0024033823e18dc4fe83b511a100be033802f016205c400982df05b6007401984a70896026c05183df2461129e2418a0f04ca448a019c02f006602c428a84a70d8e2462253c49f10761d94418819d094e43a436384ed85be0b6c13682871326043a253c53d127a11fe14f93f087530ea423f90950d66415223fc6b10d6e416a1d4d05921321ad48494067805e00cc05881710e16019c253851510921d242448515093e20c487486c704db24646bc89a080cf1b948718e2900ce038438f85150d8e26e448c85911341019e00c801305be0b6c00e838f070e17b404d402f806602c40b885c509a2130c2bd85bb005e1c7c28a85ff0d8e26e2017c1710162134426185bb00ce00bc424826d091e1452017c0b109a2130c2dd857b02e200bc28a8001141d00be0b880b100ce134426185bb0af600cc3728495024a000487184910e1a00bc415845a806b0c5c79f402f819a0b7416d83132796423c7d5906d20fa3f3479c8035005d00ce08e803280cf1344261898d0b7900ce0b883a90b8a02c4033803307db0acc4ee40338d76130c26a844b0a2a21243338845093e00cc41890e907da134426185bb212e190c2ff8a4e88971b9424784a909a2130c2dd82df05b6438c1c780e11c510ea60b88721083205c405880670e5a1c8439384c309aa199c26885bb0a2a1c242e2811d093e20c487483a907db13b40ce892e875340fc24f8033106a216c2fd86b50d62415a033c17101621b9426884c300320b7c16d83a900ce1cb439085bb07da112c8718e2901c217b41c3444b890a14540ce893d13e2280220cc19d149d0fb605884d1098616ec28a85c50d760fb407085ff11a24e9449840e18a82293c49e85911401019e1d481710dca019c20c848723be4dd2033c3a9016205c426884cb09860b7416d85bb01c21aec1f688610a2a11fc22584490cf6140c2b284ad00cd0fb616f82db1df5038605884d1098616ec070847f090a218428a40e181c2048c28a40e181620ea40b886e521c6006416f82db0bda505407043a9816205c426884c308c211c4385848f0a2a11441d485bb023a0b7c16d86bb071e03821d4c4d109860b7c16d811d26ea1aec1f6918e86fb23449d1893081c3134426185bd26ea2182058c0e1024e14541be83a90b8a27ac058849f106220d4874885b118a14c42fd857b0a2a05c442484cb0986159c15c8a1303ce4cda509c19f01ce07a4039818f1b2209fc08748c58a2a127c41890e905ba0b6c1a288c5133a0a0ca93810f141b029c4f9c07301cd02c64f5828f033e05c415c80e1024e1454424837d0752171426884cb09860b7416d80b1068a159c4f9809701be07a40c789dd0b7236424f9c531051e07342bd849f2b6e17ea058c2b90a2a212426584c30aca23144ee80b093d7134426585e881c305c4372837d0752049c50684d1099627ac2f482b90a2a0f6c4f9829701c215ec2e285fe81c3067c26584c30032004c0e681c901c207a40a0925e93e7134426185b913e61b1c29e49f3833e0a3c07281cc93d705c409385151092132c261856505ba0b6c4f5843513e527ae093837d10ee0fa2058c0b113d5264e039910e86fb049c0b884d1099617a41be801d002602744c98124941f120c2814993833e0ae426884c3051e07344ee85b886fb05c41be8993033a23741c8871f0249264e4af83858e420e421bec3a9141e134426585e9033e05c415c86e509861354509828f143a1454424819d14a60b2441a885b132611a4242827d0cce0e14879865706fa159c1678709205d0e162bd83852602439c48349939092067452982c9106a216c41890e9105e42fc00c82df05b60074061939f265e09344c9810f0ede01cc4838f5d071d287616f82db0902140c00084ad24b5284e5098a19824e1452509d1e30a79283e0b883910e3e) (q (ReplayFast.packedGroup 6 0x21244e084cb09860b7416f82db0cee25b415b871908c211444d483f7092e20d442d86010c06173c2bd894705c20d141c385671342533c2c8891885c3004c02784550a2a11bc06089cf004a26e41de8497105e0f6c1a189a1069238943ed40c18026013c060882f216e21d422c8445138219bc4d740c1809e115424d8514809f004c23389cf05c227040608515088611344d789a90cde0fdc43a888d2226013c21544418cde5652060c01308ce273c17089c1275a126c4b6882f216e11f415a80c085c3004c22b851508a6111c23389af139e11bc16e82db094226e4220849b11ea1cbc41782ad05c242fc3bb811708524192250c013133a111c23384570a2a26bc4e783cf092e20bc85b93711ab2251ca7d896c88fb07f496c446788ce212422b851488cf004c4e084cb0986119c28a80250aca004c4ce846f08ce145401289b90a6e0f3c29e849b106220d4874885b08fa21dc4c3447d8026246488584ec88df004c09284678026115406d899c8033123c00c4441802614f220cc7e127850e163a38390833b126c8bf801c82e31b543a140c5850a170a061c48f0e2103066d98946803b0a0c29f40198e2e1c4415b9514802704740b88121003a006406180c1003e004c8e280c50a2a1fec46888ab0b9e3e841f78a03033a238c1c288dc86fb0abc93f40c18026007c00c801d06fa05c4090851509a2132c26184d501821064220895b14062592220c1210a2a05c422085630aa20f54225c2ab2b8d110609095230a2910660b8801f0566277420c8963015a520a1c4c2b1220505c61c4811d02e2048428a802512be278c708896287130474009801f003200741bec0c3238905c6009801d0b5a56d439b828f023a55ec92e82ce81c30a3ca3d40478e4245ea01bc7330dc100be7ee8f07030a4032009c013023a1aec0178037075a048428a82df05b6011c45288d5113e067446e80e111a214e424e8831106a43a442d8d790c0622ec2bd910e81c322946bd89f11175011e0238037075a048428a849d106243a40b8837d004a03821bed067126105c601b83ad0242145424e883121d220bc85f802f023a391c1c482b1217e51a4053801f09960064a6481ed04e24b640b94047805e00dc1d681210a2a11bc00985f10242145401b83ad008e03840b88539274a24e20b8c1210a2a00dc1d6811d0026110426584c3005e159c00c801d0e42030c0578fa4808f048428a8037075a127441890e9105e047400985f10dfe05c41589067008d004e017811d006e0eb409085150896119c1be801308df4e8c47340138242145401b83ad023a112c2338849002603869d18940802700dc08e80e108961aec00984c3005e05440908515075a127441a885b105e42fc399846705be0b6ca3480a708b20fcc7cb910f0af6180c0c581871ded119e42488e314062342225c12101c21ccc08e8037121a53021c4c8ab20ce243a0b8c38902e20aa445540e1823a0382017c11d005e03860908515006e0eb4220402f8032132c070802f055e44fc08e81210a2a0acc14c8037075a0e2439b890d1f120faa1c4c1711156238cae388d083570a44a5d402f8032047435d800501c200dc1d681210a2a00bc1678291088100be00e84d1035600dc1d6802f02421454166827d03ea0e24220c19d274225321c4c037075a048428a87370e4205c445288d111c622ac143826f8552470a0b8c1711282154442f4171893a20bc41890b721d2419c4989371121d011e85b9223008d0386070803702e2185c26584c30daa458a0b8c019023a0ac400f801d02e1075ea64911881c30ac408e801f003200740708171a8f6098c9e240e1833a047401b83ad024214549dd849f105e20c485b90e9129a1c84399804720ce238c46a93ad1159011e4a089392586245201bc11d006e26d4090851505b600dc35d838b0af656d4023803701c256d40ce893c81c326d401b4047a74a011a04fc2ad273d011e452838911b900de08e8013003a027c01b81210a2a127c41890e9008e22ec6bc88a4808f419c01b892100fe3d5201bc1210a2a05c409085150a12009400f8037014e011c30f857b2a6628146c28940808f048428a8509006e029c01287372736126c156883114b6432431440378026007405180e6805f11bc23384cb008e00dc1a1885103ae4f3c017403781c2011c37184d109860b7416d80370b760f6432385e4806f038416e82db1c56191c1ab82db1c320b747138e1d09d200c400f850d1bd238bc01b85f324e206246ad40e1808e038426886e30986170471581d700621b8ca5781970a2d075e133826f0c2e0b3a070c4d10dc6130c2e0803105ba0b6c0708e851bd639a475c885103ae3aa472586af1b010e2614481bb8eba1bc2023c01f05ba011c710412984f227fa091c31b0251031605d80af115500ce87b882c805f06ec23e401f805e031400f851507ba12ac2d7868305b60b7c24083890af6000428180730b8a00ca062c5ed024603142a04123803e12b428a40c58bda031400f851509a2130c00982db003a12a42508123013a17fc2e0914921c61104044807f1149110616d844b1b2a0d746c440c5818a007c28a802f0882177c4a391890f2a43a41369307139237dc4fd4441818a273c00f8515005e2684253844104da4c1c29e4441855a1b7400f85150b8a1e243c890bf216e045c38383af0692) (ReplayFast.packedGroup 6 0x15c21a8cf3242e33d217ec04d15ea092c1c4892f07e214ec79942d1849e0ac40cf828d1c9a08bc98d82cf038a084c27d82d1012e02642d1806b0be6154428e95c902fa12bc12542d1849e071410984fb0c7a15ec13a8073056216e423c80df05a2048402642d18242385c57c4275849e01cc158819f051a393411790f526360b3c39b873f1b2e14f402691c500d6037c04c944724fa2be431e857b1c2d093e11790dd056243640cf828d059e499c87381c70af6052c13a864f2826029c05e84af049e1cec97d873705a2013457d8aad29322bda168d39b0936093415682a510624d6464c424f845e43740cf90e7056209d4a09824f24ce0a340e384ff1c9a154416784af21b2052c327893d017a029c0fa82d10e421c9c16f854905f9119e2339539106115262bd8549077e127c4178835217e216c08c82a5112e1aec59d93011929152649c88d5022a126c08188312a722aca17ec04d12610b46146819f038e052c158822f21b209d432790e721ba504c05e82cf21ea393493384ff0df62504257824f0aa2029c1688549205a0bf447b804d15ea42f457d42fd92420bf247bc49f11ee172c41a877d105e42fc08c82a518de2ad459e805b0bb123de24f882f11ee2c0485f88f7265e324a2a4c4af128e16dc3a0844708b20e241de83bf0a9204524a3c2fd07a20e260268af5077224ba127c2b1051a067c87381c704ea052c11790d90c9e4374a0980bd21ea393493384ff0df62504167893d04120e2430385ff049d25060a584ff056249841c485730a3a17ca37dc6fb0f620e2249ec2b11cae0e24296957e9263092c57b8aad12622bb249ccaaf14da2bf45778931848a4c5a46acaab05920a94a9248979902225c24f8c75106216dc46a8c90925f013456642d18c2a24ba13ac28d033e071c158822f21b2082493384ff1c9a0b3c4878919115615cc30382d10bfe02fc2f98e570a3a093e158828d059e499c4978ff3033e071c0a584ff21ce12bc125827505fa093ca3b8a7285fb0d1422882fc849f298ca3b824f00fe2d9213acff3095e16dc3a0845308b20bec21a8274925f12c41f783f1124316dc22c8740923347140298388922b01b48d08388921f015402b81e8805f00bc48781871ee1243e779890d83163f5213acb57242e2d52117c28d025309d4018820c813b07f417086e7006204a4117820e802b0054006809c88bb1b6c3e6441586ce117420a4909853a5442483c29f298920f641e838091ef09a447ac2712991239e0d395ae91c713d489248dd8f421c5246ad0e920ce54e45d448d18d361a5426148c580e6439a45dc0c71e9122de14291409157067c45548ad833e44d4455c1e921e60b440e348978796127441890c921d220bc85b90bf1156324c156889726062ea4647882d0e663242455c72123ae32423c5c2830f160072452d0bf21410d964ab8364913f12443884897a8d2391c96a936e90ef1c7c430c2950df1217e24784830e2a1e8438b4851aafa46220e1c1c1038609f2424c223043e3fda422cfbb04423eba41bc6f908c211a438a90f506e51fee26381fd099212f429f47f7842600f441b47f3852e53b46f291230b42130a3d0c525224615cc26547698d1e1fca386c05506151bee2b98527098507ee076821d03f61e1408246bba73a09348da46a5850a5562341d1bd0f42353a009c01326f119ee0098e448ce7004cab2464f80265022323c0131eb518de009950e8c53004c92943ab80260eaa2ffc01328a117ce0098ec48bdb004c74445e5802647222dec01328bd169e0098e0c8ac7004c749406b802601aa1b9c01306e5010e00980428aa3004c3fb422f802608ba2a0c013269914fe0098da28a7b004c6c5451780262c3228ac0132761142600985a68a07004c9d744ed80264ce226dc013236d136600991ac89ab004c32744d180261bea265c01322e5130e00984da8043004c01044aba48a08e40b644a980265524a5244a789e618442dd40d581aa38b2250c4a11872172c61f44a18baa173c699446f8062099c13a820c88cf0efc24e433fa466043a170c013056a067c0fe90dd263604243e38d29004254b494a42df8566441a16ec27104c6083216dd26700790256009808f01290b4600984ff0fed09b600980430009093e76d8f6b1ec23db44208f4e803f0a7c00f4127849e0b0a06dc29f2a7503066d990b92311013e12382c6803f0a0c8c0401987221b44878401380260a0c00c85c30a29006600c801f009d006622b84af0031013e22a80db13dd007e22b84cb09aa110c351804f08aa007c16e80db024e275c33792e509b20e6c841404f88ae115406d89e6804b0a84a6340198886007c00c40138026013c22a851508de03044e7802513720ef400f82d107b6125c4178831217e43a48c4826d128e038c9a042d18026013c22a85150182273c01289b9077a0b4442489c10996130c16e82db068a111422885310ace26bc4d48545092e2724417883310321d7c35c863d052a0b7c98c896c85bf07f4aae818f041d0b46009804f08aa145423780c1139e21244e082e1135e19cc01289b90626033444b82dd05a20b6c1de82df0a6214d435a834508a20f6c4d489a107ee125c1a4882f0fb6357c19f8e411c7a00ac024876900bd0b7e00982e105be26ba170c445009d0b7e009804f08aa145406089cf004a26e41de801f0cd2))) (q (ReplayFast.packedGroup 6 0x2414099812f000a278c1478073039215eca0149e3826604bc90a800493bb0a0435e49d7825e04c46aa49d1a876461a4e7c29f0d7927268a982c49383202416449b981124aa46bc49b58b2a22da227c0af089d26be1ea95c093530a4c91d49a1a16e4cac43a499d89121bf24ccc6210ae6188a4cac14b0c9d264e074804b0e950cc6198830c93231a241028238931b165495b44f589ea13cc37a498781d2088c0824839907247d46a64107820e13b43e3409d856a4edc0cf81e9013a44d24c2c58d280522b615a86e70dca44d4374819f03d213644ef85a921fd059e15a819f03d2059c3718297115a13b40839286915b0a5c37182b5033e1f1c8af88ac813b0a4c04e497789221a3438d82b90e29070e01881c28d870a94361491d8e4e2472252c3210949156e2ad8dc087131c741c4496d8c0a4412125c2b904951da6157915a885f0a54217465f8912197a13cc26b04f11c96392876892cb168c6fe42a3806237a210dc7e90435076e15181da92c709a4740453f856a14fa4afc2b925ed1026139840892b709a4abf494f89e653ca4a6c24300c1251e14493e48bcb13cca97427984f217924a0c49122d6239c468493d8922234438a48dd8e422374023493ba9f61f8249cc71d283d07c6159872703e124d64a7849a90bf1c7c42f4931852e16dc9754923812e510a490c2b904f9246606f81c68e7b1cf49e1447988f2001246cc07f11b1214e1df8852922b0f5490f4913852a006a487c24711d924063f094c691ef0a0c86248eb853e50da472c60903d9236695880ad21d9235605d85cf07663e82453c3bd0d8d227e8e6936e912f090416146a388861a8a439c12f27de4442396c72503e11a8e22b88730d461cb43d6829f023e225c8c48e1b114d225e14192288e5b225c44f872d053e4c9c49a87b7089a248a396c89f112e0a0c50d829f27060564081872d0021227e44b829f026604bc915815900e615ec14981ce912f227c524889d112e24d244fc243048e227c44b81312aba244a44fd5491202227614f93268f87066c2e787c3104d0b3629c82cc90e721cc44bc293003521ce22b86a310e61ca4526893b023e540c46c4873891e133426284d7026a04bc2268667042a097c38a872d0d5121263f18f7c8d47115c351484585260832351c4cd09ae1a8c4228131047521164228a25132a2954182c903060a1f82422c2a1109200743f090b7108a4c0c9618976909321245288a1f131219fc78c4849848626444bb866f1e31211650f8d5913111eb624793888e7b1f8485f90b70d751cb60988135025e54fca0d46fba452045a008c01112251b0e0818f7a8be70a0c2f946bba8d24ef49b745f3858648ac3f087e900e642fc4048119093a029c1d680e68a931f849f842cd858621cc35f417b8f5a007204dc09b02f621147d9417b844e21247f6409ba02a21247dd4005800a097c00d4005800a099c00dc135025e083200bc7050bea1272008c9910b1e2612002c017000a5524098812f002235544724011aa92004400d82cd0a9205ec08e809a8a9304c409781b30a9105ee098812f1e9a3b4c0bd8f4a859b047444e90670f1242fc9588f6311d500160998135059a09f408e80048aa33f8c7fa817b1e1515267798fd502fe3f4200bc001051a43d2002c011002e006c04d800488f304cc09a828f2ae6477c13e4477826204bca8244718e8e448a227d0c3058d0e262cc83890e2e1184236912304c615e21c4c25f04d6448c232857885fb169c7d842ed8d36227a127c3b325e5092e2ef8718845f0edc1de8ace838b2bdc57d86711559015eae68a7d150a16345444043823a015c3e3822f05624c6c0cf828d04e634a403582cf042208340a092a50086243c09782e10d8638d43a79279049e071497d87210e5a1c9c1d5824b0ca60bb45348b7716e62dd417e8b6685db0bb459d8a61166e2ce459882fd87aa1512176c67714de0b46152939e838b09cc14681c5167a2de46e886770f2a2e2443587331715093e23884770871071636185c508e211dc9b7889108721e6c0e293e127ba29820e2d3dd14d1015e11782b12636067c14690f51c9a436486e824f00e6015c0e290b51cfa053401c806b0b8a17fc29e82d1012e43c417682fd1b0e12741268a0885fb127441882fd2a72326217ec82f106242fca9c932f160d0bb61de83bf1602485c57f42d1823a067c11790dd049e0ac486c81c50cae42d401c82ec838b0ac414682cf049e0714109819f1c9a13ec02b849504ea0b4448c929285a3071410984fb0de6181c2ff86d10e8109d60f7855103d1015e12782b1051a0b3c02b8275038a50a213ac2b100ae093c11790dd21b2067c85a86571cfa00e4878811d05d9015e13a824f056208bc86c90dd051a4c6c0cf82cf05a242d432b814d007201ac2ff8057122a1cf408e82fc80af067c16890b5029a093c11782b1263600e403585ff051a43d413a90dd059e015c1c4874105fa025c07284ed121e0d142278a3087130ac414684af059d0bb68df80152825015e0cf82d1216a0534127822f05624c6c01c806b0bfe436432b827521ba015c176812105fb013457a8af9155a2beca5b95391115015e0cf82d1216a093c11782b1263600e403590d90cae09d4090805701be4a8c17e40578562067c11790dd21b2093c1688657216a053498d803900d617fc09081e92826) (q (ReplayFast.packedGroup 6 0x1c6c3908a35136624dc141843d22d64f5c4aa443d80a221cc51d85730cc215cc2bb863d00a221cc51d84650e4226cc141871b146a24dc38e8a2f075625548cf87e30fce2054400868d141610f422f89da8d1b0b4c16c84128aef01444398651147515ce2b9805110e628ec232872113660a0c38d8a35126e011c14f93c30fc242fc91580730af215dc49688ed13f226742d883ab129115de0288873147615dc4a44579880646122bbd0f30f8e16cc2ff457380a221cc14a8a3a88cb011c24880510e2a097c15982b913662554232805110e628ec37c848913f21bdc0288873147615ec4dc892d11fe28bc1d9876088cb014402384910e2a0acc4d982b912aa21cc51d8659146a24dc9ec404780a21a7c34686950d3621cc51d82d305ae011c8e084650a120a5452082330a0624b437b8489050e15ec4fc808906d6493c4054465a38201442eb85e112aa28bc2bb85730e1e21cc51d86e505a60b5c14a85030dee45d423489f904fa0ecc73e892d050e02242c883670f7e4d6a023c0510d3e25fc3468a35092221cc51d8047136624dc14d89a508ca12244fc922b11da01cc49689bd034616842bc49bd852e1a6c28482330b6605346d049a580a212444398a3b008e26cc3468a35126e10fc505869f12fe1a6c4d285090536014426985b10b6626f24d2c29b00a221cc51d8903052a269431e86fd0b42167c4dec92d11da27e24d2c2d305b255443f1498b8bae0e224c4c69f049521ce02888c910e626ca464c051023a01344644949a3122552281c7090a0525062308714926f01441218d7d12fd0bb62ed82ec92270b6416b89132495246e121842f12f1244e12985c2920b0b6416b924a91fb10dc74748af942a1ace16982d9093622bc45e88310d66554245ec2d905ae126c45e882f04a61f6a479c2d305b20b5c73c924a917b0b6416b893504b2492a457c2d905aa10ac88f849a80a30484028811f115e22f41e348cf8a6e1ae245ec05108aa0eec4cd4761855226221e3c2d905aa0b5c1e380af04b21d8245ad36f073651a2454c34f025d228e990882c8b7b3e542b2405188aa0144a7889a488bf0b4c16a853707720ca2028c05108be047c22688bc80a3117c028829f116a1abc16982d505ae102c08f891b1172233c45185370772238419485bd091e1c7c3fe88a926f922e639a8295283d0146028845f117122d608f88b491a745dc21648a38772228a45ac457116900ee01d90d4916b11544f288d308bf0eec22f48a98b8a449c1d248a385aa0b5c479481f8e520c2497189368b7b2624454445f853e0f1a1e6c2f705ea003493543c7815e244a028c45f078e11544f6805112090f1e1e3881f260e1bac24784af270e047c1e680511152242445143cd879a115445a85bd215a252240fc44d08ae115408f891b11fa014440f48fd93ca014446943c7879a11544f088fd00a30f1c02849378bb6030a40fc9e9103e274a48dc8d3117a207c46d481185ee0bd400695868b7b11544f089e9260e246a22fc44d05421b7416c82d70fb616f422f87890fc2204c44588751022115c16982d9142235e400e8413126e088c31e8293266a262a408c2d305b2204420986b30039204622b844d088628444a08a06879b11541e68811134b047c45a4811878a12bc141829f05b20b5c40884ad1d49262605d89129173047c45c49718572135a4b4c5cb21a125061508940879b0f34028494185b20b54337940b260524f612187b680a30b4c16b80512839244e16a82d7228a0462482c11f11c123f608f88ce91e71de42e590ce8f3b4a341b3445f85b20b5c22f879d022d237614293c291a3163445b487385b20b5c36d845f0eca1a92408cddf08bd1d863b0881090bf16349f1481f85a60b6432190cd0ab11fee16c82d50fe7040c216881f0f3a37423f4c2b709ad1e8614691b08d9f0a5432c944a8d9305142ab81968d47194c0974673a0aa3cfc0bf90048c6f0ad40ad93b88c5318a48388319210118a6192831f20c916f616b82d90f99169e15a938086f30de4aa2433f84ae06c419f455d85560efc2ea8d868a7b0acc14884890a7915460d28070802f1fa440487e1216e0a8400b88b68a830ae4881453f81c640ca0b3c51f0d921592002c00502cd041e00281068a7b001446e4517800a24f228ac00512810bf600282fc8a1300144684503800a1e82276c0050fe5135e002885e89ab00143fd42e1800a0b8204ac0050129004e002801289a7001433944d1800a18da266c0050c510eae00283aa899700142de44c5800a169a1b9c00506e5130e0028540894f001429f4479800a14f223bc0050a2d099e002851484cb00142844233800a140a0bcc00509d904d600284d4826700142684131800a132a097c0050985008600280208037070c0a8401184661be2002c6a3000a04c409a812f02fa04cc00d825f04ca091c14a8011046e1b24528829f10e500460978005026205f4269801b04ca0a543518293094e099c0bc81330482091c4c4855d0021099e3518131000a04bc0be8177099a1314367856a84cb11dc0024133803604c4002812f02fa05dc26684c50266135c12f826504ce11e414a88fd0ad626f423b824512d2114491388f30aa123f60988005025e05f436a86a291e726f44e28643134923be2ea88f28d47275c002d54912260014477829f120a1a8c4b888fc800b) (ReplayFast.packedGroup 6 0x24060ee89af172523f669781dd187523ce61f81dd1a65238615686dd1c8e02b40cd92e50cd23e2a46dd4fb105d1ebe41390d70f5d232614b84d6849f173c05d91892286093a461c3b111830d248c480bb0baa4ba245ec7e3120521ce0a0924690cf0a84858937090c7067ca67876f0b8a029c12747fb85420a04a3a47878eba4b4a25ac3bd0b965602076c7fb157a0a0c14f84b50f0e0a5c076886312e21af454b4863824a1fee25a80ed29be1e1e57887870ff62bb2409c7e30d491fee0908abd053e1fec57793f3096a0a7c14581ad1182046408b80b501721a349ea420f829a083a3fdc28b01da1eb454b82a902422af491480ed0f5a462454b4787896a2bc40d688c10f0e2af414f87fb15de4fcc850811900960b24405c0b50d1a20c23fdc787157a0a7c3b68a97096a03b42ef93410f97029c9cd47878eda2a5c25a828f1d5e46723c0c04b01661a323b6d20d24a11a3687490c90d1912e615483bd01764e7225ac4b9157a12d4076876d15de1e0454b88a715da0a544b8478195021db47c68aee8edb12e455e8a8101da1cfc54b87ad02491cfe14f89dc897312d454080ed0e4212e45778f8d294e2a5a25cc13315da56d44928ad8896b2a0457884b5157a0a7c9938aef050e03b44e88a970f5a460457644b595022bc425a8aef09721ace41389c1110512d6076872b0d662a5c3d684b48d670a3436d82870552066c8c487950f9207d443540ed95e603b40608a968d1b000c14591bd021e371c074802d24e91a0615686dd217e42dc7b287d68c8b0a34315c1fd10d60b522c2c19f056a4374a3b8e4d13be05a426144b982422bb2196c7e1217e42dca34832d0e090d8639b947a802f005c7be40ed95e60d84540828709722bb40768aef024242cc55e40ed81da2bc414a836115020ab42c28735283e1912076c361150223040768abd0b0a2bbc41388790b2742dc99f4585851a1cfca3d40ed80060a1c15686dd27e222dc88887e10b26161419f90bf216e1f5c06987030e0a03b47b2862b0a221f2a322cad92a222af225ccaf306c22a0414382ad0c8a2af4158849b105e53ec25c4645950215de8b693f0897306bc55544b786be049225ac125078f0a34a3d4361855a0a4c0218abd05060b143f087e3217e42dca348705065a2bb41b090b315dd0d869838eaf15e10cb61cd86c681af0ab491580d72ae90b6613592d885af097c96c42d5911621d4169c66906f9014639d924c808f01cc91540098f1220bc43c8d4f06c21272003c14126a9000e02389050db6000c1e388db000e244c0234007823a271a001c4b5087e011c003800304a62412003c04704b22412001c047093620ec3b2953b0aee12d425c82d70e3612dc00189a71ffa35f44b940038aee011c25a849b10620b5c38e8815120a0b4c16c84130c7a000c71e8213088a2132001c047093620c440a82d905a6104c31e8003048e0914a32896a8007011c24d8831102a0b6416984130d6e014409280cd106a200425a82d5000626dc222899b079e0ca2001c047093620c440a82d905a6104c35b863d10761d9441a8801096a108c004800700060b547fe810523b21db49e9832d088a51944b744b7896e011a16bc047093620ec3b28831102a0b5c16982d9139a2854209863d052a4cd44cb8903088e295a25cc2d70e42047425c4577896a108c02382d5120a126c47988fd04b2094c74788311d9e4e6ca9d833321d22134087810d1bda001c0018e591aea261c0c280cf0f0e4f4a25cc3c711c112d625a8047120a094c12c868d05ae114c52b8577096f46044df44b5808e2414129849b106243a40868815105e206434686eb05ae12e416c84b705aa1acc3fd842b0d02219c3c0886309720b4c004800305b212d407b864508251ace16b804705aa289c510871b255a1b844798e8f06664542346c04705a60b6434689050936094c418883b102a1d9440588130d6626b45038ffd082621cc4bc46b3808e126c4188815105e206416c82d50ff610ac33486b312e622be15b927e8d67011c16982d90d66104c4b588738c7a5192409c04705ae27344578a269017011c357868d120a204c24d882f10320b5c16c82d50e42289c3fd842b0cd2202a409c04700a20b54479959b1d1d202e16b837d132d1a36023868d101626b448d88bc90171a3402387fb120a0964129842f230225aa346c04705ae1a343fd89050aee10bc4cb468d8d1a0f1e02383bf078d15de24382d30e4215dc20f8e7885af011c16c82d70dba492a3dfc54b04cd1c3e1db84988d1b04744614599840a486a22fc6e3255a1b8414a865908c611842d28599106e0dcc134863b0e22176c133404780a223244d982d705b2011c52186dd0fb60a84480404780a2117c5058047142e21cc51d82d305b21a3451a86c312fe0adc14a81fd0e1e204c3b0c4130e3318f499a470f85b20b5440c92b308551a36028887314761a34367897e8d1b014402387fb142d117e02888731476117c51a8487255915de14887210df1117e02888731476117c4d985738e4220aa22fc05110e628ec2b98047142e0b6416a8577217e206421586692312255422f8a2f0e3a0dfa22fc28300a24f0c3f3880108bd15de0288873147615cc2bb445f88be11444ed45778fc20b1a2b9c051048610bc4bf446585064e5a21ec2b70d2e1c62023c05110e628ec248804708ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1904048802091b70ef41d88adc91b31b940cf89209177185c7f9485994da297c1278a64907b17fc03540fd87aa03f23f5c14121691e8e0608a9486cb0d241b2477b80e602922dac2a1105e1fac41d45a38b6a168c09746418c820082011c6a10d32008a3a6c9bd0ce5100e9379519080610e239cc6d1042118a69fc867a806b18a401a466d9e723e8c0678f6e8c83136c8f3463b880618ea31ac14127290b7e2d690f284b74eb463141db8ce2076a0dcd31326ee0b7a06ac5df1f69026e064805b01020a44926947b01da032402d839104b6035413f81b90d4e02042d68291059e09ac0e6801502da026c638809b11b22ff213fc05b07da020212dc05b0102035406485ad052244ac13586348373016ca3180d581da1254064805b0722035412d40c980b602040768739009a032402d808101da1ccc39b872103720abc13f83d517ba34cc14390670f1253ec4708c3884ff4e8c24e8be311b624920dcc27f056219045ee8d3319020a1c0dc90668c830f549d181cf1dea2f8a13fc92520ce19b43c440c98102010c04082cb00b61ccc39b87210e7203b432090f10b6e09fc73e874d01920f5447e474da4a219b685f90b7256230ec4e28c3e8c8309fc06a849d105e42fc85b92b1187630fc961847d17f9032e16e80ca878313141bf43b58a3a07b213fc9c11a5903564d389371a4d032624f882f217e4b649588c3e8103016c09280c9117209fc076805b024a032498389b3076a0a7c04090ab01a90ed66568979199909fe076805b024a032498389b301421eb405788ba81ab25e45e740819a162f8c04083b52879032607694f101da331c06a80c91999035666380d5024a016c076871f07222edc1e0921e81ab035413f463f82d217b213fc12500b603b46638cad0c8202bc31f8ccd091e1c7c4b8937d04fe171441e4641981e331c1278cac8713177c1c4938708c20dfc34586850bb2099ca46462f9bca0dca24cc2e50932255c1b645d986e656ca2bec0f30eb212ec32083f90cda18ba2aec28121b514d60ad955c89db1c6c6f284ed29da0eac34595b2899f0414260d1d9001512862d985a1025d120629a85890c0511ee4a585df0572157c3918de30e261a142614467a9f61e22224cccd2ace316a1ddcd3325ba3202118c15d2955073e4808be280eb08c431c92a680b7073c02d807501da34ac9d28be080eb01d40e7c12100b6332c06ad4f101d901d60e7804300b634ac0768c3d01aa01d44e381cf80b634ac07691e3199503562ae8d3680eb01d4021805b1a5603b469883d5135a30f203ac05b1a5603b469883d50d8e332a02dc0750242016a055c4c1099d016e076941700ea02ac02d80ed199a4f743ca90e92192419c6a793e327fa2eda02dc0ed08ae505c66487ad198e36b45db8f51195a03541528c5b015e0f044bf80730902067c14989a903fa11ec435883f0ef621645a085d92602016c2bd8973193d035605783c112fe01cc6d68bb71c361e8c3ca90c9246e4f8c968863d0af632e4ade84491682016c64f40ab80ea03b405581cf01aa25ac3f090bf015e266a06ac0ed050a0a7c06380af01aa27441dd40d58e520f7414282c51f46035477343bba86a309a0eec2e506cd073e03a80ab01da073c1ee8455193e031c05783bb1f05073e0768c0f136e32b2055c0ab282e03b2055c0ed181e331c14580ab176e01f4413858f26b902ae03a845701da331c664828b181e0a4c15491890b9e49ec1e094410f3240c40cc807310b615ec87781cf02822d0203ac125057a01d203dc557277501d607681dd024a013403a80ed00f60efc07682b1093a20bc41890e9051a4bec833886b11ea2f8a03ac0ed009a01d4076807b077e03b424e8831051625249d190e921921bbc3c389270c7a1ea45d282a5137e137a03dc46701d901d6076804d01da12841df874d093a20bc41890bf216e43a486490671a9e46f49f19237124e2f745f1807500f6161c2be8ef528d2034c9b786270a2202ac074891d8eaa208a3a6c49d105e4e9485f932f123a2e92250c28f01c21c9c7578831093a0f5490b8d3283bb1d340ee84a112a2013407649c781da1cac739495181da2544acb93a5172527169618bfc92a30a3c2d7919d123743a48ee490197be19c45d244a181da303cacb8cc483bb246c25080ed009a03b40ee88fdab2e30e20eec0ed120203b414781dd07aa12748ea883083bb0a2c1ea88fd03ba1e1c24e895117fa20c415284df21d226fe9ce88f381fe03e434144a181da26fc47982ad138212841df8d86938330dca3c8d26937f03b4393804d018e0efc05793ff1f4526f60c58efc923703b448d8cc48e9b03b43a68c371a0e26de154828b28691d36076874d2b2e309a3a6c74d106243a48eb49b380fe01f45e749ad8ece4ac246cc3cb11b123ce4798d2c934f0f54a1f4979876a02bc4bc49a5853e0a1416294270fc1264e373915e8007000c4c9468380061a0a005c00300151d6600187588e97000c3a548238006208a25dc0030975208600188208eab000c3aa475180061d424cdd469231230fa028c28f00a1265e057883c92ff429c6a74979a1da51a24b9c3d7071925be171841292d7461c7be8c3e92ab1714868494997be36b4697493787aa0f2c6844925924a0f545ee492d8e763fe2492cbe31726112c5ee491b981e077466349139d5e20c2482c15b2485) (ReplayFast.packedGroup 6 0x42d437e806b029a19441d5483d8572067c4ab9267216a024c0a6883c937f1c744b549bd800a037c16f4009851600224dbcd79011248124d4c2890f0d25fe395918a92a32c1c4168a8a929316a4718414f8cca053a339c14102f25154339897e923735e45d748e3879626fa46dc233230922ee5018c5082cb02bc0b24465854a119200dc4ff003508be1df822e8c5f1c6c317487d85264d0a16fc29705bd0e2638d83888137008c04d445f8e36117a2ccc6890b3121660cf876e906f1b1447144d5856a13523d1c71b106d086e140821a8f430a7c9c142e185260b823bec71d13160a5434c823308c61bdc2d282670a1246123a6c3bf12911a8614189348d3f0ec41db8c9a8d330a5411986f88c4b0ef41d88cb085d335e45e042e785d20b9c48e45e98b5a07f43f5814104d6068c31282390d4208ca2f2c7830015168e149809889b70a749f843f3852a198437b43d18a6e0b9419742cb82f2439a0d4c353035106fe8e3810e80474584021843f0045059605d8aa0828b20c404cd0c902c9024645d874c80470264048802322c20a3c16785ad07220a640df8145092a126c41790bf07a24c442e28445274d02668b0828f00460b3c13481bf028a493422382cb093620bc41890bf01324eb44358ab28047458404887370e7605140df828f00461844165849b105e20c485b891b1b662a7a165cb05160e0e1c5754023837e458404887370e76366c1f984050596051401794af0e9e05340a58023093620bc41890bf21920f443d1809925a2112e9d68ab287a346245504023851e07f43d093fb09b6008c93f4145a2c202440a1c28f25f502668c48a9c812310fc0df8091137a051422380990722126c4178831217e42dc864814307a24dc491b8b050c862baa048c14522c20acc04881f1037e26a442c839107e505160df81450eda26f20a2d161012206fc0f88721028a0fcc222856d1fe50fce5378a7114ce0e1e1458786840706247f341758a721ae20b2d2ff123505160dc869f06f9050e8c48a9a81231114048409991b60262048c091037e125411794ea813326f443e844b11862b72048c0c7088a05148b08495266e059414782af02c605d4048869312a2080a048c0910132050c0cb928b0b4505d6157838682cb4cdc0a2849502ca366c36a8523251626da0b2d16105964cdc0f8849102ea366c0b285e487a32bfc9b88b06828b11140a241678efa17a20a2c699028a058c8b081bf092a0fcc1e889cd101e271c0b389c1088e15924e0d161051e1a6415781bf09e627044de86692a0e21f24e3c9c7032d059e14782af03e21a7c2b284f31381051634c8191032a05142228167047526f654d8a03154121f6580824f15c121068a6887d03911a6622281bf11b612541f79337139a44b4420869913a6253c0a289bd0395274e17c933b07f527365678ac9049e2a42420d12d037e45840f886d5032e21044e3d14d07f526fe58083c915c126b629184a0837f45840df80e1018e06fc73549a9a31606e40c194911aa9214e4d695ab226d1df60d1921c819f3e1478380cf1ead18ee9d68b36837f458402181be897305a44d4440396de4eb459843eb892251c20dfc445037d03f61e583d51a2e03f43218d04840b073430e81a32bb106fe2378205088e45841478495059612e41d683eb07e216bc39587370c2e26fc45d802f0e9e100c03981bf093e20bc41a90bf0efa1e84429809f265e301a201d277039a09c421f884d0c76100a4dfc9ad138d12e68b08205088e12e439589cd077e26fc80549cdab2e271e04f8b28937f1d344e290290a4615ac27c8fdb030a3c1225cc205088e15b41df900b205227144e383bf22c2402c10284470ada40a44e28721097226fc5c286b7222d271e4df89ad0d6a3bd459449c583163c1225cc9bf0a6e12e458f49bf935a2c92102c0c7040926a6350823a934f495c0ca42038e8216dca5c83f1040525461c3874121e216dca5c80910d42254409a4699801a050c4d481970a4606421c3c49128e21a7c0488143297257249034205888a08141c386171b350e1e102849507e1024611d80910471080e3a090f1091216dc86a8387213e11cc23689a708721a64350812f251605140cb4091840605840484205840a26fc2d78dd8937f4584222828f137e032e0a080ca937f111c8b082cb092a1d042488d9b1f2a17962f28564840b26fc10249c1847608e40c792d6840b458406889c1088a0b2c223828f092a366c4e28741040a17940b34205847608e4291916704e2081425081c8938b1244a388f95242647e24e0c445088e26f44dfcd9b0c2237624dec0151352366c2919336934f203c4d345b9839a25e42dc49b7a1e21d024d4d13f11c1269e4708521032923860ca88e1032126260ca819109f247e23a6cff1201519ce27d8988830719cc3a68f1b03063ffa4cdc20904f918ee230846d071d168e0e581c70b4609c431d4989a56a072a4bfc1412366439a4bcc1cd09fe071a4b9c3d5079630aa4b8c6b904461b024b5c491270d2596310861f0a96130a4abc4910b4216cc2ff850922d525462f589648b37068c2cd494b954a0f0c553494987622b8249bc48909a5249e3219110924b0d241d883a692430eac28a4901848648aa47ec491131123d617980990715238627c856490832a4456a844b159d190684690532006423c4208f388123)) (q (ReplayFast.packedGroup 6 0xa7c4688c44860f45bc183848197ca3a7469d4307853e070e1b488b717d100460088ccf19aa093c1b48c111772019c62e81c3027e33420e1c2970dc61bf466286c30cee32ec41580dd1c4615ec5a18335048a23640fa822a8023004469e829f049e0da46238beb0386132c6468897059b111c69641c39a7a0da45f58297049e311c1d98a3f053e0a0c3a38d4103863234121890324561e843f187e500e6021403c80ff01f243a4402875f21e61d2c851857b0efe4c7c07b834d082256ec5c041c38a7e0012008c2cd002204fc69c81c300ce321c37183050dfa349a0e1cd39053e0a0c62091890f2a42fc87487e12aea01cc50a834d16f50046166813f0021059e15c84ed08c24df438a85e10c5d04fe3d18269289d004616686e3090204fc15c80670976067c15c829f052e1b8c91582c700e61f8487981c712f21f1c85f81c30232029c13a86391282004209fc29f059a06b41418167060e093c1d9895317fe240c12187e70fca48ac3d087b510b61d7c039808500f203fc07c874b0f3e0d3409f4307849e310a0b3c297056e093c6218307048e2c840a08a0b0dbe27ec0b381a30b425172240c2cd0dc6120415c80670976128229ac44507d112ee0cf925526360b2e31a82ca8943067c14f829724560b1c03987e10f8e25e485f8119014e17fc9a04067833e0ae414b800501be02fc03390f312f2264c25083ab02d21502240c29f059a06b414184bb049e0ecc4a98c4317fe240c12187e70fca48ac3d087b510b61d7c042807901fe03e43a5879f1c4604fe590853909021afc09f8227844e063225dc2cd056e0a5c1278c43060e091c50e8b20860f093c62182c70fca1d7c93f94e326690b3625d82cd17ca35e43c490bf231231041838d3927261664a7743079af21e2485f918918820a7c1839421190d0c1e47682470a6a2dea166c4bb059a17ec9c983068bf70da41278b94860f27345ed824f172a0ae42cc8ba708ca090458992ad229e11849be865b07550b3625d82830bf6273416689290846462c248829f0692093c1d98ba7172a240c12182b92a021f843f2922b0f421c542e291270ebe021403c80ff01f219a41d287510ff20c1c35f45fb86d22f9a166c9cd17ce2f6c1278a23059a2e5225dc4bb17ca162614f951089771c6c14189cd12522f9c14f824f172a19546be8ba71206090c3f087e70fca48ac3d090bf0f9e216c3af808500f203fc07c81190ea21d6405387f90d1e1bcc893849108460ecc1a4916b0b8a0e9418386bf0bf64ea433a858909751bce14a82b90dc619a4384869b0d2a258c93c82110a1209e42f686f328b91a3e21f8bd68cab27341278b950e362f9c5ed8a23059b07f41668247107e2c4a166c1fd053e48ac936883f0cd20b322ccd29d0d1e473c23584610bc617842cc812f0caa542437a4a2da85e008244bc2831ba242fc3f08659241e225c5c04a298ea21dac9e94a2797fe0c146214a25991a28845f54a2397ce0c145d34a21aa2635e250fc0891771287636f81fd03464bf22f2c5e501ed286e095812d0fad26de1438d7921d21f8c4db8d39199e2dec12393c2936f0a1c3718591139a2d0c19a89b703320a544e042cd81122f945dc8be716260a0c14f8247059928662e580b0942f165405847d987ee1f64969414b82960082019c0332605285612382c09427173405841dd86920ebc0ee44d7852a135a46ec5df06fe1a2c74c45838b064b0a3d2c51f0c351ab61fb86ac83b7223c3e2888d0fa2076a2c2d4d711b910667ac841884530a4c2c24127853e19c412192e5268e029c446889303da1f443b28153024e08a2380c29d112d174e05984ee8ba30ebc428457f8af60562293d0bf216e13bea42857e88cf149c18443f9848e1eda0fbc4671af1036636e83f7259a4c0a043c6db0b2a066c142829d0f2a42fc3cd87bb21921f243f0821b01b21c046a581f7253602dc059808709de1d5412087a502790a3e147836086cf17442e9839b07f20b9c1b34a1181124f6c6bc43c18e3a0f02507d1a91af10da62c880891af24ae41b448ab80e622aa2bfc0d328d221d407480b70ce2133a25dc57f09751c3605394988a4f1c34293880f03d9226629c88989417058c99b41c183820b72299c5391c110c1e2998537060d1a0e0748682941332ac3618cb2940f15540974a018e3a262c34c84bd1401281634b84c504ce0fca500c5db05f927fe553807d174127f65e9906715bd27e64c588f911fe3794317846113f113d66bc8bb08783262c2ef9387078211842d284f50c3527ee14b81fd27f61b7a4fcc6490e2227de2ed812e88f71c8c2ef847b2782501a4f8c2e3084127be6e88b9c93db2efcae78bba93d70acc482947a8f470a4c372871b0cb21b846f285a10f45232e37282b92636067c14988bf259e02f4083817921be191a3d5c8ff1196262c11984610bb61eaa36fc1fd056e1b7c119869d02c6456a4f4c1a51381279e3e390dc90431d4c41049e58dc60b824f1cd7914f127866bc8b9293bf559c3378c60867f0a842a4828527ea1a0419f93e28997132c13dc27b05c127768c588fd0e91276e4ed8ae090f71ccc43d49dba74a2f524e6c5911399275e0a38196842b08cc10a49d39062211a4e6c2812a22095c4db49c78aaa09e24e0c2b52361255e05e883d817e008237ec2970572067c98d883d08d200043e3857b0126) (q (ReplayFast.packedGroup 6 0x16b438e898b11f223fc23082330bb61e9438842cd859a14d40b380c109d90b360b3829f05060a5c2d685411886311c1a482cd01b2091c61b85e916411506060829f050635048c48795217e43a43f09575142a01cc1a68b808a6b10bc61744edaaf2348a176cd9b03460bb21d2d31922ee044a1c4c5d506921742166c29f24564f0c03987e1039207320fbc011074a07dc093872f07120b345d38beb088e20ac36e845917b62f5c5e283f706924b1a26ec269090309c41008274859b0e241668453088e1b746bc87910112035c63c94fd18fd0b3651282cc824f07dc00883a50b122e9c5f38283048612045f58955024d12064df871d17b620ac3618bd68263262c1bf938708c204c20fbd46703ed0f062af93ba83ef00441d28283053e0f040fb8be71b9e10641238b12884b49b4a0d866902d21c1c2e281ef034e08cc99a43c187820a7c5f58d411b9e243c5c0441992760b0a1d2c011074a10646238b950542544220cc011074a24240608bea83f71b7485b87d710ea19ac0fd43a58e3a059c1d28bff08be20ac1138c4307e730bc3618c36874b059c1d28ba70e3a117c415822717ce2f5c3618bda874b059c72e819b0502262c38e829508be23b44dc8a1124aa15ec09b86f7032e0bb62a78232844f1c74176877c82cf262c38e8a0123a21a745024011802203bc6578d0d1a220a1411383a51a260fcc639829310ce523c6148d0702ce16121f9ccaf052607f44358812874b089c6578d110dca0fcc6398293074a0ae498d8585059609045ae43a5874a34421f9c6e505c20e9665789d11851089e657829f1a1a34449938bd081df00446578d0d01de344c14188671852455c5e8854118e6523c683896902cf09042998b5c81df00440778caf0dc6059c033814d18e6343c18286fd1a0d059e614813d8506273a077c011195e2f44140829f13ea343423f87e10fc61f9c3f290bf21d2216c3af80ef0572059c08c8117016a089c6398dd11a0e25dc24895011a1e1c542f082430cd2145c26e810f021a020c35f800307e614e429b879f0fde13fc27e813d23363faa113c0a70a7e343c9af8b5d0a72091c16c86c10af618f437a936123a1059e0778011195e34345e8847f0fca1d7c3f3885b0f6a1f8c87487e1217e0a0414f871b1a1e059c6398243074a2d7429c8119022e0b6408781b3044d0e964fa80cd02ee046408b80b9016a03e477f83070106043a0b3c71b1a1e11fc3f2875f02ce2d7429c824726c249b216cc53926020e6c2fe416785722412077c011195e2f4439f8c2880230044077816719a6333c0e1c28b0749059e00880ef02ce070c0cf841905b2534c64388c501ad10660e182a108320a0c2d092991eb223442764419884a070a0eac87d0595070e8b784810542070a0b3c01101de07541418167188a0e962c68a1883b717340ed8da481df00440778ccf074a166420c8ccf0a6a17ee62e948f284516662cc8b43199e334429c85fb0a6a3174122867110ea22343af86be8bf733445dc8a1f2b4e26dc3c4943918b916662cc84bb18ba523c2998cc48b33333c20cc36917710e960778ccf049e3042077c01101de0e94a6682d985062dec150951117ca0b6420c8c87291e166220cc4cb05b334e416c82470832321a2d0c28312d115061508f59253114d6a448004874b53340eaca2b18820a0c15086dd058a4cb43f087e32aea428c85f90b700f20214069811926de21d4074804b03aa002c3e486810c5a1d4a077c01101de0e9425d8541190e0a0c29a82d88b33111c69342d985b234e22a0c425074914d632c920e8a6710141654425833e1de444590e90a6504b6141812b025a28cc4be87c911790e9615083a517ca0224ad38789217e0464053935f01ae321a1d2c6dd139a0d243bc83b30b9642f4445888f0fbe029c87487cd223655d41d28073084a039c29a8bda85b3049c121895481df05dc00880cd01de0b6462085d5069221441d7845919c90b6636e816706921de41d985cb1116223c3ef87cd22360e94212940c81df1bfc2f5874701de030462040ef8dba0b644a983490ef2172c85e888b0fbe3d0c05c80b521d21f34aba80ef010a28a216cc5cd2085072613882d882cf0a0c433414d8e36059a035c297033e072487982b90dca4c6c0a6806b0bc617842ff846909a5083e0fe82970d3a1314119820e8a7f1c6c2cc44bb82b64c5425d88588a672314aba44ed991609045bf44bb817e02f4a6580208597067c1654227844e1afa250c32900920c1e3a88ec2802300441838cd3199e33541278369076630445dc84a118ba0a94145858d1b8e21e444090bf10b604640539129268112866678cd306d22ee42c680010dca4372183c011060e128469e84bb188213b464382b90dca34ec149931b0b0a09045bd86350ce513b637282e08977274469d44a1853e093c25084bb11a2350a25dc4ed09760a7c14192290a660ae4372819f053e0464053934103d20a4c98d853f191609045bf815d0ce514fe149819f0b1a0004a018e4d115514ce14f8283058648ac3f08073217e1f1c08c80a72682426c2ff44bb85721b940cf829f05061d2425d82c324561f843f18073217e432408c897b014e34fc6459341060a17846958517052625e2276c4cb053e0a0c16283b3053e1f843f187e7217e449c864885b0232218c4bd80a716fe34fc29993408943) (ReplayFast.packedGroup 6 0x1f843f190bf21d251a40699575021a012c041807704a907de0ab82a10022018424485ab2b7207dc2758225a15e21d20fbc1570542004403084890b5656e406e81f71a3e346c337930302f6224c123876516d2136c6e78c2e83ef055c150801100c212242d595b903ee030462194fb0a9107de0ab82a1050e004414a80610f7218f41f085ab03ee085461b8dcf0832091c5b8421587ee4c0c06c888b068e20544b7956283ef0a8414386dd0336136c99687e10fc64b1408690bf216e0c44041807709dd055e14a801100c224e42d595b519aa1224adc8d410f72194433083e1053e055c6468243120648ac3f08073217e0e341a7873f023224dc1f980a708f254740f64157852a004403089390b56037469195b519aa1224adc8d410f7218f41f081fd02ae34b420281f700e60254aba935121d2311c3f184da83ef56d414a893919aa16ac244838d069e1cfc49b84b9188d055e14f83e107ee055c1238b811b9e1cfc6234157a4560b1c03987e3071620544b7406180c22f4408e81f71771018610a801100c2519c397811d044a0a9c223829502ae0d9c681822b1a0d0d9e0088061042a519c397811d044a0a9c223829502ae07dc6628cbb0457040c33f8ef8844b31740fb8c72842b0184008845f0769018608e806082630a544ad821480c301841128c5d19a204c466a8671195e1b7415289b1143e35e43c4878d0f2242fc85b88071ba2045ca348707198a03fc07c843f19760d2405a83670eb504c614a80110e3a089c4158cc519760e9405380bb18220dfc2ef81310a5a07b2112c061195e00440b38cd5055a0a546bc8789217e42dca3480a7241a304415a8424824f030466a4061824e343c293822b048601840938d0f04860a7c00883ff044a20ac2a0c2271a061b0c6834527853e049c4fa8d0f05020a540088167044a1b742a0824716ba373c614819b265a136c962810d0fc2020c03b85268a830a7c4fa8281058648ac3c5817b0fc2020c03b8669217e42dc277926d18510ffe38e88ed1a250fce6218c4717fe1c74113882b07e50ed608e8cd503ee344a15fc0bd276908ae62e812718e5089666a81271a2506d604a8224802306d4008811d199d04d60fe956b0ace01b428f8768802306d4008811d177100460da82bf023a00441da811d036a04d45a1801119a214e4115848919aa0ffc2bd85cb113d08ae16c842118ba331412286770d8608aca158cba826b047400881b5026a0ed62668cd528ce17ea09ac11d002212240da8cd1026a33543a383ff1b9e167c62e86990ce2057c9728195014e0ed209ac11d052a1b8c16c82b90842317466286c31976198c10b8843026a09c413980bd017e191a15fc11d057d1346122931c88e30f6c07342bf836a3e3460841b5836a11c464384d11a7a523c69382bf0486150215fc1b517ca13442388c871a7a523c6938281057e1f8485b88750ce215062238d3888e311c415a81b509a234f41508be5050207f4a3392d91b9e34e43f08a1516f5134623881b50b1234342a08c870912134416387e1217e37442108d268a8306d42c48d0d05b211c228ad2e7111d134612192ad1a7111c60da8be518820a742a481b5241a31020dac1b509a22e9c238858917a20a0c28a8beb291e2f6c2e590d10486111c5f34515899a288c2108bda89a306d414184d121662faa268c1b508e2162416c8bd088e306d409e8b9487ff0a54adc847085b307f4a2682950c7107e60fc857c844b0e2c1c682f306a200820dac28321660a7c0da93f10fc242fc08c811700961f8c874822508460a0c51f843f1a46043408780e901ea01dc3a88785020a111c10c829f057a004424493f10fc242fc08c811700961f9c42d82950e8e350489182430af60ffc16c8b80844b08940da829f05064fc43f090bf216634b46e88c8d056a07f4936941b289a05a432c9120844b06d47c685fc836b06d415e8011044a1086210859f0b62248428486510af11086244958310aa24dc33085e30a29095607984ce844b06d415e801109120a0c12a92ad053e13442e88225048617a2112c43f0c5a0a7c9f887e321d2043407980f50fca1d7c3f3885b016a18d42a08f8d01721e843178b210a720b6435f85810b1619d4112857c84ab35f40dac29f057a004414181b504aa1084268d0c10231108624492ad09a2029c09a84208a07430408b44d1853e43aa09ac2b9052a210c09a94608843116c1ed89f3021d0ffe14f80cd02ee384c7d48eff025a03a4013830684ab0a7c30193f0826b197c24486e30bc2178c28183ab09a204d41ff91bb0e162674210827304a906d615e8011050651943318295248e04dc0fe92790d9e0adc14f848924fe140c2ff84c5069e56bc0cc93f10fc61eec22d81b500e6452a31cd26d0cc218e2255c1fd052a0adc3248f5f283600342554649852a0adc244941b248e49fc0c785030bfe38e231cc4890a06239c26246359f1a254a266c2b90e36524c31a84cd04c218e41d588e7025d18e638d864922e118d626385e30bb118be0668177060e3bfa301c7e1217e180c6e885e88c5b3e3461746039f1a30da2ffc59f0b6213122fec2812166311a2f4cf8d17fd17467c68c428b4316c449b45998a6e0ee43014589857a0d5c0084541a7ae2ffa29ad3d7186d13b600881f7059a13b46218bff2af230bc3618c37044e253462344ed8a82)))) (q (q (ReplayFast.packedGroup 6 0x304a030c061117601840b1849b10761d9441890e9105e42fc21185410a52546c850804f0096428caba890301d201cc0168069020a0d343c288e90ea1150600f819d981627545c74163892a01843a38295091245d437c859f046615046098c49189a126c9d6819d105e300412389a102c62c8a2a0c01f0a53280c60c40619afa126c41d876500c2304c6248903180101866be849b10761d9441890e900c23054601829f08fe1a84aba8b97048201cc29440619afa126c41d87650a82013c2c589031636388c90793371b36018432889ac8a8315046be8bf7054a4e6c60583c9087e303424d883510b620042cc853705ca18041d183288b3311146044581812e039a2a0cd7d0b02304c6248541180116066be85810c05150614f85408b030ef42c086c7182916061de849f10761d942cc8bf7054a16022ccc04f0b1616dc04b945512062c6a2c5c9030bf916061de849f105e42fc08c80b5022e20cc3af883510b620c421f8c0d17ee03e42c08b8f072243c4711863d2b762c722c0c945009643a414395a7021a020c3aa8445181207e629b85990c0216042c585c903f2208a301cd7d00460ef424f882f107642fc3b285fd265e2a3c23f8a748af315e4418447d855e11f22ffcc170eba304c4138b8e8bfb17f45fb42ef85de451ca618546870b0e1455045fd88fe2e322fdca8f20ce2e3a2f4c48910f5179e9d28a948a030d1c3ab403f842600fc20f85008bc71c7441545d382925552245c3d5093e20c486489af162a4b44588440989161022224c9df0891174633b8ab48b9f4e9429345b18cde19fc5584589a19243a41458d4f0de201cc2bd87f68afb0f2c9d14579851a47522a0c2430d4114d604b85af2ab6248a276c29509d914a61a68b248a4f1abc0e78677175d1496685867718ed13be140888689db198c41587b90e8d13ae8338b9689b719bc3bb44698c7a25ba212d06717e5106633f8d59103a43821ffd3a517310fce14189c8876b2fd48338b06870b4e945cd43678d12192a176c145093504b634e869704ca04b2166c7230bbe188210ac27903d50816987809483ef0a7c8c387e10fc642fc08c8781022d077e08b811902af02d4025868c825b0e2c8ae82f1115103be80990071f663ea48048839202901865208141052e448c37b86570f4e1184234865127f61c5c38a8525025d011e371800521ba02fc083401180220a5c02386ff00c216b4077809721e2248c97683e121e609ac0d192652af25154119884d0a9a496410285c50a52456c0738ff3014e111459a936916e103be08e801100c2011c36e94632af204b416f89e500e603bc6688caf19763174338834902ae33142228ca103ba51ac401415787ee209498c40ef8022018409689e502ae518c92a82df00e603ba096c12d008e030460841578b5a1fac17685e6825b04b4008806128c6011c2768d0f129a31ca096c0470542018400894630b5a376416689f51a1e30a45ae8283142a091c3f0922b0f1651bc85f90b7005a174a077c047054248aa030c01100c200640964061823a011c37f8011070a03ba023c0110dd6011c03081df10d227e40ab41df808e077a0abc061008e00443758869072204b2030c04700220a5c0308157127256d466a415780c2011c0ef8011052e16dc04b90f307221c846088ccf1262066493d406180c2011c096815703bf047466a415780221c7447c8461090e4e1c08e8cd118ba32ec60880bb074a089c662412d823a03ba030c047023a33540b380ee808f00440968061008e0a0c0088297012e16dc87981df02ae310a0efc28300220a5c04b85b721e60d5c14f81ad019a077c4a98bff144e090c48185350f421f843f190bf21d2046405a843f185e55d408680f5000649ca0efc2830022025c2db8157a8aa49549eb404780c20a7c15e801101de055c6a08d13191a13b4121804705bd055e15e80ef00221c7447c8461090e4e1c2768d0f0a8231ca030c061002204b600c82bd0022518c077406180c20a0c0088d4100ce0a7c35e8c4280c31abc1418011052e018404b85b7025a24e48798c4727ae091ca2a8b80825b00441c886af057a1d1c03390f10c7a16dc04b812d188251540ab8b20825b00442db8097050651548c480bb27ae1e6485f82470f8a1f840968b7a82af013c1238898825b173c0ef4061857a03bc030812d057a13b2096c9bd002101860b38d128023004414a8061091216acadc89392b6a04b45dc8beb17ce055c4a68ba682af04b40088061052a1ee42d583e10c7a24e45f580dd17ae1224adc8be72b6a2ee4150821517b60fcc0608b94825b055c008829500c21ee43288661091216acadc83e12b6a04b466880c1182211e4473861d126e147c291926d03da1c3462e412d83ee108c0ab801100c212242d595b901ba0ed40968d1f129a31e2096c157050e106436e82a100c2122400885ab2b7204b41ff836718851066008829500c21ee43288661091216acadc83e108f2239c30e89370a9e148c92a873c86cf004414a806102ae1b7415084890b5656e409683ff050e1ee4328866107c225341b38bff142a11e459a88e7095218721ffc2870336136c3f0868106cd0ed60ab801100c216ac06e83f3076a030461743b5802201841f982190846055c06083b487e70a543dc86510cc216ac23c84b911ce24da1dac2a1050e254c1628367850e) (q (ReplayFast.packedGroup 6 0xa3404d824d0c56523c030424d855a1b6c1264227827e0674626811d01362a841ea849d105e15e485f8dd1180d04fe0ce8227023a026c09f832d07020ab4a4787750cd20df460294f917f504fe04d83f7055a1b7409f939a844f314c2f48447185a047461f946711c62a84603810310a5067608e819d06b229d20cec19d023a089a0cec11d033a2e6462991b9153d067608e803729f217a422394670af6116416982ad033a095c196419d84ae29d4549819d1521095ea8f9137093a20c4874906704ae040c5c6438192e60f542f48c4a86b3027c5cd40c58032008c23a8019018a008a196ca9f29f22a52062c11d03e20a34062849b105e20c485f91d509d9031608e849b07da20c454f8dc3173101862298bfa803b0a9424d953b273620c407f90e90d1a01a46a740198046006400e80c51832018415686db088e303c126c49b07ee4c449cd882f03770e843ed40998376126c41788310d0243a40d88d4e803b031400e406188a6303200ec447181e126c41790bf1ba221b45fb40198046026400c8c1705060a7c149802300c2314c196945b0cba4cd40a08c05164e16d4120849d049a0072196cc530dba0a7c6198447187a0fdca8d813fa622036e1d0924a80c3008c4538c4b088e018200cc13f0032518c06d8447065a519c25a8c01291e30e2196cc4d12ea30b206dd4630032304c60588f1105e42fc29486cf088e54aa04cc02308a6008c2a08659052a02643dc84470e5e519c22f84590dc215ecac980db05a6523c8ce8b8d2a8e2fe2169cb9b186a30b4612819d81120f0c24c40db984e30fc5c982ef17f9026604c80db033a111c16942ef8112035a0cec29f28ce0672169c29f187e2e4c196847e849b058c3f040db853e146c367844701b6067624d953b1076040c2c540db98722e4c4e68c268133304c0ce851b0a5101862558c3c8047008c0308099023a0a341138b970136126c4178831217e21ac6e881fd18050266011811d00c2008c06d849b10620a3404c40db80c2008c14680db093620bc41890bf10d607f421f84ec844f0a3414486db09364e9441890e9219221ac08786f103ea07f40d88a8d054a1f2206dc0db070e2e4206dc2890f0e179a011c061044e008c06280608047251403080db093620bc41890bf21d24324145810f021a48dc968863d00460934149933517ee0a94a9d81652735093660693e30af600b4039828b128a1b6c5c78e9d00ee302c1f082ef22ba30241a383b70fb610fc0758c0f01ee0c043bf880d00063eda011c5fb05264cd401140db80c2036c113c0c51829036e03080db12b2304c14f828524a21e1c85f90a10232072688e816580961a0c08640db80c24584066849b106243a486480db018a0a4c37584950e920a2c08792d1246e01cc606863d069a4cd42288b1d0ada2fdc29c824520a9036e24d88312192209c87486eb0bfe242c142951b01b6043c02580690d19008e04d8dd10046555c8f18bf680c301840b281c9023a313c54f824d18a60ab454f93a509b6089a126c14307fd089e04d8b98839304740b28c4b051a2a7c1ea849f105e42fc9d28b990136374460288731896313c1468b27026a14e454f80c7269105960b2811d11361cdcada828d093620bc41890bf21d2089c0e48a9d09d6493404d8dd11805072624d883121d220bc85b90bf051a0724126924d01363744ac58c06849b0e14ac58256844f126c41790bf0e6e059c11387ab09d9059626083ed023a059461d8c51291e0ab43bb82d3180505961f684c1093620bc4188835217e42dc874881510b611f404d8dd12b160d646268c0715420fdc1ea81fd083a2ca4980857b02ca093412c810f07021f6c0398c2d068e1ea42448469071d05960b2811888fb126c41790bf070a11f4276d557274a2e4c6e88b8c89830fb426088bb1891130621f811d0393126c41890e9105e42fc2118023070a0ab49d6877728d2034c334804b06fa2fec4a1820f1719058e85f90b702320e6c9b7406180c2058c0e48c4f182e30f414f84ab09b6314a255c29f12c2126ca8d953b105e20c402580fb020642fc40c90e9180a07f415b8239283202d454f84ab07ee428caba802d0bc912ae334842b07320e8c1cf83010f9a308c1f28ea50e123a6a1accc07085e30d20e4c01f0391095e4f08c268393305460781c924a109562f184ec839342fc85b8dd12b162fdc0b38c1882c701842a08423087e089c0b1895d182a30c4628829f0eee126ca8d953b1062012c87486a1214655d4074898701ea01a42604163803e089c21f8295084625146068c1909360ab49d6939b2a7620bc4188bf7009643a440281c902c6083c5c785ad25da07346058073088a0774604420f850e569c03b81b7821a00b412a416380462a3c9d28b8e80c301842a08163003e0a5460a8c0f093620bc4188833217e42dc87487bb102a1d7c6e8958b17ee30640fe842f056e30341fb81b704ae302c20e8b1d06b2094c19a93fb041e49fa1accc0f181a0fdc3b04253a1d20d8c1ac810f04a61f3212bc39121e2287431e8b1d0a721ae433488ae836f2fdc2178c0d182a251414a8b8f033a0a1cad3810d248e01cc0168077026e4cd431e841305c6122415b81b7095614e49b2927e836f095c12c81b70a02492a255d39b2a76000c25587d30491162e3b285fc80c301842a0c01f182d01860308163803e) (ReplayFast.packedGroup 6 0x56ec2e786b883cf562c58040cf83ce14e406741e7a74a12fa07ec16b01fa126c4178831216e43a40f3862b274a2c649618b0883cf192c58a40fd892a04941f6807582d601bc24a80750e8203f421f805b08a210fc117822081fb125403780750e8205ac0f380fd088a15b41f8822f21163ce40c5905281fb01bc0b5807503ce12543a0805b0d4e116c24d882f106242fc87490c904123b342b38343068201b426395290b1635542dd864100720e2c07e854108d237444ff40fd81fa0f2c91b89fc84131a9c02d81e7092a1d040c187b10bca126c41890c921d220bc85b90bf0d4e016c24a8741084a0ea429c863d097e56a46e8835083cf10a424d88312192079c24593a5162d079e52e882714e103be21f805a80eb12540b5806f00ea10fc228805b0ada03bc0b9c3f1045e0822077c49b105e20c485f90c902e501d68b084950562219403780ef00ea11141f8822f03ce0826317900a83cf193c260854514de122c5c140ef9d9a159c03684c90a3649ba03ac06f02d6016c24d882f217e20c48648173092a116c3728865005e1d3c2758ff3007a0eb419b81e704e2082403a80ee83cf3d7c204821082e7374459d8b37104e2c220b5c49503fa4d4415a88650cbe49b2084c10913d101be32b849510ca19848b0947b0e6e01bc21f84510bfa016c35384672aa605ac13891ab1ebe18f400785b7093620bc41890bf02e60efc4358dd1156505ce21a84ed105e42fc2cc8dd10a5105ae24a886528f60ac40b581731d9a182ca43856a82e711bc24a886528f60ac40178ff30e9e09f410483550bba183c0f381732b2203442a3849b105e42fc85b864907f6374455243559d3219540f7416b893620bc85f94c906a901be24a886522c251ec39b82b10cc2195c037844507b23b34305856b02d654a48d543d9892a2194158947b0e6e0f640178ff3007a100c13891ab1ebe1026a94800d02e5100e0b585dd0c1e181c0f381732b220e2c068849b105e20c4a6489db219225421ecc64f093620bc41890bf06aa47b4a644355967a4cbc539416b9d3207bc25e9529001e2252037d161092a2194a3d87370cc2195c02d845b0926126c4178831216e100c037860b0a9a256c7af800d001e05cc0f6406f90ca51ec39b82b109d63fcca57874f07b2183c0378271034a069c8d5927906aa18ca037c27d1d3207bc204816b00dd100e87484252192193c96884028cc30ad40fe926d26a2197e8e58169266a491c93c86310062197613685ec8bfb107c2fe4657892a195a196cac3065a2b1232bc5070249195600792688c9f2c5c9d28a708c97419c53746498e9a0efc6ac894a8c0709c413187388a5301f45cf44ed906243a429484ec884b10946ac860284431a9c24a845107e2088484787b10af118ee65b8d5918ad0ba61748cb68c73126c1fb922e8c6b278c55c462f938a40a2316cb0b1612240c58a462b94e64b0c53042218d4e423c80190530442173a03fc07f13fd11f6559847d27462eb22e7c6030cde173c55a460397564e94558460184821612240c6e505724c6c149809709021f1c46c44818526067c04b808f093207344bc84810041129e23c81fd09aa129c13283fd84f24a0206dc49b105e42fc15693110eee51a4069842701b50bc62ef8485092245ac34a869b04ca2154284866505e20ff204fc09f14ed168628890c9246e189c86486db05164f8c91b83110fae139c2b8882086a3326404f8ab2817302e4405410ba23a042a047c1a5017a0d440478070890302fc24041e583fa0ad414a825d138205a40f285ed002611ac46d4407832a065c0ae826d13ae0654010864f0c8e057c12e8279080e236a25fcbef17524eb45f64429970e18ec5c14375897a12fc2d040ef862617fc077837508523c322ffd0091e06062c81143759f6e3ecc774834303163ee21b8c37106ea18622fec03d042517ee38d86e08bdf1c9c1e345e782be154c0ca45e5a12a42042148fce840740ec1018f0e8ba751b4a0945c984e2174c13c45b7851a182c96581ed04e2069c291956b025d134e14a85ab0f721224330865108f2239c30e854f09a5166688b8ad28b17060c9318d548af33f34214907c80b3057402c414f8422053c35145278cde149a2a0d0e909d914a641890e9105e42dc8338d4f175a35645fa451b84e208041d581ea8a0305a489044ed9a9e569c54444eb9fe600bc3d8803d068913065b68b6b0d662c42212c425160912ae1f082950b561ee4330865108f2239c0f6861d0a4608ca24cc19f0526437a1d2c0bb074911f664883d51565021e0438dd088eb2fc49d68bac870f2fd41c38bf288d30d5c02b90e9219235e49f18a88870f0e1c5ec441d82ca045a1ffd189076e1d9a1c7c61f0c420e162a58264870331f44a68d2483930a2c9cd81c92a750d661c38caa865b29e44d48aba828b0a4c0a240238516126c04c802310610bb63e580e685a7157c4d3862084af17bc28e8622849b163c1448a128457025c0e541f7913a07da113c56d20e106de3b68018833b04fcacf891707a203e41834085810a03d4085413f89ea326a062c2810b85026e141829f0936546c49a953b106202e405a824321d206dc0874061a75a034ca3480518096083a011d0e9041d00660118019051a03140ce8061023a518c028892d01360a6422982ed18a630141158c3280c30474113813f033a))) (q (ReplayFast.packedGroup 6 0x4ab42fd914f08c21c5c1d584ff0425017e24d883121d220bc85f80130132047409f805f2a9a332416c8dd118c1017e41890e92b0a03ccad38077010601cc6bc88330ebe20d442d882f1032047415c8295065a07e415282ed04b20474152834b07ee492c1a382d90912259c1de8111022a04040e487550ea20c4c1ed87d50ed60e3402f857b2602092478a434b995a0b6462d432d9962331c16c86c318bd07e641790bf023220c487495a700e635e4419875f023a0ae414a81bd0d860bb40fc81c885db315c99a927f1b9e18f43348175167d07e605384708393125422d41bd905e42fc08b81190096029c41890e92b4e01cc6bc8cad1356083c1de816b08e2327a09fc83121d235e441790bf013204746be8421196632c462b899f054a045c1de816b088a04fa0b5c83121d2569c041958501e601dc07f81f88133447415c8d7901321c6c32c92ad099a17ec8a7821308c22ae427f84768133014431a8ac308420b6407686c31545014639083c68027072404c8051002605ac0a8828b05da04745e08bb5275606f43c38875177a19a49368b9d1ba2111c5db42ed94fe29e43c3835f150d072600f80990026072408e8bc114062eea0e4c16b002602645458a0315090266028801302d60264283815105162ed40de8787177a03549ab81b193de2eda04cc01f0131054614f828b0db6126ca8d953b1062012c87490c90622043408781650dde1bc407a806909ce103c001868d08ba213c1a583490b2d0266028828b002605ac24d883121921bbc31e8099023a05445dd8917003a0d4204cca85114229e400e87a914ed0146009816b151204745df91c70b85008e2ef87230c3d004e1c3849b10624324874882f217e0a1cad395851af201cc02895a90de218f42bd81b10b860bb408e8013042646ac011809903920ab43bb931101a603a42d041c9996e31941f083c127d90266143849b0b8620bc85f809901b737442238ccc80470ae42ef872326ae504446e4013850e126c41890e90b86569c0398d79092a004c3a18fbd1e1e011401189a319860ab40e44023850e126c41890c90b861b6c96989bb19be036c0114013893620c486486f10af620bc85f85df065a0efc1ac8787054a0f8442a8c59266618741c584f700250cb62ef8cb307c22154999861d0716092c27b84c50a12552a176c287093620c486480510b8656a431e8387105e05ac24a84b7065a0ac428391ab29922c143c38aea80a30a1c1c3816b07b201442e182ec87271b7418842ed823a126c41890e92b4e01cc6bc882f217e32d41f082ed19c2100ca3442ed81aa0f2a028c11d018a330408e849b106243a441790b7217e270c66e82ed19c20ab49d680d328d24c0c02842ed823a126c41890e91af232d41f089c32b0a03ccad38077010620bc40c85df05da0fac66583f7084a09649c68111022a040493687510cd21dac215830107260e7402f8f34822304441cf842c884b07f49cd80a724da22fc131951885db047424d883121d235e465a83e12b4e01cc63182a505d9100e05380e687b30e1c0b58495096e126c41d8765005e2c0c1ec8ac50a0e2c1c9c5844a87b3240c6e78ab2870f0e1c24d883b0eca20bc40c816b07b22ba457f88d708fe2b141468a03160e17bc0178b0313d62acc15293192a764e6c076804b077a100c2228ad2880720c487495a7010601dcac280f303f31d5441a885b03f10f6624d883b0eca04741ec847f19810f6608e83d9018a0fb408e82b9092a1d2466e8cd90806332c3618c631b9e4fdc204d36d1689100e1de811d093620c487489c32b0a03ccad38077010620d442d8d7d18c60a9426f939b00961d5422281f9194d0f6608e828707b2170c1f6cce1140633621ecc49b10761d94223847f0797047424d882f217e332c6e8886d18c50e1e0b5849b1062432414488270b860e1c572811d19790e1e144849b106243a486486f10b865614ad381b12b5218f4413882f217e4b4c0798387023a335c1e58cdb055a1ddc98880990b410f2e08e8447198e37444368c5e870f1b6c560828d0f5221ac9b38aae83e30594069416ba74a126c418882f019a478c0f8816b00b60e1c0fe83cb056a4b645e043cb83fa0a3415891d525b22fd21c3c49b105e42fc6e88baf0dba036a0b5c0cd088e05aa0f8d1e3274a126c41790bf019a05ac0f8805b1ba217bc1a8c86d173907c60f88d7d01f90826349926c82d74e940b5417382b6506a0b5c49b106205ac146817317e221ac0fe835082e7126c41890c9005e08241c38dcf275a05cc23a420982d6126c41790bf1062432401783c7051a4cbc10443bf893620c436d828b0f0e0c440e442098e5627ac0b9847c82d7126c418883b21921d941df847f02d608221dfc49b106243248f1815104110d565578aa70842280c55a435185a22eaa110cb9d177a4b0c5e04209a74a2efa0b9cba325a22eaa0b5d3a502a32ed49688bbc81fb0b445ce40cf98ca1124aca4075854a54f2037c2b10dc607f49a89335248e04d493c86511fe609b431f406da556186a017c495024a01bc0178ecd00da468403a82b1052a07b40f58271001e3d7a01cc91b18ed00be017806f01fa12540b9402f80de05ac03a8495024a03f41f6844505620a5416784eb019200bc1f7849b06ea20bc418883302a242dc874875f001a003c01c84250ba618f406781e70a72) (q (ReplayFast.packedGroup 6 0x432404f805b1ba2373ca9b802f00c200e4009828d0a0e02641da95a90c7a4cd48338ab4813f10fc009409985620a3485b90bf29921aec0af809e80bf126c0178061007220bc85f90b700be016c6e78dd103622eac283958b175d017e41890e9105e42dc01c8061005e004c6e7809900be0bc428380a880bf20c4874882f217e102c02f82a50192045c08c893311e5032641890e9105e42dc85f82a52586045c08c893f11e502665df8bf1175a141cab84061893612548aa802f1b9e018201bc4950e820f1c01b406180c220bc85f88310072004c04c8dd101dd026686490e908fa419c4138aae80c300bc6e780c9007220bc85b802f0026026403082b91062432441790bf051a10fc02d8dd1175a48dc43593e30c7a08042bd821310aa0524097815f0a35032641890e9005e00e424a80a9051a0f1c06489eb0e81032601c883121d202a41e3882f217e004c21f80c91ba22eb453b91d7174102a65df8a7923ae2eca04fc5c90ca646aa04cc4950e820f1c11040398026125404c80391136049204cd4f9024900e60098495013e455404c802f0026198c10991ab108609a41008149087e20ac064842f01ba20bc85f8dd10072167c097815f03e602a42b995348153324c48a8ab48073004c21f882b019220bc85f8dd1106243a404c86632356210c134842f007215cc9d286348073532401c4099802610fc41580c9013220bc04fc49d08a208ba04cc013108609a433191ab087e10bc85f81b11ba215cca648bae80df01d4632406181fa29e202fc09f175d014612d8cdc806f336c4138ce08027017c009803700a2111ca33845f027e19a424d882f217e42dc43a8be31ba22eba028c03700be004c0b1849b105e42fc02889bf02ce007c0d84051893620ec3b2883121d220bc85f8163052a014403f829f0506546c85090a32aea0b1c030804b01d200b4034806f02222ebc26d8baa80ff2ef45e08441176d014624d883b0eca20c4874882f217e058c211811500a20a7c141951b2142428caba82c700c2012c074802d00d201ba028d5a1177900de24d883b0eca2604009805128ce026424d8831100a20bc85f805f025604c45ce8baf175224445d18ba5023a00dc2f482ad0eee4c44069946901f629dc03f857b174219e433e85c702020f5405482e706d904c685f8dd117c62edca40811d0e6617a405080ed13663d9a095c44700a3007c0284085920637445ef406f820a1e143a8812b127e07ec4994061850620ec3b289030b6a2fca028c01300be126c4178051010a01bcad0801300be014424d882f00de0474158802f00c22ebc1688a8a80df0a540fe82b502e64b6458c806f178102165de8bf3023a0ac4030802e80a3126c419875f1062017c00982950dc60ae40288bbb176a2ef40428bb70d860fdc5ce81fd05b24cd46e78bb324f218f458586390a72094c35c83350cd2079411b40858026108402f8bb3093620c48748bb5010a017c6be8b9d054a54ec24d882f217e04640258bbb002610845d983c9176a20d4400883121d2125407e80b5088a2ec40ce956f07d20b941229048822b0a5437193350ca207f493c924726a20ad425c865c80bf031402f411183fa0ad499a926d0a0208d202fc01300be058c0888115198604c422394671972523c62c41318222058c6618cbf055a1ddc9d6866924da316208ac01300be04541568131027e19a43bb413f852a1cbc32c86f908c61bdc36b91850f7d04c608a801300be04441568163274a126c3bb939b105e20c433480a7216e43a49368449084604fc9618ac30956553208ac01300be04440b18295274a126c563883121d2569c174811500e616ac1ba83e109121ee4053838b09a60e3431e865127360b8c01e834f08f20a9431c813118ca12e46664163852a0d8208acac709560ba2088c2951272117c4df81670a0e126c41890e91af2315c5048cac81b716d424e829f02c5017e062805e819f351c5c3824326be324a030d0b7217e532435d81a702be08cc8d5405f80be004c03080cf01b632f408e85e915ca15f468240db93aa245406d811d1406330a06dcabb0bd22b5a067d3a5019e04746618a031979033e575802f15ce4eb46e78aa880c3017c0098061274a126c4178831217e43a46bc9467019e036c08e8c5f1ba2111c66340db958217a456e40cf819e0474501849b105e42fc06d8c64819f033c2f48a03158d033e5018ae080c3017c9d280cf00c22bf408e8cd680c3018408e8cdb055a4eb426d813e80c3126c41890e9105e42dc85f93a5160223340f38060819f4e9402f80cf022204745018cde8223280c58240cf893620c4874883510b620bc02f8013052a1254088811d0e8e04540b580cf03fa0ad496c82e922ea373c2bd8b47077a4c020b5c49b105e42fc1528dd10379045608e849b10661d7c2118115027e0a641568c6502e649b499a8b470cd218f40ba413f893620c48748287273654ec025820f0726272a08ac49b105e42dc15292c32a76272c1de816b088a32a2088c49b105e42dc9d2802f022203b4361958b1b9e2ad2088c49b106243a46bc93a50222373c1aa4111893620bc85b93a5054a4b0ca9d88df077a05ac2228ad480bf0314009805f274a044204cc2b901310446088811d093620c48748d791956108416c8cb900ea3162088c0511575017e9d282b90026017c04cc71b0cb2) (ReplayFast.packedGroup 6 0x6608e8013036e007400c84950e8e013c6548cff053e033c25d85f3048631ba067ccfb19fe15b49b68b56809f006400e804f194a12d467b404f803200740db8a030026328c141937b28e631a40238cf8803b04740788019003a337c0958d46803b006424a874701e2004c0db819d019a033c1e78537093e20bc4188833107642fc874875f0eca057c027890309be37444b889cb199a18f40fc801d19c107e60cf82971262210465b86f9090e330c29982e5044d013e6329575009e01cc1a68b3c82bf00640db801301e2033c29b84950e8e11bc25d856d1d664372067ccdb2a360a7c05386a1048e033a078c11d036e00640af80f10026335c141870f105e16d47ac8c8e82bf06dc00c809b01e30f3c24b8593105d026e009849b105e42dc9d68f592b16260c62f8c81013610fc63d40db8ada422a00cc11d0031014675789d28033014400c819d019a03c406d8ca902a2340206dc013033e057c6528cfd050607e463580db00120a4c9768ce683f3004c7ac806b0012339a0afc15f275a31b4a398c5482bf004c7ac925081e301440098019033e0b7c4de893100e603c46548cff18de0a7c48040f181e2329406b8c6a81e30ab4078894d0ce21a7c3ba40f198aa037607e95748033047402880dd003232a46808cff053e0efa00cc49501ba1d0c0288013003216bc04b83e1037a07e41a7915c81bb014406e8ca9184a02eca8d40dd80a2004c2d6829700320f840de81ff24c900660af88c30031014608e801303f6067c02885af012e0f840de88f525da4574073826108e603c44ab4051802607ec24d882f106243a440280dd00a207740a28d4883bb004c0cf94c91eb2097c7578cdd192a0a0c06d40518026126c41d8765106243a4237819d019a01440ee94b519c10776aba890302a201cc4f38c9880a3004c24d882f216e4eb47ac82ad2b160efc028898f1906026c21f838081bb16b416f89bd00e655d406e820b041e4eb465981dd197d083e65b81dd1985082e62c81dd18ad07e61f085af03f107fe20f87b883f70ffc00c41f984ae570a0f9c2970b5a262c38e86f70c3e176c11941e78762211c9ce8831014e20143bd80e682d70f0c24b82e502d620c48e9840f0f3907961e1849705ca0d92035c5af012e499a000c6e50572069498d806b12ae15ec2d984dd000243620dac4850369072615a937e826b0a3409a40bf8846277a02cc0bf00b106f61f0853483631c743d541a5812612620cec1ad002505d61e283d082e71284197406f80de33320b5c3c305ca47f440288150829059e39183e10bbe0dfc342838e81fb1e2487480fd23f9057e60d80c119d104fe1ff8ca28263280c632412b879e1b1a08ad09d0d8d04462ef82cd0e46008c27985d881fb42dc85f88b481df462400c40c9809e2d42054c69d04c902662ea85cb153501fe1538d590e0a172c663405b8502285201bc103083100be16b91d4802706dc0098453003e004c017811d013210bc02d8037238e01fc054849b1d3a004c217802f023a471c21f81fd26a220bc41894fb219221ac37782630c7a16246568cb708a222fc34f830b19360c0407190208153047421782b503fa126c417883129f643a4670810f1af201cc65a83e1025a092caa98237266605a4132407f80260264217802f023a471c02d843f03fa00dc5df8bb700fe126c4178831224e43a4864886b0dde098c31e88bf0b12029c5d9845109ea027e1808924813300bc01b811d0026027c04c80a9010a00bc06480128153047424a82550bc6126c4178831216e43a46bc863b1959017e43c8883217e1d8c054405b802600bc08e80bd00b600dc04f805f010a032624d8e9d050e0474205882f106242fc87490c9021e043437786f1010601dc31e857b01de46ac15682a518ae319424283e1259e503c0da4085999601d4631405f817a1b8c14a882b01ba178c42186070c2216943538269057e101a02dc43f013100de009805f006e016c21780850816229c24d8283106220ec874876501920b1c6a280fb848e2e12042c40b09360a0c4178831107642fc8748765214202141638bf1048e2c5a042c29f00c2494202dc037053e027c02f802f023a15dc24d882f107642fc3b2862d010a548416340378936004c017811d00be027c02d81fd085e0ad407d84950e9220bc41892d9219200dc9fb80fd2b52209c31e882d0b1232c207ec4950e9233742048cd881f712543a48b0b00fe2efc9fb828b093627b44188bb310d61624105820280b7027c017811d0132016c017811d0026027c04c805f093620d442d883121d220bc85f80dd0af6102c143810f021a020c03b80ef054a2cac62f8c61260211441e78c5481df046408b804b01d203dc3bf874b12ce040c4d540c9853e152403088a4818b1f843f190e900c102a608b8061a17e1b6c08c8a1b02c9017e009802f023a033424a809f00c202f405480c5093620ec3b2815100bd02f60fe815b262a4d4497a8021017a06943b740a98132016e24d882f1062016c85f90c90152209c62f8dd1198d02a6665810318c502665ce8075176d018608e8663105603744218217042646ac3a38269040207fc0a483ab04ea0afc41e405f97e2240c5d6405b905e20c485f90c92142045c1528c5f18c6209c5ce402f8026114c24a9155005e126a01cc18f03d500be02f802f007220bc41890bf21d2))))) (q (q (q (ReplayFast.packedGroup 6 0x32ba196c00519410bb60028cce85d3001466842e7800a2a0a16fc005174d0b660028be885af00145e842d1800a2ee2166c00517c90b2e0028bd6859300145f342ad800a23ea153c00516e10a5e0028b2084f700145894279800a2cd213ac0051685096e0028b7e84b300145c04257800a2da212ac00516b9094e0028b7a849300145354237800a2d3a117c00516f9089e0028af68443001457c420f800a30a2105c005186d07fe0028c4083f7001460841f9800a310a0f9c0051a39079e0028c8683cb001469c41df800a33ca0eec00519a9075e0028d3c837b001468941bb800a350a0dbc0051a8106760028afa83030014623416b800a2faa0afc00519e9055e00289d882a30014671414b800a33c20a2c005159904fe0028c1c826300145e2412b833e53a487941278d36514a08ac005023e334a085c6e70dd204ba084c4f923e50416470856c81fb097c92e40f1852652fc978942f0a9e080426140ef853e227435287e10fc642fc0ef40dd82ae045a033c79500cd036e15086dd0a9242fc85b80d328d221d49b784270375035e8c4834906020ebc05d9144818f1edc062c29f05060b1c06287a0817f001408f8010814b124415c824b03d6069c284409f86f64a5a04dc0c7013502760028a9914722bea04dc5eb07de001454c8adb11aa2bd2042c005024e304203fc6db0fb101ee2ef82b902b6169caa181eb0d3a01ec13c404d800a0132031c005009a2bdc3618aac808f0c4c03140138b62011a002c005002606dc021916080eb09ec114406f84ca04bc2aa861c80d70a4c08481fd248e4d440a54067814e37ba028c7492315013e291823a808f1744582403184c2568a00fc2650c3e188c00cc5d7140d005e05f8cdf0cee3192004c68b2521001608e800508b2004c018819f001224c4035801f002e120424e8831296a0fb200bc3bd003100260028459003e005c312849d106200240098031000a011c0a694b5093a20c44028cc1196a329c172804f0149011e00f80170c4a127441888050012004c01880471952330c1078cb7009f4ff40f24047803e005c312849d105e42dc0098031000a3d64082844700fd005e00284590062004c00f869f093a20c4a5a801f0d3e0014018801328c611ec004819f1982338465a8ca70dba075c12f80168063001422c8009009e007c00981bd008e12741de813f0061013e0028459003e1a7c24e8047905e42fc0774031876e0ef460f4019876e328a00bc3490026079487d816a8013114c002c11d002606dc0048481008e001400b8013036e427424e883105263abc3638cdc8013005c00981b70032002404b83db01ce029c01880508013011c00b81150011011e08e8017002606dc023804f033e22fc053805181b64e6a023c1b7002601ac00c83e5000a005c00981b7009e036c00482931ba6019c08c80a701ce01cc028804680cf1e5485f8eaf105e211c68c4009800a005c0db8cb319ba337c004884703ba20c2002c11d002606dc000800500de004c0db819f1262005c06d909d093a20bc85b806700ea337c9828cd680eb20bc85f8dd1002e006414184450b6a34d2033cc8f1406325a002c06f002606dc0cf8931002e019c15a8005213a029c0eb952719bd01be00981b7002e006416f89bd013e01cc06d8dd3088a011c0288075199101462f980d704822e22023cc6101ba325a00bc11d002606dc00c8047002e0144027806f05261204312849d10623abc222808480a3005c0238013036e0a0c14f85f30486091c028806f090207545978b372b9e2cea037c013036e232c00b4051802606dc14f87cb0139005e0098293008e013c0288017036e01bc67080f119b501be028804f008e005c08282a5002619c49728775014e0eb42c08624802f004c0db829f0be6090c12381d5166e2cec00b8b3c80a3013c0238013036e067c00c806f05264bb407e809b19c2014465b409b855a136c961809a81fb222c4488eaf1012211c65a409b888a316a037c01300320a7c2f98243048e374c59d94731679013e0098031036d011e00981b70002004c0db819f1262013c023801900de189424e882f216e041403a92c3088a3332037c013036e011c0ea829f0be601bc1218247167901be501804f013606da023c013008e06da027c04f002606dc0cf893100320f9416f89bd00e6374c07e810b088a4eb4037410b98ca315c62c86dd055a0d240f3924b081a042a07ec29f0be655d4121824701fa2cf2082c13118bd00c6149819f05c200c448c88ac817354042f08516813f0f940f9404f88a2006602781b7013e006405c40f19d5e060205cc11d002602e46518ca705920a4c48940b9833a033414f815107e633e200cc01901e206da04fc013036e232c00c404f823a013c0ce80cd013e057c08280b90256004c6a28145093502e606d8cd71376337463083cf0592137c05c939c82bf004c0fd80fb88de0b8204fc01303f60064027819f117e029c04f80db076e4e7206dc2a5053e318204fc013033e22fc05388fd00d6126c41790bf224e046414f8cc9013e32ca027c11d003207ec15c801308de125402781050e9203ec1e7853709024c6c1f482cb01b503ee009819d019a03ec98d82ca81f7126c41880fb296a336207dc49b10761d94141815101f64f0a082c01903f603c60008012819f2834aba404f9196004a00ec4230209) (ReplayFast.packedGroup 6 0x994a8b4095813a058c0eb80f10442023419a839f07a2090c0528191032e1844182834f080a02546ec82d8812b0cd416387e1217e42ec13e83cf012a05746f780bb07dd02963a1814903ce3e244c48335073e0f441218305058e0d3c3f080a5217e11a20f3c3d1066a050416c8281028e0e7c1218ffd0fc2119413e90bf069e0f3c20281e702ba11a20f3c021011e112a0ebc0f1013a058c19a8221073e023439181bb03ae4d54003814705b2094ca478231069e1014010808f05de0f3a0ebc09d02c60cd41cf825b0482075a078c09d02c608841cf808d01e208b412d828f03cd075e23281d683cf0f4419a824103ce11941a7422d81e20cd41cf82cd07a2090c0f3834f0cee040c6e887970fa2444c11692c902a63e240ef42cd873e0a3e22c81df088e114c1a783d906e903c6078833484a70e7c4a683d107de001c47782d881e30fbc1cf829b03e6096c07880a704a60b6428987890fc235e494d83cf04860f441f082d284a74cdc6cd80532ad903c61cf83ef03e6096c8c480bb0f36094c16c9337000e03c46e981410d9244b41e881df1246090c17c8f931dc60c647c842539b4e086a0f9c28328761c020f3c96b129a06ea0ebc447069d06c60cf80e301ca239407e81e882c7027408e8220813b02340eb816300220a3ca3181b10139058e00882e702c600441ff95b5141e0f120ebc011024905ee8a7801e813b071404e408d89be44e404681e709be0bb414d80990022075c0bd8285058a02340f387e1217e3744223835083cb0ae41d5821483af0bb404681e703ca1d249ef408d809a026426f82ed02f607f414f81f3011a075c43a866924fe097c435884882f305e41a641f3809a02640bd888b216e07ca046c86d011907ce435854905260b32046c04d013205ec26f82ed03ca07cc20580c5048e094c05e808c89bf013408e809883c709c40f144db8c8621ba269cd4725ba323a0e7c527039d133681a85f5206d13268078fdf030e40d2263c2b52615130612d827b1d3a0952094c1fd056a04a4923821124f2546413686530bd912fe25f81fb0556077225fc2a1053a060225dc54b0aaa042a25bc6dd0db606ea243c32f0022121c08a44958be200163a28005297910362f58494876725ec44088070b1a0ecc98f834911061d8c851840d270912962e693710fbe40e43c0888a87f70a1425d41a1802206840bd4123896e0fec2528122866710dc19993e6897722c435244b787f612dc19183151e5912de790831d20bd12d65e692390185128600285eb2121127e14f82a903f50f661fb83d8893b09d409e8296887704f41f743e9865a077c0ffc9d1027d06861e7824f07dd02364e881fe80e30684046807106a616e21ecc3010fe507ce08f829f002207cc49383d882f700441ec4099893e0fa4580849d15fa25345578099087629b204cc3e91602127457e894d155e0a0c123817b21a219a493680988877373c25043e987d20484560843b07d212d424e8afd052a198c3f48ae5155e1b0c22180ec896b0fa425a8121158112d61f484b5087710ec57f44b5890621da255c48310c112761f4873115fe127421d8ac08943030454d449f9582127609083e888770a2c466829f058a444445b87e10fc6139c85f90b721d2353c8de802d08762c04381936f01a651a428886270ae2012c074849b80d2247221dc29f05160b143f190e90fc242fc1f488cd087603b46e890c7022e2abc0b28725124e2bf221dc3e908762b94493844715f912660178f7c892f4104a2b903a892b1d14821449385b20044173402f83fa1f8401787e284ef29e41f38bba80af15ec17383e900ae163c11082911339015e02b8bc3078a0b9c2c883e88453163c8658826836f049413b81fd26a2124c4658107045206da249c277024a02f4164801107a254449f89111116e0f243f1863d0af60f848748d4f042601cc9f64277848e049415a849300f607f4465827b0a9242fc08c80a7117e49fc131827724f2158a249c247056a02f40fe825925b201d42a4827a8917025c1a64489865e121e74e82d0890b00443a4427d9d3a022419a839f053648aa130c4f709fa188a049c29304fa191c4ca809304c10c161e88305073d11fe445889125ca43a486481f18f364b440f8447d876a0914174447783fe16341074475854e08bc13c830504e909861308daa88e308049e64469a3120fba231c3bd0482095222fc27b048e0b2222ec0bd03aa0d946e882de88971cfc1f744498c9a453c100825f042111068c481fa886b0d546e883b4885b025c2d783e107150016002945880230014008442b800a287a214c005125d071600281c485d700141754427800a53d2212c00522dd108600294ac8833001492a4415800a25f2204c0051251101e00288c68807001455643ff800a2a621f9c00517290fbe0028c4487db00144a943eb800a28fa1f4c00515e90f660028d3a87ab001451943d1800a34fa1e7c0051a210f2e0028abe8793001468743c5800a2b6a1e1c0051a350efe0028bfe877b001463943b7800a319a1dac00518b90ec60028c88873f0014645439d800a33aa1c9c00515c50e360028c78870f001465d4381800a30ba1bdc0051a3d0dd60028d2086db00146914365800a2f6a1b0c00519d90d660028d0686ab00146624351800a349a1a7c0051a550d2e0028d2c866b0014669432f800a)) (q (ReplayFast.packedGroup 6 0xa7c069813f036e031a069c011057a0352043c01103be11bc04380b3088e0d84069813105c207fa069c2bd01a603560e983e881a704fc06d935702bd021e043844706c1021e00881df050a1b6c0ab8dd10f2a42fc3cd87bb21921f84069813f0e0208dc0039355026204dc043821b09de0544053807307c2039a069c01103be523c0af816708f60544416813080d701ac5d840b7816e035456840b781a633fc0708ca5050602dc8598cf6816f03846528283016e241c61080f9179216bc07b807324cd03e6070855d194903de0698cff03c2043a069c0f719ce052c06a8ad101a632948be81330b8a33f4145899681ef035456880e1194a50643ca90e9029603dc67e871f0722419c5e440f781c22b44a0b8ca481c304840a540d5823e052a035d31b00d5034e05b8ad08197048408f8ab6816f0a7ca1b8ce6815f21341064069853e0a1436d90c7058a1f843f190bf143643a408b8d4f020201a4057868c816702cc05b8c5502420eda05bd4f1154902ce08f83b681371874046409387ee21e443f9331271900ce15a809301f600cc0ad816903fa038c30783e503de098c0d38f5f029e116a049c0fb023a00441f080a501170a7c041c1b7202d00ce23782e1017a022c08e82b507c2004404181eb0c1a177c0c1827504b609ec1178255054e096414f803281070f8400881d104e24d440d38263056a084493c81292a32194c23c80828117183c28740838a5a147c88185c10c3501de3558e5a80c722740464057823a002a021c11d0005002e0268003880e024c11380770806000c1458083024a0acc092828d00160b3a001c07700ae049400580930442016c00184910a7a0f1409580930016049402b807729ba000e110882b0726016c2f88403054a089c0ce81c50e064b94445888d112243a43ff875f0f36034c07c80ff00060a1c17383910086026a001c407021e0434016806909a2000c1838773078e11141ff81450a6e05d435f808b043a09ba02bc125001603b402b819d07be523c201405781da0494005809300ee100c0318dd107261e5441590e92192088428392370c7a4f8c2bd8d4f00e6023402b80f7221a0ffa03bc12500160f7a00ec2912499002e092800b07fe01dc2018093003a07f49a8828d266a0abc2f8924724f209b412e80b30ac60df2059c7411b9e08cc124813502d23fca005c0770806002c00ec0990e561cdc0ce86450441002e03b840303fa0a340058721044221aca18400b80ee100c06585f10126101c0ce87410b9a0b5481c87df21d202dc059800b085e0e4a005c2af03fa08d411c852d021a03d407487a9001644848ec801c819707f4157825105160884390819d0b9a08d411c81530cd2035203bc093044e086403b80e1020e08841488721033a0714a4781db0b9a03b412487df02860a1c06582e682874dc4446875f111643a40ed8249021e01cc222834d028a0b9c29b826f043a1afa083c0772352024c07085f10dd61d04145807703a60a9410c82271a9e01cc08383930d864b4c0768881110a1ef40a182490372525a0a1c28d05161b6c0a141079a9e01cc14680e10be21bac3a0828b0db60a9407b887910fe220444290bf0f661ef46e880ed020e050e1a682e70336251c3ee813703ea0832083c491056617c40e98219044e09240dc82450a7205540c6813704263fec33294a081ef353c039828d0516089c41386ef27c60b9c31e857b2b7a0924122853902aa46243cc87b5031a04dc6d040e18432089c203809900b61cac1458083833a071423f92c280ef08640498227080e0ffc15880770132016c395828b033a07140d792c325ca1e2443c81f1112101de04980e104420ffc03b835b0b1e010c173407781c208841ff82a5044e010c17388270b1e21e443f9403217e1d7c03b80831ba203b408b840701f203fc222800b028a1e0c29b80f70c8625c2070c3ff0432089c2038721033a0714a47887501da222c4468891087e010c87487ff0ebe1e6c1c982e701a60a1c07c810d021e03d403b84d1088a051429b83b9119e10440b940d585561454383409381260f1406a80e1033a11641c4814481c3049406a819d01260f141ff82b1035608840e1835f0131035604983c501aa049450782e70286093c04640d581260f141ff80d5011a041c39380e102570da4173410781aa02341e58107080614fc1fd8220820f035404683cb020e1e54141829f1ba202044bb822110be049e1d9805e820f43a48648d7912f60b9c0a6822081ab035423d935701da0b9c51084028127024c08387270249041e092928f01270494203809307fe06742f4822100e2026439d828b1ff2041c17385af01fa462403995ac820f024c1ff88ef0339024e092819d056217a41af804304420234173828b104e191443c81af080501c612684a48003047c0d286e505724c6c4ab819f03d200042408293119601c404984c702ba44d409580730086041c19a839f04b60a7c120922a820f041c12a832f0c020ef2083c9850119024e083809281e310ac19740a589120cd204ec28505120b4202dc04d00b50256081834e80b7023404e839f0442058c19a80f103ae0f443a18243012a096c052805b05b10296141829b1196434c1f7405b866a0e7c1e8805b060a0d3a02dc3350536016c3f2875f048612440f988ed07de0f3c12585df024e0f8433486950d7e) (q (ReplayFast.packedGroup 6 0x2fe1e780bf22a900964c087e3219200945ea82830402090c5d082b702660a7c5e992d301b90806100844f14f9009601282d70fc242dc9a58443179d080608f82d683ff19dc26941f78da608420d2c3f7020603dc4698112803707f414987c7033e069493382b50036071a0faced5030e3b720f9c2df048209ea0ecc0bb03b107c620481f683d3102407041e787420e5443841d3813a074c378858f13a20b420e9c8850eca21e485f81d303c7461c22041e185a20b7c232836483bf107c04341dba5c608ea0ebc24708be22741e841d584f6096c44e8274835f10640d7827483a305ac74e81bc839f36cc1c041b987020e3412b81b90785071624f8255065e0ef410783590373040c9b58700835f106423e41ab81fa44d20d4c9570aa1069e189854283430c4c8cd4037865600da0cec329006d063629d803682eb0c9401b4173875e00da0b3c3d3006d0596191803682c70c8401b415f863e00da0abc31d006d054e18d803682a30c6401b414f862e00da0a6c315006d052e181803682930c9c01b41458a6e00da00fc723003d04be391812e82871c8c224413f84ee0b4209bc44713b9049e1a081268213148c08440098e46002209ac8b901ad04ce26b80d682630a2c0b2412f85722372085c10b0cf504ae4268086815b1d1c3a185f1015904a61ed83d70005049e226916882470cd41978355070e1b6c3568d4e820f0cd46a792030881040681584cd205617dc2fc903c81ff14bc291808681f746ac32340d78022002a03dc2bd019a124c04e801100f6035c32d85e701f61d140b5855f0462523c9fa89d706ca53dc34384050af611e409781a9004103ee066849301ae179c32d80110e4603ec04780ff246e53dc31e857b042e21541b9812f0d0e0804103845d00421e54984886a81ff21e485f844708b903ee046829f057a027421282d7024e4f8a06bc409019a124c1f980c70e4607dc04640c7818e0fca03dc0cd09260b7c05e83f300f6031e060816a80f70b7c3918d7d011a01a41b2402f850601ec20480cd0926031c16f802f07e6035c9ab80ef0119035e0668493093205aa017c29f0812124c0fb82c5011a00bc391816a818f09ec03d824108ca111c1b2407b853e00440668493057a1d243a182c900f6117c063407b819a124c16480fb05be35f403d81fd056e0d941f991890f2a43a486495750ab201cc1658451006e035c16b823907c204b207dc0cd09260a7c12180c681f300441f785f1034249ec04b819921cd036606c849281ef0c0401b40d99f1a0fba065c2b503d6078c0f640b7802603b2059c1cf0cee19bc9578c98815b1bac02d4035806e00d48a682028133098417d4087868a048c01b407da00e01ae17280378132021c07c8099010e01ac64f8037195201f46be80b280fb026404380ad194e0cb401b8ca900d6327c06684e50e5a02dc145932f0f2a432407b92d3193901ae04c8087015a329c03e8d4f0f121e4485f888500d63744059406b8132021c0568ca7006e32a4372832d056e462460487ad1946209c035407d810e026419680d9006e32a439282b7015a123c22681fd095e032c38a807d2a320a4c5d840d9810e026419680b301b211343618c9c81b3021c04c80d9065902b60438099065a11340438099193a021c04c832d006e32a426b8731056e02dc05986c3015900de01b80f78132021c226832c815b110c64f40378132021c01b8c9f08860cb201bc099010e03dc55b80370f2a4f7201bc099010e327401b80b301ee2adc8749067176203ec05b866f257e4b9465380ad13ca302207dc08701320a4c0fe832d0e6221ac65340f981960cb207bc0870132047c1964099824204742144087810e047c04c40e1853e4c9c3f087e3217e035204cc13d013253c454840dd858a1f8436d8a1b0fc643a485f841d218d034e2ce85d70c3d03262ca8d7901124aea04cc0dd0aba0384069808701921eb406e889d0131038606980c90572021c07084d715a50386070950301b9038604380c90f5a0ae426b8cf88193037406480d30aba2b5206ed4f10192021c06e811f15a9037615c808701ba232408f8a7a81bb0a0c06e87e32ab1037606e80d315a5037604387ad01a60a0c4598099053e48a406ac29f01ba37ba064c0c901a6035453d82a1044a0384064c9a50191038633480c901aa034c15086dd010e0af453d88ef1522152406d833f217e42dc04080b328d21c1424680a70742171411f87db101e0fd2064c0c901aa439406982a115a61e3c5e540d581aa0a8447b40d988ae02da06ac0d50166021c06982bd291e110c04040d581a60a4c0648ad3050a0a840fe93c681930a0c04394cd01a61cc405b80d9159e035406440d9810e1cd40708731016e120c06982a1057a0a5441584ab2246194413380f715922b2c1a480d5018203640598a910972020207bc2a12189038604380e1016e22e4a6680d3159e2534064c9070166307c06994cd159e1574a0c8bc7217e534c3f080c881c3115c04340d5929a02da069c11f010f10a4237801103be021c046829f13a2034c09f80b3264e0b8409840d38022077c4e8813f010e0a7c046801103be4c9c09880d30482075411b40d3810e00440ef829f011a4c9c09882930b09021e04380b701a602cc121829b0022077c1428ffd0f6e1f841ce90bf087e37441b040d380220af404380b703be) (ReplayFast.packedGroup 6 0x11ec0958459075a00741458007038a0a4c24f8471001209a407e82110af618f4376887910fe220485f8817100e11040dc806b125500264a487c70526002408584c3293903ce02b8050803b17c402d80f3003a141c19a401d803a0142079c5f100b602d615e8050808f17c4023805b12fe0142025c3810f6e07e2023c2190a0e002c145844700960ba4321913b00a20ed415286eb0882046400080a725a2029444183e10ec637dc023404b80a2108c14f81990c86156449e92f910f2105407980f5217e046408b804b016a133a0ccc00b00a2111c1d88199059200040fc94a32311066614586db088e43048c48119022e07e405388bf03323a742a487d7079208741f0922b00e6011a10cc50700a2111c1c3837b071a081e12180c4840b0e1c17483b506aa19dc26d42039e22411c0af904a84033c04781814f1e0d064e0c9903482031874080808c837f06fc80d415582aa41b20ebc02925124a120a8cf4520ea054484241bf9e0a054481041b582b20d8c915419ba0da3ce40ba908a82f3066c0bc816502c63c5a0cdd0491e2a05d482841799e22052482541619f9205947e34137826e05340ab8f28826f3cc40b290648137026c1dd412d817a1252083c56d05d640ea049c25901820a5a034c1511e3501861c3806b065d0146436809300a244e4001801100d204b4083829f05060b143f190e90fc242fc8c4811703f20fbc14b83f900c104b614f8283058a1f8485f9189041e54441f94107a272000c99b887d02c205e2034c86d012644e40018011017a0004034812d020e21b404991390006004405e800100d2177c14190110736431a083d1390006004409b886d012602f40008069006604b48054051824a024c436801100a2000405e80690bbe0f84083812d853e06da083c2c7201640443f090bf073637ba034c08d0e9207540eb901680a300440498107025a02340288069087504b62cd842d1246141426288ae820f024c00880cd10da03fc083849313a20fca083c093053e004439f83ef113a152404690bf07c20464053955d008e01cc6a7922b0f22091c44282970ab20584102838081ff07e44e883d08153155c6e04093824a017e008833510da0ba415b805f000202f41688275012602343a4858f26da5004820409380be000416881fd26a235f41aa8011066a21b417482b70066177c15f807f11061d8c2438d4f00e6024c1c3930f025a00840da915b2aa60bcc07f8264812721fc40b85df0db6190c1fb809308261184171824b087a02a41c5407f80220cd49f192d1105a15ec1c3832f261e06d202fc86d00be07ec1548011066a0ba405d885705a21f0c04683e103f6066c154833505161b6c15b8119020e1e5403990c925a23e2c096838680bf07ec1548d7d06aa004419a828b10da0ba4197834900fe06fc14993350c7a017c91b41bf802206fc19740698506556444e87e300d2168c1b241ff853e0a0c37d41d98022000a0dfc42b020d01de26582e1036e01da0d3c01100361032028c44700a104ae09580970a3106962df84252081048e4b58125002204541978349270e1184235800105a203c42ca8d790246385c3c6863d100e27c41b54193829e40920c8c4b3069905fe80f902702f7054478741559e72054483e413381760692095c72300120f840bd410f850206b414f9559116e1f8c2bd90e9037e01cc0d9838b05b6009a012c32f004a0f22082c3e307ca002a074c3390c1a07b200ec737003903760ad93bb020a147c28e85a681af2c3c095409b89a607fc3378c928093077433f83b4808f034407380028057035c8924027808e3f74013809b066e0cf47798fd91fae143402484e30056037422a8459190a1dac11e87f1109606840d383570be20554271850d047a212c36c81a68137463404d40dd9de6011c4868fdc8137009c023844508b211447798fdb1fba3f540cb818b045e1ad435b8fe71fca3f8c91287ed2492026a013c0471fba009c7ed81491de5009e25680471fba009c7ec815f1de5009e6f380dd1fae009c1b78377054610cc5878047032605f47e88fdd1f5a3f5440d821f1fc609e48fb8333047503760238fdd02ea3bca013c0271de5027e1bd806b0791009e7d680471fba057c0ba8149008a3f647eb8fdb1d7e3e9c7f1802701d2138406e8811013e0de417b82f50886111c21b8f4b1fbe003425e8fe5246a0cc428586b10c4e3f847bc83d50ae2126a06ec0471fba1134229843f161e05f40c9822f0d6204ca023cef3008e3f6c06e8fd9068605447eb817f021e064410986d301ae002ca9483e1279d064620f821282ff03747ec80471fb60d0c0a88fd722d23afc20d84172ac1043e023810e82ab015c05f4047a31a011c7f386d501ae002c08e8748808f03747ec8047072e3f82023c0dd1fb2055c2b083411fae0e647bc802b009242a43028fd11fbe13a41ae81a10fea1dc4023817f1fa9050600682fa82672f347f2410f895a3f6a06ec1411ef2043c7ed80dd06763bcc0b28fd7241604cc1cd8fe08283148419d830c8267182c7f3410f81ba043c30b8fe6821f0cec2b6880f0321037636a8fe6817f00443a48fe6804b009405f80dd077a0a4c121829b050a0b0c3f087e30f8243a4864810f29ee3abca6d80730af6083c0a081cd04aa06640aa81d881bb009406e8025017e0a4c14f82470e323a8206ec4a304a9)))) (q (q (ReplayFast.packedGroup 6 0xde01b8059837a083c16b87fb065d00de25f80370b2a05ac1f983490baa02ec96d4037813a4c8a01ac035006d011e13d807d0126095201ac447020a00d440780e9032900d61f08105006a18348b4840501ca038caaf81ed00b200840c79541057d00d61f3810507c2004403487430be200cc02d801b013a12dc0668047080a065405489d7006a0574010842103a203940d4834708e611b41a984390b8219a42b7861b25ca21d40a885c511161f7c87483110f9a04c4207810c808f0f84082914d032d00de1f3810508b604141f385f10066016c034801b07c2033401a804703a100d61d6813f065e0184078898c8067006c1f3801107c201b41e084c1075a0f9c08283e10022006c034803300da111c233803700f2027c07580350c2a03d480e818b040103d68a692970992009c0c281b303e903ae082861701d5027e082806d088e119c171809f0c2e05fa04fc10500da111c233809f204e053c81d409f820a01b4223846707ce0f84008801b006618540c9808906b203dc2ff4079875a0f9c08283e10022006c034803300da111c233803700f2401c80b90090c2e053c806407986f2453494b90ba806f12dc16b82cb06ca01ac1a480f7271a1ff401b819d0a62062cab7820280db00cc08e806900360f9c00883e1020a1d0c03686130c1a45a431b807901ea0184a85809e81eb04141f080eba2d2407a036c03300360f9c00883e1020a0eb403693bb04b603d413d807d04aa352c1a48595264101b608e83e7002201a41f0810500d9034e0358092815b0184049c5950692228a03cc25504b601f442e827a806700cc9dd811d00d2006c1f3801107c20414260845300db1d0c01a403381c60ad41f3860d03da07bc0b4806d087e00ca036c367138d01a607183e707c2006c45f85df03da01a40ae826304e20ae415f8019080228b2034c11d0032102c00885f108a6014402d80a5005b06bc062401b81ca038c034801b005a177c0d5402d87ce006c00c810507c2039403481cb229a034c016880f01f606b42f8806d08a6014401281af00b6127c10185a3036a1e54220406d820a4af429184f901fa15aa034c0e301a60414016880f01f60f9c1f086090c2a16a42ce801b00324d0417e947d04be09ac420845300d100b601681b107ce004402b806d07de07ec00d801900a2102c1df8241018901b61f3805700da02ec082801b003201441da845305d201e41aa80f7020619dc0898091a2ee10c203cc3e7003610fc00c406d87ce015c0368051003501b61f380fb00360064141829d08a61064869402d81f60f9c0d8829707ce0f8412a83490022096c36d82ad020a0eb406680e3231202ec3ca879921d21f3488d91bd1a9e0e9c01680eb00f2052c1838ee0806b00d4407818280370f9c07d801107c20eb407281190036024c0368091214901b602b809312920a4c082880f00da07f40568123025503f60fe87c70c26148c25d80fd132218a2091c123266904ae09d803482471b4c01a40ad8e721d0a036c9490526015c082816d02de0aec95e800d05f201b430d81cd0c0602b2036c46f05261f1c0828615038201a47c3899b038d006e0728949052604641f380e300ae03ec1f081050be20eb40cf801b036206ac89a84dd1082016c407857b0c26185414c828b042218f43768881110a201c3b2806908a6111c0364069835e01a2036c06d058600d4231807d263d046607283e701f61824307860d0526252493381cd23de068c04984d90305042e229801881ff07742ea81fa80d3413c034904c81f703941a640d387ce015a044c06b06ea1654165407d84ae01ac12a404b839e0db2023c5f100b6007474e801f867e0ef200ec5f100b60b7c223828527ea523ca7b83650b2a0d6200cc00b000f011c00e86eb000e00241f0810500321c8c025956f0a0e014400f806d00fa03940698f011ea6057c80e855f03e6022423140d3820a05ea03ec723204d01b61aa83b500c203dc0818fc2803f011c00e86eb000e00241f0810500321c8c025956f003e4022025c309247256c4036401f81ee0f0c03e83588033011c0698009808e002400f801901f6097c131804b0bbe07ac0f7861d1cca158422d40198e46050c30f86230bb6006207dc0090096177c30e82b9057e00740238507003e001c04e86e5021603fc864886b0dde09c4139863d259e07ac0f7821301f6051c73240ff853e177c28387950fc6046416380a7035e22fc0f68271031e0832025c047003a141c00f8007013a1bac0258123025643a43c887e3110a03fc7fe8559071904ae00e8047003e00246a7807301ce116c2b08f8924ae0402091c38706aa0ba41da83a503f5012e24f81af00950026004801f8a0e0142004c11d02561c8c0a1812f0222007c22c95450011007e391801f0bb60e3a004c007003a02740238009053e07140dc806b02e6406a004c04702460022095c133008e00742bd812a8267011c0d7845b008e00742bd85611f1244bc043838301ce029c08593e30f2637ba097c7230abe18844cc894f13ed04460978575022104ae085829f02b1042e1c3835505d21b0c1da40f5845e190c12b400781e6015c02380070002127c00e804b035e374c22d404b85160814869804a81a7041422d40078e46426c149800708e2034c4fb8964800f03940034009876a0e1c1aa813303f5001e02380f300ae) (q (ReplayFast.packedGroup 6 0x15c00580210056006c02680030032008c0068ff303fa07dc366825f22b5003601e9277010e498c006891e804700bc0138023030e06147838057004200ac00486cd0da65692017c00b0042006c0274023804e405c77f800b0042006c011900d0312013a011c05700420134021402182160022005c04d00060474005804d0006002400c8021004600ac01786230da21b2cad2402f856a00644c880328017002422c8009009a000c00c8021004600ac008802f0b8a00e4233800b0996016c07b805f02e606f406d82d680bf013400180192041016e142834b06b2285c1b2400b809a000c00c8355001603dc810402f809a000c00480210032008c0178100808707640b84039888e0022017c1d902e2187a010c01b0012013400180190042044408e802a804300240108169005e0ad44c88264805f0024265804d000604740049357002215ec9f1887929f60742010c00900421a442ee81c88043002415a802f0042155430282148043002415a802f0042032a017c68929a900862e2804d000604740049357002215ec00d84c308f2027427f817d0162096200dc009009a006c0014009804201340018009023a0ba2004c02f009a000c00c80390012008408e8451076a10fc1aa81030cee03dc0488dd0807300bc02b802a805f0134021802f00420b4407981dd009a0ba40018019007207f49a894fb10f201fa01cc02101e60212017c021005b0134001811d00be077403a8084804301340018019057a018402d8021005a014402480a7294637ba016c06100b60084a02804d00060af40d7801900c2016c015800908160312010c02102ee013400182bd00d6014400c800908160184016805a804301a403082bd009a000c010802b017a0962010c04d000601a42ef8019001200840ec84c1007201b4228802e80db107c10b4039809a000c01c81472abe0b7406f88be8073013400180190012177c15c82bf0146039ca078956805f43e48fd8100804301a40268003003201ac004802f087e00e415e8051004100be03582bd009a000c00c8051053e018402d80690bbe07640bb81af02b215ec30f810f005d008623a804d00060064004845105e2119c010865303be184442a84a88043013400180190012023c10b91ab259e503c0104039857a01442ef82b9009a000c00c896b06fe188423a851f0d5218c410991ab007101ae03482bd009a07640158743011501a6030806902d61cfc0c04069809a000c00c806100b6002405a840b00d207e410383be80d301844e8805b857a01342f881d90376014402d406180c20af402686ff00560a84001801900d206dc060804903f252a41054069857a1bfc0088285009a07643a182a10006006486885c50afe187a030c445057a1bfc003802a809300440268003009243a43f1829f22b20042024c9f31a9d00ae026800300920064008802b050a55643f087e3217e43a40678dee809f09ec14b88ef04b1006e223801a809300440158427011a0a1402681d9096e2274aac87e10fc642fc50d80d4800b01340ec800480570ed401583550206109c08b802b06aa01240ee84272401006e00c855f2956006c9aa402b888e00aa019c5550a960e1423c83fd00dd00ae008828b03ba0ed417492c311164324969843f070d006e229845901ad004602681d9000604540dd8011053e006c24988ef22ae0fbc046802b0e86020a015c04d03b2000c05e825b03fa4d4401982b509aa08248998459069e03dc8108173079e17fc4c88555094d006e02681d9000604540dd8011053e5334046807701820fba008c2832166016a005c173065d001e008800b0056111c21f8007023a001c00d83f08023002c258802a8017002c08f84470056002c00c801100973b3402540118056002c00c808d00220474223804f05d6051406e83d105d227440fc404f8056002c00c8447231612849dd81068017110c005402b887e013c01595a5042610dc02cc84d0069013e221843f088e013c003c125002212140038742809f110c02b404b806e013c2b240478242015a01bcecd220100ae221802b088e002c0088d7d023a1d0a015c4432316111c0058011023a00ac046812d020d00ae21f84470886002c00881fd003200ac11d8031101e02bc01ac13702a900ae015883709f6188a00fc29f0a05007676685bc803704840058019803e04741f3801107c2006c00e8019065e2744107401d85b2112c19a40199d3a0f9c08e801b003e0f841d6801905be014400e4019803603342f8811d027e007c1f383f3053a027400c90d30486011a00fc11d00320f9c00883e100360eb42f880690066016c00f80a5006a00dc74e894d008f114c164401f85ae0cbc00f81bc806f03240b5403580b6032416f4019823a006200ec16b05ae23041f9401987ce006400883e10036007401984bf00da018401a89b5018d00d604e81dd05a203fc50b401d87ce0f8400d8105075a17c402d801d00960b4200ec3ad020a006c1f083e70be2016c00e803705bd00761f3801908420eb408283e1003600d42f8805b008e0274120801d05821f8c864882d067e06f200ec3e707c2006c2f8805b003205ac1658583003a0b22025c0ad065d00de1c680d3077900d601a83e70036004400c806d013a0f8408283ad006e0164044806b0de243dc025406d83760b6447783ee80c306f410788ef05ad) (ReplayFast.packedGroup 6 0x402940078002008c00380cd000a0344022800f013100060008023000e00840088055003e011c04080d1161e0bfc0068ae707ee1fcc0ed8ab08023008418540078042007c0028007002a56442d78011008600bc91c95b106e1004600f8007002a56442d78023000a004400980590425004e00691f72a52021c6ec91e0800f00840118001003e00140088073000e004c426803b0425004e0068087006605e4587830f234614ac30c800b047615ec11194031929001e0108023000a55dc0034011804a04d405040018042008c00e801f0006011c00280110002005c97180290025005e0168086800300040244013803a01040108b0f01021abc11d800b002e19bc29288eb002500b68b4803c8023001400f801d0042004401695b125c60ea2016c01d000a008402380530101006600e8021008656c4971800a8023006409a80110d5e0084011952922420074184863d003e011c0028081006a213401d90d5007e02bc4228031005a015e843908f02ae3d1a016c6af016602da00cc01f003a0064010802d04fe014e07b902680a305940b18f3e801300248448f3d02ae41fa027c005007900ce019816102ea05247e24049ab6200d201ec04f007a01240ab8f3e809f422c83e815f1e7101362f280090af201260a9803c808b06fc022814d02ca3c0a022cf0102ae4062021c0210046009e013830b097a0502020c023079900260048f2f029241ea01ed08102923cc201cc51d0035005e3538017001500ce7778eed02c63bc2000c127000100be9188000805b12d4000402b81860002014c81f0001009e9f48000804b4c1c0004023889a0002010c4430001007e08f8000803b115400040198e520002008c3dd0001003622b80008017002c0068f3702c63cf2006c17502ca4222005d06f1e4e0524835400982a6057c79b4007911200d2002c4af0001000e2568001809a000c08e80050012023402681d90002001c1e882e9113a0b22003c009009a000c2428007011a07640d2903b0a7205140ea84510252405c24b8dc10d6e02ac333904480030014005804d000600ac0048485000e000400682e91b36001c004808d26da1272006c04d000600ac00081d908760a0c004808d009a04f41f681f9077e03847fe400b800a0024046804d00a20044005800d03ba0fac077400d809a000c0d680510022002404681c30b96009404b84a3034d002e0288009000a013400184850016001c004808d009a076400e4005800e0024046804d03b2003402b801900a20014005801da7761252005c0070012023402681d903aa405c81d818b1e1d0016004800b00090036223804d0006047400f800d000e366c016801c803f003402b801f000e366c02b8023009a001c6cd828b0012023444e81e92ab100360268003023a0034004808d003e1b6c005845300420e1c1da835505a20fdc1528103104e21e485f87db03ce046a006c00700ae12747f987b126e64c4c22c80070bfe0024046818d1f0a0e8c81b400b809a000c26580010055001e0048007001a148c005801b9d9a1592005c04d00060474006800b02ee0024003804d000612140848523017e3c3c01493d10ed61fc488a801b1052407a00dc009009a076427881a100ca0d5c0d681a480170024003804d0006121400681090a4648fc82080bf1e1e002c0c29016800f006c0268003023a014400380090009001e00d804d0006047400c800d0a4600240ad8459000e2c3c2b484f702fd006e0268003023a0034019818f009a009c015803d057200e40bb801b001202340ec80411e1e3ef4022802900ba075c017876b208a4454021904112da02ac38986c512bd010e2c3858f23250106004804d0086000a01ec039001a00cc0c781770a4614c4004804d000644b489f804100a6009c01e80438daa121201ec009011a013478790271f7a3e3c014805d005e1dac88a8139073208a201cc00d1d9a148c0048447088a1592019c01b001a002495e8033088e11142b64033803e0084011c02305a10086004808d004222740f94021853e002404687af03c1006e02680030056000400692bd009a000c004808d01f2002402680030b46064424587950fc6078c23b4019801201340ec80510e890036006805700120234026800303b201443a290a5025a01440088009011a01340ec81d504b2534400d400d8042002402b800d011a00640e981fb113a0fca00ec02f00390086004804d0006015c0108485001a4cdc852849c8043015c006849f088e0084017828b005a168c3ca87e3058a1102017c04d03b202541cf402d809a111c004808d004600b2010c04d088e127c004808d003a008c010802d87e607c416840218b4652c200ec04d03b2000c0ff8114801b015c015804d00060084000800d003e008c0f082c905a2090c16f400d809a000c000800900ae121415c808d03b21244006801d0ab613e46aa81d48043015c223801f0042008e004808d104e21e485f84350012018a010c057005601340018001088e0ae416881e103e63b342a9807b229e079200fc02b009a07640018115073e0d3c0818001003e124a00dc009011a0134156829700e2096200cc009011a01340ec80d8801b0ae405c400b809a076412d8009011a000c2c6858f04aa08ac13d400980ae008401581fd00220024149804d00060064016886b00ce0122004c02f0012))) (q (ReplayFast.packedGroup 2 0x2c3c11d800d004e00cc0bc801500261ad40289070802b088c013817880272ac40b38c8e8023003c0238021003e02040018005003a0132007c003003e001400e8001001a008c010804b000e004405b809b02ce00d4ab49577001e19b2008c037007200aa003c5210035000600e8003003e001c002802101da) (q (ReplayFast.packedGroup 1 0xc002801d000200340118021001e002400380568013000c00580270011003e010801d0046004401380010042008c00e8005003e000c00780110336) (ReplayFast.packedGroup 0 0xc0028669003200740018001001a001401b804e800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37013 : (runProg 6 (evenMask 217) (s37013,get4 s37013 0) p37013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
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
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h26 h39 h46 h64 h76 h79 h80 h88 h90 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37013 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,Z7589,(R u1 Z3 1)⟩,⟨(R u93 (R u90 Z1287 90) 93),Z4616,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u109 Z2116 109),Z5528,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6432,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z263,Z3877,(R Z7786 u64 64),Z263⟩,⟨(R u29 Z1502 29),Z4807,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z5694,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3021,Z6578,Z3021,Z3021⟩⟩,⟨⟨(R u15 Z530 15),Z4298,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u39 Z1770 39),Z4900,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2556 113),Z5788,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R (R Z6819 u24 24) u68 68) u88 88),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z998,Z4496,Z998,Z998⟩,⟨Z1967,Z5411,Z1967,Z1967⟩,⟨Z2738,(R (R Z6054 u24 24) u88 88),Z2738,Z2738⟩,⟨Z3413,(R (R Z7109 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R (R Z7652 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z1369,Z4683,Z1369,Z1369⟩,⟨(R Z2187 u74 74),Z5548,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z2891 u88 88),(R (R Z6464 u24 24) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z297 u78 78),Z3989,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1557 29),Z4825,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5712,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3045,Z6622,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4336,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1830,Z5335,Z1830,Z1830⟩,⟨(R u113 Z2604 113),Z5845,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3294,(R Z6842 u68 68),Z3294,Z3294⟩⟩,⟨⟨(R u93 Z1076 93),Z4520,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1993 39),Z5445,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2769,Z6114,Z2769,Z2769⟩,⟨Z3489,Z7148,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3773,(R (R (R Z7681 u24 24) u64 64) u88 88),Z88⟩,⟨Z1418,Z4706,Z1418,Z1418⟩,⟨(R u108 Z2273 108),Z5577,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2949,(R Z6499 u92 92),Z2949,Z2949⟩⟩,⟨⟨(R Z347 u79 79),Z4025,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R (R Z1628 u24 24) u64 64),Z4855,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2508 113),Z5736,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3078 u44 44) u64 64),Z6696,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u90 Z920 90),Z4368,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u108 Z1858 108),Z5367,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2650,Z5867,Z2650,Z2650⟩,⟨Z3311,(R (R Z6877 u64 64) u68 68),Z3311,Z3311⟩⟩,⟨⟨Z1128,Z4544,Z1128,Z1128⟩,⟨(R u39 Z2040 39),Z5463,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2785,(R Z6238 u75 75),Z2785,Z2785⟩,⟨Z3536,(R (R Z7344 u75 75) u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z164,Z3842,Z7736,Z164⟩,⟨(R u93 Z1485 93),Z4787,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),Z5660,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u90 Z2990 90),Z6538,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z383,Z4047,Z383,Z383⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4875,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z5752,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R (R Z6736 u24 24) u68 68) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z970,Z4413,Z970,Z970⟩,⟨Z1940,Z5387,Z1940,Z1940⟩,⟨Z2673,(R (R Z5988 u68 68) u92 92),Z2673,Z2673⟩,⟨Z3335,(R Z6984 u92 92),Z3335,Z3335⟩⟩,⟨⟨(R Z1173 u24 24),Z4575,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2072,Z5497,Z2072,Z2072⟩,⟨Z2828,(R Z6288 u75 75),Z2828,Z2828⟩,⟨Z3614,(R (R Z7508 u24 24) u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,(R (R (R Z7634 u24 24) u88 88) u92 92),(R u1 Z16 1)⟩,⟨(R u90 Z1342 90),Z4652,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2133,Z5532,Z2133,Z2133⟩,⟨Z2869,Z6442,Z2869,Z2869⟩⟩,⟨⟨(R u14 Z267 14),Z3881,Z7806,(R u14 Z267 14)⟩,⟨(R u29 Z1509 29),Z4811,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),Z5699,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3029,Z6594,Z3029,Z3029⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4312,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1812 u103 103),Z5315,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2576 49),Z5803,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3242,(R (R (R Z6825 u24 24) u68 68) u88 88),Z3242,Z3242⟩⟩,⟨⟨Z1005,Z4502,Z1005,Z1005⟩,⟨Z1972,Z5416,Z1972,Z1972⟩,⟨Z2746,Z6064,Z2746,Z2746⟩,⟨Z3451,(R (R Z7114 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R (R Z7661 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z1382,Z4692,Z1382,Z1382⟩,⟨Z2209,Z5554,Z2209,Z2209⟩,⟨(R u49 Z2901 49),(R (R Z6474 u24 24) u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3995,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z4842,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5716,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3049,Z6656,Z3049,Z3049⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4349,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1839 u44 44),Z5339,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2614 113),Z5854,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3298,(R (R Z6847 u64 64) u68 68),Z3298,Z3298⟩⟩,⟨⟨(R u93 Z1088 93),Z4528,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R u39 Z2001 39) u47 47),Z5450,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2773,(R (R Z6124 u24 24) u88 88),Z2773,Z2773⟩,⟨Z3498,(R (R (R (R Z7227 u24 24) u74 74) u88 88) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3795,(R Z7689 u92 92),(R u1 Z92 1)⟩,⟨(R (R Z1434 u12 12) u26 26),Z4710,(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨(R u108 Z2279 108),Z5581,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2973,(R Z6512 u92 92),Z2973,Z2973⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4031,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z4859,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2512 113),Z5740,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3083,(R Z6706 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u90 Z924 90),Z4383,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5373,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2654,Z5872,Z2654,Z2654⟩,⟨Z3316,(R (R Z6889 u24 24) u88 88),Z3316,Z3316⟩⟩,⟨⟨(R Z1143 u88 88),Z4548,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2044,Z5470,Z2044,Z2044⟩,⟨(R u39 Z2793 39),(R (R (R Z6248 u24 24) u75 75) u88 88),(R u39 Z2793 39),(R u39 Z2793 39)⟩,⟨Z3555,(R Z7371 u75 75),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3854,Z7745,(R u1 Z195 1)⟩,⟨(R u93 Z1489 93),Z4793,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),Z5668,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2999,Z6552,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z408 1),Z4257,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1730,Z4887,Z1730,Z1730⟩,⟨(R u49 Z2528 49),Z5760,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R (R Z6767 u24 24) u68 68) u75 75) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z980,Z4470,Z980,Z980⟩,⟨(R Z1948 u46 46),Z5398,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2677,(R Z6006 u68 68),Z2677,Z2677⟩,⟨Z3351,(R Z7000 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z1195 u88 88),Z4583,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2077 u103 103),Z5501,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2836 u103 103),(R (R Z6356 u24 24) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3618,(R Z7517 u92 92),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3697,(R (R (R Z7639 u24 24) u88 88) u92 92),(R u65 Z22 65)⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u92 92),Z4663,(R (R u90 (R Z1356 u74 74) 90) u92 92),(R (R u90 (R Z1356 u74 74) 90) u92 92)⟩,⟨Z2156,Z5537,Z2156,Z2156⟩,⟨Z2877,(R (R (R Z6450 u24 24) u88 88) u92 92),Z2877,Z2877⟩⟩,⟨⟨Z283,Z3885,(R Z7839 u64 64),Z283⟩,⟨(R u93 Z1530 93),Z4816,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2420 109),Z5703,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3034,(R Z6600 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u15 Z741 15),Z4321,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1817 u103 103),Z5320,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2586 49),Z5809,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3258,(R (R Z6829 u68 68) u92 92),Z3258,Z3258⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z4506,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1976,Z5424,Z1976,Z1976⟩,⟨Z2750,Z6078,Z2750,Z2750⟩,⟨Z3458,(R Z7118 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R (R Z7665 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z1401,Z4696,Z1401,Z1401⟩,⟨(R (R Z2214 u44 44) u47 47),Z5569,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u113 Z2921 113),(R (R Z6482 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4008,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1581 93),Z4846,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2481 80),Z5721,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3054,Z6668,Z3054,Z3054⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4356,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1845,Z5356,Z1845,Z1845⟩,⟨Z2628,Z5858,Z2628,Z2628⟩,⟨Z3302,(R (R Z6855 u64 64) u68 68),Z3302,Z3302⟩⟩,⟨⟨Z1105,Z4533,Z1105,Z1105⟩,⟨(R u39 Z2032 39),Z5454,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2777,(R (R Z6192 u74 74) u92 92),Z2777,Z2777⟩,⟨Z3506,(R Z7324 u75 75),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3811,(R Z7706 u92 92),(R u1 Z104 1)⟩,⟨(R u29 Z1470 29),Z4722,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5585,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u90 Z2979 90),(R Z6524 u92 92),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z357,Z4036,Z357,Z357⟩,⟨Z1659,Z4865,Z1659,Z1659⟩,⟨(R u113 Z2516 113),Z5744,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u108 Z3090 108),(R Z6712 u64 64),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z932,Z4397,Z932,Z932⟩,⟨(R u109 Z1906 109),Z5378,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2662,(R (R Z5964 u68 68) u74 74),Z2662,Z2662⟩,⟨Z3320,(R (R (R Z6971 u24 24) u88 88) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R Z1147 u88 88),Z4556,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2048,Z5476,Z2048,Z2048⟩,⟨(R u39 Z2801 39),(R Z6262 u75 75),(R u39 Z2801 39),(R u39 Z2801 39)⟩,⟨Z3575,(R (R Z7489 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z244,Z3861,(R Z7758 u64 64),Z244⟩,⟨(R u93 Z1493 93),Z4797,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),Z5674,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3006,Z6560,Z3006,Z3006⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4274,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1755,Z4892,Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z5780,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6773 u68 68) u75 75),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z985,Z4476,Z985,Z985⟩,⟨Z1954,Z5403,Z1954,Z1954⟩,⟨(R u49 Z2682 49),(R Z6024 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3359,Z7025,Z3359,Z3359⟩⟩,⟨⟨(R Z1199 u88 88),Z4596,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2081 u103 103),Z5506,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2840,(R (R Z6404 u24 24) u88 88),Z2840,Z2840⟩,⟨Z3633,(R (R Z7570 u24 24) u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R (R Z7643 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z1360,Z4676,Z1360,Z1360⟩,⟨(R u108 Z2165 108),Z5541,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2887,(R (R Z6456 u24 24) u88 88),Z2887,Z2887⟩⟩,⟨⟨Z292,Z3946,(R Z7852 u64 64),Z292⟩,⟨Z1553,Z4821,Z1553,Z1553⟩,⟨(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),Z5707,(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47)⟩,⟨Z3041,Z6614,Z3041,Z3041⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4328,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨Z1822,Z5326,Z1822,Z1822⟩,⟨(R u49 Z2590 49),Z5814,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3263,(R (R Z6834 u68 68) u92 92),Z3263,Z3263⟩⟩,⟨⟨Z1042,Z4512,Z1042,Z1042⟩,⟨(R u39 Z1984 39),Z5429,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2762,Z6092,Z2762,Z2762⟩,⟨Z3464,Z7129,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R (R Z7676 u24 24) u88 88),(R u65 Z67 65)⟩,⟨(R (R Z1409 u75 75) u92 92),Z4702,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R Z2241 u75 75),Z5573,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u113 Z2934 113),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4015,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u93 Z1594 93),Z4850,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2502 49),Z5732,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z6688 u64 64),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R Z904 u26 26),Z4360,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1850,Z5360,Z1850,Z1850⟩,⟨Z2646,Z5863,Z2646,Z2646⟩,⟨Z3306,(R (R Z6862 u64 64) u68 68),Z3306,Z3306⟩⟩,⟨⟨(R Z1118 u24 24),Z4540,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u39 Z2036 39),Z5459,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2781,(R Z6216 u74 74),Z2781,Z2781⟩,⟨Z3527,(R (R (R Z7337 u24 24) u75 75) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3827,(R (R Z7731 u64 64) u92 92),(R (R Z139 u68 68) u75 75)⟩,⟨(R u29 Z1476 29),Z4728,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5656,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u90 Z2985 90),(R (R Z6531 u64 64) u92 92),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4042,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4870,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2520 113),Z5748,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3105,(R Z6722 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z960,Z4405,Z960,Z960⟩,⟨Z1930,Z5383,Z1930,Z1930⟩,⟨Z2669,(R (R (R Z5982 u24 24) u68 68) u88 88),Z2669,Z2669⟩,⟨Z3327,(R (R Z6977 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R Z1169 u24 24),Z4569,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2068,Z5493,Z2068,Z2068⟩,⟨Z2817,(R Z6278 u75 75),Z2817,Z2817⟩,⟨Z3591,(R (R Z7503 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u14 Z256 14),Z3873,Z7773,(R u14 Z256 14)⟩,⟨(R u93 Z1497 93),Z4802,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),Z5688,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3011,(R Z6567 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u15 Z524 15),Z4288,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1761,Z4896,Z1761,Z1761⟩,⟨(R u113 Z2552 113),Z5784,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3207,(R (R (R Z6806 u24 24) u68 68) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z991,Z4491,Z991,Z991⟩,⟨Z1962,Z5407,Z1962,Z1962⟩,⟨Z2731,Z6030,Z2731,Z2731⟩,⟨Z3392,(R (R Z7083 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u29 Z1267 29),Z4603,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2089 45),Z5523,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2852,Z6416,Z2852,Z2852⟩,⟨Z3644,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3671,(R Z7611 u64 64),(R u1 Z7 1)⟩,⟨(R u93 Z1292 93),Z4618,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z5529,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6434,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z264 14),Z3878,Z7792,(R u14 Z264 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4808,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2358 109),Z5696,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3023,Z6580,Z3023,Z3023⟩⟩,⟨⟨(R u15 Z531 15),Z4300,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u39 Z1772 39),Z4901,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2557 113),Z5797,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R (R Z6820 u24 24) u68 68) u88 88),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z999,Z4497,Z999,Z999⟩,⟨Z1969,Z5412,Z1969,Z1969⟩,⟨Z2742,(R (R Z6056 u24 24) u88 88),Z2742,Z2742⟩,⟨Z3417,(R (R Z7110 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3735,(R (R Z7654 u24 24) u88 88),Z35⟩,⟨Z1370,Z4688,Z1370,Z1370⟩,⟨Z2189,Z5549,Z2189,Z2189⟩,⟨(R Z2892 u88 88),(R (R Z6470 u24 24) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z298 u78 78),Z3991,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1564 29),Z4838,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2470 80),Z5713,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3046,(R Z6626 u64 64),Z3046,Z3046⟩⟩,⟨⟨(R u80 Z823 80),Z4342,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1831,Z5336,Z1831,Z1831⟩,⟨(R u113 Z2605 113),Z5846,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3295,(R Z6843 u68 68),Z3295,Z3295⟩⟩,⟨⟨(R u93 Z1077 93),Z4525,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1996 39),Z5447,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2770,Z6118,Z2770,Z2770⟩,⟨Z3491,(R Z7151 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u1 Z89 1)⟩,⟨Z1420,Z4707,Z1420,Z1420⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5578,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2958,(R Z6500 u92 92),Z2958,Z2958⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4027,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R (R Z1629 u16 16) u64 64),Z4856,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z5737,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3079,(R Z6698 u64 64),Z3079,Z3079⟩⟩,⟨⟨Z921,Z4373,Z921,Z921⟩,⟨(R u108 Z1861 108),Z5368,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2651,Z5868,Z2651,Z2651⟩,⟨Z3313,(R (R Z6880 u64 64) u68 68),Z3313,Z3313⟩⟩,⟨⟨Z1139,Z4545,Z1139,Z1139⟩,⟨Z2041,Z5464,Z2041,Z2041⟩,⟨Z2786,(R Z6242 u75 75),Z2786,Z2786⟩,⟨Z3538,(R Z7353 u75 75),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3843,Z7737,(R Z165 u12 12)⟩,⟨(R u93 Z1486 93),Z4789,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z5661,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u90 Z2991 90),Z6540,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u80 Z388 80),Z4048,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1712,Z4884,Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z5756,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6737 u68 68) u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z971,Z4416,Z971,Z971⟩,⟨Z1943,Z5388,Z1943,Z1943⟩,⟨Z2674,(R Z5992 u68 68),Z2674,Z2674⟩,⟨Z3337,(R Z6986 u92 92),Z3337,Z3337⟩⟩,⟨⟨Z1186,Z4576,Z1186,Z1186⟩,⟨Z2073,Z5498,Z2073,Z2073⟩,⟨Z2831,(R (R Z6290 u64 64) u75 75),Z2831,Z2831⟩,⟨Z3615,(R (R Z7509 u24 24) u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3679,(R (R (R Z7635 u24 24) u88 88) u92 92),(R u1 Z18 1)⟩,⟨(R u90 Z1351 90),Z4655,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2136,Z5533,Z2136,Z2136⟩,⟨Z2871,Z6444,Z2871,Z2871⟩⟩,⟨⟨Z270,Z3882,(R Z7807 u64 64),Z270⟩,⟨(R u29 (R u14 Z1510 14) 29),Z4812,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2381 u78 78),Z5700,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3030,Z6596,Z3030,Z3030⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4313,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1813 u103 103),Z5316,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2577 49),Z5806,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3245,(R (R (R Z6826 u24 24) u68 68) u88 88),Z3245,Z3245⟩⟩,⟨⟨Z1009,Z4503,Z1009,Z1009⟩,⟨Z1973,Z5417,Z1973,Z1973⟩,⟨Z2747,Z6066,Z2747,Z2747⟩,⟨Z3452,(R (R Z7115 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R (R Z7662 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z1383,Z4693,Z1383,Z1383⟩,⟨(R (R Z2210 u44 44) u47 47),Z5555,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u49 Z2902 49),(R (R Z6476 u24 24) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3996,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u29 Z1568 29),Z4843,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u108 Z2478 108),Z5718,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3050,Z6660,Z3050,Z3050⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4350,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1840 u44 44),Z5352,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2615 113),Z5855,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3299,(R Z6848 u68 68),Z3299,Z3299⟩⟩,⟨⟨Z1091,Z4529,Z1091,Z1091⟩,⟨(R (R u39 Z2002 39) u47 47),Z5451,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2774,(R Z6166 u64 64),Z2774,Z2774⟩,⟨Z3500,(R (R Z7271 u64 64) u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,(R Z7691 u92 92),(R u1 Z99 1)⟩,⟨(R (R Z1437 u12 12) u26 26),Z4712,(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨(R u108 Z2280 108),Z5582,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2975,(R Z6516 u92 92),Z2975,Z2975⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4032,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u80 Z1642 80),Z4861,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2513 113),Z5741,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u108 Z3084 108),(R Z6708 u64 64),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨(R u90 Z926 90),Z4386,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5375,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2659,Z5879,Z2659,Z2659⟩,⟨Z3317,(R (R Z6947 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z1144 u88 88),Z4549,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2045,Z5471,Z2045,Z2045⟩,⟨(R u39 Z2795 39),(R (R Z6252 u75 75) u92 92),(R u39 Z2795 39),(R u39 Z2795 39)⟩,⟨Z3559,(R Z7374 u75 75),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3857,Z7746,(R u65 Z221 65)⟩,⟨(R u93 Z1490 93),Z4794,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),Z5669,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3000,Z6554,Z3000,Z3000⟩⟩,⟨⟨(R u1 Z415 1),Z4258,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1735,Z4888,Z1735,Z1735⟩,⟨(R u49 Z2529 49),Z5769,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3158,(R (R (R Z6768 u68 68) u75 75) u92 92),Z3158,Z3158⟩⟩,⟨⟨Z981,Z4471,Z981,Z981⟩,⟨(R Z1949 u46 46),Z5399,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2678,(R Z6008 u68 68),Z2678,Z2678⟩,⟨Z3352,Z7013,Z3352,Z3352⟩⟩,⟨⟨(R Z1196 u88 88),Z4584,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2078 u103 103),Z5502,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2837 u103 103),Z6384,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3619,(R Z7530 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R (R (R Z7640 u24 24) u88 88) u92 92),(R u65 Z23 65)⟩,⟨(R (R u90 (R Z1357 u74 74) 90) u92 92),Z4668,(R (R u90 (R Z1357 u74 74) 90) u92 92),(R (R u90 (R Z1357 u74 74) 90) u92 92)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5538,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2878,(R (R (R Z6451 u24 24) u88 88) u92 92),Z2878,Z2878⟩⟩,⟨⟨Z285,Z3886,(R Z7841 u64 64),Z285⟩,⟨(R u93 (R u90 Z1531 90) 93),Z4817,(R u93 (R u90 Z1531 90) 93),(R u93 (R u90 Z1531 90) 93)⟩,⟨(R (R Z2433 u79 79) u103 103),Z5704,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3035,Z6606,Z3035,Z3035⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4322,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1818,Z5322,Z1818,Z1818⟩,⟨(R u49 Z2587 49),Z5810,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3259,(R (R Z6830 u68 68) u92 92),Z3259,Z3259⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4508,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u39 Z1978 39),Z5425,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2752,Z6080,Z2752,Z2752⟩,⟨Z3460,(R Z7119 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R (R (R Z7666 u24 24) u64 64) u88 88),(R u1 Z43 1)⟩,⟨Z1404,Z4697,Z1404,Z1404⟩,⟨(R u108 Z2217 108),Z5570,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u113 Z2927 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4009,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u93 Z1583 93),Z4847,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),Z5722,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3056,(R Z6670 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4357,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u108 Z1846 108),Z5357,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2633,Z5859,Z2633,Z2633⟩,⟨Z3303,(R Z6857 u68 68),Z3303,Z3303⟩⟩,⟨⟨Z1114,Z4535,Z1114,Z1114⟩,⟨(R u39 Z2033 39),Z5455,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2778,(R Z6194 u74 74),Z2778,Z2778⟩,⟨Z3510,(R (R (R (R Z7332 u24 24) u75 75) u88 88) u92 92),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R (R Z7711 u64 64) u92 92),(R u65 Z126 65)⟩,⟨(R u29 Z1472 29),Z4724,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5586,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u90 Z2982 90),(R Z6526 u92 92),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z360,Z4039,Z360,Z360⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4866,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z5745,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u108 Z3092 108),(R (R (R Z6719 u24 24) u68 68) u88 88),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z936,Z4401,Z936,Z936⟩,⟨(R u109 Z1917 109),Z5379,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2663,(R (R Z5968 u68 68) u75 75),Z2663,Z2663⟩,⟨Z3323,(R (R Z6972 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z1148,Z4563,Z1148,Z1148⟩,⟨Z2049,Z5479,Z2049,Z2049⟩,⟨(R u39 Z2804 39),(R Z6270 u75 75),(R u39 Z2804 39),(R u39 Z2804 39)⟩,⟨Z3581,Z7496,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z247,Z3864,(R Z7762 u64 64),Z247⟩,⟨(R u93 Z1494 93),Z4798,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),Z5675,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3007,Z6562,Z3007,Z3007⟩⟩,⟨⟨(R u14 Z466 14),Z4277,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1756,Z4893,Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z5781,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3195,(R (R (R Z6794 u24 24) u68 68) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z986,Z4487,Z986,Z986⟩,⟨Z1956,Z5404,Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R (R Z6026 u64 64) u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3372,(R Z7030 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z1200,Z4600,Z1200,Z1200⟩,⟨Z2082,Z5507,Z2082,Z2082⟩,⟨Z2841,(R Z6408 u92 92),Z2841,Z2841⟩,⟨Z3639,(R (R Z7572 u24 24) u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,(R (R Z7644 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z1362,Z4678,Z1362,Z1362⟩,⟨(R u108 Z2173 108),Z5542,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z2888 u88 88),(R (R Z6458 u24 24) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z294 u78 78),Z3954,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 Z1554 29),Z4822,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),Z5708,(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3042,Z6615,Z3042,Z3042⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4331,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1824,Z5328,Z1824,Z1824⟩,⟨(R u49 Z2591 49),Z5838,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3291,(R (R (R Z6838 u64 64) u68 68) u92 92),Z3291,Z3291⟩⟩,⟨⟨(R u29 Z1044 29),Z4515,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1987 39),Z5430,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2763,Z6094,Z2763,Z2763⟩,⟨Z3465,Z7132,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u65 Z68 65)⟩,⟨(R (R Z1410 u75 75) u92 92),Z4703,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u108 Z2269 108),Z5574,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2942,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4016,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R Z1604 u79 79),Z4852,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2505 49),Z5733,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3074 u64 64),Z6690,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z906,Z4362,Z906,Z906⟩,⟨(R u108 Z1852 108),Z5361,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2647,Z5864,Z2647,Z2647⟩,⟨Z3308,(R Z6869 u68 68),Z3308,Z3308⟩⟩,⟨⟨(R Z1119 u24 24),Z4541,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z2037 39),Z5460,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2782,(R Z6220 u74 74),Z2782,Z2782⟩,⟨Z3528,(R (R (R Z7341 u24 24) u75 75) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z160,Z3829,(R (R Z7732 u64 64) u92 92),Z160⟩,⟨(R u29 Z1477 29),Z4732,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2289 108),Z5657,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R u90 Z2987 90),(R (R Z6532 u64 64) u92 92),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4043,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4871,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z5749,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6723 u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z967,Z4408,Z967,Z967⟩,⟨Z1934,Z5384,Z1934,Z1934⟩,⟨Z2670,(R (R (R Z5984 u24 24) u68 68) u88 88),Z2670,Z2670⟩,⟨Z3328,(R (R Z6978 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z1170 u24 24),Z4571,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2069,Z5494,Z2069,Z2069⟩,⟨Z2818,(R Z6280 u75 75),Z2818,Z2818⟩,⟨Z3595,(R (R Z7504 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u14 Z258 14),Z3874,Z7774,(R u14 Z258 14)⟩,⟨(R u93 Z1498 93),Z4803,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2326 109),Z5689,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3012,(R Z6568 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z525 15),Z4293,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1762,Z4897,Z1762,Z1762⟩,⟨(R u113 Z2553 113),Z5785,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3208,(R Z6813 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z992,Z4492,Z992,Z992⟩,⟨Z1963,Z5408,Z1963,Z1963⟩,⟨Z2734,(R Z6038 u75 75),Z2734,Z2734⟩,⟨Z3393,(R (R Z7095 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R Z1278 u26 26),Z4604,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2107,Z5525,Z2107,Z2107⟩,⟨(R Z2861 u64 64),Z6420,(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z3649,(R Z7582 u92 92),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3672,(R Z7622 u64 64),(R u1 Z8 1)⟩,⟨(R u93 Z1293 93),Z4620,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z5530,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,Z6436,Z2867,Z2867⟩⟩,⟨⟨(R u14 Z265 14),Z3879,(R Z7795 u64 64),(R u14 Z265 14)⟩,⟨(R u29 Z1504 29),Z4809,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),Z5697,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3026,Z6584,Z3026,Z3026⟩⟩,⟨⟨(R Z536 u12 12),Z4306,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u39 Z1783 39),Z4902,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2558 113),Z5798,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R (R Z6821 u24 24) u68 68) u88 88),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z1003,Z4498,Z1003,Z1003⟩,⟨Z1970,Z5413,Z1970,Z1970⟩,⟨Z2743,(R Z6058 u92 92),Z2743,Z2743⟩,⟨Z3424,(R (R Z7112 u24 24) u88 88),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,(R (R Z7655 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z1376,Z4690,Z1376,Z1376⟩,⟨Z2204,Z5550,Z2204,Z2204⟩,⟨Z2893,(R (R Z6471 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R Z299 u78 78),Z3992,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z4839,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u108 Z2472 108),Z5714,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3047,(R Z6627 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z4344,(R u80 (R (R Z827 u78 78) u79 79) 80),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨Z1834,Z5337,Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z5852,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3296,(R Z6844 u68 68),Z3296,Z3296⟩⟩,⟨⟨(R u93 Z1082 93),Z4526,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u39 Z1998 39) u47 47),Z5448,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2771,(R (R Z6122 u24 24) u88 88),Z2771,Z2771⟩,⟨Z3495,(R Z7162 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3793,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u1 Z90 1)⟩,⟨Z1422,Z4708,Z1422,Z1422⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5579,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R Z2968 u26 26),(R Z6502 u92 92),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z349 u103 103),Z4028,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z4857,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),Z5738,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3080,Z6702,Z3080,Z3080⟩⟩,⟨⟨Z922,Z4377,Z922,Z922⟩,⟨(R Z1867 u68 68),Z5371,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2652,Z5869,Z2652,Z2652⟩,⟨Z3314,(R (R Z6882 u64 64) u68 68),Z3314,Z3314⟩⟩,⟨⟨Z1140,Z4546,Z1140,Z1140⟩,⟨Z2042,Z5468,Z2042,Z2042⟩,⟨Z2787,(R Z6244 u75 75),Z2787,Z2787⟩,⟨Z3540,(R Z7354 u75 75),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3848,(R Z7740 u64 64),(R Z166 u12 12)⟩,⟨(R u93 Z1487 93),Z4790,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),Z5662,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u90 Z2992 90),Z6546,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u80 Z394 80),Z4254,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1723,Z4885,Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z5757,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6740 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z972,Z4420,Z972,Z972⟩,⟨(R Z1945 u46 46),Z5389,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2675,(R Z5996 u68 68),Z2675,Z2675⟩,⟨Z3339,(R Z6990 u92 92),Z3339,Z3339⟩⟩,⟨⟨Z1187,Z4579,Z1187,Z1187⟩,⟨Z2075,Z5499,Z2075,Z2075⟩,⟨(R Z2834 u103 103),Z6350,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3616,(R (R Z7510 u24 24) u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R (R (R Z7637 u24 24) u88 88) u92 92),(R u65 Z19 65)⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u92 92),Z4656,(R (R u90 (R Z1354 u74 74) 90) u92 92),(R (R u90 (R Z1354 u74 74) 90) u92 92)⟩,⟨Z2145,Z5535,Z2145,Z2145⟩,⟨Z2872,(R Z6446 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z276,Z3883,(R Z7816 u64 64),Z276⟩,⟨(R u93 (R u90 Z1527 90) 93),Z4814,(R u93 (R u90 Z1527 90) 93),(R u93 (R u90 Z1527 90) 93)⟩,⟨(R u109 Z2409 109),Z5701,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3031,(R Z6598 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4314,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1814 u103 103),Z5317,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2578 49),Z5807,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3254,(R (R (R Z6827 u24 24) u68 68) u88 88),Z3254,Z3254⟩⟩,⟨⟨(R Z1011 u24 24),Z4504,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1974,Z5419,Z1974,Z1974⟩,⟨Z2748,Z6070,Z2748,Z2748⟩,⟨Z3455,(R (R Z7116 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R (R Z7663 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z1384,Z4694,Z1384,Z1384⟩,⟨(R (R Z2211 u44 44) u47 47),Z5558,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u49 Z2908 49),(R (R Z6478 u24 24) u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4004,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z4844,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5719,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3051,Z6664,Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4351,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1842 u44 44),Z5353,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2616 113),Z5856,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3300,(R Z6850 u68 68),Z3300,Z3300⟩⟩,⟨⟨Z1095,Z4531,Z1095,Z1095⟩,⟨Z2030,Z5452,Z2030,Z2030⟩,⟨Z2775,(R (R (R Z6186 u24 24) u74 74) u88 88),Z2775,Z2775⟩,⟨Z3503,(R (R (R Z7308 u24 24) u75 75) u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3800,(R (R Z7696 u64 64) u92 92),(R u1 Z102 1)⟩,⟨(R u29 Z1468 29),Z4714,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5583,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u90 Z2976 90),(R Z6518 u92 92),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z353,Z4033,Z353,Z353⟩,⟨(R u80 Z1648 80),Z4863,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2514 113),Z5742,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u108 Z3086 108),(R Z6710 u64 64),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R u90 Z927 90),Z4388,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5376,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2660,(R (R Z5907 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3318,(R (R Z6959 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z1145 u88 88),Z4551,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2046,Z5474,Z2046,Z2046⟩,⟨Z2796,(R Z6256 u75 75),Z2796,Z2796⟩,⟨Z3561,(R (R Z7376 u64 64) u75 75),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3859,(R Z7747 u64 64),(R u65 Z232 65)⟩,⟨(R u93 Z1491 93),Z4795,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),Z5670,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3003,Z6556,Z3003,Z3003⟩⟩,⟨⟨(R u1 Z420 1),Z4265,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1736,Z4889,Z1736,Z1736⟩,⟨(R u49 Z2530 49),Z5774,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3180 u64 64),(R (R Z6769 u68 68) u75 75),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z983,Z4472,Z983,Z983⟩,⟨(R Z1950 u46 46),Z5401,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2679,(R Z6016 u68 68),Z2679,Z2679⟩,⟨Z3355,Z7014,Z3355,Z3355⟩⟩,⟨⟨(R Z1197 u88 88),Z4587,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2079 u103 103),Z5503,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R Z2838 u103 103),(R Z6399 u64 64),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3620,(R (R (R Z7567 u24 24) u88 88) u92 92),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R (R (R Z7641 u24 24) u88 88) u92 92),(R u65 Z24 65)⟩,⟨(R u90 (R Z1358 u74 74) 90),Z4671,(R u90 (R Z1358 u74 74) 90),(R u90 (R Z1358 u74 74) 90)⟩,⟨(R (R Z2158 u44 44) u46 46),Z5539,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z2880,(R (R (R Z6452 u24 24) u88 88) u92 92),Z2880,Z2880⟩⟩,⟨⟨Z286,Z3914,(R Z7842 u64 64),Z286⟩,⟨(R u93 (R u90 Z1533 90) 93),Z4819,(R u93 (R u90 Z1533 90) 93),(R u93 (R u90 Z1533 90) 93)⟩,⟨Z2435,Z5705,Z2435,Z2435⟩,⟨Z3037,Z6608,Z3037,Z3037⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4324,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨Z1819,Z5324,Z1819,Z1819⟩,⟨(R u49 Z2588 49),Z5811,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3260,(R (R Z6831 u68 68) u92 92),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4510,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨(R u39 Z1981 39),Z5426,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2754,Z6084,Z2754,Z2754⟩,⟨Z3462,(R Z7126 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R (R Z7673 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R (R Z1407 u75 75) u92 92),Z4699,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u108 Z2220 108),Z5571,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u113 Z2928 113),(R (R Z6486 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4011,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u93 Z1590 93),Z4848,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z5723,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3061,(R Z6672 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4358,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1847,Z5358,Z1847,Z1847⟩,⟨Z2639,Z5861,Z2639,Z2639⟩,⟨Z3304,(R Z6859 u68 68),Z3304,Z3304⟩⟩,⟨⟨(R Z1116 u24 24),Z4536,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u39 Z2034 39),Z5457,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2779,(R Z6196 u74 74),Z2779,Z2779⟩,⟨Z3512,(R (R (R Z7334 u24 24) u75 75) u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R (R Z7722 u64 64) u92 92),(R u65 Z127 65)⟩,⟨(R u29 Z1473 29),Z4726,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5653,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2983,(R Z6528 u92 92),Z2983,Z2983⟩⟩,⟨⟨Z366,Z4040,Z366,Z366⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4867,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),Z5746,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u108 Z3095 108),(R (R Z6720 u68 68) u92 92),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z941,Z4403,Z941,Z941⟩,⟨(R Z1920 u103 103),Z5380,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2665,(R Z5978 u68 68),Z2665,Z2665⟩,⟨Z3325,(R (R Z6974 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z1164,Z4564,Z1164,Z1164⟩,⟨Z2050,Z5480,Z2050,Z2050⟩,⟨(R u39 Z2807 39),(R Z6272 u75 75),(R u39 Z2807 39),(R u39 Z2807 39)⟩,⟨Z3586,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u14 Z249 14),Z3866,(R Z7767 u64 64),(R u14 Z249 14)⟩,⟨(R u93 Z1495 93),Z4799,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),Z5676,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3008,Z6564,Z3008,Z3008⟩⟩,⟨⟨(R u14 Z477 14),Z4278,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1759,Z4894,Z1759,Z1759⟩,⟨(R u113 Z2550 113),Z5782,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3205,(R Z6801 u68 68),Z3205,Z3205⟩⟩,⟨⟨Z988,Z4488,Z988,Z988⟩,⟨Z1960,Z5405,Z1960,Z1960⟩,⟨(R u113 Z2714 113),(R (R Z6027 u64 64) u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3373,(R (R (R Z7041 u24 24) u74 74) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z1254,Z4601,Z1254,Z1254⟩,⟨Z2083,Z5508,Z2083,Z2083⟩,⟨Z2843,Z6412,Z2843,Z2843⟩,⟨Z3641,(R (R Z7575 u24 24) u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3722,(R (R Z7646 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z1363,Z4680,Z1363,Z1363⟩,⟨(R u108 Z2174 108),Z5546,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2889 u88 88),(R (R Z6460 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z295 u78 78),Z3986,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1555 29),Z4823,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z5710,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3043,Z6618,Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4332,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1825,Z5329,Z1825,Z1825⟩,⟨(R u113 Z2602 113),Z5843,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3292,(R Z6839 u68 68),Z3292,Z3292⟩⟩,⟨⟨Z1065,Z4516,Z1065,Z1065⟩,⟨(R u39 Z1989 39),Z5443,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2764,(R Z6098 u64 64),Z2764,Z2764⟩,⟨Z3467,Z7133,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R (R Z7678 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R (R Z1411 u75 75) u92 92),Z4704,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u108 Z2270 108),Z5575,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2946,(R Z6495 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z329,Z4023,Z329,Z329⟩,⟨Z1606,Z4853,Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z5734,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3075 u44 44) u64 64),Z6692,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R Z907 u26 26),Z4364,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u108 Z1855 108),Z5362,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2648,Z5865,Z2648,Z2648⟩,⟨Z3309,(R Z6872 u68 68),Z3309,Z3309⟩⟩,⟨⟨(R Z1121 u24 24),Z4542,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u39 Z2038 39),Z5461,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2783,(R (R Z6230 u64 64) u74 74),Z2783,Z2783⟩,⟨Z3531,(R (R (R (R Z7342 u24 24) u64 64) u75 75) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3830,Z7733,(R Z162 u12 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4784,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2306 45),Z5658,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u90 Z2988 90),Z6534,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4044,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4872,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z5750,Z2522,Z2522⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6725 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z968,Z4409,Z968,Z968⟩,⟨Z1936,Z5385,Z1936,Z1936⟩,⟨Z2671,(R (R Z5986 u68 68) u92 92),Z2671,Z2671⟩,⟨Z3331,(R (R Z6979 u24 24) u88 88),Z3331,Z3331⟩⟩,⟨⟨(R Z1171 u24 24),Z4572,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2070,Z5495,Z2070,Z2070⟩,⟨Z2820,(R Z6284 u75 75),Z2820,Z2820⟩,⟨Z3596,(R (R Z7506 u24 24) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u14 Z261 14),Z3875,(R Z7775 u64 64),(R u14 Z261 14)⟩,⟨(R u93 Z1499 93),Z4804,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2328 109),Z5691,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3016,Z6570,Z3016,Z3016⟩⟩,⟨⟨Z528,Z4294,Z528,Z528⟩,⟨Z1763,Z4898,Z1763,Z1763⟩,⟨(R u113 Z2554 113),Z5786,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3209,(R (R Z6817 u64 64) u68 68),Z3209,Z3209⟩⟩,⟨⟨Z993,Z4493,Z993,Z993⟩,⟨Z1965,Z5409,Z1965,Z1965⟩,⟨Z2736,Z6046,Z2736,Z2736⟩,⟨Z3395,(R (R (R Z7107 u24 24) u88 88) u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u93 (R u90 Z1281 90) 93),Z4608,(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨(R u109 Z2110 109),Z5526,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6426,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,⟨Z3652,(R Z7583 u92 92),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3675,(R (R (R Z7633 u24 24) u88 88) u92 92),(R u1 Z11 1)⟩,⟨(R u93 Z1299 93),Z4651,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),Z5531,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2868,Z6440,Z2868,Z2868⟩⟩,⟨⟨Z266,Z3880,(R Z7796 u64 64),Z266⟩,⟨(R u29 (R u14 Z1508 14) 29),Z4810,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2361 109),Z5698,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3028,Z6592,Z3028,Z3028⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4308,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1789,Z4903,Z1789,Z1789⟩,⟨Z2575,Z5802,Z2575,Z2575⟩,⟨(R Z3237 u47 47),(R (R (R Z6823 u24 24) u68 68) u88 88),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z1004,Z4500,Z1004,Z1004⟩,⟨Z1971,Z5414,Z1971,Z1971⟩,⟨Z2745,Z6062,Z2745,Z2745⟩,⟨Z3427,(R (R Z7113 u24 24) u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u1 Z37 1)⟩,⟨Z1380,Z4691,Z1380,Z1380⟩,⟨Z2205,Z5553,Z2205,Z2205⟩,⟨(R u49 Z2895 49),(R (R Z6472 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z300,Z3994,Z300,Z300⟩,⟨(R u29 Z1566 29),Z4840,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u108 Z2473 108),Z5715,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3048,(R Z6628 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4345,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1837,Z5338,Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z5853,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3297,(R Z6846 u68 68),Z3297,Z3297⟩⟩,⟨⟨(R u93 Z1083 93),Z4527,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u39 Z1999 39) u47 47),Z5449,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2772,(R (R Z6123 u24 24) u88 88),Z2772,Z2772⟩,⟨Z3496,(R (R (R Z7203 u24 24) u74 74) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R Z7688 u92 92),(R u1 Z91 1)⟩,⟨Z1431,Z4709,Z1431,Z1431⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5580,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R Z2970 u26 26),(R Z6510 u92 92),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4029,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z4858,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),Z5739,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u108 Z3081 108),Z6704,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R u90 Z923 90),Z4380,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1871,Z5372,Z1871,Z1871⟩,⟨Z2653,Z5870,Z2653,Z2653⟩,⟨Z3315,(R (R Z6883 u64 64) u68 68),Z3315,Z3315⟩⟩,⟨⟨(R Z1142 u88 88),Z4547,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2043,Z5469,Z2043,Z2043⟩,⟨Z2789,(R (R (R Z6246 u24 24) u75 75) u88 88),Z2789,Z2789⟩,⟨Z3542,(R Z7356 u75 75),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3852,Z7742,(R Z167 u12 12)⟩,⟨(R u93 Z1488 93),Z4792,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),Z5667,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2993,Z6548,Z2993,Z2993⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4256,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1729,Z4886,Z1729,Z1729⟩,⟨(R u49 Z2527 49),Z5758,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6747 u64 64) u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z979,Z4469,Z979,Z979⟩,⟨(R Z1946 u46 46),Z5397,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2676,(R Z6000 u68 68),Z2676,Z2676⟩,⟨Z3341,(R (R Z6991 u64 64) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z1193,Z4580,Z1193,Z1193⟩,⟨Z2076,Z5500,Z2076,Z2076⟩,⟨Z2835,(R (R Z6354 u24 24) u88 88),Z2835,Z2835⟩,⟨Z3617,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R (R (R Z7638 u24 24) u88 88) u92 92),(R u65 Z20 65)⟩,⟨(R (R u90 Z1355 90) u92 92),Z4660,(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨Z2146,Z5536,Z2146,Z2146⟩,⟨Z2874,(R Z6448 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z277,Z3884,(R Z7817 u64 64),Z277⟩,⟨(R u93 Z1528 93),Z4815,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2411 109),Z5702,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3032,(R Z6599 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4316,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1815,Z5318,Z1815,Z1815⟩,⟨(R u49 Z2579 49),Z5808,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3255,(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),Z3255,Z3255⟩⟩,⟨⟨Z1019,Z4505,Z1019,Z1019⟩,⟨Z1975,Z5420,Z1975,Z1975⟩,⟨Z2749,Z6072,Z2749,Z2749⟩,⟨Z3456,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R (R Z7664 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1385,Z4695,Z1385,Z1385⟩,⟨(R (R Z2212 u44 44) u47 47),Z5567,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z2916,(R (R Z6480 u24 24) u88 88),Z2916,Z2916⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4007,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u93 Z1580 93),Z4845,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5720,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3052,Z6666,Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4352,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1844 u44 44),Z5354,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2617 113),Z5857,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3301,(R Z6854 u68 68),Z3301,Z3301⟩⟩,⟨⟨Z1102,Z4532,Z1102,Z1102⟩,⟨(R u39 Z2031 39),Z5453,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2776,(R (R (R Z6188 u24 24) u74 74) u88 88),Z2776,Z2776⟩,⟨Z3505,(R (R (R Z7320 u24 24) u75 75) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,(R (R Z7704 u64 64) u92 92),(R u1 Z103 1)⟩,⟨(R u29 Z1469 29),Z4716,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2282 108),Z5584,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2978,(R Z6520 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z354,Z4035,Z354,Z354⟩,⟨(R (R Z1654 u88 88) u92 92),Z4864,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2515 113),Z5743,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3089,(R Z6711 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u90 Z929 90),Z4396,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R u109 Z1905 109),Z5377,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2661,Z5947,Z2661,Z2661⟩,⟨Z3319,Z6963,Z3319,Z3319⟩⟩,⟨⟨Z1146,Z4552,Z1146,Z1146⟩,⟨Z2047,Z5475,Z2047,Z2047⟩,⟨(R u39 Z2797 39),(R Z6258 u75 75),(R u39 Z2797 39),(R u39 Z2797 39)⟩,⟨Z3572,(R (R Z7387 u64 64) u75 75),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3860,Z7757,(R u65 Z233 65)⟩,⟨(R u93 Z1492 93),Z4796,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),Z5671,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3005,Z6558,Z3005,Z3005⟩⟩,⟨⟨(R u1 Z421 1),Z4270,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1749,Z4890,Z1749,Z1749⟩,⟨(R u49 Z2531 49),Z5779,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6771 u68 68) u75 75),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z984,Z4475,Z984,Z984⟩,⟨Z1951,Z5402,Z1951,Z1951⟩,⟨Z2680,(R Z6020 u68 68),Z2680,Z2680⟩,⟨Z3357,(R Z7015 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z1198 u88 88),Z4588,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2080 u103 103),Z5505,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2839 u103 103),(R (R Z6402 u24 24) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3632,(R (R Z7568 u24 24) u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R u65 Z26 65)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u92 92),Z4675,(R (R u90 (R Z1359 u74 74) 90) u92 92),(R (R u90 (R Z1359 u74 74) 90) u92 92)⟩,⟨(R u108 Z2164 108),Z5540,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2883,(R (R Z6454 u24 24) u88 88),Z2883,Z2883⟩⟩,⟨⟨Z289,Z3930,(R Z7847 u64 64),Z289⟩,⟨(R u93 Z1535 93),Z4820,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),Z5706,(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3038,Z6612,Z3038,Z3038⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4325,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z1821,Z5325,Z1821,Z1821⟩,⟨(R u49 Z2589 49),Z5812,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3261,(R (R Z6833 u68 68) u92 92),Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z4511,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨(R u39 Z1983 39),Z5428,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2757,Z6090,Z2757,Z2757⟩,⟨Z3463,(R (R Z7127 u64 64) u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R (R Z7674 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R Z1408 u92 92),Z4700,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u108 Z2223 108),Z5572,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u113 Z2933 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u15 Z317 15),Z4012,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u93 Z1592 93),Z4849,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2497 49),Z5724,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3067,Z6680,Z3067,Z3067⟩⟩,⟨⟨Z883,Z4359,Z883,Z883⟩,⟨(R u108 Z1849 108),Z5359,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2645,Z5862,Z2645,Z2645⟩,⟨Z3305,(R Z6861 u68 68),Z3305,Z3305⟩⟩,⟨⟨(R Z1117 u24 24),Z4539,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u39 Z2035 39),Z5458,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2780,(R Z6212 u74 74),Z2780,Z2780⟩,⟨Z3517,(R (R (R Z7335 u24 24) u75 75) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R Z7724 u92 92),(R u65 Z130 65)⟩,⟨(R u29 Z1474 29),Z4727,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5654,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z2984,(R (R Z6530 u64 64) u92 92),Z2984,Z2984⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4041,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4869,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z5747,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3100 u92 92),(R Z6721 u68 68),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z959,Z4404,Z959,Z959⟩,⟨Z1924,Z5381,Z1924,Z1924⟩,⟨Z2667,(R Z5980 u68 68),Z2667,Z2667⟩,⟨Z3326,(R (R Z6976 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z1167,Z4568,Z1167,Z1167⟩,⟨Z2067,Z5489,Z2067,Z2067⟩,⟨Z2815,(R Z6276 u75 75),Z2815,Z2815⟩,⟨Z3589,(R (R Z7502 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u14 Z255 14),Z3868,Z7770,(R u14 Z255 14)⟩,⟨(R u93 Z1496 93),Z4801,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),Z5679,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3009,(R Z6566 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4280,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1760,Z4895,Z1760,Z1760⟩,⟨(R u113 Z2551 113),Z5783,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3206,(R (R Z6805 u64 64) u68 68),Z3206,Z3206⟩⟩,⟨⟨Z989,Z4490,Z989,Z989⟩,⟨Z1961,Z5406,Z1961,Z1961⟩,⟨(R u113 Z2720 113),(R (R Z6028 u64 64) u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3375,(R (R (R Z7056 u24 24) u75 75) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u29 Z1266 29),Z4602,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2084 45),Z5521,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2846,Z6414,Z2846,Z2846⟩,⟨Z3642,(R (R Z7576 u24 24) u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3724,(R (R (R Z7651 u24 24) u64 64) u88 88),(R u65 Z32 65)⟩,⟨Z1368,Z4682,Z1368,Z1368⟩,⟨(R u108 Z2176 108),Z5547,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2890 u88 88),(R (R Z6462 u24 24) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z296,Z3988,Z296,Z296⟩,⟨(R u29 (R u15 Z1556 15) 29),Z4824,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z5711,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,⟨Z3044,Z6620,Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4334,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1828,Z5330,Z1828,Z1828⟩,⟨(R u113 Z2603 113),Z5844,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3293,(R Z6840 u68 68),Z3293,Z3293⟩⟩,⟨⟨(R u93 Z1070 93),Z4517,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1990 39),Z5444,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2768,(R Z6100 u64 64),Z2768,Z2768⟩,⟨Z3488,Z7137,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3771,(R (R Z7680 u24 24) u88 88),(R (R Z87 u68 68) u74 74)⟩,⟨(R Z1412 u75 75),Z4705,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5576,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2947,(R Z6496 u92 92),Z2947,Z2947⟩⟩,⟨⟨Z332,Z4024,Z332,Z332⟩,⟨(R (R Z1627 u16 16) u24 24),Z4854,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2507 113),Z5735,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3077 u44 44) u64 64),Z6694,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R Z908 u26 26),Z4365,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1856,Z5364,Z1856,Z1856⟩,⟨Z2649,Z5866,Z2649,Z2649⟩,⟨Z3310,(R (R Z6873 u64 64) u68 68),Z3310,Z3310⟩⟩,⟨⟨Z1127,Z4543,Z1127,Z1127⟩,⟨(R u39 Z2039 39),Z5462,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2784,(R (R Z6232 u64 64) u74 74),Z2784,Z2784⟩,⟨Z3533,(R (R Z7343 u75 75) u92 92),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3835,Z7735,(R Z163 u12 12)⟩,⟨(R u93 Z1484 93),Z4785,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47),Z5659,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47)⟩,⟨Z2989,Z6536,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z381 80),Z4045,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4874,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z5751,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6730 u64 64) u68 68),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z969,Z4412,Z969,Z969⟩,⟨Z1937,Z5386,Z1937,Z1937⟩,⟨Z2672,(R (R Z5987 u68 68) u92 92),Z2672,Z2672⟩,⟨Z3333,(R (R Z6980 u24 24) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R Z1172 u24 24),Z4573,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2071,Z5496,Z2071,Z2071⟩,⟨Z2822,(R Z6286 u75 75),Z2822,Z2822⟩,⟨Z3613,(R (R Z7507 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u14 Z262 14),Z3876,Z7785,(R u14 Z262 14)⟩,⟨Z1500,Z4806,Z1500,Z1500⟩,⟨(R u109 Z2356 109),Z5693,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3018,Z6572,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z529 15),Z4296,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1765,Z4899,Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z5787,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3211,(R (R (R (R Z6818 u24 24) u68 68) u88 88) u92 92),Z3211,Z3211⟩⟩,⟨⟨Z997,Z4495,Z997,Z997⟩,⟨Z1966,Z5410,Z1966,Z1966⟩,⟨Z2737,Z6050,Z2737,Z2737⟩,⟨Z3412,(R (R Z7108 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u93 (R u90 Z1286 90) 93),Z4612,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u109 Z2115 109),Z5527,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6428,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3654,(R (R Z7587 u64 64) u92 92),Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37013 ok37013)
