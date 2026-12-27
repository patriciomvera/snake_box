import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s35245 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244399) (lf 57349) (lf 57349)) (node (lf 3825541159) (lf 7896071241543333707806) (lf 3825541159) (lf 3825541159)) (node (lf 130306960662733) (lf 9298276005921082507318) (lf 130306960662733) (lf 130306960662733)) (node (lf 16577880275) (lf 140753998405750) (lf 16577880275) (lf 16577880275))) (node (node (lf 11342585993) (lf 810743594935025710) (lf 11342585993) (lf 11342585993)) (node (lf 4362444841) (lf 8265006128515753967656) (lf 4362444841) (lf 4362444841)) (node (lf 12618104422856248672278) (lf 9298167936022699835476) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9372063017957968363702) (lf 936839987327336486) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 44531361882121) (lf 6641539514444890226704) (lf 44531361882121) (lf 44531361882121)) (node (lf 11511308765289750364200) (lf 954857684640268332) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1827031) (lf 1130533258238197772) (lf 1827031) (lf 1827031)) (lf 141304224751841)) (node (node (lf 10134659209) (lf 112159850332176) (lf 10134659209) (lf 10134659209)) (node (lf 9371810785588483047582) (lf 9150593962542034059310) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1908841) (lf 1071947981182058534) (lf 1908841) (lf 1908841)) (lf 3277107))) (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 9298113863140357341214) (lf 3154485291) (lf 3154485291)) (node (lf 1958097) (lf 116561118134336) (lf 1958097) (lf 1958097)) (node (lf 136905641320661) (lf 1071931485487300616) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5167521805) (lf 1144013269854871604) (lf 5167521805) (lf 5167521805)) (node (lf 1482805) (lf 8265096200508301541416) (lf 1482805) (lf 1482805)) (node (lf 8120967241) (lf 139653010145376) (lf 8120967241) (lf 8120967241)) (node (lf 141303956300021) (lf 1108013059601662008) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 3422724115) (lf 7084324422609508073488) (lf 3422724115) (lf 3422724115)) (node (lf 1564827) (lf 9371909854331165917228) (lf 1564827) (lf 1564827)) (node (lf 827427) (lf 1130517865209397262) (lf 827427) (lf 827427)) (lf 3293443)) (node (node (lf 1288081174635470862) (lf 9372080975723843518480) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 125908377247941) (lf 105565196386356) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925227) (lf 138005084799032) (lf 1925227) (lf 1925227)) (lf 3375425))) (node (node (node (lf 1220741) (lf 79169669586960) (lf 1220741) (lf 1220741)) (node (lf 15906218155) (lf 6420241649148895789096) (lf 15906218155) (lf 15906218155)) (node (lf 15101206733) (lf 9372062987713613070400) (lf 15101206733) (lf 15101206733)) (node (lf 9298276040563618513076) (lf 747674507715854348) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 918828891648401540) (lf 589859) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 65424767508519) (lf 9372080988917983051816) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056403) (lf 137997836550152) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347516) (lf 1153055658179723332) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 117110136283283) (lf 9371729694952907980816) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107765) (lf 7527091332868290822190) (lf 8389107765) (lf 8389107765)) (node (lf 7852597349) (lf 1044920335634071572) (lf 7852597349) (lf 7852597349)) (lf 3195157)) (node (node (lf 11611218053) (lf 7527046288075924013086) (lf 11611218053) (lf 11611218053)) (node (lf 7047028805) (lf 123157382692916) (lf 7047028805) (lf 7047028805)) (node (lf 13429788191944845590572) (lf 140750642700356) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293521))) (node (node (node (lf 11208417415) (lf 10603749406) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 9297942731852075089960) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 8265096220299510841420) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775538391) (lf 8560226076996030562318) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 96217938911371) (lf 14362001443) (lf 96217938911371) (lf 96217938911371)) (node (lf 855784546461073558) (lf 819749695013699628) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305037) (lf 140754333794312) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902398014) (lf 9076897092324469669996) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12282159251) (lf 864770298124697616) (lf 12282159251) (lf 12282159251)) (node (lf 4228309039) (lf 954858784151896110) (lf 4228309039) (lf 4228309039)) (node (lf 7449944167) (lf 1071941933532561430) (lf 7449944167) (lf 7449944167)) (lf 3440927)) (node (node (lf 88859811120685952419553314) (lf 9371729702649489375262) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 42336231399437) (lf 12214403126) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324271) (lf 1130537662458789992) (lf 69826438324271) (lf 69826438324271)) (lf 3162467)))) (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 57728185999399) (lf 9371810767442782191646) (lf 57728185999399) (lf 57728185999399)) (node (lf 121509793800333) (lf 12885491776) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007157) (lf 7231763262812585050120) (lf 2007157) (lf 2007157))) (node (node (lf 2885787659) (lf 963865983540641827) (lf 2885787659) (lf 2885787659)) (node (lf 11215908652483279650832) (lf 9371810772940340330536) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 16577716439) (lf 9298276022413756923988) (lf 16577716439) (lf 16577716439)) (node (lf 9372058511608756486326) (lf 1153029267886997542) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 9731956877) (lf 7822131135164449013776) (lf 9731956877) (lf 9731956877)) (node (lf 499763) (lf 7822338316140471222316) (lf 499763) (lf 499763)) (node (lf 1826975) (lf 1130538755796418572) (lf 1826975) (lf 1826975)) (lf 1157564759124410592)) (node (node (lf 1302683) (lf 9150539902853831098384) (lf 1302683) (lf 1302683)) (node (lf 17248559293) (lf 138550143057966) (lf 17248559293) (lf 17248559293)) (node (lf 13282128667113555558440) (lf 1130538757541249062) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3424565))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 9150548917749667250206) (lf 15772000427) (lf 15772000427)) (node (lf 1663119) (lf 8265105220901695832128) (lf 1663119) (lf 1663119)) (node (lf 134706483601589) (lf 1153029265873731592) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 95117487743115) (lf 12214362166) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864341) (lf 8265105207707556298792) (lf 64325255864341) (lf 64325255864341)) (node (lf 761931) (lf 139654620758136) (lf 761931) (lf 761931)) (node (lf 1153058410315284712) (lf 140753461166136) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12013723795) (lf 8264916043329066860560) (lf 12013723795) (lf 12013723795)) (node (lf 2056371) (lf 9371954890327439704108) (lf 2056371) (lf 2056371)) (node (lf 942147) (lf 1130533258372415502) (lf 942147) (lf 942147)) (lf 3383707)) (node (node (lf 1302673) (lf 756691603649003550) (lf 1302673) (lf 1302673)) (node (lf 125358554316997) (lf 963869282075738164) (lf 125358554316997) (lf 125358554316997)) (node (lf 16040960235) (lf 17181925432) (lf 16040960235) (lf 16040960235)) (lf 3522881))) (node (node (node (lf 1006706695) (lf 963849490866397200) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763674252) (lf 7822194198753371848744) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728595) (lf 1117004865827602504) (lf 1728595) (lf 1728595)) (node (lf 9298276040562678857908) (lf 7674728317161321299980) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 25840603766799) (lf 139646433034307) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633159703) (lf 8264925065921484406828) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956932425629850) (lf 1130517864806744072) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224719085) (lf 9076843033735778336848) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 954862087049461892) (lf 98965710602256) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559221) (lf 100067235512366) (lf 12953559221) (lf 12953559221)) (node (lf 7852564549) (lf 1071941933398343700) (lf 7852564549) (lf 7852564549)) (lf 3227927)) (node (node (lf 15369314437) (lf 9150359766565317345310) (lf 15369314437) (lf 15369314437)) (node (lf 5436416009) (lf 138550545711156) (lf 5436416009) (lf 5436416009)) (node (lf 130307900154029) (lf 1130533262801600592) (lf 130307900154029) (lf 130307900154029)) (lf 3211609))) (node (node (node (lf 9740061023700435124228) (lf 810740295393411107) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131403384938639) (lf 8264952085320225423400) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206597) (lf 117661435084876) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672183) (lf 8560226080294565445652) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10671480967) (lf 1144031961552699459) (lf 10671480967) (lf 10671480967)) (node (lf 1107989974220062870) (lf 100067101294636) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353229) (lf 698140415009931276) (lf 16980353229) (lf 16980353229)) (lf 141304358953151)) (node (node (lf 14429708439) (lf 105562780467216) (lf 14429708439) (lf 14429708439)) (node (lf 8523341871) (lf 1144009971320029230) (lf 8523341871) (lf 8523341871)) (node (lf 7449927719) (lf 140747891458070) (lf 7449927719) (lf 7449927719)) (lf 3227943)) (node (node (lf 100617059377319) (lf 98966650126366) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928820162573) (lf 112162400469046) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773485231) (lf 1071986464089030764) (lf 140203773485231) (lf 140203773485231)) (lf 3309923)))) (node (node (node (node (lf 548875) (lf 3277173) (lf 548875) (lf 548875)) (node (lf 7046766601) (lf 1134993975838048286) (lf 7046766601) (lf 7046766601)) (node (lf 8707800064226900869260) (lf 7822338327135587500096) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727597867061) (lf 1153002877594271752) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624254603) (lf 819754092724666420) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 11274879016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839167561) (lf 9298167937122211463254) (lf 5839167561) (lf 5839167561)) (node (lf 66528440393785) (lf 9076861025044543668262) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14026940559) (lf 9371657637358869921808) (lf 14026940559) (lf 14026940559)) (node (lf 11585104751533025017898) (lf 9150503889449974857772) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 17248821471) (lf 1130485979371716622) (lf 17248821471) (lf 17248821471)) (lf 1157564758855778496)) (node (node (lf 156136825651220) (lf 9150548910053085855760) (lf 156136825651220) (lf 156136825651220)) (node (lf 680003) (lf 819754093060210740) (lf 680003) (lf 680003)) (node (lf 136904835915945) (lf 138001863180344) (lf 136904835915945) (lf 136904835915945)) (lf 3178809))) (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (node (lf 1053937981860438154) (lf 9298167906335885885470) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1958031) (lf 9371909865326282195008) (lf 1958031) (lf 1958031)) (node (lf 136905641205973) (lf 1153049057083326472) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 112709673787525) (lf 954868679756505152) (lf 112709673787525) (lf 112709673787525)) (node (lf 16443154611) (lf 123156577386536) (lf 16443154611) (lf 16443154611)) (node (lf 1810635) (lf 1130480481410842632) (lf 1810635) (lf 1810635)) (node (lf 140754200461544) (lf 8560226106682844512324) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1220629) (lf 9371720687753653223440) (lf 1220629) (lf 1220629)) (node (lf 9224227824150015983770) (lf 9298276000423524368428) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925349) (lf 140747891392526) (lf 1925349) (lf 1925349)) (lf 3260681)) (node (node (lf 1843345) (lf 92369580261406) (lf 1843345) (lf 1843345)) (node (lf 1026937276964839556) (lf 1144013269854912564) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040943787) (lf 1130531062973005892) (lf 16040943787) (lf 16040943787)) (lf 3227973))) (node (node (node (lf 2617368583) (lf 1134986279256612880) (lf 2617368583) (lf 2617368583)) (node (lf 7449468971) (lf 6715398561528040243240) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 1144030862041055304) (lf 14295916691) (lf 14295916691)) (node (lf 66528440148023) (lf 1153035863212032012) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9961448974183116652550) (lf 1135019264605519939) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104703966975552176150) (lf 7527082324569524437036) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 794717) (lf 1130533257969762312) (lf 794717) (lf 794717)) (node (lf 9445872513900345131228) (lf 9076897076931306881104) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 30238650327047) (lf 7084369458605781860368) (lf 30238650327047) (lf 30238650327047)) (node (lf 16980091061) (lf 7822284274044454305838) (lf 16980091061) (lf 16980091061)) (node (lf 1908965) (lf 137998776074262) (lf 1908965) (lf 1908965)) (lf 3375389)) (node (node (lf 98967590600836) (lf 6715398556030482104350) (lf 98967590600836) (lf 98967590600836)) (node (lf 1679563) (lf 7527136373262611120182) (lf 1679563) (lf 1679563)) (node (lf 139104127393965) (lf 1130537660848177232) (lf 139104127393965) (lf 139104127393965)) (lf 3490139))) (node (node (node (lf 9740205152083120300038) (lf 11274616867) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1071961176664260750) (lf 819747495990444072) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 990909030104334484) (lf 9298167931624653324364) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310421719) (lf 140747555143702) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1187857) (lf 16643981379) (lf 1187857) (lf 1187857)) (node (lf 66524279136309) (lf 7527136367765052981292) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523620447) (lf 137998104985612) (lf 8523620447) (lf 8523620447)) (lf 9445881521099197104318)) (node (node (lf 118208171532435) (lf 918813493921644560) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575583) (lf 9298113871936450363438) (lf 12953575583) (lf 12953575583)) (node (lf 1908967) (lf 882796796832153638) (lf 1908967) (lf 1908967)) (lf 3195179)) (node (node (lf 127005875314855) (lf 7084369466302363254814) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827885064449117683724) (lf 8265105215404137693238) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911023) (lf 1130538762238869612) (lf 16040911023) (lf 16040911023)) (lf 3228009)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 112160789856286) (lf 128104447402121) (lf 128104447402121)) (node (lf 1712331) (lf 9150503900445091135552) (lf 1712331) (lf 1712331)) (node (lf 68727329169461) (lf 8560036922513145774088) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1155085) (lf 1008905279020367907) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 7822338313941447966760) (lf 12282388627) (lf 12282388627)) (node (lf 8120885321) (lf 139652339056726) (lf 8120885321) (lf 8120885321)) (node (lf 8121131113) (lf 1098992666072973368) (lf 8121131113) (lf 8121131113))) (node (node (lf 14026940553) (lf 7527028265980833103888) (lf 14026940553) (lf 14026940553)) (node (lf 1548443) (lf 9371900847131911159852) (lf 1548443) (lf 1548443)) (node (lf 1153045214564942032) (lf 137998239203342) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195139)) (node (node (lf 34636696838159) (lf 138548129792016) (lf 34636696838159) (lf 34636696838159)) (node (lf 97926090784102505085681668) (lf 7527136372163099492404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108541542568) (lf 138004279394360) (lf 128108541542568) (lf 128108541542568)) (lf 3391803))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 139648580960286) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388905489) (lf 9371954901322555981888) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104664461493) (lf 1153056753664835592) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 918813498284261508) (lf 12885450816) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1499191) (lf 136350717116456) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 747682759421771784) (lf 1827019) (lf 1827019)) (node (lf 2089211) (lf 9003056050843736145988) (lf 2089211) (lf 2089211))) (node (node (lf 5704687637) (lf 8264925050528321617936) (lf 5704687637) (lf 5704687637)) (node (lf 532541) (lf 98967723868206) (lf 532541) (lf 532541)) (node (lf 1990891) (lf 137998641856532) (lf 1990891) (lf 1990891)) (lf 3244301)) (node (node (lf 319523) (lf 6420241643651337650206) (lf 319523) (lf 319523)) (node (lf 15436791942) (lf 116560312827956) (lf 15436791942) (lf 15436791942)) (node (lf 68726792478765) (lf 1130534361507938372) (lf 68726792478765) (lf 68726792478765)) (lf 3293515))) (node (node (node (lf 1122439) (lf 86866250981406) (lf 1122439) (lf 1122439)) (node (lf 25841409253391) (lf 7895990182247599030312) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 16643981384) (lf 1744981) (lf 1744981)) (node (lf 69826975162423) (lf 936826793187803150) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 96216999387271) (lf 14227767363) (lf 96216999387271) (lf 96216999387271)) (node (lf 135801968418967) (lf 98967589650476) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369933) (lf 1130537656016338952) (lf 8389369933) (lf 8389369933)) (node (lf 9335178535360133824700) (lf 9076897090125446414440) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10256777044239291965458) (lf 8264961079325340647440) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4362592311) (lf 9150449847353957941294) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 1130517865746268182) (lf 16443547845) (lf 16443547845)) (lf 3490077)) (node (node (lf 125356406571140) (lf 8264925058224903012382) (lf 125356406571140) (lf 125356406571140)) (node (lf 1663115) (lf 105565330604086) (lf 1663115) (lf 1663115)) (node (lf 1135037413930401964) (lf 1062977065811017832) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3408225))) (node (node (node (lf 11342520455) (lf 963864884029186092) (lf 11342520455) (lf 11342520455)) (node (lf 3154485265) (lf 9297978760649094119464) (lf 3154485265) (lf 3154485265)) (node (lf 1098999269653250196) (lf 117661971955796) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310323383) (lf 9002947939163911618582) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1140973577) (lf 1135043453861691459) (lf 1140973577) (lf 1140973577)) (node (lf 35737953542185) (lf 9150449846254446313516) (lf 35737953542185) (lf 35737953542185)) (node (lf 8523603999) (lf 1130517865075179532) (lf 8523603999) (lf 8523603999)) (lf 141304359002305)) (node (node (lf 118209782210711) (lf 1116971880478736400) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325175) (lf 9150548926545760272430) (lf 17114325175) (lf 17114325175)) (node (lf 16040911015) (lf 1044926383417786406) (lf 16040911015) (lf 16040911015)) (lf 3211569)) (node (node (lf 1035923583082487942) (lf 100066161770526) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130305886871749) (lf 9298167919530025418806) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986913395) (lf 1130538762373087342) (lf 7986913395) (lf 7986913395)) (lf 3195245))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 2751782921) (lf 8265006123018195828766) (lf 2751782921) (lf 2751782921)) (node (lf 121510062301325) (lf 918839882200711232) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577880243) (lf 5239505895649074839560) (lf 16577880243) (lf 16577880243))) (node (node (lf 756683911430455428) (lf 95662343831587) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3020234769) (lf 105564391079976) (lf 3020234769) (lf 3020234769)) (node (lf 16577650899) (lf 136353669906516) (lf 16577650899) (lf 16577650899)) (node (lf 9372063017957968232630) (lf 1044926379994841126) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 5435957261) (lf 7084261372214724771856) (lf 5435957261) (lf 5435957261)) (node (lf 11511308769138242404392) (lf 11543314476) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 17114587351) (lf 1071941932861472780) (lf 17114587351) (lf 17114587351)) (lf 141304224751809)) (node (node (lf 1237129) (lf 9150503874056812068880) (lf 1237129) (lf 1237129)) (node (lf 1581121) (lf 9298167915131978907694) (lf 1581121) (lf 1581121)) (node (lf 66527500509225) (lf 1130534359494672422) (lf 66527500509225) (lf 66527500509225)) (lf 3309875))) (node (node (node (lf 80273610948740) (lf 3219847) (lf 80273610948740) (lf 80273610948740)) (node (lf 90068884478223274941366282) (lf 9371900839435329765406) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712271) (lf 9150539929242110165056) (lf 1712271) (lf 1712271)) (node (lf 136905641320629) (lf 140746615619592) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5167489029) (lf 918834384642531382) (lf 5167489029) (lf 5167489029)) (node (lf 31339638579221) (lf 116559507521576) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549304248285167688) (lf 9298276029010826690656) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 136905775554793) (lf 140753058463800) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3422740499) (lf 774698305577123856) (lf 3422740499) (lf 3422740499)) (node (lf 2056383) (lf 123156845821996) (lf 2056383) (lf 2056383)) (node (lf 942183) (lf 1044920335231418382) (lf 942183) (lf 942183)) (lf 3318163)) (node (node (lf 10671546511) (lf 6420223629252828135454) (lf 10671546511) (lf 10671546511)) (node (lf 117111747289221) (lf 9371810779537410097204) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449976939) (lf 138005219033144) (lf 7449976939) (lf 7449976939)) (lf 3408193))) (node (node (node (lf 13221666949) (lf 918813493921341456) (lf 13221666949) (lf 13221666949)) (node (lf 12684992653) (lf 6715389554328785485864) (lf 12684992653) (lf 12684992653)) (node (lf 14027432081) (lf 9372081002112122585152) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618382004) (lf 1153012773467504652) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1171471) (lf 589891) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 783720897994670124) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728667) (lf 882790748243132424) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675216444) (lf 1153056757691367492) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12147925125) (lf 810727102596153360) (lf 12147925125) (lf 12147925125)) (node (lf 499757) (lf 7822239238048180518958) (lf 499757) (lf 499757)) (node (lf 7047258181) (lf 1130531059751780372) (lf 7047258181) (lf 7047258181)) (lf 3277077)) (node (node (lf 15369347241) (lf 7822194193255813709854) (lf 15369347241) (lf 15369347241)) (node (lf 4899512329) (lf 9150593965840568942644) (lf 4899512329) (lf 4899512329)) (node (lf 13429720636300764741676) (lf 1044949473161969744) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3342673))) (node (node (node (lf 1237127) (lf 1116979577060089886) (lf 1237127) (lf 1237127)) (node (lf 131403384971407) (lf 9371729708147047514152) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726246480931749908) (lf 116561923440716) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905775538359) (lf 1153035863346249742) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10671480971) (lf 14362001475) (lf 10671480971) (lf 10671480971)) (node (lf 1107989974220161190) (lf 7822239236948668891180) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980386013) (lf 698136016963354636) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544365527102) (lf 1153056760375722092) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14429642899) (lf 7527136352371890192400) (lf 14429642899) (lf 14429642899)) (node (lf 4228309023) (lf 963865983540854830) (lf 4228309023) (lf 4228309023)) (node (lf 7986815079) (lf 1130534358420930582) (lf 7986815079) (lf 7986815079)) (lf 3490079)) (node (node (lf 88859811084653856798556166) (lf 7822230222052832739358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551710733) (lf 1116992771199664182) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438291503) (lf 1130538761970434152) (lf 69826438291503) (lf 69826438291503)) (lf 3195235)))) (node (node (node (node (lf 155655) (lf 3178869) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 963857187447832606) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886822541) (lf 1116998268757803072) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329415253) (lf 7674485120582419595272) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 2885804043) (lf 1008901980485435427) (lf 2885804043) (lf 2885804043)) (node (lf 1369119578441187344) (lf 918826688061177896) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 16577650839) (lf 9372062998708729348180) (lf 16577650839) (lf 16577650839)) (node (lf 2039929) (lf 8560226090190170095654) (lf 2039929) (lf 2039929))) (node (node (lf 114908697059469) (lf 86871082516496) (lf 114908697059469) (lf 114908697059469)) (node (lf 1007677) (lf 7896125292435443646508) (lf 1007677) (lf 1007677)) (node (lf 17114587295) (lf 140747891376140) (lf 17114587295) (lf 17114587295)) (lf 1157564759124410560)) (node (node (lf 1269907) (lf 9298113855443775946768) (lf 1269907) (lf 1269907)) (node (lf 140750441922748) (lf 139649654702126) (lf 140750441922748) (lf 140750441922748)) (node (lf 108807751456828358694338600) (lf 140748629696550) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3506485))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 11745452171) (lf 9371909846634584522782) (lf 11745452171) (lf 11745452171)) (node (lf 16040681615) (lf 117660629778496) (lf 16040681615) (lf 16040681615)) (node (lf 139104933028069) (lf 8560226073697495678984) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 112709673787531) (lf 1135007169977540662) (lf 112709673787531) (lf 112709673787531)) (node (lf 11363464596172608782356) (lf 117659019165736) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 12765696389844770111562) (lf 139654889193596) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140754200477940) (lf 1108019656671526968) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14161207443) (lf 94567664025616) (lf 14161207443) (lf 14161207443)) (node (lf 1400987) (lf 136350985551916) (lf 1400987) (lf 1400987)) (node (lf 548899) (lf 1071941932995690510) (lf 548899) (lf 548899)) (lf 3178761)) (node (node (lf 1581215) (lf 7822176178857304195102) (lf 1581215) (lf 1581215)) (node (lf 116561924366468) (lf 12080185396) (lf 116561924366468) (lf 116561924366468)) (node (lf 15906726091) (lf 936856485035114564) (lf 15906726091) (lf 15906726091)) (lf 3547567))) (node (node (node (lf 1543577607) (lf 9663963152) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 8264916056523206393896) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1135019264605519944) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 1153029266142167052) (lf 2023543) (lf 2023543))) (node (node (lf 25840603750411) (lf 963882476215304259) (lf 25840603750411) (lf 25840603750411)) (node (lf 93694038668630720082395158) (lf 95669054717996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 1044920334828765192) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 1153049061915164752) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237015) (lf 9150395787665754980368) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 9297978763947629002798) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 1130537656821645332) (lf 15906709733) (lf 15906709733)) (lf 3277079)) (node (node (lf 12148121733) (lf 9297933719155262193694) (lf 12148121733) (lf 12148121733)) (node (lf 57729796874249) (lf 139650057355316) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127590605) (lf 1071971070926241872) (lf 139104127590605) (lf 139104127590605)) (lf 3277145))) (node (node (node (lf 9740205138888510980100) (lf 810740296400142376) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 855780147877691534) (lf 98967321215016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330671253) (lf 9371909871923351961676) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775440087) (lf 9002947938064399990804) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 11745222791) (lf 15033172003) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 9150404810258172526636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232471756) (lf 747682759690207244) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 9445881521099734106334)) (node (node (lf 12282159239) (lf 9150449830861283524624) (lf 12282159239) (lf 12282159239)) (node (lf 8523341855) (lf 112161863598126) (lf 8523341855) (lf 8523341855)) (node (lf 7986798631) (lf 140754333909014) (lf 7986798631) (lf 7986798631)) (lf 3260711)) (node (node (lf 96218610196615) (lf 9150395795362336374814) (lf 96218610196615) (lf 96218610196615)) (node (lf 59929625468997) (lf 8265096208204882935862) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943791) (lf 1130534364192292972) (lf 16040943791) (lf 16040943791)) (lf 3342691)))) (node (node (node (node (lf 548883) (lf 3309941) (lf 548883) (lf 548883)) (node (lf 57728185999369) (lf 1144001175227007006) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132620) (lf 7896125303430559924288) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528305913909) (lf 1153003977105915912) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11476787339) (lf 864790088998453300) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 1116985074618269736) (lf 12282405043) (lf 12282405043)) (node (lf 8120885333) (lf 9371954913417183887446) (lf 8120885333) (lf 8120885333)) (node (lf 8121147497) (lf 936856480001851448) (lf 8121147497) (lf 8121147497))) (node (node (lf 9731940489) (lf 6420223621556246741008) (lf 9731940489) (lf 9731940489)) (node (lf 1564861) (lf 9371864818334892130348) (lf 1564861) (lf 1564861)) (node (lf 15101305041) (lf 747682759824424974) (lf 15101305041) (lf 15101305041)) (lf 1157563659344150720)) (node (node (lf 156136825651212) (lf 123154966773776) (lf 156136825651212) (lf 156136825651212)) (node (lf 1613893) (lf 8264961099116549947444) (lf 1613893) (lf 1613893)) (node (lf 136904835899561) (lf 114359611818040) (lf 136904835899561) (lf 136904835899561)) (lf 3211577))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 9371954882630858309662) (lf 1417261) (lf 1417261)) (node (lf 1071978771065159822) (lf 123158187999296) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 136905641205941) (lf 9076861008551869251592) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 112711552868493) (lf 963875879145463872) (lf 112711552868493) (lf 112711552868493)) (node (lf 16443220149) (lf 9150593959243499175976) (lf 16443220149) (lf 16443220149)) (node (lf 2056413) (lf 698136016694919176) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 8707800059272789360708) (lf 1024123) (lf 1024123))) (node (node (lf 3556941843) (lf 783705504831881232) (lf 3556941843) (lf 3556941843)) (node (lf 1548349) (lf 7822230230848925761582) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 140754333843470) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 1843393) (lf 9150341752166807830558) (lf 1843393) (lf 1843393)) (node (lf 1892567) (lf 112162266251316) (lf 1892567) (lf 1892567)) (node (lf 9224444023324234301610) (lf 1062957274601717828) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260741))) (node (node (node (lf 2617434119) (lf 783713199668355102) (lf 2617434119) (lf 2617434119)) (node (lf 3154436111) (lf 783718698971414568) (lf 3154436111) (lf 3154436111)) (node (lf 16309215443) (lf 14362001480) (lf 16309215443) (lf 16309215443)) (node (lf 69826975260759) (lf 1153049057351761932) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 9961448981879765196806) (lf 1144026463994478659) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 93696104730989123407757334) (lf 7822230229749414133804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820749) (lf 1071941932593037320) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345131196) (lf 1153055658985029712) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 47830836371463) (lf 819734301850910736) (lf 47830836371463) (lf 47830836371463)) (node (lf 16980091053) (lf 7896071250339426730030) (lf 16980091053) (lf 16980091053)) (node (lf 16443613413) (lf 882790749182656534) (lf 16443613413) (lf 16443613413)) (lf 3391773)) (node (node (lf 125356406571176) (lf 7084333437505344225310) (lf 125356406571176) (lf 125356406571176)) (node (lf 15772262603) (lf 7822284278442500816950) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930598604) (lf 1130538760359821392) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3539291))) (node (node (node (lf 9740205152083120300036) (lf 810742495423397932) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1071961176664227982) (lf 7822239234749645635624) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269653364884) (lf 136353133035596) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310421687) (lf 7674728322658879438870) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 9346855575561) (lf 16912449603) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558569) (lf 7822284272944942678060) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510338079) (lf 882790748511567884) (lf 6510338079) (lf 6510338079)) (lf 9408965512754617893054)) (node (node (lf 118209782145171) (lf 954842291477479440) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114341567) (lf 9371900848231422787630) (lf 17114341567) (lf 17114341567)) (node (lf 15638257831) (lf 1130511269750145062) (lf 15638257831) (lf 15638257831)) (lf 3309867)) (node (node (lf 100617059360903) (lf 819741998432305182) (lf 100617059360903) (lf 100617059360903)) (node (lf 100344827939109294114897932) (lf 117659958689846) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718383) (lf 1099009161364930670) (lf 17114718383) (lf 17114718383)) (lf 3260777)))) (node (node (node (node (lf 1204357) (lf 3277175) (lf 1204357) (lf 1204357)) (node (lf 15637749897) (lf 9150503881753393463326) (lf 15637749897) (lf 15637749897)) (node (lf 16040730827) (lf 9371864829330008408128) (lf 16040730827) (lf 16040730827)) (node (lf 112434676557187077582389332) (lf 1153012773199069192) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1140957195) (lf 12080021539) (lf 1140957195) (lf 1140957195)) (node (lf 16308953267) (lf 8265060171711282511912) (lf 16308953267) (lf 16308953267)) (node (lf 6510256201) (lf 9372062999808240975958) (lf 6510256201) (lf 6510256201)) (node (lf 66528306077753) (lf 1107999865461932088) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 936828446616682632) (lf 8264898028930557345808) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 2056381) (lf 8265105209906579554348) (lf 2056381) (lf 2056381)) (node (lf 843877) (lf 882790748645785614) (lf 843877) (lf 843877)) (lf 3219847)) (node (node (lf 1288063580368977934) (lf 139647641436176) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 97926681079912863791333380) (lf 7822284277342989189172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117020816129425576) (lf 129752774836280) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3506491))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (node (lf 7315365933) (lf 9298275992726942973982) (lf 7315365933) (lf 7315365933)) (node (lf 53331750395921) (lf 136352327729216) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664330421) (lf 7674485122781442850828) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7527046280383705464964) (lf 1135012667535679552) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339772796951) (lf 138549740404776) (lf 31339772796951) (lf 31339772796951)) (node (lf 2056415) (lf 1130494775062216712) (lf 2056415) (lf 2056415)) (node (lf 2056435) (lf 1153049061109858372) (lf 2056435) (lf 2056435))) (node (node (lf 10182981059645083369476) (lf 95667175669776) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389140541) (lf 9371756733043346669614) (lf 8389140541) (lf 8389140541)) (node (lf 133056612319460) (lf 882790749048438804) (lf 133056612319460) (lf 133056612319460)) (lf 3162383)) (node (node (lf 352291) (lf 6641602572536254922782) (lf 352291) (lf 352291)) (node (lf 5436416069) (lf 8265105214304626065460) (lf 5436416069) (lf 5436416069)) (node (lf 68726792429645) (lf 1130537660042870852) (lf 68726792429645) (lf 68726792429645)) (lf 3457357))) (node (node (node (lf 10134610055) (lf 918821190502998046) (lf 10134610055) (lf 10134610055)) (node (lf 61026049810447) (lf 8264925063722461151272) (lf 61026049810447) (lf 61026049810447)) (node (lf 7852433477) (lf 16912449608) (lf 7852433477) (lf 7852433477)) (node (lf 69826975031351) (lf 140747018272782) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9731956871) (lf 1117009263874179139) (lf 9731956871) (lf 9731956871)) (node (lf 105015642742935) (lf 9150395803058917769260) (lf 105015642742935) (lf 105015642742935)) (node (lf 761933) (lf 1130538755527983112) (lf 761933) (lf 761933)) (node (lf 2089087) (lf 1153055660595642472) (lf 2089087) (lf 2089087))) (node (node (lf 10256777044238822162438) (lf 100065222246416) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592303) (lf 9298023799943902789678) (lf 4362592303) (lf 4362592303)) (node (lf 2007269) (lf 1130531059885998102) (lf 2007269) (lf 2007269)) (lf 3522845)) (node (node (lf 1368103) (lf 95668115193886) (lf 1368103) (lf 1368103)) (node (lf 15772246155) (lf 9298023804341949300790) (lf 15772246155) (lf 15772246155)) (node (lf 9298226494919463764140) (lf 1130533264412213352) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3490145))) (node (node (node (lf 9731907717) (lf 11543085091) (lf 9731907717) (lf 9731907717)) (node (lf 4362461225) (lf 9371765736944066543656) (lf 4362461225) (lf 4362461225)) (node (lf 1761367) (lf 9371909876321398472788) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 1153035863883120662) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 44531361898505) (lf 1144052852273938499) (lf 44531361898505) (lf 44531361898505)) (node (lf 66524816023605) (lf 9298023798844391161900) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101321431) (lf 1044920335097200652) (lf 15101321431) (lf 15101321431)) (lf 141304358969569)) (node (node (lf 118209782145159) (lf 1134986279256653840) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819226783) (lf 9298122879135705120814) (lf 12819226783) (lf 12819226783)) (node (lf 2023655) (lf 1130531060959739942) (lf 2023655) (lf 2023655)) (lf 3244337)) (node (node (lf 1035927981128999046) (lf 9150404802561591132190) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 112713566560397) (lf 136351656640566) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896691) (lf 140753461534830) (lf 16577896691) (lf 16577896691)) (lf 3244397))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 286725) (lf 286725)) (node (lf 7046766631) (lf 105563719991326) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323533) (lf 954868679756546112) (lf 130306155323533) (lf 130306155323533)) (node (lf 16309182643) (lf 7674476113383164837896) (lf 16309182643) (lf 16309182643))) (node (node (lf 1138699) (lf 95662344003630) (lf 1138699) (lf 1138699)) (node (lf 4362444817) (lf 9150449844055423057960) (lf 4362444817) (lf 4362444817)) (node (lf 14430134423) (lf 138552693194836) (lf 14430134423) (lf 14430134423)) (node (lf 9150697582724241866934) (lf 140748628885542) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5435957257) (lf 711647910793822224) (lf 5435957257) (lf 5435957257)) (node (lf 11511308769138242388008) (lf 1116987273641525292) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 14967038111) (lf 1098963530625744908) (lf 14967038111) (lf 14967038111)) (lf 141304224555201)) (node (node (lf 1220745) (lf 9371864802941729341456) (lf 1220745) (lf 1220745)) (node (lf 1441187619047702584) (lf 9371954891426951331886) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13282196222757368004680) (lf 1098969578946330662) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3375413))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 8265105202209998159902) (lf 11745468587) (lf 11745468587)) (node (lf 16040730767) (lf 9298113881832055013440) (lf 16040730767) (lf 16040730767)) (node (lf 139104664576213) (lf 7674728314962298044424) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5167751181) (lf 963870381587324982) (lf 5167751181) (lf 5167751181)) (node (lf 64325255864371) (lf 9298113868637915480104) (lf 64325255864371) (lf 64325255864371)) (node (lf 1549304248956256328) (lf 9372081019704308629600) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 141303956300009) (lf 1108015258624950328) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12013707411) (lf 7527046280379342618640) (lf 12013707411) (lf 12013707411)) (node (lf 1466539) (lf 9150593961442522431532) (lf 1466539) (lf 1466539)) (node (lf 843843) (lf 1130531059349127182) (lf 843843) (lf 843843)) (lf 3514795)) (node (node (lf 14966579351) (lf 6641584558137745408030) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 918833285130944564) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742763) (lf 17181139000) (lf 7315742763) (lf 7315742763)) (lf 3440961))) (node (node (node (lf 1613957) (lf 918813493921603600) (lf 1613957) (lf 1613957)) (node (lf 15906349229) (lf 7084324435803647606824) (lf 15906349229) (lf 15906349229)) (node (lf 15101206673) (lf 954875276826345544) (lf 15101206673) (lf 15101206673)) (node (lf 9150688575524852891828) (lf 1062926485121597452) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 17043571204107) (lf 136347495497795) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424633258023) (lf 7527055302971760164908) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056395) (lf 1130511267736879112) (lf 2056395) (lf 2056395)) (node (lf 14020088513050138345532) (lf 8707908152260916215888) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14295408773) (lf 7822230214356251344912) (lf 14295408773) (lf 14295408773)) (node (lf 8389107757) (lf 7896026214343152943150) (lf 8389107757) (lf 8389107757)) (node (lf 7852630117) (lf 1062934734143586324) (lf 7852630117) (lf 7852630117)) (lf 3162391)) (node (node (lf 12148088965) (lf 8264916051025648255006) (lf 12148088965) (lf 12148088965)) (node (lf 57729259970569) (lf 9298167918430513791028) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639757) (lf 1130531063778312272) (lf 139104127639757) (lf 139104127639757)) (lf 3424597))) (node (node (node (lf 1368199) (lf 1134993975838007326) (lf 1368199) (lf 1368199)) (node (lf 105015105872015) (lf 7084360464600666636328) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704470319301) (lf 9150539935839179931724) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672231) (lf 9076861011850404134926) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 11745222795) (lf 1117010363385823299) (lf 11745222795) (lf 11745222795)) (node (lf 1107989974220161174) (lf 7896026213243641315372) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832804045) (lf 698139315498287116) (lf 14832804045) (lf 14832804045)) (node (lf 115457101795695841518534718) (lf 1153056760912593012) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10671546503) (lf 7822284257551779889168) (lf 10671546503) (lf 10671546503)) (node (lf 8523341879) (lf 11677532206) (lf 8523341879) (lf 8523341879)) (node (lf 7047274535) (lf 1130537656955863062) (lf 7047274535) (lf 7047274535)) (lf 3522847)) (node (node (lf 88859811120682653817520134) (lf 7896017198347805163550) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162629) (lf 1144014369366540342) (lf 59928820162629) (lf 59928820162629)) (node (lf 1648378493627318318) (lf 140753058619496) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3228003)))) (node (node (node (node (lf 548871) (lf 3195253) (lf 548871) (lf 548871)) (node (lf 3825541129) (lf 10603790366) (lf 3825541129) (lf 3825541129)) (node (lf 8707854109071898132676) (lf 1135012667535720512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727329415221) (lf 8559928836122088685576) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5033287691) (lf 11677319203) (lf 5033287691) (lf 5033287691)) (node (lf 1466419) (lf 954855485617012776) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 123159664394326) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440393833) (lf 1153035864956862502) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9731956873) (lf 9150296708473952649232) (lf 9731956873) (lf 9731956873)) (node (lf 516147) (lf 8265060173910305767468) (lf 516147) (lf 516147)) (node (lf 1843297) (lf 140754333827084) (lf 1843297) (lf 1843297)) (lf 9482770506747171569856)) (node (node (lf 1269899) (lf 9371900831738748370960) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 9298276001523035996206) (lf 565315) (lf 565315)) (node (lf 13282196222757367775272) (lf 140748629434406) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3359031))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 15772016811) (lf 123155906297886) (lf 15772016811) (lf 15772016811)) (node (lf 1958111) (lf 9150548936441364922432) (lf 1958111) (lf 1958111)) (node (lf 139104933028053) (lf 8707800026287440527368) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 112711552835723) (lf 918839882200670272) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363716799950966136882) (lf 9150548923247225389096) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1827037) (lf 17181139067) (lf 1827037) (lf 1827037)) (node (lf 136905708437736) (lf 140753863868472) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14161436819) (lf 9150359758868735950864) (lf 14161436819) (lf 14161436819)) (node (lf 2056363) (lf 138550008840236) (lf 2056363) (lf 2056363)) (node (lf 106994141370981130044981282) (lf 1130534357884059662) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529)) (node (node (lf 1843359) (lf 7895963155152276619294) (lf 1843359) (lf 1843359)) (node (lf 125358017388676) (lf 1116991671688036404) (lf 125358017388676) (lf 125358017388676)) (node (lf 15906726059) (lf 1130517868833275972) (lf 15906726059) (lf 15906726059)) (lf 3178821))) (node (node (node (lf 2617319431) (lf 9664225296) (lf 2617319431) (lf 2617319431)) (node (lf 3154468903) (lf 94569274638376) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 14227767368) (lf 14430150867) (lf 14430150867)) (node (lf 69827109511255) (lf 8560226075896518934540) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 25840603750407) (lf 13690830883) (lf 25840603750407) (lf 25840603750407)) (node (lf 93696104730989123407855654) (lf 9297942734051098345516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321741) (lf 1130531058946473992) (lf 6510321741) (lf 6510321741)) (node (lf 141304224653533) (lf 9076861048134287851600) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 30238650327059) (lf 9297969740255699828752) (lf 30238650327059) (lf 30238650327059)) (node (lf 16980123837) (lf 864786790799114286) (lf 16980123837) (lf 16980123837)) (node (lf 16443580645) (lf 747682760361295894) (lf 16443580645) (lf 16443580645)) (lf 3293463)) (node (node (lf 15369412781) (lf 9371720695450234617886) (lf 15369412781) (lf 15369412781)) (node (lf 7047028745) (lf 9372062981116543303732) (lf 7047028745) (lf 7047028745)) (node (lf 139104127590573) (lf 1130534362313244752) (lf 139104127590573) (lf 139104127590573)) (lf 3359067))) (node (node (node (lf 79791760605864921497911300) (lf 864783491727163427) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1071961176664260774) (lf 9297969753449839362088) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470204565) (lf 123158993305676) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775440055) (lf 1153035863748902932) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11745353871) (lf 15033172035) (lf 11745353871) (lf 11745353871)) (node (lf 35737953558581) (lf 9297978762848117375020) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 1130494775330652172) (lf 1826911) (lf 1826911)) (lf 9445881521099734106302)) (node (node (lf 14429642887) (lf 9298023783451228373008) (lf 14429642887) (lf 14429642887)) (node (lf 12953575607) (lf 9298077843139431333934) (lf 12953575607) (lf 12953575607)) (node (lf 16040927463) (lf 91269867438118) (lf 16040927463) (lf 16040927463)) (lf 3309863)) (node (node (lf 127005338443943) (lf 9297969747952281223198) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928551661581) (lf 116560447045686) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718439) (lf 1130537662727225452) (lf 17114718439) (lf 17114718439)) (lf 3178857)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342709) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766217) (lf 7896125284738862252062) (lf 11342766217) (lf 11342766217)) (node (lf 8707854107422429315212) (lf 8265060184905422045248) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329300565) (lf 747672308692598792) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 13624270987) (lf 918833285130903604) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 1134999473396187176) (lf 12148170899) (lf 12148170899)) (node (lf 6510272585) (lf 136353804124246) (lf 6510272585) (lf 6510272585)) (node (lf 66528440295481) (lf 140750642249784) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 114908697043081) (lf 6715371526736136437776) (lf 114908697043081) (lf 114908697043081)) (node (lf 1548467) (lf 116559775957036) (lf 1548467) (lf 1548467)) (node (lf 17248821469) (lf 1130494775464869902) (lf 17248821469) (lf 17248821469)) (lf 3162371)) (node (node (lf 1279072875734794252) (lf 9150593946049359642640) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 46734412161093) (lf 100067638165556) (lf 46734412161093) (lf 46734412161093)) (node (lf 136355080093924) (lf 138002668585016) (lf 136355080093924) (lf 136355080093924)) (lf 3277113))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 3020251149) (lf 136350046027806) (lf 3020251149) (lf 3020251149)) (node (lf 1712209) (lf 9150593972437638709312) (lf 1712209) (lf 1712209)) (node (lf 136905641074869) (lf 1153052355618258952) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 112711552835717) (lf 1008911876090232867) (lf 112711552835717) (lf 112711552835717)) (node (lf 16443154581) (lf 9298167911833444024360) (lf 16443154581) (lf 16443154581)) (node (lf 1810587) (lf 698139315229851656) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 9002947964452679057476) (lf 1040507) (lf 1040507))) (node (node (lf 3556941829) (lf 7527055287578597376016) (lf 3556941829) (lf 3556941829)) (node (lf 4362575925) (lf 7896017207143898185774) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 747682760227078164) (lf 1925351) (lf 1925351)) (lf 3326217)) (node (node (lf 15101075601) (lf 9297915704756752678942) (lf 15101075601) (lf 15101075601)) (node (lf 1761415) (lf 9150503893848021368884) (lf 1761415) (lf 1761415)) (node (lf 1941613) (lf 1130533261996294212) (lf 1941613) (lf 1941613)) (lf 3293509))) (node (node (node (lf 9597689991) (lf 810734798842003486) (lf 9597689991) (lf 9597689991)) (node (lf 7449468967) (lf 7527055300772736909352) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 1144031961552699464) (lf 14430134419) (lf 14430134419)) (node (lf 69826975260727) (lf 9076861010750892507148) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 96216999387275) (lf 963886874261880899) (lf 96216999387275) (lf 96216999387275)) (node (lf 100617327796375) (lf 7896017206044386557996) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369941) (lf 1130534357481406472) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345000124) (lf 1153056758496673872) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 47832447049751) (lf 7527091316375616405520) (lf 47832447049751) (lf 47832447049751)) (node (lf 1135012671898681516) (lf 8265006131814288850990) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15906676933) (lf 1130511268676403222) (lf 15906676933) (lf 15906676933)) (lf 3440925)) (node (node (lf 125355869667460) (lf 783713201413275678) (lf 125355869667460) (lf 125355869667460)) (node (lf 13758980235) (lf 7896071254737473241142) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930598572) (lf 140751448268880) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3318163))) (node (node (node (lf 9731907719) (lf 918828887084392492) (lf 9731907719) (lf 9731907719)) (node (lf 8781505959233624260750) (lf 8264961092519480180776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098995421161226388) (lf 138552156323916) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 135805995245751) (lf 1153029266813255702) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1140973581) (lf 17046683683) (lf 1140973581) (lf 1140973581)) (node (lf 66524816023607) (lf 8265006130714777223212) (lf 66524816023607) (lf 66524816023607)) (node (lf 8523604055) (lf 1130511268005314572) (lf 8523604055) (lf 8523604055)) (lf 141304359002361)) (node (node (lf 100615985488007) (lf 1008885487811231760) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819292335) (lf 8265105211006091182126) (lf 12819292335) (lf 12819292335)) (node (lf 16577847527) (lf 936839992360697894) (lf 16577847527) (lf 16577847527)) (lf 3326251)) (node (node (lf 127005875364007) (lf 7822239229252087496734) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 123157516910646) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144045712696983726) (lf 1130537662861443182) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3342711) (lf 1138823) (lf 1138823)) (node (lf 127554691580040) (lf 116558836432926) (lf 127554691580040) (lf 127554691580040)) (node (lf 14027415695) (lf 7896161332227578953792) (lf 14027415695) (lf 14027415695)) (node (lf 112434528969722038816768052) (lf 936823494652919816) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5167489035) (lf 12080144436) (lf 5167489035) (lf 5167489035)) (node (lf 16308920467) (lf 112161460944936) (lf 16308920467) (lf 16308920467)) (node (lf 8120967253) (lf 136354475212896) (lf 8120967253) (lf 8120967253)) (node (lf 8121131065) (lf 140751447654456) (lf 8121131065) (lf 8121131065))) (node (node (lf 1204243) (lf 92368640737296) (lf 1204243) (lf 1204243)) (node (lf 1564851) (lf 117659287601196) (lf 1564851) (lf 1564851)) (node (lf 876645) (lf 1130511268139532302) (lf 876645) (lf 876645)) (lf 3227907)) (node (node (lf 1288081172555022350) (lf 9298275985030361579536) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 97926681115941660810297348) (lf 7896071253637961613364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136355080093864) (lf 138004547862584) (lf 136355080093864) (lf 136355080093864)) (lf 3522875))) (node (node (node (lf 1155205) (lf 810727102260609040) (lf 1155205) (lf 1155205)) (node (lf 7315234829) (lf 9372062969021915398174) (lf 7315234829) (lf 7315234829)) (node (lf 53331750363153) (lf 138551351017536) (lf 53331750363153) (lf 53331750363153)) (node (lf 134705544077493) (lf 1152999579327774732) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 918828891648401546) (lf 116553870278723) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65424767508531) (lf 139649252048936) (lf 65424767508531) (lf 65424767508531)) (node (lf 1826971) (lf 85221278416904) (lf 1826971) (lf 1826971)) (node (lf 2056427) (lf 9076861041537218084932) (lf 2056427) (lf 2056427))) (node (node (lf 12147925139) (lf 9150368766067990708240) (lf 12147925139) (lf 12147925139)) (node (lf 4094074925) (lf 7084369475098456277038) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 1130511268542185492) (lf 1876069) (lf 1876069)) (lf 3211535)) (node (node (lf 417827) (lf 7084324430306089467934) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 117659824472116) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792429613) (lf 1130538759554515012) (lf 68726792429613) (lf 68726792429613)) (lf 3178833))) (node (node (node (lf 11208351879) (lf 954849988058832926) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 95668786282536) (lf 61026049777679) (lf 61026049777679)) (node (lf 5704818709) (lf 17046683720) (lf 5704818709) (lf 5704818709)) (node (lf 113038991888536552793096246) (lf 7674728318260832927758) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 96217938927759) (lf 1135023662652096579) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802505322663) (lf 9297969755648862617644) (lf 135802505322663) (lf 135802505322663)) (node (lf 1024093) (lf 140747891343368) (lf 1024093) (lf 1024093)) (node (lf 14093884496544902529118) (lf 1153056760107286632) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256777044239291965446) (lf 9150404794865009737744) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362592287) (lf 9371810776238875213870) (lf 4362592287) (lf 4362592287)) (node (lf 1876165) (lf 1062934734277804054) (lf 1876165) (lf 1876165)) (lf 3359007)) (node (node (lf 30239724216359) (lf 9150368773764572102686) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 9371810780636921724982) (lf 1679437) (lf 1679437)) (node (lf 1135037413527748780) (lf 1071984265065775208) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3514795))) (node (node (node (lf 92918464454789) (lf 1116987273641295907) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154452497) (lf 864783492264230952) (lf 3154452497) (lf 3154452497)) (node (lf 7986667543) (lf 123159530176596) (lf 7986667543) (lf 7986667543)) (node (lf 135805189939383) (lf 1153049058022850582) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5435957263) (lf 6346391609265000529936) (lf 5435957263) (lf 5435957263)) (node (lf 66524279119913) (lf 9371810775139363586092) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843423) (lf 1130531059214909452) (lf 1843423) (lf 1843423)) (lf 141304358969537)) (node (node (lf 7896026205551422750854) (lf 1143993478645612560) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325167) (lf 9371909855430677545006) (lf 17114325167) (lf 17114325167)) (node (lf 16577781927) (lf 1062940781927301158) (lf 16577781927) (lf 16577781927)) (lf 3309873)) (node (node (lf 1035927981531652230) (lf 9371765731446508404766) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323589) (lf 138550679928886) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662547) (lf 140753864188020) (lf 16443662547) (lf 16443662547)) (lf 3309933))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 548869) (lf 548869)) (node (lf 31338833174537) (lf 9298023791147809767454) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306960629957) (lf 963875879145504832) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224480056519836713138) (lf 1152998479547695112) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1006739467) (lf 918829986596020270) (lf 1006739467) (lf 1006739467)) (node (lf 4362412049) (lf 9298023796645367906344) (lf 4362412049) (lf 4362412049)) (node (lf 135804116164759) (lf 139652204838996) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372063017957162926262) (lf 7674728331454972461094) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 79724190736521) (lf 7526983229984559317008) (lf 79724190736521) (lf 79724190736521)) (node (lf 516157) (lf 1135001672419442732) (lf 516157) (lf 516157)) (node (lf 2089183) (lf 1130537656284774412) (lf 2089183) (lf 2089183)) (lf 141303956119745)) (node (node (lf 10067542152) (lf 116557896908816) (lf 10067542152) (lf 10067542152)) (node (lf 17248559295) (lf 136351119769646) (lf 17248559295) (lf 17248559295)) (node (lf 13282196222757368004648) (lf 1130537658029604902) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3391797))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 117658348077086) (lf 11611234443) (lf 11611234443)) (node (lf 1958091) (lf 9371900858127027437632) (lf 1958091) (lf 1958091)) (node (lf 139104664576181) (lf 8560172030501967134728) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 81000834017446539126980612) (lf 12214255651) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987412501) (lf 9371900844932887904296) (lf 64324987412501) (lf 64324987412501)) (node (lf 778333) (lf 138555109113976) (lf 778333) (lf 778333)) (node (lf 141303956283625) (lf 140753326932024) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161191059) (lf 7822194185559232315408) (lf 14161191059) (lf 14161191059)) (node (lf 1466523) (lf 9298167914032467279916) (lf 1466523) (lf 1466523)) (node (lf 876611) (lf 1062934733740933134) (lf 876611) (lf 876611)) (lf 3547567)) (node (node (lf 8191210140077751713934) (lf 7084306415907579953182) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377182341) (lf 954862082686779444) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449960523) (lf 17180876856) (lf 7449960523) (lf 7449960523)) (lf 3506497))) (node (node (node (lf 1105927) (lf 954842291477438480) (lf 1105927) (lf 1105927)) (node (lf 15906218125) (lf 7527046293573482151976) (lf 15906218125) (lf 15906218125)) (node (lf 123159329734800) (lf 13690830920) (lf 123159329734800) (lf 123159329734800)) (node (lf 9298262528114529304756) (lf 140746884055052) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 17043571204103) (lf 138546787188803) (lf 17043571204103) (lf 17043571204103)) (node (lf 65424633258007) (lf 7822203208151649861676) (lf 65424633258007) (lf 65424633258007)) (node (lf 1663131) (lf 936833943771676680) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 9003056057440805912656) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14295670933) (lf 8264952072126085890064) (lf 14295670933) (lf 14295670933)) (node (lf 1024061) (lf 8264961095818015064110) (lf 1024061) (lf 1024061)) (node (lf 7315693637) (lf 1130533258775068692) (lf 7315693637) (lf 7315693637)) (lf 3211543)) (node (node (lf 15369412777) (lf 94568603549726) (lf 15369412777) (lf 15369412777)) (node (lf 7047094345) (lf 136351522422836) (lf 7047094345) (lf 7047094345)) (node (lf 139104127639725) (lf 1062963871671484496) (lf 139104127639725) (lf 139104127639725)) (lf 3359063))) (node (node (node (lf 1122313) (lf 783718697226534947) (lf 1122313) (lf 1122313)) (node (lf 131404458746023) (lf 7822230227550390878248) (lf 131404458746023) (lf 131404458746023)) (node (lf 117112149942421) (lf 8265105227498765598796) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204444672215) (lf 7674728321559367811092) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 96217938911367) (lf 1135024762163740739) (lf 96217938911367) (lf 96217938911367)) (node (lf 1107986125593821334) (lf 8264961094718503436332) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980353237) (lf 1130484879725854732) (lf 16980353237) (lf 16980353237)) (lf 141304358953199)) (node (node (lf 12282224791) (lf 8265006115321614434320) (lf 12282224791) (lf 12282224791)) (node (lf 4228243487) (lf 1135002771931070510) (lf 4228243487) (lf 4228243487)) (node (lf 7986864231) (lf 1130538756467507222) (lf 7986864231) (lf 7986864231)) (lf 3162407)) (node (node (lf 88859811120685952352403462) (lf 8264952079822667284510) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 8265060179407863906358) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718443) (lf 140754334580840) (lf 17114718443) (lf 17114718443)) (lf 3260771)))) (node (node (node (node (lf 155659) (lf 3228021) (lf 155659) (lf 155659)) (node (lf 7046897705) (lf 1116979577060130846) (lf 7046897705) (lf 7046897705)) (node (lf 8117504253868195217548) (lf 1144019866924679232) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727597867093) (lf 1152999579059339272) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9597722763) (lf 11677491246) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 963862685005971496) (lf 3691421747) (lf 3691421747)) (node (lf 6510272597) (lf 9150593984532266614870) (lf 6510272597) (lf 6510272597)) (node (lf 8121147509) (lf 1153049059096592422) (lf 8121147509) (lf 8121147509))) (node (node (lf 114908697059465) (lf 9297870661063897497616) (lf 114908697059465) (lf 114908697059465)) (node (lf 1007679) (lf 112161729380396) (lf 1007679) (lf 1007679)) (node (lf 1585320401457348688) (lf 698140415144149006) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1157564759124213952)) (node (node (lf 156136825323532) (lf 117657408552976) (lf 156136825323532) (lf 156136825323532)) (node (lf 614467) (lf 9372080992216517935150) (lf 614467) (lf 614467)) (node (lf 13282196222757233557544) (lf 107762541953080) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3424567))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 15771984011) (lf 9150593953745941037086) (lf 15771984011) (lf 15771984011)) (node (lf 1826959) (lf 9298122889031309770816) (lf 1826959) (lf 1826959)) (node (lf 139104933028021) (lf 1153035862943596552) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 95117487743109) (lf 954868679756480547) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593337364) (lf 9298122875837170237480) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810643) (lf 698134917183275016) (lf 1810643) (lf 1810643)) (node (lf 140754200477928) (lf 140753998102584) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 7748434236364146507923) (lf 9297933711458680799248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056347) (lf 139649520484396) (lf 2056347) (lf 2056347)) (node (lf 1892581) (lf 1130537656418992142) (lf 1892581) (lf 1892581)) (lf 3227913)) (node (node (lf 1581201) (lf 8264898036627138740254) (lf 1581201) (lf 1581201)) (node (lf 125358554259588) (lf 1135006070465953844) (lf 125358554259588) (lf 125358554259588)) (node (lf 16040943819) (lf 1044942876092203076) (lf 16040943819) (lf 16040943819)) (lf 3195205))) (node (node (node (lf 1543626759) (lf 1116971880478695440) (lf 1543626759) (lf 1543626759)) (node (lf 3154468879) (lf 9150359772062875484200) (lf 3154468879) (lf 3154468879)) (node (lf 16309199059) (lf 1135023662652096584) (lf 16309199059) (lf 16309199059)) (node (lf 69827109511223) (lf 8707800028486463782924) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 81604190059559036492267526) (lf 13690830915) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93696104730989123407855638) (lf 9371729710346070769708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402717) (lf 1062934733338279944) (lf 8389402717) (lf 8389402717)) (node (lf 139104664527069) (lf 1153052360450097232) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 47830836371475) (lf 9371756716550672252944) (lf 47830836371475) (lf 47830836371475)) (node (lf 12685058221) (lf 7527136368864564609070) (lf 12685058221) (lf 12685058221)) (node (lf 15638241477) (lf 1130494776001740822) (lf 15638241477) (lf 15638241477)) (lf 3326231)) (node (node (lf 15369347205) (lf 6641611579735509680158) (lf 15369347205) (lf 15369347205)) (node (lf 12175328511995280900106) (lf 864791188845625398) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 130307497500845) (lf 1098992668690514000) (lf 130307497500845) (lf 130307497500845)) (lf 3391835))) (node (node (node (lf 9740205152082650513412) (lf 864783491928686632) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071952929991475342) (lf 9371756729744811786280) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269653364932) (lf 9150593979034708475980) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775308983) (lf 9076861015148939018260) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 6420178585566483398790) (lf 1135030259721961507) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772813353) (lf 864785691287486508) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338135) (lf 85221546852364) (lf 6510338135) (lf 6510338135)) (lf 9445881521099733975230)) (node (node (lf 14429905047) (lf 9371810759746200797200) (lf 14429905047) (lf 14429905047)) (node (lf 12953575599) (lf 116559910174766) (lf 12953575599) (lf 12953575599)) (node (lf 16577798375) (lf 137999849816102) (lf 16577798375) (lf 16577798375)) (lf 3326247)) (node (node (lf 100616656707719) (lf 9371756724247253647390) (lf 100616656707719) (lf 100616656707719)) (node (lf 100344237589254090412032012) (lf 9371900852629469298742) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203773452463) (lf 1108015261108060268) (lf 140203773452463) (lf 140203773452463)) (lf 3211625)))) (node (node (node (node (lf 1106053) (lf 3162487) (lf 1106053) (lf 1106053)) (node (lf 15637749927) (lf 8265060166213724373022) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898083468) (lf 112163071557696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329300533) (lf 7674593206973476683784) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7453250302387237781643) (lf 963869282075697204) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 1144006672785145896) (lf 16308936883) (lf 16308936883)) (node (lf 8120967255) (lf 138552827412566) (lf 8120967255) (lf 8120967255)) (node (lf 8121147449) (lf 1044949469739221048) (lf 8121147449) (lf 8121147449))) (node (node (lf 14026940557) (lf 756683907067609104) (lf 14026940557) (lf 14026940557)) (node (lf 1548459) (lf 9150539918246993887276) (lf 1548459) (lf 1548459)) (node (lf 17248821457) (lf 85221681070094) (lf 17248821457) (lf 17248821457)) (lf 3187075)) (node (node (lf 1302559) (lf 136349106503696) (lf 1302559) (lf 1302559)) (node (lf 97926681115943860034904130) (lf 864790089333997620) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1117020816129425576) (lf 127553751547960) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3359035))) (node (node (node (lf 1122437) (lf 3441023) (lf 1122437) (lf 1122437)) (node (lf 7315234859) (lf 138549069316126) (lf 7315234859) (lf 7315234859)) (node (lf 53331750395977) (lf 9298167925027583557696) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664461525) (lf 1153055654153191432) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 774698310208405636) (lf 12885426211) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098981675319574676) (lf 9371954888128416448552) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1827027) (lf 698140414741495816) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 1153035866970128452) (lf 2072827) (lf 2072827))) (node (node (lf 5704425477) (lf 7822203192758487072784) (lf 5704425477) (lf 5704425477)) (node (lf 4362575917) (lf 8264952088618760306734) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 1130494775867523092) (lf 1990887) (lf 1990887)) (lf 3195149)) (node (node (lf 123158188507280) (lf 9371702681051725103134) (lf 123158188507280) (lf 123158188507280)) (node (lf 1892487) (lf 8265096207105371308084) (lf 1892487) (lf 1892487)) (node (lf 68726792478797) (lf 1071964473856475204) (lf 68726792478797) (lf 68726792478797)) (lf 3342661))) (node (node (node (lf 11208302727) (lf 864777994370547742) (lf 11208302727) (lf 11208302727)) (node (lf 7449468943) (lf 7822203205952626606120) (lf 7449468943) (lf 7449468943)) (node (lf 1089988771796639890) (lf 15033172040) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69826975162455) (lf 7674512145478718750734) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 9731956875) (lf 14227767331) (lf 9731956875) (lf 9731956875)) (node (lf 135801968418983) (lf 8264952087519248678956) (lf 135801968418983) (lf 135801968418983)) (node (lf 761941) (lf 1098963530357309448) (lf 761941) (lf 761941)) (node (lf 9445872513899808129212) (lf 9076861061328427384936) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10256632915856606773254) (lf 7822239221555506102288) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 105564793733166) (lf 1564735) (lf 1564735)) (node (lf 1941733) (lf 936833944711200790) (lf 1941733) (lf 1941733)) (lf 3473693)) (node (node (lf 125356406538372) (lf 7822203200455068467230) (lf 125356406538372) (lf 125356406538372)) (node (lf 1925323) (lf 8265006136212335362102) (lf 1925323) (lf 1925323)) (node (lf 1067481769849749676) (lf 140751448006736) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3375457))) (node (node (node (lf 92918464454791) (lf 963864884028997667) (lf 92918464454791) (lf 92918464454791)) (node (lf 4362461229) (lf 100066832859176) (lf 4362461229) (lf 4362461229)) (node (lf 9003002017000365523092) (lf 139651667968076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310323415) (lf 8560226081394077073430) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 44531361898509) (lf 17046683715) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524279136297) (lf 105564659515436) (lf 66524279136297) (lf 66524279136297)) (node (lf 6376054815) (lf 936833944040112140) (lf 6376054815) (lf 6376054815)) (lf 141304359002337)) (node (node (lf 118208171532423) (lf 9664266256) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292319) (lf 117659421818926) (lf 12819292319) (lf 12819292319)) (node (lf 1958119) (lf 1130517866820010022) (lf 1958119) (lf 1958119)) (lf 3178801)) (node (node (lf 819750800968704134) (lf 8264961087021922041886) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114912724082829) (lf 9150593966940080570422) (lf 114912724082829) (lf 114912724082829)) (node (lf 1990771) (lf 1108016360619688046) (lf 1990771) (lf 1990771)) (lf 3342697)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 9150539910550412492830) (lf 1400875) (lf 1400875)) (node (lf 1827025) (lf 8265096213702441074752) (lf 1827025) (lf 1827025)) (node (lf 139104933028083) (lf 1044909887320424456) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3020038157) (lf 1135006070465912884) (lf 3020038157) (lf 3020038157)) (node (lf 1089971177462849682) (lf 7896161319033439420456) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8120868937) (lf 138553498501216) (lf 8120868937) (lf 8120868937)) (node (lf 8121032761) (lf 1099005860212703288) (lf 8121032761) (lf 8121032761))) (node (node (lf 1543675923) (lf 9371702673355143708688) (lf 1543675923) (lf 1543675923)) (node (lf 1564843) (lf 9298122878036193493036) (lf 1564843) (lf 1564843)) (node (lf 827459) (lf 936833944174329870) (lf 827459) (lf 827459)) (lf 3260675)) (node (node (lf 1288081174635470870) (lf 9372062961325334003728) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 97926681115943859833552900) (lf 8265006135112823734324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136355080077480) (lf 138004682096696) (lf 136355080077480) (lf 136355080077480)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 819734301515366416) (lf 13221601413) (lf 13221601413)) (node (lf 11611234445) (lf 9372080983420424912926) (lf 11611234445) (lf 11611234445)) (node (lf 1513254010118275088) (lf 139650862661696) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 9298276040563618513108) (lf 1153003977374351372) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 918828891447050372) (lf 117653516124227) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772698647) (lf 9298275998224501112872) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728715) (lf 74775045537800) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 1153052359644790852) (lf 2072701) (lf 2072701))) (node (node (lf 14295408787) (lf 9297942718657935556624) (lf 14295408787) (lf 14295408787)) (node (lf 499765) (lf 819750794525327406) (lf 499765) (lf 499765)) (node (lf 7315726437) (lf 1130517865612050452) (lf 7315726437) (lf 7315726437)) (lf 3244303)) (node (node (lf 12148121769) (lf 774706002158518302) (lf 12148121769) (lf 12148121769)) (node (lf 44535120437257) (lf 9371909858729212428340) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792233005) (lf 140750642962500) (lf 68726792233005) (lf 68726792233005)) (lf 3244369))) (node (node (node (lf 1171591) (lf 10603487262) (lf 1171591) (lf 1171591)) (node (lf 96218744414351) (lf 9150368779262130241576) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852433429) (lf 1144052852273938504) (lf 7852433429) (lf 7852433429)) (node (lf 140204444672243) (lf 1153029266276384782) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11745239183) (lf 1144030862041055299) (lf 11745239183) (lf 11745239183)) (node (lf 135801968320663) (lf 9371756731943835041836) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 140746616168456) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902529086) (lf 9076870070726705397868) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10671546515) (lf 9371765723749927010320) (lf 10671546515) (lf 10671546515)) (node (lf 8523358271) (lf 918829986596061230) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 1130533258909286422) (lf 1892455) (lf 1892455)) (lf 3408159)) (node (node (lf 88858040197222780681601030) (lf 9297942726354516951070) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921869) (lf 963870381587365942) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 1130534363923857512) (lf 1957999) (lf 1957999)) (lf 3539297))) (node (node (node (lf 11342520453) (lf 1135001672419401772) (lf 11342520453) (lf 11342520453)) (node (lf 4362461201) (lf 7896071247040891846696) (lf 4362461201) (lf 4362461201)) (node (lf 65426781003799) (lf 9150593983432754987092) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372063017957968363734) (lf 9076861016248450646038) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1140957193) (lf 6420178585559972954128) (lf 1140957193) (lf 1140957193)) (node (lf 66524816023593) (lf 918828887084433452) (lf 66524816023593) (lf 66524816023593)) (node (lf 17114603743) (lf 1062934733606715404) (lf 17114603743) (lf 17114603743)) (lf 141304358772929)) (node (node (lf 1237141) (lf 7822338300747308433424) (lf 1237141) (lf 1237141)) (node (lf 17114325151) (lf 123156980039726) (lf 17114325151) (lf 17114325151)) (node (lf 1892519) (lf 1130533259983028262) (lf 1892519) (lf 1892519)) (lf 3195187)) (node (node (lf 1384489) (lf 7527136360068471586846) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 139650191573046) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662515) (lf 140753863925876) (lf 16443662515) (lf 16443662515)) (lf 3162479))))))
set_option maxRecDepth 524288 in
private def p35245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41660b782e6801f003c068505780860ebc1d6846b20a93e362788f8c8ff3208c3fc505587a21322829c54908c21872828c0d10e77208439d480190322002827c23d0a8e0fb42e1504d9f760a2a825c5e5100f1dbc3cf88068f2f20cc3cb8310a09315c43215047837203e412980711f8e077a822c11f08ba00c409d50198372080c80c504389fa1462820c5fb0cfd01ce2a58072a07f3ff4068503d8102254a23cc66f05cd11d623a84af08f140ee192826a9f773eec3b3474590421d1281cc2c30cb91486290851b206f0afc0f24fcf87a210ca3e4c1b91f9d1ebe3d7845d10461f2425245c38b46170a81ac11f02b540ce22884c8a063152c817c03f08160eb2816c40907f61322815c483099140a628084c8a04f00ec05c481d8ae6165a16ec65f0a750b5e16b82dd06611f8e3cf881c8f6b208c3f1852c8e471c8c3da48179042205a7e7c56b1f9d01ce2d485d680e301c40008072a027404c2e950258bf61b2431f502389160ee2810c7530ebd407e11683309f873f0c3d7501d805640427e4c1b9057e3f24038501984a6078a3fbc7f70edd3ffe2b282bf0d3e3ffc7de90189fb315d43738fd9203714e42fa50198a7e162a80bc25503c540562ea90138a7218fa808c38d0a92116c1ce500f8086061a806c44d0919402e2fd85590a75402622e839ca00f00ac03747f78f3e1fdc2c350058faa1cca801c57b05d301641dc42e785ce0c7417450018066041c05d4fff83723fea7fec7690e7f206439f4ffb8aca014c0f24ff98372047c15f81e502b63fde3b5874b90061d2a7fac6b509e20dac3708ff39de2067a79ec0651e793d360b48505091919261be8f4c8c87153c2ca45dd8c9214cc32145d98bba14c42ec4ff18aba07627f7c46709913fae04780b69fd30dd41704e999d323fa47f54fed8a5e14c42fa4feb9d323a5a7f4c69d1d8d3f9e3cf87f69e4f15547934e998d3e1a6474c4fe5811e03ba05dc08f01751a1e35c86b70e191a0e34185370d0d3f8e2be81fc9fc30dbc7a84fdf89be13841d84fdd90761e7618887ab0f393f6e16788370f1f207c3c74fd98aea1b9c3404fd7811e02e27eac18d01713f4e2278606901b208c4064fd1844e008a7e7c2c103c93aae34c869f1d55204640188109f9b0a4c1984fcb8af214ea7e4c1e51f8f1ea43954fc580aa3ea24a6cfc5129a183c4a24fc58c22184c4c54fc390461cb27e0c7f10ef720643bd4fbf8b12078c7dec7a90fd91f063ea87c09f7720843bb4fb9844a09aa3e2c82b103e1f127dbc039075d3ed629d86bb0c0213227d9c56d0b2d0e6e1c6839a9f6312d4263840e8d831acc1a086c09f5b1aec7d64faf871a150c1de839a9f5b17f42644fab8a860f042c54fa9844a024c0774fa78c761b527d2c1690a0a069a060c50b06fe1bc205ec0bd003203027d1c6b90a0619ec3774fa18c6e189429d4f9f868a16fc3624f9b8fb61f743d346d78d720dcc27f86ff0dde15d41a684e30dae12a62d48f9087e713fc7cd43f187e212a41f94f9d8d6e139c31686d89f371ae437f8f9986e61bc27cbc45f03213e5627486d69f270f5c35e85070bce1bc418f85b29f231adc36a86d70bf6154c29d471b80860eaa38cc0150e361c627c7c6b90cbe1bbc25b86069f1b143c3718f8b90621f5a7c4c37d0de53e1e2a783a89f0b15447c1c2170b313e062b0858c9eff0de43764f7d85ca1234149844d02913dee232846909913de628681b684bf024c12f80ee9eef0a6c1984f7589ca104a7b9c6350d593dc62b883b89d930a4c1714e9b9d923a5c3498e9a9d931a7c34b8ec88de71ae4379479590061e527b7c04500453db622684c89ed71394264474190461d023ffc8210ffd204e1a481b68e471c8c4094f698832107c24284c89a5b34b469584c89ecf157402283ac9ecb1f543da4f37824a0cc204bc18d012d1f2e40187ca8ebb3cdc3ae4f6389c20f44220840e9ec30ac42ad85ff0c8d3d7e0e080229eb3108c7ac4f579eae1d727aec5df04e11ca63ae87291eb71f5c2874f59884209c27abc8330fad3d5609f814500453d4e0768f51844a09c27a7c4e508e13d3635c85070be61bc27a5c57f03f93d263d8873990321ce27a3cc6d0dee31d23a1c8030e851fee40c87fa9e8b17ec31f4f43993e17445914f418d6e1b5a79fc8230f5d3cf62bf81fa8f8f20cc3e34f3b8ea61f6279cc8270fb13cde41988249e6b13a420a4f3386963c4a798c4a30f5e208c3e44f2f8f12207c3aa46ed8d721bb2796c7af10461fba795c35f06d22d32794c61106821b0a793c5a90ba93c963c4881f10553c8e112826c9e4315bc2ca459f8a5e1a022cec59d0a5e167a78fc331051a0ab278ec72510593c6e04c85b51e253c662ba86809e2f20c44124f09867e3c22175c2eb1e2b0c9413a4f13844a0922788c977050a2c0a787c3d509913c3614389769e171adc1a985d10db13be63598ef89e131acc26e86110d853c1e77d83849e0b1e8c3a9c8290ea51e1e41487869e0704c430484729e030a4c77fc225069e0cc277ec4dd03213bee41387a29df3137436147e18ab20eba3d4c8210ecd1c9e39387a88e2f1c5c3f0852c9def113423948279052209a77ac7a11de720cc3ae4ef190721d8e3ee8762906320cc4184eef81320922776c83110661e82392c7250eb13bae268833903213ba6279835d033d3b9e2d9832b0991) (ReplayFast.packedGroup 6 0x3a9415f81df0ed61d2c81a90e88a3b01645388e651be237bc2c0851d0aca15847488edf21f63a9434f88210a02108476683c701fa163c4bc908b0d5a11a475e451d9cfe29c4732804f220e14748828e90a1171fbc79f91008a3b11ec02c8e6504a608140f1906f0ed21ea476f88010fda4354845851d0932200a883ce7f220a3a4410281851cde3fe4752510580b220fc72a80332207085404151018fa243a2865c69f1d4929c641f8e55006601545388082a06f0a641724a71907e29c472a50338ada1652538ce7f03fe023c02a8df11bde085410d8ea51d223b5c0298565206e1a7c3d487ed1f563af42ae8f6f1f6e10a42178f6709ca40ca41fce7f107e399487f9101042a086c7528e9105ce3b5c53883c72195440608190caa1ff015487ec037010543ee1078ea4a1f315cc2a890f783f607e40eb8f0103a943d62ae81d6907f20fc87450f3863e092241fc02d1cfe047c07a8087009e00dc8758ea51cfe07fc10a821b1d220b9c76b82bf0aca20fa878c55d03a943be018838d023e208c82250ed8a023f3a875c059010543a60c28e6ea197108c76650098aca402220bc5650416078a208c4110962105a4c8c031219520a64c88995091e2622134c2691051055e08f8156a1cf187c29d50e58a3a4352871c57d03f1438614d8fd2a1bf098419850dd845a14ea86dc4b7097e10ca86cc47d0cb9435e3f78584a1ab095c2f250d38a6a174a868c509034d3d262a38087005e08f40538f490735433e2b6854b0b2d43361f28faea07b40f421f50cb88ba0e6280ac6a7202943261e8840ca18f0de419850c588120ec2861c53f0b0943060299036a17f1e643a847af8f5e1f4285ec4df08e140268048ffca0eb17ec3509074a1773cfc85cc7ef0b1d42de0a0812ea16b150434d858a9f4f00bc7d350b38a920e7239ec73d01a142c62848377034d42be12981e2a15b1e5400a50ab805a1c7638e80d0a15300e47dfc54f0759034e7df80d29067094c41950a7a07e077a852c43321470f44850c09101711d063a08746a13f086402b8082a13b15bc3519040a137256c0aa898ea133146c1cd471d8e7e1c7284bc3d1081d40f63df87b094e30afc104903d14e1163e2c7851b0b1942560438718a10b1554841446d88da1f8283cc0591ee141ae2b68598a08f142c0d3502587aa025a175c37505d520fe0dc883f03ca1c843b650198a961662804cfbd1f913ffe3d083849ffb0144129856503c53f262a185889f7f3ff40ef4fa787ce3eba7cfc6b10bf61aba7cbc5410d36163a794c55507593b9e1ec8022906703447fe81e2905315e40fc45878a7e161a411c743002920862bf83b8903f032c38c481b89a23e5a40cc203208d20261038fc8900715947df47eb8a7e42123f4c57520f11f9e1048ffe8fcb1af477347dd809241aa3edc04d2031148602985208fab1acc7cf46d78d6e3e9a1f9c6d707e51b1e35986c6872f0e341cb4399871a0e621cfc38d073d079e0dc81e683bf06e40ef41e38372078a0f0c1b903c11b7e35a86de8dcb1ad437246e18d6a1b8236ec6b50db91f4e3598f288d871acc36146c58d661b12371c6b50dc51f461e090088f571a8481247658f561d923adc7ab0eb51e0e3ee87828f3f1f743ed471f8f3e1c7a39ac79f0e690f3e3ea83ce8e431f54390474d8faa1d323ddc8090f751e2640f87888f0320a43c0477f90521dfa3ccc8330f311e36419878c8ee7200c3b947cf9006206a3dfc8190f7d1dd641187748ee3208c3b8473790461cda38ac8210e2914b63f5852c8f9b1fa429647b98fce14b23cdc7e50a5912ae3e984aa8f331f3425547838fa212aa3c0c7cf09550f3e3dc83ce86231e6c188477f8f320c42148c78305211dd63bf82908ee71e0414842238ee6088a3b8c77104451c7e3ba8222802b1c7c00a471d8e3a005238ac71500291c863908014a02b1b242a99014a12714e42ea4fd38d763f4a7d2c1891f493e5635b8f949f331ae47cc4f858ae63e1212fc05d04bd04be0c5812e8c0f1aec30346eb8d721baa377c6b90ddd1bc635c86f08b671af42d946d58d6e1b52369c6b70da51b4635b86d0834f06240d346d98d6e1b6277cc3471df140ae283902aa04715ec8114fa386f23e8a060c6b901813d2e0328f4a9e1713a4785509187fe0eb2847c325063e0b8a846c15f00451f8e1e087e2a117161c28e85e4a1131c44316870e9ff712c42194469807215647db83ad08d2119482a4ff780a606e481a8ff71ff5402601890089f7f08147df50878b52174a817c555205d3c061ba8f008eb31d6418887dd0f3542161078588a06f082481b508387a2104a83ac57520e93efe0dc82551f7d42067de8588a0ff140c7c447e380623eac79690088e9f1f8c3a75009871a150c804507d9f5a13240958456a0f7049c2645079a03619fa7f7c46b1fdd0e761c6839c83cb06e40f250378372159481b507786a20cc283ac6e70cfd3f8e079806c85bf018416f8fe2a04b154c8125073800601b2838c0e50045405e0dc9016a0df15dc1dc506d85be3cf2835c565203141a604884c8a0cf150c2b08588a0cb16ac26450638b521b242e94fe79fce1cd2815c5f31f111df6244902a8e6701a411e873305161f543be476f8ede14b43cf87ea8ecf1d9c41090618e5601a282fc42f0991408e0319022a0bb03e40344ff980a63fe282dc4e508e5)) (q (ReplayFast.packedGroup 6 0x4e40ca47578f761d5a0e9c55b03a53b5e2398ecd88de3af60218f289d4b154c3208e918a72174a73fc14b0c960b92737c1e904d539962a881d29cab11740188f31073938ce01b81d49be3153c2cc49758092417241fc54f20ad20660828070824b191431f829320ed00a6092829e800300a421880008a3b13fc377442f8fea1622134c4612165055e02e826880533a940ab851d1c663994024842f1d2200a473f82bf103100a60bf802882af055c8748ebc8a83021c0ef846d819e0a260a6871882af0a240ab446b8e561ea43ee43058e6a01c2144c42f1d22147471982071d49055e0ab8e551cca147471983051dae44a476680fb223a0a22182c51d1c6639941e680f905133b7c2178e910a3a38cc732872b0f520a243ee8ed68513055c72a8029008600046f88def0a9e0eb41d783fb085a3fba0abc029008610bc7488e650a3a38cc0ab8ed7041615942368ee10a820f3434c84291fce162a0abc54f0052010c1d683d10052153c02183af08d60eb400080990842104a014c42f1d2214747198e65009200046f88def1cde00a47528207051203c4034872d02ae3cfc73f83050a36159476b80630e623af42a7906f084210b421384850992046c40fc03f08120eb2398c029078620fa182ce650a3a38cc024842f1d2239bc0148ea5040e44c2144ce6f0a3a38cc752842f1d22081c0148e65009244b476680fb00d21cac3d490af1cca14747198049085e3a4473780291d4a081c8968ecd01f601a43968f3f0a360f24144910e82af1cac3a287a90e5a06e488682bf023e14940ef881f02ad0a261448ed70a9e1474719842f1cca44b476680fb22560004182814b00c641bc0b481b3120a25d47fa8ee312fa1bf481943059d4a3a4473f82e7057e254a144c51d1c6639bc014842f1d223a941038e65009244b476680fb00d21cc43ca828922560e0c0228ff105421a7c1824289a25e08cc89583831cde14747198ea5085e3a4410380291cca012407d80690e5e1dec1298288a25739bc28e8e331d4a10bc748820700523994024912b0a3644c68968ecd01f601a439587a9215d44ae895912f9d9a44b62108000a25714747198e6f005210bc7488ea5040e399402480fb00d21cac3d4872d1e7e00048958ed70ada094c0ef83c9107e3af42a7859912c20bb478881bf128544ae8958e6ea18b1574862512b885e3a4428e8e33041600a4732804901f21d9c7fe510f907e3af2217c42f1f0a3b5a874c51d078638ca865c5ff053d10be732842f0a3a38cc10880f900e240143fa90e8a0a301042ad82b503ad3f8e01f83aa9dbf14740388e328763157402283b08b6340143fa858e846316c4118458d8a7214c43224429804e01247f14001800240143fa84291dbe414476b8561221e432c2c640018852000472a910f0a3a38cc872c0ff00e1431602283ae885f14741e68e32885314747199051079a3b5a000d0511dae147471983cd0002443c28e8e3308523994024806f0852399476f90511dae1584887872b200a1ffc3fa90e50b1110a608484231d9a1474719810512ed000628e8e331be237bc0008025000600ac0148ebd1cde15748928ecd225610a47328edf221e1474719825701a21cfc397807088531574047805f1ede049c214842f20be3fbc862512b8a3a041471951198fea401403850518a3a38cc88c81051d9a108c82851298a9e449601f9090a2334144887851d1c6637c46f7805f08463b34892804d1d220f24038872f22521efc88c5125a0a2108c766851d1c660f2476f910f0a3a38cc8928e6f005201a439587a9202e3a4439787bf20a2108c766805f1be237bc89491199d7a446472a803d21f144a639787bf08463b3421f83dd1ecd449682884231d9a017c28e8e331be237bc88e9125004a00ac0138ebd1caa15441d78f671ee211ac1fd908aa24b41442118ecd221e1474719806d0e561cbc3d4877b0f7e44a48928e54a2530104894843ea1f3085c87c512987ba0f9c7df8ebca24b3b7c88790171d22414402f8571224a085c0fc505f8852417a80bc569202d449601d9051221e092c145823302123faa828d0511cc9445621f87bf0e5d414628e8e3301f2443c76f91151caa4494012800300563af42a890510e5601c41e490911d99414628e8e3301f2095c0249050a24b147471980f91dbe012488791250e561ea48948f851d2144a62b487daa24f15343538594a22b147471980f91dbe095c024910f004e021c88a91258a3a01a47195123828e0ada890c3d30b65447e14982e4a23b14741e48e32a23701b47e381e2a233147471980ff07ce10fa88bc08704ba034288ad0510e55444e03090f8a22315fc0fc510f9d4a14741068e329e5b3cb42c4510b80a2442a886c053057e0792885c08701ea20ca883c55b03ad43ee149837505c93f061458fc10b1d29c6256848c8a3b441c76b8a710a3a43ec5485109869e3c4a883ca7122091476538851d1dae44162a885710b313ef60a38ef68a3b14741e083c71f7944060b1812e94e3147410d8ed722020f1c53851018a3a086c76b8ea50d3e085474881ff0b1e1fb43d48ffd22013ef675e8ecd08863d9a7d5c205215e3ef47d55101821a3992874d0cb0b1d422e226902894e30464766483f88ba0e7228ec1831cfe20fc72a803314e2399402780590a3a3b5c84f8f7101063a4423d81ff04a6) (q (ReplayFast.packedGroup 6 0x3f242b2802b0a860e7422c839b07ba33943d58fa71a0934d66a082110b6235041088d3521763512398cdcf19ee372c21487309b9f10842118d03085234aa6a2c21119de10a47d38d170846364a6a0ccbd1a6b083c85c820f0316063479f87d10b1e1fd48028d35196a01040114d35805601c48728105237e33da672c02b203a0e6c1ce83dd08b21eac6f984211b9d1eae2a987ab1bee418c70047ab8aa617ec3d58dfb1b162b462d48fca958b15541fe83ac80df081c0374a4788ba2a62520c62d08e5249649180a115fd002600491c9124a00dc667492580120c641958249239201140128cff008236cc52083c3124929061068d9a924b24943968f3f1a8a36cc25a84c308e2264422e80a51601249687289750792349c2118dc68013472401b91c9001224945238421047a0c641958249098e12d42098cc707d22c3a492c009124a4724012818b031a108467b81051ede33cc8e18547077e40f41cd4925801210848e48925008a470a492c4c7096a104c07f823d00ce002418c832b04922494218811a8e6310c468f41f987da3d22004c0090e62083467784b5098e4724195832103f21cc4022841504e20c6412480ff148208f406f89248e671ff47b2839a8e63472439983930e611cce03e8caf047a0c641958249064207e413884c7096a105466183ed01be1ccc492407d806e4722004c1f92392002403e473386560c84399407d86320cac124824b00fa0c8401b8733995e040c7ac8cc680fb01f43998a47806e32ba399c23d05161de43fc904f0e63011401b8cc280fb131c25a8d0319a608f401c84151b6e0fb4523807d12490026195832103f209c48e48009020a03fc7ac8cf6801301040c6818b1ede092c01280090e621ccc5684731831a062c7b7873100d900260c6818b1ede002403887318e5a1cbc79f877b051608f46798ce50a8e1cc2004c009158a2b42584c4231b952b4667983bf084633da562c23d05161de439b80a71483108c8e14111822203ba1cfc25701ea0a2a0fcd1c906320cac12484c7031612d4261818d1ede00dc0208415073e36dc6818cd31a920fb411e81f9038a2b4409c8471161107e65238203042236046ee857303f10e7e25a84c7031a062c7b78415239200dc18c832b0492168c1cf8a41195e2b148888cea958b080c8254a41847a29041f68b0e948308f46618a411ae207e42b98daf04222932520c255040629021cfc041006e06340c58f6f004a07fc0e291c1047a0e7c66180ff158a35c412a8569009a0a2c7dd81e2958b07fc0c6818b1ede085c6c78daf0ac20f343f58fe721c90e7e11e83ed0a8e413c5628ad10ffa09547b2839b073e04e469a8cb5042e0f146a051c183fe168c01b818d03163dbc0128cf3195e151c8258ceb042e33bc67d83c50ac247043f58cf70fde3cfc866504b84aa15a4026904b03c5473e0368fc99fce3f228e6d1cd04ae094c6c051cd898e12f425a84c31a26095469651cb831a062422180eea393062c8e3c18d004547161ae8384a387470c1f483e519e5470e67b83ed1b5547060c6818b1ede33cc0128037195e0f142c487f5200a46fe4ba842319c51b5e27383510dad46f60528192a37707a410e51b9828e061a8dbc49b093a25e28dac937093624ca8d9c5550aa611ba8d8c4cf1e0e1b128d7c5050cde05e424647a58f1e1e928d6c6bd235716bc264417782e205dc01151a989e21ad42688780a34f08ac13851a58c4e18e429d51a38a6e14bc32251a189a2466a269c36509a5467e268919b233b3cec28744b9897e12e4246519b8686027c0c9519989e213cc504519786e20dfc388519587a210528c9c3bf077a38c28c8ceb71c520f2c75d5135862e0c4c0f59134a31f156c0ec518d8be609ba8c5c37d04e7199c28186ee84df09cc18f826ea31314048c3c16309194616333902a97c707a41734bad8cf645ca5c8cbe3175a0bd45c84be385f60bb45f1518383d24606847826ca2ff0df4378517d821609c28bdc6110c26313a8bcc4cf0fa545de22a812e83ef01740fb5175a0462084171517382de0b928b8c36b09f21b8a8b7c5031f3145b61ec8096a25704c4895501b8a6e406a7eec6b50c9e0a3c7ee86e0a2d7180422b4f5d81863d728b4c6690ddd134e27884d28fab13643ea4f258c323c928b3c1eb0045459638091638c5e1b528b0c3d901ae025a8afc1f31fd144ce27a9132a2bb182477c515b86be1b823f4c2e105c605bc3f4515386821864361513989c60d4c27f86f706f23d0437786f10b8e44e2057c0af22a5455e11280df0be6455a8acc22522af0df4138515582ae0b9a8a9c0a90045454614982b6a29f12e4209514d8aaa0eba8a5c64b02960b9a8a4c4f90ead451e23984bf082545161a987012287138c36a5141828e11ca89fc1db05993c961a08f250d8544f63c78760a27715641d651398aea3e4289bc451025d44d606c826aa267193437051318492155c0eb512f868e13742da86c4a25b0ecc29d512b8c120ada88ec05d00452e9e3078611174d443e0598248a1d30da41b589d4a1670dac37090779de2068282ec0990b6a0922792cf25055d415e41a88270fa53fc6226846e9e63135430786c29dc7183c77c4ee19e2e1b0a76fc78310710fc605283f08f77196c370475786ca134e32786e087e30e54269875707e10fbe3ab83ee89a70cf426980a5032b) (ReplayFast.packedGroup 6 0x18c693826b1aba094c07c806d12661cac08b80cf010e33fa6fbcdef0786333a6f9c20304a60afc4ba8fc703bd37be02c80089bbb00fc1ff8fd49bb3063401e80b8801307940044d9b822a1f2601980828e2b062c0c6806500450efe01d80be8003000467f818b031a00f4011806300be0efc38a8d5d1a4e35f41958321064e09ac6cd82e104a60afc59f43bf877e0f2466743bf80b20efa38ac065077d10a61098070877f000467f81e5807a4722000c0011a4e026402f800880030004667809900b20022000c0990002019403e40019afa080c04c8001086a131c25a841307960efc6ec8db30a9e0eb400b80088003021c07b80491afa00046ae802708521cac12980ce800335f40248715079210a439587c90f52079415c80008f9315ac8118dee800301240c5818900c605f424580010f92366a38ac2031af9033e0dc873b0f52078c0ef80cf0a4a053438a493584a624d26e7c4f90341372e29f820b0b1134ee69d91cf1b55365e26e83470d8935b677a83849a9301948884caf9a9232bc07980f7198d32be65780fb19ed35266598ce30202347a6a0c189036d34ae10182111af134161c181b699f709545a44cb780fa32dc02f8cb299e709548269016996f01f403280630642030c195826b1972094c6798cb719720c841938cbd05c2080415f8a509047208c09d4cf383fe01f40328cb900c632bc043874d008e32f41298cb7057e429a3a6cce50e9a03d407c8cae8e9b01f43a6805f19c51d3667280ff1966017c03e41e78e9a1db40f2827d03cd339602c807c99a7172429d483380a220ca599c185056d25c60b7866f05c91eae69182531af11cc60c5818d0072008a321c6f50da904464b880a5124501f603e8110873b0cac190818d031203bc218826c8223062c0c68f6f073a04443218ccb1b5e33ec6e183e7077e1eac6cb820d0e61291e30f860694830f0c1e48daa8c873e14321499189f242ca398d1150e611f6e7a5872f82de061a321c7db0222190c6638caf0e5e00242a584c7031612d4261818d132216a47b78023081e330c02085d707ce32d40e08471148d26463218cb902220cac0c58321031a09b466982551ede331c65784c7096a103c66183e716d51f6e3218dfb1971190e66b81110f561cbc2b880090a96131c0c584b5031a190c675804d0fb6339420785b119e601b4396872b1e7e1ea480b8d030b52175c2e99011004614ec68281c10c3e433a3edc643022233dc1df8ce519e5190e3ed872f0ae2339401381110f56131c25a840f0c8626443b38d75077e35c23b3c04d0ece405a4c8cdcb077e36da321c0090a96062c0c685a90c86175a3edc1110f561cbc2b880090a96131c0c58319096a0c9c261818d19ca103c3ed85a90bae174c011853b0382433c30f86070d4a1b523edc0270316063401180410fb60134036872d0e563cfc3d490171b9636dc6a483e713211f6e6ba8d7107ce4454038472f82220e740c5818d19f6332c6e18d790e5e29046ee804d040603fc01383e7077e01b4396872b1e7e1ea41cd851b0fb63502520c04d040603fc013818b031a405c3b6900500da0efc397cf6f1b5d04461ce811119960cac2108321084609c45208cfb1a46021c6ee8257009203fc01380d10e7e1cbc4ba4a4183fe080c8888d78822315c408880090a96062c0c68643804607042cc45b1804e00ac67941118012190c5998111084616c2088c42106560c84088842304e1044621080090c8604442a58319064212d426191cb148234ac6b691cd0ae20e2c2209127127211bc8da4d6d86320c84193857303fa16541c586a505ca05bc7b84d2b8886044266bc203041a35b2520c111088611de49d896907e309dc49541118012176425a8111031a062c2a580230c86108421a85b506560c842618dcf008237cc0e2826d08ee108c8e68b6515962ce45b583f116dd044600485d90d9206340c5854b0bae008c01285350b3216540ff86a31b9e00243218b3308420cac190818d031209b408885b119ae37dc6c08d2b0ad6290266bc5b11b1615a46988a4180921f6c520876d010e401467983c300d9290602488328c87152c25a84c307fa3af41d485d70bb214d45208642966710846698caf00120cac1908b330bb2335c65c826d0ad2472c659808701ea01444198dfb840232f266bc4210012152c59985d50a6a3e0a599ccd30a960cac1908dcf04da152c6e78cb904aa33743648cbd198612d42618cd71be6472402081c5196a11dc23082a9166537ce18c83271cca35148e44dcf86320c9c2b982170b2e39948e4862f1a8b010415b4d418862348a69ac20d1b2d0e7669a8421073934ee69d83c5079636aa69dccc7077a330a69acd35073b0e741e683c7198d34d61ce832b064234d46578cd3084632cc13880f504ae34ec0ff8205222232e269dc18d0316008c52e893b03822b2c052844316d534d60c6818b1ede08441e28cf30046108c0208d3b01fe009c6db832b064209c468d80870092095c4478a5d111a071459c81330e321cb403447ab820a03fc67b45b181f203fc671439d831606341ce85b11ede330a2d8c2110f5633942d88cf299cb062c0c68f6e8b6316c487247ab8316063434f8f6f1b1d1cc603890e5020a33da1cecd350d3e32f410880091a6a1a7c1ce8d451e7e1fbc83388190e610e7634986990e5a401479f87f520ce)))) (q (q (ReplayFast.packedGroup 6 0x3e2c3704b0986ea39ba520c50b06fe1bba49ac4ad096e244e31a9140920f3e6c287488582ce0ddc17048438c5e1b4a3eec26d04e2023c88e477b86763cc23b4c4dd032519962f686650dd51d9e1e88441082516c60c985498eb620bc36245418cce1aaa203c407086511b62e88f9488d7179c29d44458e52068220bc0a10325101e02f8fe487f3188c29d42dd8cca0b721cec27f12ed0c361bf904685a70fe420384c885a30b4c18682d08733013420b4109a0f214042a78fb7215213942269054819f153c1d68065075e3dc405fc4e507a2422a03bc5532025011e84081e2804b18b436a40018002131c19584bd0642033c03b8025021209ac2d88432804b00940238077198e332c1e380cf196603f465b8cd7000206341cc87151972094c8048ffd19861da4205877b017e08cc1454399998e332c1e38cb7096a130c01f803b198632d4238845d189901de03b828983160634222802280ef011c0128cb70002005c03b40cf80be033c1ce8109808e00944898cb6819f00940238109196d011e6678ce50002033c023407d83061232023c18d048e02da012c445004a0004263832b097a0c8438a828900fa017c13585b10866111438a8001008e2b141cc83c31ae10e6666b8025008e111438a82890e9a01f402f800106420cac13585b1158a348c1e187671b6d0a2622287150512017c2354289808e0004817828908422902144c4c7097a10cc000844500ed011e222800119ae062c0c682891a461c5421184210046011c031807706420cac13591cd11062214193874d00da1cb439587a90e760e6480b8ceb1a26353423682e1167d0e6626384bd096a130c6818d811a5a15046b04289888a06340c58023051200940009031088a1c5466b832b06420634023806300be2c2413585b1239a091c05f83dd0fba00ac036872d0e563cfc3d483990736152422c851b202a078c6c547dd9aa635c46db8d8f0ad220222a4c02b0736146c2a481e31b0916c62b8854b0b5217d429d87dd0b290a2666b844500fa1d3467b8d35008e0004012854b00ce0cac190871500c6017c1d6826b023616c4036872d051233ac6748ce31be633ba144c32706420b840c489351ae23534689838d07ce021c42189070512255249acd171a36354c49a8d0e9a2f363c68b893587ce24d268dc321064e0afc6f982e11a360f9c4aa4cf7808e33dc38a806300be009c6ba8d571a3e37cc6c94d359f6201f43a68445000200942a5806706560c842b8871500be09ac08d8933239a16a42fa853b0fba4122691c18d158a35742d84b09820a37a2236c08708d91f7625e8321064e130c32f86ef224e181a235c1090739111600b803d00f9009601283cd004a1114000902f078636ba03bc11700ed00960128ddd1af20134222846b1b5e00ac66b8001031a2c2400b805f0fba348c036872d0e56091c79f87a9017e42bc1ee90989613079422247dd81e2041403b8dc288d700040c6803f1af900962228067000200943ee8445161211ac6fb8715007e10846d5446b888a11ac489c03d0e2911ae22287dd161211ac66b818b031a3dbc6b88d3b009a346c07c806d239a244a235c0011b8e335c00b804700ca017c7ea8d3501e22b140368d7108d6346a584c7dd088a335c000818d1bba2c2400b804700be34d46aec4051ab934d669a8d74961337743ee8b091bef10846ba804d19ae10842188d359a3e03e469a4b099bba150c1c987dd088a335c69d91cd1612012448980f900d9244e39590050f521fd420b89129613344c5848def809a200a69dc06701860e7458480f1021615846ba804d1a7537a607c8d1e9bbb1c5401e84449613131c25e84b509862c2469647dd888a00f43ee4db3860a1eda52cc5430aca16223eeca59088a335c000818b031a1c546ee83dd081604146f4806d0e5a1cac79f87a91f5e35c43ee802300be36ca6f4c18b031a011c0114ddd888a00040c68d5c94b311140338001004b009438a8a589b8f10142058daa9b67063468d8d7d8816357612380be9a6b11ac0364a59843a349a222c07d00ca019c10e8444922735e46c090671ae11eae1fe8f66888b01f402f80650e9a019c66b84450f564734489805f0842046c48b4913a39a0f2c2108d7504a6347a222c32100fa017c195806504d61d340338913023611141da8a5314b6125452c4cd799ae000267fc2111a69335e67f81ff1a4e01f465b806519ad349e01e8d26801f003c0ad4d2b9a56332c65c820919791c8e39190529a4f155c12381d499ff07fc06790eb199f044c03a807c819f005c019807c80ef10147ea4009822e3772000c0091a4e00246ae8df71b66002400b80011b8e01dc6f78ccf004e399467f40779bee36cc0008dc700ee03c46ee874c80ef37ec00480790002371c6fb8db300ee377467f80871bf607fc7008d7d0012011c6678f490e5637a40674f498012011c03440779bf607fc7008d7d1bee36cc0048047002e00046e38077199e399467f8ef5810e094c06790609ccb15748484dfb801237ec6fb8db30002371c73280f101e6377467f4de984ba37a2732c0c31c0235f46fb8db30012005c0008dc706560c64190826b0406094c4898117049243c2700c0650011349e02f8d269abb018c6ae4de9884237a26fdc059199d37de00480651afa37bc6678203005637dc00480470002371c195832100be) (ReplayFast.packedGroup 6 0xfe41b88373150240741fc837106e647021b8c1bf203a0dc482952398c9a2642913c3471df9489622986610c4642e21b8c1bf07f20dc488e922524722e12912cc9f07f20dc41ab923913b245746e743f987f23fce80e8c3299ff0dac27c8ff322e10fe60df9225247e493c0f983f9069e0e2c38486b9244532f667f8ccb041e32f2853c5f3205615f48314fcba14e3f2a1fcd23f244a493c0f981f507f21af491143f9852607341a7922705ca05fc1fc82b6a49f3cf4912515d9de64572912c34f247e0e2c9128f23193e493c2f987089de30dac778524f869e0e2c37e8ca11e46177c8ae883122e228b28f4c34723d1493614982e0a44b48fc1129224a4973ea419845b1868e13742d85249a37e1da2699c82f0d8d338667080f91a65491e88a90d0a48b33041078ccca48707342cb52418ebe067a91fc1bf2475457626e8347069e1d444128efd0ed24574362813101320adc2da8325049148f67d48fe5049148ee5bf923984fa2ac291bc64f132148d66988cdd01e6342a907d20f1c8d48ce02a8083003203ba918c067030d48be283866508d61bc2916c4f706d61eec0aa8ff2a4570da489952298262061a773c509222a069c21981651dcd489e0e68df0a0bb0d1c82e522581da09aa911c0f11e02473c0c6874d004602d46ec522180b63ea2778c22504d63c8c06185df1de2373a90fc1f504d9487602b81faa14f1aec8534ef19de245c290dc669148105e6337817905c9486626c83e90d8937ce0e68f010d7637ca8a3c4e5228d485e19d86c2a42b19ec379521382fe33aa253c4a7032537ce1498f0106ea1af46f952118a022082907c0f31c45483637a8648a4170f448628414a4131b648d290b1845a42c2903c3d70bce16ca902cb81145e470c647520386fa17bc136857d202948065918cf718f922160f48884a3ff0ce420b51fd882e31ba80ed01d2061129e25386e0a3f7364c01151f9a3da06da8fbcfab107547968f28ae68fbb0c7419287dca3eb3fcc68f4e7f9a3e39fc0cf51f3895e12fc20a51f183060c340db51e386be478a8f7d1711eba373a8f6c16919d547ae8a981b6a3d3209c3a984dd0ed21b1404c85b52211453e256914e9ea717cc7a9505d904e1d4c1a784dd1a361da4362832520b9479e35e82290661479659291491389412e27c904aa3c7209441791e199de3eaa846c1652119477e02a8082a3bb19a488851db9bf62c8a88ed11d16fd476631182b6a22b03a488a51d781e206da8eac4dd0d89474e14687969f773eec66751d186ce0682838c0eb20e1473e0c582951dfd473626e8347237e0642872c0e721c9472e7468e7b057e3a728e1c0c906ce3e328e0c27d16a946fe78e8ef8a31346fc8c48ab2a37f0bfc1798bf697cf105c5f351bd80b2061a8dac1cb1fad46c631f82b6a3130bd453a5155864a09b28a9c16719d545066ae8474a257052c0c3512786b60d744ec511d819228b288ac0e30045444e13f8b7ea223141c37750f1864a0c5c1959084a1cb038401150cf827a008a85cc2970c0d1c8e3918030a1670adc02081d49ea70df47a9507f8cce41fa858c3d70b6542be14a8022a14f3bfc14b853a8a930d1426e85491bf5428e1418a809ffb19e47fe506384da418c13846018d723e24264857b0c02120c3425099845609d2848c37d0d7219e43399085a1ba0cc2840c35d06b227da831c05d03f5418614382851495414e5aa827d1501413614b83308f831f04402504b81920682630c41718c1412620b8a9aa08f0a1c13f8a5aa07b180429d5031850a2c8a80ec1bf20114056285837f0de5404e2f7853aa0130a1c5584ffd8ce614ea7e4c44f08dd3f1e11491209f7719a48154faf86b23c1a7d5c72707093e6e098860908e93e3627b81a09f070d740d04f498bd24482755c377066139be0aa8e6589ee067a700c14708e937ee26e919a9bef0a4c0b382e49be714ec6f881f505c537c6331866d0a7537a628084329bbb15947d540d380a2034a6e5c6b51f19371e0268df29b6f15946e54daf867646c2037c04d00dd36ae10b9112877b0ef480447af87821eba404c04d1011338e1e88ce29b37158486140cf8e2a033a1f8c27f07e12eb61bc8bac9b2711548c441f981ea07e26c7c03b21450a460de82908ee706f43b94775837a1dd2111c1bb04451c7e0dd871e8ee306ec3b843cf871e0f3a6c2c3431a99347e27c8d1e8f770d943dd4d0389fa340a65cc4fd1971210e1a888428ed30d1c3b446658a0e19923b3c4e10ecd360602c8d9a9afb13548a94d798ae237c2134c3c3203900c601882689aeb08147fe4d718b4617926b0c6931d5533ae2848cea9abb0114878482180ca20826abc36b1de620c427c8d1f033e192c0a5848c9aa70df42f781ed1e45353626d91bc9a77136c1c28f05237934d628b84469a5b13e44128ef310620684691c25722e1347e1b586e09a370d1c26e8753104e06448958ef89a2f0d440a3863b056d344e0f48fe88f7713d43dd4d0f89fe0de43774d0387a211042194cf789ae466a677c4f91de620c40cf82c30dc1105e26d841699d70dec07681a699d315ec24183b899c7421420747dd852a1f7266bd185199f1c4c3244cc382f242c265cc4e108821462162c8310dbe0b143cb4cb78a160dfc379816722aa0c32411c087005a208a65ac3d11e16174479a8559008a0ebc31d81d69967)) (q (ReplayFast.packedGroup 6 0x4a0e1a5927c997b11342728efd1e063be2564cac9197949ee31886b0959341841a58ac8a3cb0cfc26b813903213c9626e81391e49418693d80f1036e48ec8f29060a4ff0d641c24f1b868e13743a988271e3549ee93d8c9ea4e70dbc93951ef86d647ba93dd23b1c8a06ac93e834106de49b48e09273844a49ca737c3631cdd49ce85385f31e4549b61a384dd0ea2209478dc7691e361b12904c0bf17e148066ab8750a0af137482b9148a3cb089489ec37b058943d62b78688a13b011487a47558eaa1e2415550138ea6209c77e8ff385523be2167c15509ee0b3c89e819e85df0bbc5c982f917ad0bbe17782f3173d3cbe1b7838a855f3cbc1574e4582ee2f02699c6310a752c3626e83471a661da2442c249007a441a3eed26d0f410dc62f49012847739043ee41779fe649cc0bb823b05631be4324423ba4e60dbc0bb835124fe08ec1498d1303d2060c0bf816f05c646ec84e82b6847703c4158927302ee0d4493f836f03560e2c381823b038a071c1b88885064a0a548b34885a4e605dc1a8927f06de06ac1c5870304761b240e281c70d6e16d400082b70662061409e822b004641c40f5826f206608721b8c5b500020dbc44292831fd641341b8423b994205dc94f8351056208ec04c927b09d21b6431c81c51c8908ee0bb9273047613a4586832506a21b6431c86271c8209b40f69208961b05dc1a884e90db218e494f86b724e60ac407881c5161a39161e883af1e692c3694180b7031a0cc211dd273056203c405e823b161a0c9414a81c522cd2c360bb835101e20ac405e874d24e6407c586423b81e20ac405e8177253e49cc8f28e4504762fd45169201249f19e43a851e597ea28b49008cef86ca33bc3a84b0d82ee0d4493982b1138a2b9c5928b0d23ca193c26d883513221d4c061924f02620adc83e8627234a390486f52a189f20dac0cf529f86a218ec27386d8a53b0dac677529b830a4a626e7c36b1b9d4a6601b91daa52f39fc3d052959e7a09d284cc5752132008a949c2091c354a462df8c6ca51f33ac811902aa14740c46195061a0c2428c57a528d8bbe030c137528b9e7a09ba944c5530ba94a1e8fb86e284c31b9c1305281845645b292fc3d72115492628186f2a0ef45c41b584f920ed476e83e81d4a2cf41c4135916d22cd42c6858853aa3832fd465090f18cf228b286fc1ed04dd407e35e901e84c309841714e418bd617c429d4885807a2212678c5350ba919e641891c10d6a0d8c77988311b9e0b1c06186790f2d22161b78feb250609c233cc21f04e10b160768ceb03f60184135417782ee3fca15ec293110905de93982b102ee49f41b7829303d20b8c1a4838b057a1c2435c86e70ce619e413681c721e10af61b7829303d20b8c689834907161a8435282b7030208720bbc2b102ee49249408c9f17ea32748ed86090c1e1acc1a285490ea231f411b83490356051c51682b706c6474a0bbd25f0e9a0d24939836f07160ac437e81770bbe492464f8ca117ea476c359834506ca027c2a48751046e20c43cb82c50dbe0a3415e8e4119e2437a0bbc177013e49261588b2282ef0d24939836f07161bf415892490c122c8c64f8ca117ea1acc8ed834506ca15243a882371de620c43cb87bb051a323415b8041058e28b40768ceb234e05da163c36509f2347c163819ea4bf49cc1b782b101e2497c93e9283007a3fac2f98270a4bf03c4158927306de00f47f580b7234e177c92f9285835628b292fcc9f1942476c92f9170a09b1aec8265249a5024922941c22b038a02da940d1bf193d49269248b26a4ff0ac493ecab105062c8a0fdc27104d615e40fd464386a218bc3214f6d89ca3db293dc09f01422c32118c093046149e605f8c8ca4ef1154264512d88660f5c896417986ee05e273fc4f906d63bcc4188e7ea2d30de48b4507d8ab60ada0d2c1a520f93aae1498eaaa167155c859527581922642939c2b124e3496c5bf526f83562712936c8311a3d49ae01f8feaa4d319a417252679fca005c7f552659df63be2931c4e5081949862bd8680a4bf1c9441c525d85262eb292dc279164546fe8df8dfa9a671d6c699525386ce0da4519524385761e5a911c4c1096611c28afc75106d23bcc8254ac9959209e413e8a4a9593296c1418ac8a0a73c141c250478bce494a80ecfe5002e3f5a804d00918653f2e3fd87f09f67015402b826a9a5705ac8af42b1a03a0ac46194cbda08e414a158c1bf05612a6e138837195a209aa158c371069e48ec1b7838b0df21adc8e782250356072c1588ab7135e3bc483882710bbe15e42f59171234a20d478587531536136c9278131056e0c9c0e68fca85630dc491d834f06de0e2c0e587030d6e473c1588f01039a32f40f99222997b496c69542b186e248ec1a7836f0716072c0d586f90e061adc8e780f1197a3ecc14b92430af207ec00e81cd15a2442405c82b11e15490e8388fe09f6728b47788ca0997b473c112834f01e20cc43a68dd9016a073492e8d2b248632f2695cf231f6634aa92ed25b00ae472292dc18d044a09ac02a8022a4b315e42fa52578df20e2a92ac5070de21bbc2f38ffca4a717b48d25251869e18e42e686d2a48715cc92151f58c96052c8fa524f8142063a91fc27d16fd0fe61a3841686e340741fc837106de30ca741c20d0422080c74151c18bbe45c21b8c1bf203a) (q (ReplayFast.packedGroup 6 0x3c7a5f5c9f717d6470c9044c6f8e9a4b94517911d18dd4a8e3ad882f256913b62768e44a3af141c29d8ffd0bda1bca88ec367254513b60ac82630356327c1a58aa125ca2dfc88e8a2d193a31f41b38f09104a3bcc8e181a103363234276814b209319ec8064aa186e61bf41c544a79e361e8a0acc15919410b163028455053d05661318159044a05dc2538a69067e2a8416289af23ae2a0465e90490ea21d4c3d1878b06ea29d4953c2ed24fd475e16289af04c605dc534833f044a0dbc65e90490f161d42162c37b04c608948a982c4997b0d4c2e888851e152a86253815904c603c455a8aa1036e26bc554c36f06964a9a550c4a7156a05640d5817714d24b94550833f15020d7c96f915314ea0bb43dd927f15521e8c3a98827197a412260ac64f0fb9129e2538c1523ad4b4e9698b9f25aa2e4a969d2d725aa4b4a96bcc3505e22f5a943c29b05c5494e0f483751de13fee2568ffaa3fb07a41ba8f22a3f70d7c9435173a5be1b8a878d0b1020604147034c1584c605641bd8225182a43c28b3ce6301f238ba878c26b1f4a2082858ce5101fe38ba630c29f0c061ab260fca1722cd30560768158942f1aec14e83308dbf008400d80b8894f056413181ab183e0d2c797836f02ee30543848bc1044a0cfc25386df0f161d448fe8d4d17cd1e2e779883123dd1b7e19f89f7145e285c1b2828f05e2193c20b875110621e3436f82cd0bbe076c79144a78d6e08940e185d11e163c4c3048099016a02b42538ef103d607b40f2802306620a743c2ce412161129e19f89f7145e0d9414782f10c9e0ab43c2878b10621c942534c1f86960dbc96c8177183e2f1495389e6983f0dbc1a592d9182a307c19f8c6121e228c4638867925ad43c69538a2c98c30dbc1a58f2f25b2305460f81c3067e0dbc1e890f1146219e491687511922479464084e518c23f8472086bb0cc218848b9908aa1e30cfc1a5836f21e249b28b9c3271fa5318622684e501d603947aa8ef71e9e1a841d191fa983f27dc9538bf8982b460451646dd8bbe1b720acc1591941057619a926e82b32dfc0ac815d25b6098c9298c15183e412c3af875306a605dc388846d18da30cc5e08335082d307e929904b0ebe1d4c0bb8c1f18da105c19f8bc0983f494c825875f0ea605dc60f91e51781307e06486b709d2264464e8c7d0c96193c32683d117ea3234845836d064e45ca60ad2db14590566722826302ba4b6c5bf925302b209fc19f8a0320961d7c3a9841723ca30549748c1e82b3494c1a9870308da00940ac833f23ca31820aecca11c8a4b6c131815d16fd4bae07a8dce82bb03c40db834b067e494c64f815d02b31d44779815882bb1da477e8099254605668258a2c801705740058158a5d318b478551559dfa3be40989154a5cf1d4c8f252e5a3ca3c746be52e382ce434296fc34725bd4b8630687b4a5bf20d441d8faba0263eaa96ec66f0d5d4b6e0d59113186500962738024a5b31c0c1c552d78ea2105a157c139055d49c601980b8a14714bc2fa4ad7867e1d5477e426384c649c456b82b121452b5e56b90a2a4df0d7c67bc2fb07092ca63d0883122652b5e67b8b2902ee2b5c19f8a4b24e2098c1a6836f24de2b9c0d58f2f138a1c0c5928d4d8c9e3532937cb29230249ba96ac2ed05ea2f0a969c2fb17ed4b4611c8796a59f4b2416e4cf799ee428a965c44f0d114b2627492c8a4f313dc64951c18c5a1aaa7eec167061935361b282f1051e13e468f89911fba20dc061821f0f1e44fc1354cf7a4fa0d0c13192cb0df249c41b781ab19ee28b46368ca11a9a46048e0875099ef05dc5e081ab06861c0c37c836f0d6e28b46508c9d06d613e48c08bf523823f743a8823719ee00045168bf518fa48b493c52cd8bf61a02965d27104c60d3479752c98b9618ac368521586f248527cac4e91f2a1b542e285cb21cd4b1e1b6838aa58b15c429d52c38c5a1b4290dc6f524354b062b782e6a57f07a4175426384c6327a130c1e9161209bc1928260a3030dd40f492bf0ec620e468f91710c96177c8c052bf86d613e46e7819f257b030c95cc14b24b74afc58451558c123bda888c19d02962f8c68986e722a9098e5918263222203c468251dd86f24772888c2632222496c6198dfb0eb620bc95e92b725714af613c8b7ea4b7496c6198b7f06de37ec3a883472381444688892bca57f0c946895111986637ec3ad882f25720de433486fd22214af66fd875104c6496c5168b7f06ea4aa46505013868e404a95dc2991a25098e0d590a28463098c11852b9a56a391295bc6fd0c913f6e1b2865b1fb61eea95acf09193932de3348cb687132ac40d58388a55b155c95652b183e609aa941c29906610e261c48c9ea4773c4c01e855103ad2b263108fd2871349f4941838924762b241b6822525621ae437e92b4a2b317cc8ac52b582ee2f0464e834105fa3c24308882b105a1e24392876901321d3478f52b1a4764a0c1c48ac906da4ac2959c185025d4ac651692a719414abe7798dcea5072b241b6928307154ab601b81d6a55739fc4128f08a5533bcc4188e7f064a47ba953c2251e3620d43af91eea40b05bc6a4847898df481463780bf18fd4a8e1a384dd0d661d7c3b188270d8a3be42da82a70492087c188506182de14048064ac9a0c24a8c07881b715920c5c18982c4a54b153432352a3a0c2) (ReplayFast.packedGroup 6 0x2bea4f8c9f10f7628229b4c48520bd414e82981929d0704f47414127824e061a9b3c83109a54cb62a7932ca6cb13c427984ef1455244627884f312214d8e78e87d49ddf346c3b483251ddd4d8612b8dce96a72cf45ae922d16a5474606491d09c0b03e407a80fd1c094d7e25d84c50865380e08281031c054d7603183b8816f007400b80b69eaf3d5c287535b8afe14ea9acc4f30ea21d4c77987d926af068407e850ea6ab37a41dc4aa7845e16ca546caa7151a123c5474aa78936125454f4a97952e126c55353538a5e0ee29a8c4bf096211ca9a7c34303214d261a886d8a68b4d149a484f1269b4c3441c4cb39966143a9a5c27915f94d269a2934789e2456a9a2cc9b268709fc1428acea683303c24d8c26a5c70ddc971533f9e96330c41051b5869e46d4124533d86be372a99dcf6708e94ce601e8fd6a66f48b44d04afb868e2bea99ac36b14c542de22890b6a66711440be5325852e4c92755c1891d5534ee1a18d3aa66300fc23a5245a48a08341088d98a65f1ca46e7532d807e0eba880c3390325176e2ab85da9d0711548804a8b82de49324c1c43d0876311424e8c4892332464545891692f3260c4bc4c2d8c9e196c6164e1f983602844b74c9b9262250413b896e98f7326c24b849d18f5326e64d848f191538661a891a50db138567418e19040a083c70a4e199d0638641008e1ea6570ce48e2419d89e61ca40ce4983886e260a994cc07094230b2058c0b1004542de14a90b69c67155c7195101852a44023e0c7c1087d4c9e836826ea64b18a47e950e380ba438a991c019002e03ba617c43b180529f653e8c2f050e09f45a64c2f92c209ec4994a7d922e294c13f8a7c95f330646c28af897b72f6c7378c2ea6431d4c6c250e38a0e3d2c87183790de54c7e2aa83a8a63b00d4867467386f219cc943531b80b243f27abcf57033d431e35c8293218d4bfe0d18186937b050c4de4919887a10dc48c49bd827a445247fc8ff1379307697f8c2d093a307298cc3b90a6e115a98bc13d028641c298ac295027a04ba02dc05b00ba4932989c4cf242d4c4620c908aa61f10f4625530d8f3e143a982d1b7131212844b949bd937a4c144e9530b8a6e14bc31f530980b601540c349b98ef60cec78348ff91fe26e413f88fc91ff09dc14288fea60f13cc1ae8444a6034c04611849b18154c1613c89029347268c17989d0a60735b40d05301894212746024a8b88762a2a97fc497091e308a8d8c2b70bf641f48d84b5995f225ac13c8b58a3df20c4779822506ea47ba907c0810b22483a97ec4af0c0d4bee8f292f9a04239ba12cc36704b134ce3108d32a5ef0f4405984431ee94bd621984c9089e3902979c4e70a0e3e4c3688f411f420c4c2f686f0a587139c96152ef8cca141c97785c51f254bc61af835d14654bbe7ca92cf06261bba976c1390eaa479296dc4e71f421b523c6c1f50be209ba165c443212d0abe30982ae84b33bcc3c687970336096416552d7889a355a96ac159035e264a91fc1e901be09aa0b5c16b03e60b9a907c1f104392fae1b9838a976f2edc5f58bc4976f18445db4a7583d2423c58442ef81e6394216cc2ef14ea29a41768a8082530b640944389a41e396a0acc1590712192491f52bb8042007c077503da07a132217ec2f905fa30d295ac50708423e62954c5cd0c561b4a094c1292547180c14f5285851e0b3e1b182ce832b0cfc26b8194a4db154c323511d82c24aea804c63522453f6e0aa8fda871332840bb8bc1223a0e24804504b867e35321c4d26d0712087c636833f082e1d44779904b044a0dbc3c59284a0972dfc1b4904a871344741c4504ba0964a12948c369209549f6282900ca4db447493e520986ea4aa25dbc60f176d47d61a6836d25b1475614782aea27f0d34012511d83fe05627dac5011aad1dbe0dc876f03c13c7e19d86c49dfb114c264424d849a0b2a722c455025e0ca42644c818af63ed2363c3410d8d2f9e2238de88f4b0dd40f4836b09f2344c8fa82e288db327c9488b22843f0d4c2364159843e03c40ac81b684c70a3c1ac927f0f4a0b320acc26302b23d4c5f34c6f86a6187c36a4c1f86a60cc25f3d11317cd2fde2ab85d297cf087c61942af867e0abc8f24ad786f2141c8eb85e70de51e262e385cd1ff91b06333900c8c8319a4379421f82b2087c158826302b2087c3c48ab102ee2f04415837306962a8411286b9067e19043608ca317f231c4518828f05e2105c1b187510f1a40ac2f9864b227e3c8a360c33f193a1844784882d0e4a2f9c3b480990e9a0bc436046418386190456b8ca305e22fe256bc1c31aa608949368ef315ae20b4392876901321d3478985c90382307c29d4ad7867e475478485b5145e2fdc7a48e6f0a76323c338902a8c83327c11286b90c821844784882d0e4a1da404c874d0d8119069368ef325ca05dc5178bf718fe39bc1478c8f15ae40ac22681310ce2190482d482b8be647f23c4c263043e3d4c0ac421f82b20dcc131821f0df213b61a5838a843f056413184ed043d1b061a08f1f04921e242da882b0d81087e10f8c9e97d7184c640421f9c8a0d1c0d5834b1542087c5c08b47055b1844784828f05e220ac3c482ac843f4b941a386b306e60d2c35c92a3082e1da477e80990e9a31bc3088f09104a20ac7798789043e2fac5f3421f86c20a3c1788797043e))))) (q (q (q (ReplayFast.packedGroup 6 0x60c25185651aea0784029910d202e34642188d9e83c3354468881e11ace1af4262832f097612cc2bd8c810ede155c2ad8d551abe359432e84231ab1078616081e104aa10c46b144a3830608546a78d6f06520c8c17081ff04a620fc3f987cb102e12ec26084a30af63624246847d05862f7a251c7ad0d7a1aec3b7853b1ae6156c6c3869b0946362416185f921b1128e35d86b90d1211ec25147ad8d7a1aec35c855f0ac61dbc29d8d891ae6156c34486811b0e11ec34584a388b6128a129c7ed0f5a08540ff883f04a51dbe35e86bb0aba14ea32ec54508b60f941cb4253843608546bd86bd065a131419784bb064612cc2608ce51b6219746f18c810a7a156c0e1846f1bc2116c8088397005e0f7467e900104d634941298b608cbb086c10a8ce51b620e346bd8d9903fe1af435d83230652192c2b582c105c62cfc29d853d0aae156c6ed8de10d2217e43b78ddf0cba1dae12984311a4919766bd82c10ad601640ff81e10ed61f3c32e847b20dd1dbe12a85a30edd2cfe6bd82c1065a0c8c2bb8b3e99cb35ec6cc86bd065a131435d832f09760c8c25983290aba320429d8de305c615dc1608b3f84da377c12a8b3e907f1af4262832f097612cc2c5855d190220fc52cc69f0b1d162e2c58d6f14b236422c5c6bd098a1aec19784bb09663394640853b0abe15dc2c58db91b7a1a547c0458b8a86419c2c586951bf133962ab855b0fd615947cb8d868fd71fac85a8dec907f368c349858e808f01441028253008d203602b803722051e4e2ac93888f2326642df89808e6f24ac48e828112d1011e2b280468b4313cc26784448a430d44271916489131e8c233c753104e10b640d8ef887eb0bd493f41d987a23daa001c8070d4a076400183f5078612221facf851d11000e3528389100e076421683f51d6e07fc2118e5f00a2094c10d8e2901f2408c73a82bf1b8e077c001903e885b408c3528389100e07641e1855104361cdc70984230842014c15f8e0f03b638d41378253169237c42d081e287eb10d410d873683b3201c35283f519ca0764216902308cd122610d82171c35119e23382191b160422233c3c91c36403c067442d9f0a3a320ecc3f5100e1a940ec8dd50792086c66e41d98d4a1a8c1fa8ce5101a408c6d2880703fe0e242a8856f0d1607641e490c51ece116429082a91cda119c24483b900be20fc2168e631d9e03e46e38569000620ca0eccce502121a9435183f5101a408c6d28053100e07fc1c485510ade1a2c7178045218a3d9c22c852105420aa40ec8e110466119c3c884898cc21224698853a8f2304241dc805f107e10b47078e3501fa33ca290c2bf06021e443c987a90a4120367698dfd0792042471b47938f261e4440687a9273d369673d8d69079204247094d3187a63fba672c5510ade102a1fac5510ade0fd4205c6bb0d7a14ea1fac40b0846408c89483890d4a0fd46b48d311a1a033c6c58da519ca33726d2c0271b8d3436021841f8072061a1fac41f019e0fd220fc1092046403a205d1290d4a102c7c28e42881744a43528d0b1a1a076c02283f5883e408c2a886a30ade1a941d783ad158a0fd47f784210815201e2a8856f0b311f0622f8a6683c7095c100856903c6201c86a47378e6e38a41dd8e2e8e6f0f24395c3c31d6d102e272905b1dee12dc260844f207a4484192831f05c21bc434443fb9ca203d473143898aa215bc2cc83fb209e1a942a8804503fe36a42058e2307923a7489284232046033c72383891cb639c4742802700923bd2205cda51b5204221fdc6a51b52413c6d283fb0212388a1fdc6a52046019c8278da51b5215442b7900f075e3efc1fd838922523a7407d8e5b00be02fc1dc438980ce391c1c4810127490fee3528da9209e019c8118e71201e033c7428fbf07ba012c2a883fb1d3a449456284231c8e3a9c72d8027010e01ac3968737047a029a1fdc6a50ade1544827902300ce403c7df843524620f741d78da51b521cac20583fb1d4e3fbc24483b900be10b472d8ea90ad2168c12e87c10bc91cae82785510d4a019c8118e71201e0ebc2b78fbf2462119c272804b1b4a36a47239083004e0b4c03584890e560ee439d805f085a396c88b8ea8a09f1a948278e23274603e40828e5b274b108c74e53a38d4a3a543518ead209e388c13487b70e6a00ac9d1806b0096408c73853a1809a080c036504f8aa215bc9d0473387da00bc399904ea7471a9474a85510ade0f0c71193a1843616629cfc61d0a46443262ad39f0cde19a462a539f97be199c5f251f7a3ee456a9a6c4f1269a456a9cecc09093630829cdc13108e94e66279850f1f16347a9cbcb150b7e318a9cac4b70a314e4e9c98977086e26029c9c43d0876311a9c8cb0309362c523e4c0b70f914e3e2788cb2a71b1394237538b8cde3cf29c4c4df1ded41968d985d30d7a41929c3d227270b40840cf53838526448a11dc29704754e063179348a59f1bd49618a410b8a4b3a977c6f525dd44fe381913ea6ff0df4376537d8b8a44829bdc5cb0c6e1b629bcc36b22654dde19a8cf6a6eb0cfc0c843bd840a0ef257dc33915f54aa61a992a89e9308b47a4528181ca4a029b9c32b000216d418c8248a2eb018c8ba4b3d86ca2cf2829c33920a5285e0c58a169a5b0d6c6965371868a1b0a9b7c34303254db63a99100a6d70c4c1724afb8686) (ReplayFast.packedGroup 6 0x168c2b08d9b0fde1fb43fc85c1041e21c438b85f90c1a374c53581cd190100160e986bb0d7a15dc29d81cd16c237146ca820f0e46374434c8dad023a01c42c787ef0fea3cfc80280311a7e00142b285631aee374c8368d590096061466440059ba236b479f8dc50a860e3425986b7098211bc808845b000a0e5c5528a670b6e4b82391cb611b8a36b403886bd098a1aec19784bb0966156c8288795190214ec69f855f1ba635dc6ca82090d2a1f8a0e9cdad16c237142a181e1023a01c418d8329102e33e42ed8dc90fd63cfc3f787231ba2156c82881d30f2a4a646bb8db719911c8e30487228bb71af435b85da902f2d846e28071007a07542ad8d271b920784391c8171ba236b425986b7098211bc22d8a99149216fc55245238a8600c43918f3f0a46435a40bc20f1b29203e69282051a29202e5fb8dc88fe701c46f68d271a0d1fae01788168f9f1af435b8bf68f6301b43d8872c8f8701c41f283e70f57351c6938ce684a7156c12944a38d6e1ae4384442f88ba352a129c0710d761adc82892230c7d0456196831b0229078603884c50966103c693840c822b0454124411d823a10bc0f08071006e016498d832d098a0c8c2518d810842043c13880971a92008c3d58e832006110c7b382528f5701c4196831b2262074239cc5570491128e08e84a5107e047425286bd098a0cbc25d84b30aba1dbc3ca8c810aee128a252c07116c20cb41918db10aba1dbc3ca85771af6377c136825514ba08046cc442f823a2d841e68db1060b2d842ae87951af601c46ae820319e5029e405880f0e2e1ce400880a686071a546c841e1823a33145b08ccd078e33240388d5d0aba0cb418d87ab224a092205dccd519760cb4191826d040a02ea08ec3c10239077e038832d098a0c6c6c080970492008c74181d0823b2d84038832d06360c8c1e18ccd2636077c2ab8ddb023a108408781151bbe349467e8f59049208f412b8aca83bf01c45b083c3199a016401b931b0f2a075c6bd8051023b0eec6e2405183720a841c6832d098a043c08a8d2519fa025c0288023263a04746a1845d104502ee12a8a5080e3077c672821700e215fc3b780bb07820f0c66640bb998a0f346d84071894a10bc182830319ca085c0ff87950aae156c0e181c9017601c2025c04b03c102ee05d8dc501f21f3a05dc0f1098a12cc07f80f90f86103467c80bb1a411f0e3e587c3084634623e5c4231a5d1f0e34d858f0fde1ec679f826880e307fc672821706061e542ad84a500e200ac6f08db3202101c601580711b421a6485d901080e301c480287f514b1129621783050606339410b81ff1b5a36446d887950ab636ec34d858f0fea401403880f908463472217c7b119c90c1667283050ab61e52214d1190b1d0c161818ce5042e10a4252857f0ede1e5429e81ff020a0c1421f807107ca40142178db0860b0c143e147b5805643323d8c55d0f2912962528429060607fc3d885571b3a34c43f547b199ca1e5635e86bb26b5129667282170d7a1aec6ed857f0f2910a61818ce5042e1af435d855f0ede129421487951bb510a60ff8ce5042e0c0c2af876f094a1af435d810508521e562ab853a885336742148dec894b07fc252851b9b2236c46dd810508531a6c2c787f5200a10a2252c51b07d700ac1f2839b0f621efc082843e8607339410b81df0d7a1aec666857f0ede14ec29e85570ab6070c0e48cd103fe330466c869b0b1e1fcc3e587950fde3cfc662838d00ca15fc32e845b202233241cb8005005e0f741f58cb1084233542b08cc903fe1ae42ef85a30f6a17e46a881fd05720c0c1c184a5022e4d126a8c32d064609c48be80ba9a9f1aec35c857d0cfd34c608291189a231aec35c926099f71a646dd48338b123f9c9d0476d809a10842118ddf1a4a15a480b80f90eda20cc802907299e708cc3b7855d009a15dc6ef8cfb19fa44946e2810519e533ee3b785771bbe08cc02680ff19e533960ef8b6104392f7e0d9870a97232e445e78b9705e2302a5b0c5510d7a1aec9624b478d7a131419784bb096632046de4b418ae2087240bc3ed07351f3e2118d248d0315dc3b787ce83c7108466a41e1878a401a0efc6bd098a1aec19784bb064612cc35c8329042a077c0f0818305c2205c2bd8c810ede1a042ab868b107e108421181e31a3235bc6c88b3f80a237720f1c3c1078e35546b98db51b7236b402985a30846078c68e4817842a060c0f081df006e07fc25d84c100b21234837881709470f1c251483f87820f1c6d6481780b212ec260848d077214bc2af832d098a0ca42118185025e008c04b9125078236f46aa8d731b2234f423e8ff88f9f10846d64253865a0c8c136832905c636f46b98d9104a636e23d6c6930d3e368a3b5cb2b170e09dc61d44a3865a0c8c136832905c6374c6bb8d951b9a094e1608cfa83c3086c10a8d7b03be07fc0c181e11af636646ad82530862377c2b481851a863fe423d847d2006378a129cd7b1b32356c15f832906460b84196826b04a6377c9af81851a86128c2b48ff908f6400a251c4bb0982379c28b8b47091a12545a242538d7a1aec259857708421dbc29d8dc51b62155c8648ddb07ca2d020f0c2550945077e10d821503c207fc12987a91b3235ec0ef81831ab5077e02982bf202e077c251c76b1bbd078612987a9042a07fc41f87ef1e7e)) (q (ReplayFast.packedGroup 6 0x6ec0de877e821f02841f740bb86be0e12038c3470ea6209c90c876880df3c746cb406d8b5216b413840698a5e14d42eb406781e601a2028c63b2705012e02589b0809b11c489d84728097160c51a40478b52428c2e9402b8af6402a002c0050ede15ec0154031868e3c1c6cb402b805600c4002855d0f2a011a015c0310f5a00ac0388005213a16047b9811d152500ae01580050aba3eda023c205041e35ba018c00507261292015c0050ede157403886bd098a0cbc25d832309660ca40158cc116c21e546408577199a32ec1718cdb058202ea017c43b18e500ae002830500ce160408e8071248a2a42002c02b0f2a14f40188b61005e001408e804707d636c2023c031005e001408e80470f6a1edc39a82111031011e002802b0f2a156c5b0802f023a084428d402b80622d840178005023a00ac29f804b1ae6011c0268d1d100610c46dc404b800a00c408e802f16c200ac3da8f3f0fde08442c5402b9b6235ec015854707ca0414028839a80632d840178005023a06046da8ddb0056150c0188d7f0416159408288328063060435d86bd009637ac2bb853b0ab637b40178db50056001408e807102ae00c4694810500921ec2025c181005e0014038832d0646177c0258d7f1a9200c4138810501be2472025c1811b6a2d846ed8543005e04746f7403196c200bc002843503c208443e78dda805f2d84002843503c200bc02580310f9e3342018c005086a078408e80710d7a1aec01b8031021e01bc0c08deb0aee14ec2ad8ded00da340408a8d2901fa0ef46bf8d490496074c0e882331f82083c6ce41d3823a0a8429181851a8d01b6018810f03021aec35e8deb0aee14ec2ad8ded08b601b4002843503c20f9c6314181800a10d40f087ce821f1af435d8db51b72155c085c5770a7500c6002843503c2047403880311b6a349c2ab85db19ea1e545a382331ae60c0c102810304aa3f02018c561000a0474038854300de16143f78f3f1f4e1f4401887f320a21eaa018c11d0ac200142a1806f0b0a1fbc79f803108b60e5c0c287c280df001421a81e10d16094c34c87cf1bd901b603884b30982488c828846e809700bc002843503c2047403886bd065a1aec1918ddb1b62349c2ab8cfd0f2a14ec1f38d7b0aee377c136825516bd00be002811d0d7a1aec017806f009636c46ef85770a76156c6f0865d0f661d0c0c181851ab6350c6cc82a92089012e0258db90d761af42bb853b0ab636ec08e807109661304237806d1ae6364410487e71aaa06046c8831b065234f483e82a90f8101b635d86bd0aee14ec2ad8cfb000a01c46a481570496347407e8037023a01c418d83291b22083c7e0823316660742025c06d0f2a156c00283e5086a078408e807109661304237804b1bea055c69781f901fa341c0898185085e25fa025c06d0f2a156c26084b308de00141f2843503c2012a036c00507ca10d40f0811d00e21af435d84b30982042c2bb853b0ab6043c0368d86821f08142b283e50a7e16243f787f11e7e1efc218865d087e03f4697410b9b06081454e406f80de0012017c005005e01be66283e5086a07840389245153900be002843503c204740388037005e14fc08783e50e66074c08a806f0ab6042c68341d3953a177c196832304e235245b58257101d043e29f85df065a0c8c087811504e234746a480471ae504560838fd6821f16d4196831b049233d41f4823d161d042e087865c80df00dc03881d5046614fc002811d00de2d1c67a830307d2366c7e585c280df00dc03881d5046612ec25986bd098a0cbc64085610a7e001408e83e50b861ff43fc8f650fde3e9c86186931a1100be0028db107ca00ba036c46f0097116c631402f823a001421a81e1188d0016002802f00962d840858ccc80972d840178005023a01c4196832300da012c3b68d7a80db2d8410181d31af500be036802f0d0236e2017c06d000a00bc08581e2805f019c2c08005023a1af435d9245005e157c29d855b03be3cfc08a806f0b1d077e2c08067248a04743f7858f022b1a6434f8da0805f16040339245005e14fc08e8f2d0b02019c922802f0a7e04742c4806f8fea401408e802b04d21f4408a806f12ea1f2c038855b20a2158a08ac0711b2236843e890511a71043e79f86990fde366a085c0710b8101b6002802f0b6a01c4036803700b24c6c087811503be4d4c0ea406d800a1584017853f023a01c4196832300da331410885890fda1ea4085804b1ae5042e12a839880db0014017811d0a7e1ccc2c08071248a419c3f687ff00da042c12582551a9233b2085c5611ae200ba036c11d0b02491483387ed0ffe00142b0802f0b4601c403685e5049609546a48cba80db01c408e8005005e419c01585df0fea4014036891d01f21fb43ff85610b46042a2b1c7951a6d042e19683230bca108c7ac82550ac501b6196832301e2042c9d0806d04e201242b1cd491a2901467e193a0805f047403886bd0d762d842b18db11bb6349c2ab8cfd0f2a14ec0178d7b0abe15dc6ef82550e2e333401b8059263601440eb4717840603fc026911a8ac701c419683230ac6012c0388205042232ec2e0c1192635158e08e80711521074e038832d0646012e7ac8d48800b1af435b81e11016074c1198dad16c237142a1838d023a01c435e84c5065e12ec25987231ba21a646ca80051b9a) (q (ReplayFast.packedGroup 6 0x26941ba8da1136a09ac0f988171ea2177c8ab89b706be4b7c371897109ea26b23f8c375044a09ac0f98817000a368c9b9833106662d1c6d08b0914ca1fc44da89a50c220bec67d835f22ae26da3f8c375044a09ac0f98817000a368c9b9833106663d445a385df1b422c241ae915714da2b04537886910d613e43718cff1cfe137441c8751104a06443b1877b023e373c02787f095830d7430882fb19f529b65368ac1252e05726d2d09d082129961ba822504d607cc40b80051b464dcc198834b168e368458489a7150e299495591571511368e1ba822504d607cc40b8005015e062c1218330902f0dd418a8299053602bc40b4da186ea089413581f30d6e0d4c6d080af03164a0a6d0c3530d6e0dd411293731eee205a6cfc5030cce1bd41be86ee9b3b04e41c94d998a0636626cdc66f20c1098e19a82628483001412047bf800a1efa6ccc16f209136561ba923e9b2300146d54d8b800a43e2676c4df19d933162738cc482e314140b84d8986da3b226c3c4df1fe101461a880509b0713a49bd47758df61dd2134c55104d136062e48fc69aff0d0c9764d7b868e45522bec57d2131098e17682629aef14048964d7386fa429a6b8c37923ad35be1bc92549adb110c05f818d03160ed4058802307463ec26b3c5031f1229644384d658a0621c43774d638a0625d61a6837312e9357e14d86069ab710f454849758df225d42c54d598dea00926aad2090f41354654182851499352e1b986fd04e5351e6ae82c088d71bdc2354d4386a617448874c1f8d6e307a69fc0a10b6134f61be83309a1f343c8e24d239a46373a69cc28f1fb534de26d90529a63135c09c82fb072534be19f84169a530ce426d81908a5b185c306852c9a4b0d1c17983849a430dfc68ec6671f4a3466218901499cf18246734d158df609ca687c7a11de620c467c4d0985da341e19d8faf0d85340626783eb86760bec1f587d299fb16d478f4cfba4ca0e1267ccdcf251a45c267ac4f309a20e1482987a10f4e0264779879f0342143c0618cf3886a046a676c4fb0a31339e098938899cb001405f4cdb8fba1a02128c8310f2e09443714cd9875a11c266ac4fb25ad1f9e3a988270fcd33460a592a0999b05bc23c4cc58c5a3bda660c70109c6410a360c5030d8132ee3888f40996319ec8154c8185da4a12637cffd1efd317e33b880a97ef0bb48ea4beb8c763ef25afce051c06382c07f8e3a8f231e4449541e596be4dcc1b7822503c92d7e002836f1dfe2d7c0e6803d04752d7e0028f0106de3bfc11281bf03962d7c85780e503f52e9e2e8870896c33cf40f04b5f869208941b791090aae41347208fe100ba07820f2c1e500be01941354b47800a1dba599c01d002e02e2594cd6d033d2b167b382c0954b085490e4a99828e4e22549c4db0142414a533c339106a20e43a9876325d6064a52cc22d26f929462219082949303240a5819a92ff17cc7f0497589521bba0b8c45502e21232438c6770ce214ea41fc4fd091a10842578518906713cc8e8482389d24dec35b81890a12076422783d10866208c03384650db1208e1e8843300ce498a40cc6670c3e09144054723844a1c8a40bc2251ea21c8e13587231e250e4e19c83930d01203e7798ee89017140c375480389c613ec28c92c30c5a4e247f8804315891ffe3a98827244e3c0c36147fd8dee0d4436a446b89fe138c37784a90de109162f6846a8483090412283308ff31b5425682dd0ddd1fd66ae8e3308211fce1a98c6f25523d042bac5c70a7512a62ba84a91e811dd63348d0e821715b480c40678b52042a024c049004e019a091c12305761dd43a3815a8fe320d441c87530ec606843f7d22710461da23e8c4f90fa11fae3a888250fcd1f8e26e90530fc600c23f3c7691b2e1f8e04c85b50ecd1f461b58ef31062373c37180c30bbe340a342c5fb0d421a123e7c50707ae179c219467f8d0a431c33f47cb8a06199c37547c38e120562053c0a70c391f0601c805907723edc05f83ac8f7f010487c4429820a10a2134c03704d11ede01c83aa8f6b317c5d892e518a11ece26e9052822f045c05e47b1a2f62e9c5d747ad86ba0ce4268935903251eae124808f1ebd1dbe1ba805b844a3c048e7818d26e600f4011805b25611db61b992488e8715442cc47338bb2155420740b1815602c2391c55715a11c5e2fd928686130c241c2469986720fd2349c2931cfd1a463d091c48d1b13fc3754681867202ea32ec703043d176e1b6911e8b830d2c797458f89e20c0a2c5c6f91f31162638188428b0b1e2c7ad458386ca372a2c0c5810b063b743488ea28b071a3434d8eae8b033ab477286951db5158e0618099023515861b984ec8a8f464c8c8453d86a2458a291c343047a064a28dc373069a495a262c37f04e512ee7798e6e894b001487b442f86ee37da1f7c29307c90fae77d91c487370d7c1cd43e7869245421f2c62f06a20ada1dec29306f249a21cdc335165249ba1ccc71102b10b3e14782f10ca20b3a1cbc4e708e10e4e782819086370d245f54305837e020a181c43b0a1d0b8e0a58ee8858318d470042698436075a130c4e309fe1bdc28c42559e2e1dea129c6470d6107e61478f2483c70dbc7dc41e186de3c8a0efc37904c1075606f8a7483a705fc23a41d189e60d8c7ab406f80de489a0c0d3631b09047608783f8822b) (ReplayFast.packedGroup 6 0x45c46e792a11a3e177c061814b0c963c0c70288f9108e239242bc42d11da215643184a110b1211e3478ef8908310b43a788ed09e213441c8838f23521f6428784350ebe20d476f81ab1dca20f68b88dcf2542347c2ef8fb4885b215c3a788ed09e213441c8838f23521f6428786b5035610b442e836b1bc206bc420849b108d10b63a7842d03561c0c4768391071e13c48d4875f106a0c1c19f83430dc2192c355862f10aa21cc6e785c1035e20f2216c857071e0e4447684d109e21ad43c1882d11961d6c46c88f3068e10b242bc74f11da13c42688391071e46a43ec850f086a1ad43c1882d11961d6c89f88570322064c098809910ca3be436292190c1216d49a8887f1eea216a43fc38f072223b426884f10d6a215c3a791a90fb2143c1b58de1035e2132432c8b310ca0dac43f48b383561d3a43fc8ed09a21d3c2788391071e46a43ec850f0d6a37847cc48578e9e44fc4768391071e13c48d48835060e0cfc1a383430dc2227c43f864b0f030b047b981bf1af1029e1548523014d1d3e7d8885710c223b41c8838f235220d49a384d10d6a13c41af87a306720e1434b8e051dea1d3c3c0485791da13c42688391071e46a43ec850f086a1ad43af883510ae45c47028dcf2542347c2ef88b31f6b030c0a5864b1e053ec60d488b911da13c42688391071e46a43ec850f11961d6c880810310993ebe1a49382909f23b4423849d109d3e9e2738fa10da1232e47684d107220e3c35a84f1095521e643c88ca9033206497e82449f3306bc4284f97a3ba22a27c8c66b0cc214ea7c4c4431f9d3e060988cc49eff11347da49b782de11e490889b69c870e441c78e429ed7139c36a86d1062a172c2e28ffd18de3f4c1b84f658672055427b8b28897b114c85c42f18d721bc425e83131f2213242d58f40855f0a3c17882ae9eb7173436c4f5782d21b027a8c3a107460914923902320293cfe34786c29d1f13947474f2d8e260562791c07f223a01e40114f178cce346668c830c9e2b10dc287485d90ba126c42c4f13a726143a783c4351e0712e46f44eff8dce12a2772cee510b93bee1da802291f3239c24b88f8911f192444747c589e6133c1ae935688c71f142314ef5802600341c8838f06ba1e646f687a102b60b0c1c24ee5893a218a770c8e9091e237a76fcedf11ca127446a4edf892e123c46d4e0587220e3c76f836b1c09378e424848f108d22c6459848f11611e061c8838f0f02378a76ec42724293b3e2e88f129d930dfc7d248ed821e23b2757c1d908a244524bac4e712e93ab628389749d531c3c0ac4ea780724532168c05926a63eda0eec1dd05a13a8e37b8648821f06cc08788b8823b0e341c7811c9c87489c26e90be90b706ac42d4ce7904e1d4c9138ce71df1043e08788c29c0313ec806410f821e233c00284e11c02390c747849911c53a3e1e8908b089a06340c583b51cb73d5401183a308e1390e700849f11b11fae3e887ea9c7700146b64e11807e1f82702cded1c0711f468f4e0191e2380447b86b5021e233c1c8838f1c061c0447981ad10c2137427c87990fd5380e0878cb9119d380608788cf1bdf1bec65c4881875a361a087c8c31bde10e4087483d907a220406488549bfb0eac1d4801726a51d063a0815a9bf323a444b864311c937de190831908d537d61be846a821f0e341c791ff09b6043a6f7c1b1109921e66c288789bdb0e441c784ab0eca067a6f5c33b2389379e19d86b307220e3c3cc87a1104a471434e92169bc70d742948525106a1d7c3d18d1f033e40e48e24de187220e3c25587650eb6068407b81929bbf13fc37d85189bbb0d247e64ddb8af61f026e9c29320fa37c488f41a7a1ca069a6e8c17712cd081e7518e31040e3a3a6e6c37503d209b46e4c3250f4937169878c709b7b3bcc4188d229b77368c6dccf3b1a5d163e26c858e9b6f0e3c1c887809b6b171429d4db380be3dc263fc4e30db12ede5db8bc318fe18646514db186ea460a6d6c35f0676133c1c286970d3a3b849a34dab89e213cc5114da98a1e13c42798a3d093a288a6d1c4cd0b1d2b0684e863521892afe785870e955f0c7478a4a878df61a322a3c56f0d4a165225ec321097a1bc21e2d1910a8e3b2c1e28e2e950b13cc8cf4a6d90623bcc27c8a6d033d29fe770937894df3bcc41892a114db452c68f4a6586f6307a4dbd38b201926d60208474874f3fbc1d391c8935b07ac075826e894b46fc50842db89d21b6202bc057006e156c25242d585b60b54198471d809e021c38e49a78d9201da4d2c29922ed21be0328d8a90db15c405f935c90d702fc41046638cc60a6c1724869889e076240bc55124f51fc635580030d61090e121823f05ad1a060c580af26e507ce0d481f286030d7c278917283e70dd4112826b03e6205c0028da326e60cc41a58f510bbe3684584824b0fe20c044d38a8522ae2a2467f8a87151225c453f836b09f221bc43680f10296054c0a782e50c961b9441a88390ea61d8c3b492271b9e021c85543018fe20dd4112826b03e6205c6d08b09134a0c0455f868103622ad2340c971155e125454a4301a2ae0dd4112826b1ea22d1c0f988170bbe2c244d6835d057233fc8b88e7f10724b7c3a887a10ec621a44358769244e1a046e78087023e00b4180804f215926b61128b09157926963f88225168e2c244d982251612)))) (q (q (ReplayFast.packedGroup 6 0x10ec053401191da13441c8838f0d660d1c08e82f1119e00442778799060f1d443eb88250ed2486428740118022001c0d4884885e323b409d83470d6623b42688391071e1e6472187510fae209409887690a1e3be43628099086a18242da9146823b3d5c00340d18f461d4c3d087c7000e23b41c8811d05e20c1c37a80c11482192c06884ef0902052c218830c81a3001c37a84c501820dfc34580d111aa479444b8df90c5e210c1a884e90b521fe40e68878860f001c1bf88ed11ba123c68e88e685e31e84003837f11da13441c8838f0d661e642778d1d11c504763d187530f42001c47684d107220e3c7ab84b7023a1acc3cc813b89de238a08ec8ed11ce125446340a783522142003c00710c101ae00381ab10c1004647684d108760472006c0810235001e47684f309a20e441c7800700d61acc1a384ab0f061d6c4168ef910362362003c0070d6601aa003c00d071e0e4447684d109e61e0c4168011000e182477c88f2802323b427984d1071e0e44255875b001a04c47219375028e227a003c8ed09a213cc1c7839109561d9400886b9001a11d4003830706720cfc1a38ded1176227c0a583e7115639bc4738503201a061c02c87310aba376a003c007071e0e4447684d109e61e0c41685b51b2e01ae00688f2800f23b426884f3071e0e44255875b032602649a88db70fb2143c21a8783105a11640068f75000e365c479400791da1344279838f072212ac3ad8193013236dc3ec850f001a0fa44688007115a029c1b388871e6621d46fd806a814f23b426884f31b6e1f642878de100d706bc4224007871e0e4447684d109e61e0c4168ef91b6e1f6428784ab0eb6064c1f481910e4e1d942958529000e149428f852706ba1f141c28de7014d004600688ed09e603442688391071e23ec35983471c8612ac3c18db702621d6c41687d903263be4362850f01324864304881b0b6a10d4469914711bd00360358011089a139c006810f0a06004c8d980f70daa1894033880b18be0bc207bc50306260c6437891ad1ac9004e281844d09ce1adc3688f410c6e0c4c18c8d6523561bc2006c0d111ee0c3c1ae806b002203dc1c6800d1de61e8467b83f51b32004a006c8ed09e613441c6800d0a1e10d4035850306ba004422684e71dd206840a580c3201a1b9c338867b075204ec67b43a9889a139c47684d100261a6409dc7a30ea6064409884730c6e35da009c4e717d62242006c35d00221164035847b11da1344009800d000e1f5c3ec87df1de61d4c3938ee9032233dc1fa874102750e3637a88f0861f01ac00884e7021e358c45c410f81a223da07bc4e701a20ce419f80f70df22fac45040f789ce2fac4494011802203dc06888ed119222f437a849d118903de06888ed0936128446f86f511b5033e0408186802323b427984d1019e36dc3ec850f071e0e44255875b0e4e1d94035847b01ee0c3c07888b906720d741c28ee922023bac0d0810f0f3a08d4008410f8a520034087401180220034293824f0ee21cf2187c1af01ed043e151812281f715641d440cf80d623b406780fb11b6126c46240fb91da128424e88bc819f034447680cf071a370413987cb062615dc7ca83b081ef01ac0cb88ed021e06dc07b8d631a9613a44c1884e81ef034447680cf91be126c464406b91da01ac76f84290dea033c07b88b1035e378c95a92ef1bae10ec46740f791da01ac76f84290dea033c1c68dc1061e03dc279819709a2043c0038383036e0b4466f80fb0a1e4c1c3eb8ef319ea20840cf8dc71b1903ee4768edf08521bd41c68dc105a2337c1e488c2819f03dc06788ed00d63b7c27984d107220e3c2558db70eca1c9c3ec850f01f60d7477483851bc2052c6f1818701022a3417c82f3113a0fbc45440fb91da13cc2688db70fb2143c07b806b1dbe10a437a88b1035e378c6f083631f2d03de476806b1dbe10a437a84f309a20e441c7830b067212ac4588765035e378c419888e819f23b40358edf08521bd421686b709e613441c8838f0262033c183830b067212ac6db88b10eca1d6c3ec81af0342063c28780f71bc5033e09888ed09e613441c8838f03221d443a98ef30f321f64187850f033e06840c28da719be03ec067442981a23b8447640cf871a14946e08043030a337c1e48809041a363421480cf1bc901ae035842d11e1186e283897480d723b427980d109a20e441c7806b09561d6c25b88e9092a232225bc62d09ce23b426886f51ab24b0c1898333032204c423a84730aaa12dc37786f10b520b72035c42d11da1cfc24a819701a223dc316913f08b21adc35f810f0a520e3400680070a3e1bd46ac92c31b8232b46ff8315062615540db861b1f1e03c440a80670e6a1bb40358ddb19bd1cfe31680d1071a23a437a8d592586370418a83130aaa3e3c917442d91da10b425088be885b125c47640d191da13440098011001a0e441c786b509e246a446588350ebe1f64287874f085a2104423885522e238141b58dcf2542347c0a5864b10ae239426988a502b60db402882e50e92225c146873f067e1e746f0825b01a1215e1c8838f11da46a441a88551a3e192c3af92a1029645c427884d10fb2143c6e780c30bbe3c1a42ac42d0e9e23b40d58854908f1d3c42381ab10ad211e21688ed09e213441c8838f23521f6428784350d6a1e0c416875f106a) (ReplayFast.packedGroup 6 0x9fc5c448798b9a191243bc49b181121d614c8c1e90e7321c432c49b18b9218e13f89da90c31134272891290bb186430789ea90b7058c01144818d260c0410f83e7131e205442d85c109a2143424093650a1e1f5c7798a2710662dda42dc3e70d26158240ac1ab07cd1a4e18083e70e0a3234349830107ce263c37c84d103562c7464c8a27102a466a36ec64b0dba09ba349c30107ce1c0c37c8705131e0e1c349822503ca06ac42d8bbb144a324c647833f0f1635343a88bf11a5e494c65e8c6690b7079411287030df21c141a6885b10ba17447858cbd23fa2c2488e907502d61eaa42ec4d126ca120428787d70fb21d4c42e920913ca36ec50a485d98d634bc5df485b944e32645de8c9520962fca349c3e7070e0c0438186f90e0a263c0d58c8d26ca1a4c268885d144e0ae443084d10fae1f64779875310b620cc06380c511122df459a92a126ea056e08f815b026a005242ecc8d26ca289c42e87d710c312dc28746938d261744646929f192a127463c485d9de620c44198b7916fa134c5a24693991a4d9424084d1144e143c63487d70fb23bcc4188753106634bc5bc8b7d166a134c3498b4490b720cc6e78b7c89031204646485183d24a1a40dd26b21911d0696191c10a4b17146f843e79856214451383e70e820c0435b898f10ba326442d8c950fa21e840ae8bbd0a4a1a645f9876f10352176220826090b70f9c180874110ab1c0465c474983ea42121f3c8550e820c0435b898f07ce3a8c64c8c6906be1d2464a8a9310360bec17a8bbd0ede2fca3a4cea31932138c38091ff0ea23bcc0d68a271b9e030c3a4881b0fe617c486f485986a6009242ac85114020f9c4c787410602215440d4857803e0ee242acc1306a637d4618874910aa494c5ea8c2d1a3e20d43a98d2f037e2e7242ac74906a637d461884e30e0214843f98b9d0be207b413780c31b9e1d7c3a98d2e90a306b43a0484fa5520b72423c2dd26fd1d063a08c8c871f141c1bf81890d6e0e3c0ec80b5015a114484692468e830c044c787411856211c25b835309a2326427885250a1e1f643a991ff220231a404c8ece858f41c413842ab867a20c4779929d058e0aaa3a0c98f07ce30ac3a08f53108d1d0626887408e97056c00ac74b0029213637a830a909309142034847850a2c722bac5cd0ae920561b5935886030c0464b47dd8fba1a62180c98f060220540d9881b90362c7240ac30103662052422c4dd14ce347a40ac3e70602263c3a481ad102a30ac64a8a2709ba211464c8a6724a645245f9484586ba21142f987e323fa0bd45f9484586ba263c1128c6901422a4c2d882fb0b6a45648da8bbc902b06b43a4824b18560cec4708a2709ba149c64c925314ce2fcc68f917123c6195432c8f1f242e168c2a287188e931d2461543e7902a263a180cc8d0602263c42288471092213425b83e6909b4adc5138103193121260d58300908f2ddc13c8b1c908b3234180898f03560d2c513810319322a843d6410389e6133c1b593590ed2040c07a932e86030c040db48418676404c8e24741885a289a2c7c3f91e76163a180c98f102a0dec40d8b1d044a30ac1438c8d15563d4c0768c9904e2177c2f885eb06021d045de481b850a30aa40acb7704fe30aa408c33f03250c0e4198ef30fae13cc2668302901714cc84948098d56201c35848019e4646ea3fdc167196e19a45f147f98e3a170a3e9c4750d72142c0ec845110d20dfc7a845a182fe491a1f3c98f03560f9c2798a2687cf133c513850f0fb20d1c64a919f0ea6209c361849d0fa621dc913860915aa04c41f38ae506c607440a681510e421682368c3cf0da11fbe33f86d08f9b133c2878f390fa91f1e3a98eee8f8b10f48cf47b9869e0624149816706ee4b8c8f389bd1ba51eb664a84a118a51e6e8e88783a0424682109c21325251dc612290148ecb457c1fc472989e61ca4419474f8ace17e438cc5e510021c623a4c28715551d1e2a2861d8c3a2044363474186f60624112834f209a1cfe0e1853a8e7b1aec7bb47358ea247fa38ec7fb0e31001e003871c8a5b001c2964721800e1fba00ac00700291c66003879a8da3001c3e646c7800e1ee233fc0070e41197e00387188bfb1d9c8a68f628abb135430c86c68a531d9c2948f628a57040c71e4529a6464532293c6fb0c91149613f8b768a3f177c8fd44b7887a314a255d04d0cfd120621d8c68885b1eb407a8103260d10a61498d1a83bf07a40ef43e9853609020efc1df01864442126c75f0ec21dfc3c7824c87530d4c23543198a0e0c621c8c6f525520c621c7c4e91e160f442e884c90bfa47cc7bd8559071b0ebc00d845686331bbc32f922e861f087c8448f0a861719943f942f18f4220941c2869d262504ee1b586b51de620c41638796823b0a4c3d2410f89ba1d4441285231b2d034626d836b1a6e33bc88040a7863e39fa035c0070c22013c78491cd105a047c09a872502b61da484a874680231d7c41a8d1f2542192c0a585da800f23b400384a11185001e478810f000e348400888ed11c6123c46c4011800e3d5c00880a711e60344003806b0dea356490d92cf0dae0ccc45188ad254e2252053c8ed027623b42688391071e04743cc830b05e21f643a984b7082e029a178c8ed09a2001c287843b03522132053c0a7000d047600388ed09a21d443eb84b70a1e)) (q (ReplayFast.packedGroup 6 0x1f2c333802a861717b462f402ba5522064185400b801622ac28681b7001647b4234400b801600ac980418f868e2622005c50d036e1a1c0c7800a8d0f00ac4b4800b244a228c34388d5876618aa343c02b13ca235434349e58a1a2902343c687181d069e2828169034d228e451850d23f12626233883491ab126c46a934092ab139c5f548a3805625a4451850d001606dc8cb8a70914700ac005850d14821c3c45f88a10a1a002c45f8447039606dc2688a41244a3a0c0b4802b248e26241d9911506ae06140e681bf267e16646bb8e150bbe372c54447b5882a41c20bdc17b02e62292315c575108500ae4f287b50a1a002c01593050a1a002c0db87b5031f3a0c91283b5031e18aa3dac50d036e47b45328469801614340db8a0108d2143400581b714021ae445187b50e25254e4a9843712a929c60b48e830396491a532c9e5119d290669081b6943f018c806402b89ca113401581b693cb279450f88ab8a1a06dc00584e5089a00ae0c48505115611340a38f4d1e9e00ac82d4a1f8a1a47e42868a1f036d288e13f828714b9287e4f28a1f144611a6268844d1e9a192c2344a2393ca1ae43da850d143e1c4c4514a1f8a1a06dc4f2800b14030624226834f028e0b040b490091e9a07340c383291bb5279628689e5036d27ae24d8a0c93cb47b413f89bd96de268624d8b6493133a0c0b481cb07ca0c74923498389d238624bac14b0d8125ce1b88d66929b19ec173494b8a061bd48b4442d89a210b2489c44d09ce0d4c3168cc51f3a3c2c76648a9a4fa19ac454490f816a1042484cc2723ca2e8a47dcbcd23ca322a47ccc0523ca2e5a43cc353095e114c36a88791e8123de2a8859491e7089453248f192d612844b048ed88763712474c7d71e29239621d872891c71f643ef872710812356608858f18491a1e601858f18190e961d2898c881b02d40e08da48017002c20686870a1a001474781b7114611347a6864b23da1344234c469094222ca45cc0391e5122ce4cb88d31875228e06084311d911a1e28687110e261a1c3da81b69123139c1eb83d91f423d5423947b586a6139c226850103123b2426483d70856405433886770aea13167d086d8881b002c206850d036e0014226850d0312131405f9393088e3d348f6864b00061344234d39311ca25da001c0031d960f041e68eb71c5e205c6ed440d8a1a002c7bc8f5702d21c3c1a988a2881325344c4894b25ca26721d2c94f25ca26821bbc949130e4b944cc41e792e6250c972897a8017002c4674053816a1744274920a801714340db91ed0016014a0c7c0b5076623141d284688017143400581b682e3316c9728baa8017143400581e706ee103400283b50766087c1e8850123da18ac0b884150cc2224404c84030812063c2188d810a7615440e190ff078a29f20c7c1710cc2192c22a91ed098a13447d28ffb063a0d5c7f6812f0c8e04c43f887b509e21b8441a8753031d22461d983b50c5605c433088c5218a104421184688c574454452440d876602d42068661118a0e940db846988263e921d2c8c5016a108c21884111b020e9429d4413862643ca206c0b50a022324246856b08a60e94462853b210610846c041e780160f44280850d06ee104c34387110e26174478584e90b1a10541e883b503ce1f844528423081910560c5927683cf02d420a802b03cd104e1d985010c56123422988c5098623246c983d1076a001423488a520e2108c4598fe5082511a623481b68c57199c3508abe8ad72324246919508a62312234c0b507a214040c48f170e1e17447858f3508d2403a1bbc50d02d206da177cbef03a2288a164c3530c563d6a0f3cd19036d002e286800b036e47b4029c8d52601002e2868377036e47b40b483b3001619bc8d792dd240a232422986ab0b261fcc323400ba72614342238377036e13146ea889109d614342239393036e05a473d91ed032e3754002847b1e963a340058ed511c6120c3be8e6d20be363c0c282ee8017014c2b582c903ce002a0fcc2ed03f10dde2868447036e47b445c8cc30cde0ddc90284311b26070477348e7a04e061a45cc50d036e35040b48f170e1e22460b48f1723da4e4c26888910c9622e4472c8e5181e09fc5b4489186a605a478b91ed2726134425c88c91e9a364c1d98453053e15d436c86090c5614ec11485b323ce177c1ab8dcb11ce126c4488be517ee2ec2471c4d111c622e624d88b911cf309c13f8b7291c7238c472c4f11e5632ca471cbb10272314245cc4f10a1e1f5c41886e122b622e2470c90112124b9448748a5914a02b401148df8452092246ec6b9044a34f246dc35d26ed080e70e82031d011116279844491b3140c76e48d584fe234c24e8b6e90bb217450f48d384fe2e1a468c35f0fae47843ef48cf92ee232e24d8986919312bc53848c78b6614ea462c5cf19a5229645280228427084c10348c381fa03d472848bf8c5e3c2a45ec09709720f6c7c848bb86be22e61b48b3c9167445422a905e834f0dec0d348b188a61232456d0cb0d59228e93e88a31f390bbe71782ef1cc522ae8d68d80915311346998f9107424e32452cfd12049228e2e685c71f21228621e8c2e913f19bc951489d84fe2daa44bcef310623cf467c4895850e26c2449c16f21f5224624d8c0e911f09fc5c54889866a4a9a42dc16d10b5221e957882490ff) (q (ReplayFast.packedGroup 6 0x3a3c18e900907660d5c190831f03564b1c6a58047166607f40e080b907b210cc2ef8a4109a211ec357848b2726472c0018dcb18a905c6020800b06960e2c18f854302e2084c35786b11f3e19ac4628249110a00f482880ad1d06216c8de802282e306fc0058041069606ac53e92bb0186150c0e085011a9629940a485930b224c241d78fe5247a425c46284af0cc205c42464a7d801601040d58d4b037e2994520c26922ce03f459e45438082002c1a5838b06460c8418f850d03564b1c6a5939309d629047a582130a852906520901d26464aec39c81bf0292094c1349369030d290602381bf0a02070405c83d9099212143be8a4094cb1ac42adc55b04a51d0e80e93232261084e1098a6488bb1abc53e86b088b71d0c22d845d030a39aa3a1ceb5030a117c73342138cd61d0a105c4c31155081e10382131c46082c74245439d3a3a342a182091d952d866a48e149677017402a821c942f285c29d4a559b2e28da44fc1ab0015150e343889e833b14bc8694041801606742a1836f167629545b0866f02de364c0c3804120e12d862188b60968b14dc2cc4b3b844a3ecc87e4a559fc210840f1836f16be2954337816f1b2648440c3803b1ef9295679e81e28a8706740058d4b0a86030c0d5923314aa2cea59ec005087a4e4c62e8c5b141a3a3c6e78347189a119e233875e94ab48147a58a549677356c54bc4d113621ca499a844494ab441470a4543833a44140058d4b0e0606740d592050a8610d452a88ac94c72d0c2c18b72921f27549cc8b68915b13444d8872914c2040c53145438016352c381819d03562cec456854321d922b60058d4b0e0606740d58b3b240a3d2c002890f1ab622b470a490f8016352c381819d03562cec9028f4b000a3a3c87688ad09a2177c70a8aa3152e126c4874b3ba20a4e4c44f920514ab3d2c4e7d31b1c29243e8748dca915b3a3c8768fed203601647db8067121e020a44fc4d113621ca45308a630b1e29522a1cfed20d50676002800b06960674112836f0a86227c0e188ad016a02b442d907108aa140450b848d1c8236047c848ad83863ccc2e481c11f22364c838489f83ca1c0c39181c11fad1c8e1b7822506963ccc3a687390ba60cc429c85a923fa078414f80290d4b08540b181868a870dbc112800506963f840f181eb05de150c05a80ad114a216c456880d030d150e1128723204a070450b802285df089458481e306de079400287030696074c7c281c11faa02e41988021219631820e9c36f044a0d2c799873900da174a0cec00b000a0d2c0e9819d05de01540d592bb1f8a48f40778fe50e7206fc2e4818d043608547c88ccd0d5a432c1c3833085df06740e9807f00f2229417786a51b250bbe44f819d00fe074c03c88a5001606ac6a5818502c6115409782991d06062c002868b08f614041e88d931d1e3914816864b0d42100c7fd85df033210f462e8a0d24ea2d920ccc4d105de273c0cc8e571cba39841e085431ca9273e268881913c2160c4e8419989e61ca40cc850f1b961f645b992e716750bbe73c8e7308b60bba44fc19d030a067403f81d300f222940b1845500160d2c0978325053a092411fc3b3118906760e9800b000a1c0c6a5823f018606ac99185011d1e0b7c35285930b2229c41d781bf0ad605c60a5819d087a05c4626419d89a2067440c89df13ae4b944e7481989a227ac40c42df83564c8c95d834b037e08740a4805d04be061c144838705be0cc211fc1d30016227c11f4989876a229244fc6a51b260ed40e088a4847f00141a5821d0382227c056823f10b6061c1c388ad00ca2292456c18b1e6d227e0e1821d037e0014381834b0e9a0e1c05f89891e95074e44f821b03a5207e2d58de883a7227c2c986a50d4e143400580050e060d2c0d5881f203a4c8c280874d075a0e1c0df88ad03a64032456d323257613ac0a481870a024c8c0b7922110b606fc1ec82c50991207e44f86a50d4e14342238b5f167a113440f8187119200ec7df846e903f2cf4286844716be227c2c986a7000a05fc456881f08e92cf6286800b088e2d7c002870309d622b459ac1870076409c0108ae5837e0522456c00b070e2d7c599834b02de06fc0e08289047e02e416280912051227e0058703000a0d2c0d5889f203a4aec3a688ad1f8a06fc1248739042a174c6668a898a720a7c1c391e6915b1d340d592bb03820d2c0df821d04be0e1c4568330913f002c28681c1088e2a2444f8abf830a060c55f86a126752afe22686ad11922a363188cd8913f002c1c381bf001614342238a890696060c0e08079000a1c0c6a58abf1faa49c401082270662227c0e18a8c957f070c5468f910452011a546c6ad0972191c29b901b26a92a260e08005069606fc10e8b5f1bb208fc05c838706620084456c2df030e05246cd8f4a85bf05bc16f88ac84a73e7c12940ff9512383c07f8e3c951303e407a8e068403080470b4a7d8ab63e42102ce17040a38aa023c7390492011c2e985391aed299635586af0a9a2992177c81905de33fc4eb4a71876a3f92532c6af07661662520c6ab0d5e12e4500cfad2549279639e88c4858b13041628330931319bc3568647076a1c5c16a86629157114c16291e70a75228e21d8b6a85ab05cc7e882d4903336ac28787d71de620cc50e468788762a72234c3cd07823892015c273063a) (ReplayFast.packedGroup 6 0x17fc30183d90db21c5c2659393134a22b46d487d70fb21d4c34a88fb0f16160a34ac6950d363b422c1cda90fb21d4c47d858313f5106e35b8fe103c615e479986cd154a132420d8b5e8e47002c01d87231481294e748829e8e4727cc1a588dd0df21ae40f2927320560394951801b01721c8a520c00b12fe00ea2b5c1f50ad527ce6ec874c9353184c51047178d6e139c845441d86c611121cbca611dc6295a107c5750491055e2268396824b0c940978fd0808f10ec63a802f0c1e318a01dc00b0076083c3f480c3000a000c2868501008e10d420e81250df216742238cb509d2023c05a8415222a008c02e8e15152d0496001850d0e12002c1078047084a10d4280803b0fd2000c90a859d1e96385426881ab0249011e01d80050e2e011c9c985d1196a3c2c27490c9016a3a3c3f040478076083c44f8d490016055c3f480c3008e2a5a38bc50d00061c240abc00b0076083c3f4803b041e055c001859d0e2e38546ad47178076083c0ab8003001606ac023871682af055c871459f8a66167a107c03b2636083a38bc4d1024b04942508470841f1404002803b0006143438b8709041e34d41e88cb509d2262620a89888e2f00ec001859d041e34d444f89a91c2a1c5c7a549a9800a3a3c21a84d1024a12745514989816a2622107c03b000616741078b611ab5083e01d80030b3a22b44d2820f134a00ec001859d115a134444f869f0249269672c80f91c3922b671580f91cc11fa60d5923288e3294c39489a8824b297c39489b28097012c3948a5c8077002c001834b0a1a0e1c01d847100aa06ac0c192bb1f8a48f47f280050e9a06fc10a82030e7a0b9c092867d0aea1c22101c2c504051d0e2ba856b8cfa0b9a238c03b0016000c286847103560d2c22e8d9920c20ed438486750cfa15d491e4543918a0832245c16f09160a6e91e8fe50ba20a6c38444718076002c00181ab25764c8c238845c8917017459d92c10a850a6e2809215175a179c192829b0e7235c2238c16f15ca061a101c501091a0ed4951924a824b1404218921480770014101803b024a01fc03c88a5031602fa101c20300760494001850d089a366403f81850e12139c23884730c6e0eb2101c00b0a1a000c0928203007500d601c803508e1080e2808183201a111c7ec848b04062f9a245c387069601641d98743091500ee09280030a1a00ec45684019b321c2435b8e8e80770494001850d0802111c5af8d990e12139c01d8fd509ce0014850908a8077113401f803b08e11006001850d088e15ac5af41258fd21004092862b82de01fc31547c182f61f02092c4010fd20494001850d121f001448743b183820ec2487c3d10a0205bc0c387170e1213a420a81c115c91c5e28084212429100645687e9024a002c1c3834b000a01fc03c8183030a22940c584550a020f4426483b30802100c38b48ad8006117240bc32504520b9433a853a8fd334d409247c185ce1f0417247db8e123c2c27485d10fc243221d8c503242a2eb41d887c1853207bc452445d9e9611722b5cb33076615aa315c0790c5505ce0b989a48e2f09240df81c3064a3f44455812e8ad707f42a1445d9682150a092c00b070e000c1a5850d0a020ecc1da812507a23f3c22e856b02de01fc315c185134a22922b5cfd90ad600cc4528455230d15ae7ec80050e9a18ac2ab87c1030615aa22ec00516be150c05a8f4b114a0a6420a8bad09d21c22092c45d0a02002c1c38003069614341d981251ff6436c21983d924e2122c90a8709037e1c5c4d385750cea357a38bc6d90386203438b86448917436c1da848b098f140421983d9098e155c6bb81c104820a74011448b876a0ecc280862b0492122c0e0832525663f42092c3b507664e4c002845d0a02002c1c3800306961d0c66187db013200cc7ea84d10172089c6ee873d04d2070c09282451d3236a43ec875303260cfc5e347db8016000c1a587db0b5217d437c85d30e720c945d647db8492070c4068325045214ec33987e88e870e1c1a58fd90e8618ac0198dd9030602e42468227037e0b12315c74d0c551d0e2ab85a90ba61be42fa462b849206fc0e081c31fa222ac8c3445d96be1404001845d08660ecc6c787db0a8723dc10e445d80060ec45af8f4b02de2cd21d8c21d04271544819420d9fa21eaa101c3d924e1080626184551fa20b12020c4eb01723f54834400380160d2c0208f2f000505c699c8f32800701040b8821302e20104005834b07160c7c28681ab00064aa410f8d4b0b22111c9c987f30402407412485c70d9e3e4435542018fe63fec80d862b04d2459a0b8c00b000644fc020821f06960e2c18f83b10a1a06ac963868b0d5e3e7c335857504922ccc80e8447272607f47658eb71d1a2cfc73140478406083410040038082002c1a5838b06460c842868003086a111c05f804704260d2c96381ab1a961abc325845d1b02177c26888ad04fa298c24d890e808f0d2c1c58323064202fc0e080470b26108c1da8421114a36047c88d92808f06fc53240038082002c1a5838b06460c7c18e81ab02e20ecc74790090006084c3a186b11f3e205c69988850b5235da001c04100160d2c1c5832302e23a3c9c9831d20120d5c19081ab258e011c061901d000609a485840039e961344357848b2726472c001844513e5011e020800b06960e2c191850102e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4192072c0eb01ca3d540b881e502521b7c7eb90cb266104a60f2836f044a0d2c39c85d30a7217ac14f81e10d4a418a07fc70306de08940e98b3305de07ea014c00b1a9600ec0f2850d0052109c6a5836f069617cc2ff4029801600ec0f2834b22b217cc815927302e2078433885b5000223740148129042a061a077cdd926e502fe3ec8055904e015201dc03b1a9200ec8828003139e247202ec49b12ed015689787c68097000c98240418d7a497a01dc041001600ec1a5838b0642000c10f8005017e06fc025404180160d2c01d92c703fe11ec0208f4b030606140df82690ac101060019393007625dc28684471ece1cac717403b808200ec005834b0a1a03bc02e81ab01fe015414d40ff835601741a5848a80bb0d2c1b680ff199a01740f8923d1fca23149b983e881ff19bc0d1817905ce198c14c805d03e207042a140ef808203bc02a800500160d2c1c3818303564aec7d48fe526e606fc10140ef88ba002c38180050076000c0df80959d1e0dda020c03b00161434020862b06da0254077866f0802070448787da81df07043e040959a960ec2020cf4b00760104315821d038607042a3817b05cd0106005803b06960e1c02081bf006e0f44280800500063a3c03c8183030a22941448e4509d2012e46581e680830ecc10e81c30a8e06fc0e08501041612340318d93114900ee44f809500160d2c01d836d0a1a001402081f100ba097c91e8fe505121ce439e82d715a215d410a82170eda1c2483082de80830254005834b00760db444f850d008201547e2818320b23f9439c84790cfa19ec0258708812b025410a850d088e002c01d836d038603fc6bb857701dd03fe33a928681df00ec005850d038603bc0df809504d200149c984470696000c2fa85a90b5e08a41248dd902de11e417387090efa1b2c74c899681df140490a86730489025600293930a1a111c01d804103de07c4005834b06da227c00181bf0386070414482d5102e14ac16b8d7715ae177c48884d10a1e41843eb87d9130e20c43a9809522e247944a74095a3ca2402020c03b043a070c020404b809619d429d857511bd012e943908f041d01062a39058807700ec0058041113e01540df834b247a155c077809500160d2c144923d25760ecc0258a890ba5012e0028501247a0a242ba86cd1df900ee0df81c3113e0104005845d0e0629c49b992bb0696017c91e83870075010600583870a024e4c28684470082227c001834b076a0ecc0c1807f09a2012c488850f0fae03fc38481bf0332080424641999fb24b347fd84c70db103fe1c38183009614041a58703043601fc55f81bf038623841d2820b1aad012e280834b0f9e06fc0e1820b10e21232020c00b0a1a3d2c1c380050a020d2c10e81c3038206fc7b3854708ba1c0c353859104160ed4246817f08ea364c42d8fd1008245b201dca530481000e005800300761702001c2112636227c07f8199000a3a3c00182110b3a002c1a5803b258e07dc10f804b040e356a025c59d03ee140410384d10b3a11c41ab804b06e61bc42128eca81ff00ec0cc80ff083633841fb84030a0226221abc4d11b521f6441389b115721ca41cb4211833200ec00583d106960e2c190850106463db41b9835703560fec06192c7043e000c59e84d1088a206410843fb8332002c1a5803b258e000c1da838b08ba070418e8183030a45dc45242119b5211143eb89dd13c24d9c4e84199801606ac1fd80c3007613b40cc916f00061fa410843fb807606642868be707b214341fd9271088e106a1fdc44707f513b601d81ff08f606fc2768183030a09a410a85618a1a111c9c98e8d1cf63b2c8e58ff71cd913b600581ab007613b480e850d088e1582276c00b0a1a00ec276831d033215e40c1818500f201fc8bb802307b22f9a2bcc50d033200ec20d841917cd08462868447272616742bc8e2f04223b2a2bcc687152d066621881988ac34e4c8584199801600ec1a5838b06e606642b680031fda16520ccc00b069600ec96381990ac2108401d83fb00662ccc04145618076108420d41fd876622aa0ccc00b007607042b085010356177c001847b0a1a3fb480d8f1903fa06fc10e81850306111c9c983ad201a123474d88790c7e06620fec57915a207f459985828ac3002c01d85608b070d2c124831f09d914ae1b6873c8837459c08280fd1c1d0fee461852b07f5031606380c50cfd00ee286800b000600ec20d842703ca0dbc1a585830bff07846c082250a0217fc65e8709242a35ca2ffc225038607040f68a1720e1160e286800b000600ec20d842703ca08942c187090d6e13a465e81c10857140421587b48b0717cc01d442783c600140f282250a0225fc1e88e8f0e12014c2748cbd082a07ac452441b801600ec1b7822500060d2c28689f3083605bc39e856b084e05c42ba8cb10e11109e01d800b0836089458481e302de15ac4f9834b06de1cf40f280030a1a25fc38486b70aea0b5c44288c90db1106e005803b083605c439189f30006143438486b70d9a0b161a581e5044a0dbc162905e8837002c01d836f044a27cc28680030e461c247f0834b03ca0b142138f590835109e28086b70d9a109c264441b8076002c1b7822513e60d2c0f282c50a1a000c39187090a02106c59981fb1fc217ac60f81e30af2177c0d581c3007a2a946c5853b0172) (ReplayFast.packedGroup 6 0xd4c1838531199a19bc90281ef076612346c987728a6306a43888d9924ba32745168c7d17820bec8f28f0526550b16162894b19410b163888cb1102d012602485310352194432f8ca104d34aa41a9866504d2213418e82c51f26439c36942c5895e171c2ba86cf058a181a32fcc8d035232745168bf509260b3c63e86d7178119466468b23145a197c5fa4547964609dc5bf4531809214c48ee8ca08a63012464681dd06a632746508d6f0a5e14c496d849318f907765918ca10c92200a024c0490dea3282024c1a90e2201242a391570d0a280c61a8c2917ae2d540aa86511cde0b3c3b08b9f0f1e06fc0ee8a808d0b012464e8c8d035228b41cf8bf48a8f06a42a38a0315ea30a45eb865fa5f236122a3c7110352151c40b902b0be6037c1be90811a6e4b4c8c48351231a09c48d389ad03da0c9434281c5219e0ada2a3c65f0a8e0294592465f814a2bd22a3c0a5138a2c6c573839f85ea0252024c547009232743888c3322ae06a432f83390f121d4c3d1839f05fe2ac232fd157035206fc19c87890ea61e8c1cf82fb17810e7e8e2838506b62762024c7110a8e30cc0d48339193a323451684f70092052c10182fb05fe054e5e081bf156101260d48c8d193a455c05183391032027402480ff84f62ac2024c1a9145a13dc475835b06720d4c119837903fe02040df8bc105f6471410187a10f46054c0a78ef30ea6197c7c691e50e5a1de463e8049073e093c2738cbf1c421e5c77f80fe903303c45c0888b13b22dd440c82fb05fe2cdc0df8a5a903313dc1ae91c504061e840a78ef3000e3e323ffc2ff14d106f60dd81bd0f2d151e38887ff0352205c2a3881915ea2c944e28a4b06ba0bfc69b4819868636143a987a3193a30cc5168ab105fe471240bcb2310072dfc13b8c328fff029459147ef8c220d0453f47e98396008a12ac35f04aa44ca235c35108d51f763348ad68fb736cc2194691a0424742253c4df08e50c262538dea859b47bc348426590623bcc3c5920919f2099494541db89f20d7432782f51322456c0618837107609bc3c7872703b60c24166474b868e1ffa38fcdbd0ea11b96915874a8cb3361490487508a5b1d443b4426384ae1b92045c33b04960bb44448d0f0f42076c779813b04c6373c04586590e3e14b23e6cc1502b91f1e26d835b05f60e6c0ae8d3707261e84051809d1de620c43a547c185da02523c4c4db22011d2e9508dcf1a3e047c066864f0e951dce22981ce8eb3193c3ee47479c824a2a395ceb1078638aa057c0af082a2082391c6c91f9215d236ec5f10afe1b36211826e8d8f11f473846a7844a0dd443a46a5823e1c8234dc61105f6082a34ac6fb0cce20fc33d46878df6462a33dc667150d19ce1af92df22e221043af93608c57052c7004603814203422ffc4cf1e3d17d631286371ae117ae2d187468b9b08ac01145c18c922ce22d4c27f133111de13b89c6807700ec23b4583946e3d4c5c4457986e6077c79745619b0a2b322a3c0df03d246320e4c1c906e1150e2e686c90b8e1e248708d70880308ac200453d864a0c5c15b452b8ee61b1a276c2251b29134e6c2892083c307d40f044c783d21b7453a44b38f7627ea245c10f0676478c09d82371b2d12266f9832f0edd120619d835f1b5a0bc43d18831104e3cfc9a341a383460fd223cc7030a7911be237919e88e326048cd8b0e80d73c244128ef3254201ac6e7446f886a1d4c0bd445d89ce46cc009442b876634ca213c453148d10969ba8135826a04cc003440388761f32200c3751f990fee06c802287ef0a0453543f186263c6a1f4d1ef05ed0f6e2ef921e860f037c6d042f7868e133418341dd85ee07721d8c14b27090e963ac919a872f313c8f28bae8723052c920438793321f544954377971e1f5456740af9a92019405791611ebd0d5e6c28ae8839f02bc2ba824904523f440e7853a85df10dc62e42df9b0a24aa16bc43b13350b560c58e44805f00bc4cb409586c63d9201dc09501e200ea005d01b00150b1637a884e85370dd442842698a0e0e4210ac36d1bb9015e10a805684bf1aec43442438e02200a120c003090108761128b0884231c54437420f81e227ca105c33919f5080e1ae8b2884030d1c24441f786b234920f3c0c321b6355a0f1c35b06be0d744f041d386b60d744ed41a39dda134a0ccc0710f4505ee41a875f107905c677c85f90ed2365c051809d0b6e16ec3f740ff851a0b92015c6f5005503967b389b4812b2d5c13c8af680a74d2c5ae404b87b62a9a01dc3f100530a14565400b9fda019a001c00b069600ec1b7838b001600ec014804b000a0794112850d19623a3c0018709084e13a465e8053085647f2001c04b001600ec0028e8f000607943818376809700a4005803b06de0d2c11280ef0e7a02540b7856b0a1a140407287090d6e15d4799817103c6012c121906081cb002c01d802902de079400187030cde40341bb4095807632c4014c0e50052002c01d81e5044a0d2c286850107a202543848ba7084e1adc2748cbd01d610543d540958006002c072803b03ca1c0c002809481cb002c014803b06961434072870901fe3f842f885eb009605e622684e71f4204a623784731d7a1b6207fc6b702e216d4366800105890396280800b007607941b7822500060d2c3818377089a0ecc07f81710b6a039400083310966)) (q (ReplayFast.packedGroup 6 0xa23c7d3290f13125c24a8c0a8f0f090401d4029835600a401d877980060f9c3b9c49518111dc60c48ce48ec30d3c214452b8876467a014c1a900510486090852a8bff1d4c41385fe8ac315845b64141a16e0504095905a8ebb09dc59645ff8a4617fa3a0c49711a51cb658b849b16091cae24b89968de7468459842e58d421dc2014c2e500520904376c49516c900a6014893a85cb0b9413f894885cb0b9413f81bf0dd709ec48e46d3891e261a19ec63520124e0c35886ab052e43d2172c3830075098e27c86b506ce088419e8d850ea23bcc41887972542373c146814b05ca192c13146cfa3a639fa354c4dd0d66043c01892d120a51a062728e5a8cc74bdc12f88c48beb058481b459786ea39fa2b7c01b002e05f2234c56f08d21caa2b7c3bb078e0f2471340ff8d6e368478080d90d01037607f8c32805703740f7802a8a8f0204956402b835e00aa0f7c0b30ba213a452840a79de6029c5368dcf03de030c058902500450e0641a875f1a450bae03d8f28853303548d3413f853204fc89b42ab89ae367206ec0dd035e30ca0bac5510b2e20742b78d8881bb05d406e8bf50d9e32842fa8c6d09d22c8c1c182ab17821aa491685c50b96323417582f505e63274558862f1f22489435685910a750bae59186cf01ba2fd465082ab178248b4646895518fa135c1af833724fe414c3d0823502750aae3e68c9d05da34e4646833724fe1e843d187530f0e47941558f8118f903762a385f518da03742a386cf19422c8c51682eb023a0a0455842eb945a17d463685470d9e32845918bc105d60be41c08ab085d70cdc1758c9d09f20dd41af932b23f6080c3d087a30bbe052c73f8a6d0ea62964331831503ea479429d8d8318f90bae27c839b02ba47ec1018c8d0f421e8c2ef814b1de620c43a98dcf1a3e4794061864b18fa0bac80646cf8a8e17d43208c6c8d0b1a147b585c50b9618941b88c6e82eb06a451640dd81ba330c2848ceb07a2110c219817520dd103e1d1840e8d530d449c08cba8d0b3d247b58fa70c6e17bc637456d8dea4b246ac862d25860c541898f8f0b8a0b7429d86ed0ada1aa209bc11f026e001a175d21105d519c627c92788ccb4b243a0452589d2420c6718524897b19942e285cb12e621c431384bc8ccb13a49a48f49130618e42f78d6685fb0e0c17e46418a0e037c320461f86fa1bd496486651f2a0c5430f837114b214ea30fc6f50c3e3e3a332c5350bde211a17ec2fd0ffe2f0a32fc6d51e82154c6b746418be63e222fac38307ba00aa298c27b135d113e18e8325052e2a6a154c22b211907f66aa838483b706a44f3402b98da00ac619408b81b6008a015c1a9145a00ac0fe82a9089e08cc4758c9f03b60cec26c925317ea478c3628ef9037e16dc0458bc0889f327c0c08b22855300ac36d81fd0e1e205c07f84db193e2dfc696871f242e3c7c3b4922707da06fc5e08f6705523a52166c6c9216507f60fe8c32839f48941a983b3076a073a0fec1a9005607f407f8a2d03b70ce455882811646076c5fa82f3089e49fa0edc1db09120b3417c8bc083b732740ed82ff059a2fd2227c8970f4103fe07f8b7e83fb06a4015808103fa113c2768a2d17ea13e426d8339037e2f04176839303ba080a0edc4f903b6327228fcef3000e0682227c35f03522c8c51680a509f2136c9b787511de64a840d0814b0186496c0688bf483b7076c17a851e870337246ca41fd835200ac36d8531102e0d4c5168b7f089e0e045fa81c301a248b404c8c8d26e606fc0fe8bc0889f483c0df8bc10e3e0d4c69491e5026231f4273862d1f3a11cc227857483fb140415088890f4207f46ab40a7864a029a298c1a9102e23ac5168b7f193a1f1c32f42698dea09a2114c4e70db217d4114920688bb0de4320439180ea008a0e4c66902d629d488e829b1b6203540e4802285fb0bf417d8ab284b304f40a1802283bb052c91441d3889a11720a9c37122fd00ae61981a90056077465084db0352455c0a98a2d03a62dfc64f853117ea1994646915716fe19c464e87cb04b20e445e0467189b60bd41f589b9041634dc5e08c7d0c120264741814708ea089c0228efa8ccb327c35983391cde055413d8ab1037e2f0414782ed049914c664f91dd1ade32741f581cd17810e4691282c5839a09120a9d15703521c4c51681d316fe327c0a98c8d058a2fd429882598d660ce414782ed11124b943d08c7d12ea09620a9c4f707222fd404a82f305da054a32fc1bf17810e4632f8c7d25ca2f041a783bd08520e4232fc6690a0e0de437985e70bda34cc87086ad0fba164c07f42c58cce455c28386b902de33341bc88d905ca232419280ae83bb077461b818115e9077623688171942335c32484db0e1e205c7dd8bf503ba060464f41dd964e271458d8f1f00931d74737402b9866012416281dd005632820abd22511a900ae280802b02ae0c2c32f8c7d193a2fd41578bc124a21994375867110e215d47c946658bce411c12288710979197e1a980130b8e4b6a0abc02b22ae32745fa8b7f0d321e8c3a98d290262055c63e91e50a632f040df80fe844f089c8b041578a02139c226815708e61564364862507660914298853a83bb012416281dd19422fd40d490810dea2c8c64e865185ea34ea303c1c5004514c61eb87e4858b30cc1628fa319410b160b78501058a) (q (ReplayFast.packedGroup 6 0x35e2868cce816313941e880db01ae02c42078022870f1ae42839054831f01540c780bb00aa017458e8279035e263a02ec0bb103a015402e8387088e06bc0014447835e133447283dd0a1a0b7c4cd8753088e05ea1c3c0bb00ba133440e88e500aa146c0d78003070e3c7416f479187ba1e443a988271b0a365c497481d80aa02ec01481af0006242c2afc279138d017602a81af00b911c624e855e83c71284580405d83c602ec02e84d1000611c44c0479b8d4a067a238c4f323a21d7c3a9847080bb02ec0f1881d0636000c279879b09a2017427991d10e52073c21e8c5a903b01540f180bb0ffe255400184f30f36000c8db84f323a21d7c24e875323422caa3cdc9870f362c5240bcc85093a329a0f1c029102e078a1c8c07b0721205e50c88610e41078e50c831b03c51e1e35c8d6c8f03310c0c08afc88cf119c24e849b1891119e63284a118890cbe001896d030224820e7c34708cd048e0478022817f272424e89c280ab02ec02a8c2b04ee2c740df827b1555015619780bb005202fc1ad8787102e13cc0e78123069e09ec0df9205153a29dc55d83390d660bdc02a8ef30f460684774932b049e490a091c02901760cbc3c381cf017e134440b84f306b60ce47bc827b04ee1d745878a4d0d660bdc0408ef31b7a077467a81a11dd22cbc78f9313019a093c0a586c1272e182c0918796839f02fc7418781039e09023c0c9550f01205e13b89c704f61e560df89b08f0f00a405d832f017e1e1c1208e3b04f606fc551849b15211e1e430878184ee4e42390c9eb143911de2788a38817f28142798477182e13343908c3d03022bdc1a78c09086e02fc287472192aa4e7223bca0508ee38ec9ce4477800611dc57b41dd904a20b47798725033e0774913447789e61e6c4b4432f8f5a02ec19784f30f0e11dc30e84d10bb61c842508005194e3a3c6398277086e2cac287834f017d1c86279831b188e316c17b827b1de62a447748081029646e22edc33d0bb5187661d84a1181111de4aa84770bb7320c2afc49b18b111de4aa833d893a1284626432f805228d42508a0c8637339411bc32f1d1d078e51a849d1439054623b8a048177029459c40af9efe1d42052c81d005202940a881af13b62e2c05d80af069209040f18201885200420f1d22d1691055e1499008817702bc268815713b606bc12085610176078c1b584f1245a4e3c287864b0fae3bcc950814b0bb62d2c89f8b4282af02bc5c78703227e055c5b9848f16f9063e0d78240815f02bc4ed81af17162b2c0c7893b087a2d920c7c34709e6133c28787d70fb2205c3a9882716921da46cb8239027502be0d7818f015e276c27980bb233e078e45187ff1711063e0d789db12762e2427987ff1146467c24d8ac282a30294053881c817724fc89f8936815f2b3489f8ac6814f1bf418d40a5903a00a405280a7046e1e040f180bb02a20cf40c7834f0d7e1434387820116920a4c0b781cd015d054611b8b8b014a00a440e80a7046e1e0405d81e30a1a1afc387818f0676478c98986090d561ac40df864b07123fd44c882f3253a05340a888670ea21c8219ec18f069e1afc001850d0e1e080619e8b6e831f063c2b0834f16920a4c0e68429091e1d7c774814b16ee02be3378ccd12e212e446492110f2a0c7c057418f89e60d3c0c78201093637ac02a875f1dd20b0c3708b68817708dc014881d014a029c3c081e306760d3c267868b10a62784278883d13ae051c31a900926a207340df9383064a0a5c4e889a31b5e341c05d91fb0b6a168c2a287a10bbe16cc418853b268e157c32a861c907b126c4ea4781869e274c8cc8b5d0f022d4449a863527062d4c430844d169e355c17b478189362d3211bc029103a029405389db16ae0d3c41e8b49014a00a405389db16ae1e045bb81bf046d1e0640e80a71342199c3c08b6e907b0ef40a58ee908521d7a2b0c48f048108de19d84f302aa211c10140a7814a2074014850d046e029c31a86bf0e1e1fc45b240a7907a20740528029046e2d5c5b7803b0ac22dbc741820126562b2c1ae8181021e0a045c58b6b1de64a7452e8ee9169202040a580a7107f050c0c3483d8052276a11bc9db09e62d5c1ae82370582357401d80812372052c0cf8ef3021e2b2a11bc9db16de08dc2b0c48f16ed08de5ab925d06ba0cec3598acb1692043c100932b1de63ba415d8797046e08d42d840a5903a02942b08b88826f13441ae84f30fae1f647798753026d158645f8ac5137908467748d1f08fa2dda09bcee9034204dc77540a59032207401480a50582357404091b9029608444ef8b5b1dd21d7c3a9856110c22d9c24a8b7a84230b046ae80812372052c0a383511ab225540288d1726ca0a540be930913b62d4c774875f1de61d4c3eb84d12202143c04c8cf2814b00a440e89db014a2e2209bc137220102965ab883f107a2ddc426821115962dac5a48b8b014a0342108c62f06a20a4c3378ccd1a8a0844356484d8c5e0d4416d85cb0b8a48947c892c50d59211e1798a5c907f18bc37a854116ee20f62478b6e903b20745c348378d4a068240ec4a116c920660148f788d4b013c3528190900713cc779929d1dd206848298393029a200a33ec16f0aff19f42bf82e6902f1f641a48428900700b400347ff89d211e23f2c497178d1816302829e8f8f123c61040298352) (ReplayFast.packedGroup 6 0x318c2478c68808f0aa402381e2834b036c0db404781e20aa411882b309e613448cd842d0ea23bcc0d28047183a0c041a48579092e069a023d19f01e208c47418503102e10d48df8047038a17cc8388fce834b0acc21682a90a1a4c041a481a485530aa49c8430d81e23de2154c2b305524adc15982a909a2466c3a987511de603c418683011cde123c643801117d90c3615984d109e6467c21a919b0ea605ec43942a989a2466c3a8875309e6467c216830d01e20aa4610430d885a03c41868301065310d40bd8c3e861b3bcc737848f17a6309c166c2930b2d0ace0368720856319bc44942a9891e461418042758da246a205fc1e91515012606b89cc807b00f402480bf1c664a7a05fc0bf260908ee95080071b9d02fe05f84f3067a078c8cf843d18b1069e8d087511de632547378bfa809301240d3899d042f12844bd41a7807a069c0a38175009208ec18088f106924a6419491410c1201b410b827509e613449b8882d0f3e143c747939284eb24342508904847701243954217809224b42508922834f4c14024c231028e00f42868049047613cc10b8349034e450494c8609065209d418091bf1d1e23b48cf4275892e46fc37992f9180108ee0248231028e01b48a0860904761284252423ba37e28ea024c231028e00f411d821706920dbc0d3914125321824192832709a2213c024830119ca4a540618275094210f420e8aea84eb134457f8b0715c20fe41b193588093125c5988aeb00923be211dc06d139212844df4231902e00f405f81e309e6100c3e48467233e10d43fa4223891e125c64141e38e5a12740f141a78692069c01e40bf80da02fc14182a883a33a3c18040c5818a088a0d3c293253505d61c18216827b18248a0406182aa080a01ec50d00da018411d86b71026081c09e803c80c314340368813047600f40db8061027b3cf42ce8e1480c30dbc35b82931a5645440ba907d0c4e38541448748807b08ec35b850d00da204c0d3803d028e081c15480610a1a06dc1b78143027a4c5c1da85cc80c331ec0308a9f093a2ab2030c48f245a29ca01ec23b034e061c036827500c225540a582a909a200f40e88d5d046107466d481d10fae29ec77992a0807b01b4268823b034e061c13a806112aa0aa428681b706de3a0c0a5881305623cf401e85df19fe2af201ec43504de09b483883250a7a00f416686cb21064e4a158cda903a21f5c44b8a7a855326ac24e89b280c31434036806084eb061c1ba829302de45d211dc50d00da204c0d38217034b0dbc0d242318b3a10d41e28d5b122d0186409856f23b60c7414a8060842f143403681b6840f0a4c69580c104b1069e036850d034e0ac40db41a7834e081c2f993172515081e06b81a70a1a01b4409837d030e17cc815906d109a09b4192832b20fa476c118856e80c315bc0be91db2612018481d41a78a1a01b41498d2b10261ae4060825920fa40ac1449090834b1c241c540e18aa2166a060c18d080101b60d480e100da03b406087fb06f60c340b2817f0a7a07ec0e3827104d617a410b82dd0d59030631180c081c301b407081ab0a1a03b48f840e180da081c1a881a5034e0384186815f02ca05fc11d8275202a17bc40e829710d109d61868351038a05940af837b031242342be822b095508ee186835106f6219c31c862706e2111a103c1ab01ae01b2070c0e101ce096497f41a58526059c695830d25fe038412c406da2a60694675806d017a211a0d3c169107e069a0d2d213034a14f489e41a5835608ec675827502ca47b4286806d040e351c27586330c4600140d283d70a763dc42bd86ae84eb1434387420780da33ac0c181ab23da0f9c2778ceb02ca08ec286870d1e7a3dc4103891909d101b611d81ab06f60624286806d01da33ac909870f0552071c13a8e410c463e7c29e81c51b2209aa154cceb02ca057c90980ed06f606246a3913d0b9a0c9418b832d045608b429e803d20fa3dbc94482b30dba1042036c1ab00da47b43418275038e3904992882884eb33ac8f680ed06f620840e282a904e9069e74181a680db0dec03680ed19d6057c0b2913d062e219a036c23b03560dec0768ceb23da057c0b2806d0b9a006401e8d5d23e61a0441444e989a220f4287423b8d6e0d4411d829302ce34ac7558fe9045607d412c881c847713a442181c519d6484c84683e5038e08ec940484389d218bc1a8837b01da33ac0af816510cd20f63ef87270fb21d4c3eb8831107a4684421482987ce143460e8497091e20a41428b1689a7134c4b14843948a290c34c8a4e89d306ac286871123da210c27480bd19d6211e94081c5211913a636b83510d6e13a2421c35106f603b46759213227a057c0b2832510ce41f4313874684030d24100476d985648b461f4677884209ba055c22b01aa0f540558096866317bc33b876c84630d241be86b9108e407c198887104621db23dac50107a21ed2350c3511ab1030631980c0881f1bd442140c1881e0dc406042b38c460acc429440f8c66188c350840e90d3071c1b8486783f617341928d4490a73d8484245cd8b9a07ea428c1c721b913a627486d519d60f440d2484f8c7a18a472041a583120692426d02b20da4632423c325052e0dc4136483d922a1eec48f481d86f6062480f91a5056d111e9939014881f0dc480a40db86923cba036c06d2511)))) (q (q (ReplayFast.packedGroup 6 0x63c053c495160501b6053804880c70a8401e818f014a01240348063091e125406c806d00a209dc61040d98d4209dc602406d80c60d0c150803d031e02940248069091e0884036836709de02fc6a38d1703ee0a340a5819f0ebe1dfc35a8277187d02fe13b832917a5018e150803d031e123c03180511629018e150803d031e123c02480630d422c52031c06d00920a8401e818f08f600a405f8d471a2e07dc14a806302f902fe23d82cd055101b6150803d103201a61508049007a063c23d8479096a12b43ff87030b1218bc35b86ab0d621544039858b00d2175c29c85ad042a1a22024c2a1007a00a402480db031d0126150803d031e01b402480a480db06bc150803d031e029424b832d008e265a024c04904ee1e22024c2a1007a0cb40c740478f06470a01ec047007a351c31a806d066201240fb80d501b20502024c06d0a1a34140368047007a351c09e833d140900f60238175027a01b40f180bf007a28a424a8a0e807b011c0ba81e3017e01240d284d1007a04f40368a370302120424b81a71455078e09e806d146a01240d2803d027a01b426889f90d321e8c3a988270a462952024c1a5007a13441c1813d00da272c4e4848100910696023863b02ea051c28683ef228105d60ba803d827a01b401e80f103c500f601e813d00da0cac18080db892e28d201ec04712aa00f409e806d0a1a281406d82b70e1104f602381a5027a351c06c81f701aa18d40368331028305f40a08ac481b3051c31a853d01b207ac89a826b063a402205fc0bf04e107de04091b8838b20944168ef30e4a0fea0a9c753078904f602382a102a607140fb82f100a204f419c8459081e329c24b8c96827b134419c835d09e60a840a38459228218241b186c3027a10044124363963e125c59842f183ee07140a982a1008e116420e833905e20d8c3d1875308062ff4653839f192d0bc60fb82a1008e107419c835d02a613cc22c84d1165a0e2c77481a1027a0d7427983c50d4a0bc443e441d82a6011c0a3863b22810d8e1408ab90d3229da0fbc1a5035e1e3c0e2c1530542011c0d2845912aa09c40e2833903ee0d8c207c13d0807133c1ae84f3021e10061e2880e827b051c3ad882f027a4c4a1b1c281157507de19c835d09e61164268838b1dd206845968ae910f629343528f0503ed09c6741814705260dd4695816f112615ac8a081870cea18f4089807b021a437429d802304e216bc04b41c58542011c0d281af12aa134422684f3028e116457b8c3d068a0714412882d1de61c945ec836307f7067c1e2cef30d6606840de86a4838b4dc43ea860920b6305a0a9c047034a06bc0a3850d0102054c1f780d50f1e0fec0e2818702963ba4779810e838b0f143d08ef303890fee1ae838b038b44ac77440d58526447469581c5004603541158b0887df06bc0a3863b0dae4a7c68b81c50a7a1c4418e8297052a071c1b88a9b05320fea0a9c1a50102011c0a38955017e061c0a5815306ba3ba477987a10716043c1e2cbfd0d32329a1c5cef30f420ce41c582f116550e2e598869915d9054e0d281af008e25542868713089a13cc0a384d115ee30f41a2815308ea416c7b341538c1218f431486c3104a3bcc0cf92a106c62f742818152834b14340368047034a351c0db833d838e051c31a853d038a0d241b79009052e0a54163433190c22b12196c49716550696036850d1a0a0692186c4d11e25069601e832d008e143418681a509461c243898349056e0c0419880c10526447469586068663125c5fd8e6f0ebe1d4c8d08996834b01b428681a4861b00f4196804700da14345958497060206dc18682b7856e0cc42ec430d865a01b4286870901b60c3449043318d72051c2268503056e3d3c2da800105a50ade0a3834906620cf41c582b726a2071c14b8371118d0e2e31e86290f090cf642886290a790cb6023806d0a1a0cac89f81b68657011c31d8147007a071468b853d063a0a5c14a81c7058f39041634329a45a123c61342cd891e48b457142a99632123c5904047a72201b40238720840f28742478a2683c728140d7890a808f0aa40f180470496176c103832917da0b346434329840e092c24d8873059a2f82103c3510d6e081c1f742cd8d6a13441ae833703761d443d0936f269e471411a813107ca0a343ce831110761d8c68f82c31dd106ee268842d06ba200c0dd813a8553078c279804705520b3461081af0ffe261c2958c62859b0d0c2688c21190e06bc1b78987007a466c08e87510cf22fb2154c1e3008e0aa4247849b06520b340d78c0886531344279919b233e1d443a9843b06560ca4615432b88f21ffc25784ad18ee355c63442cd933625a4166898f08f2361425784ad24010b364b487ff13010aa61a184d103c612749808ca9035e0dbc01e8997023a466c9278bfa817f0dd405f41e3808e0aa40f1835d059a320c24b8c7924ba12f45f6865118c50b36023847105530df437a862f0c86187c20784ad0de201cc35841e3808e483498086f901b5011e9c8804700da2874036804713d5069e3208a14808f011c0f181a70463321424d8c5a834f176c0d382a904610ace35292a0846330846438231021d0aa624d848f18a60ac4604887309162f82118c48b059a2fb20f1c047035e233a0d3c50d256e069c66b8c97091e32120d3d2b70a1a06044678cd70c82) (ReplayFast.packedGroup 6 0x7247478a26839312545064135826a308409a887683773bcc41881a79c064a82007c33909a20d7427991e502721d4438f83931de606ec17c8ee90342123c145804f001e1dda0d2c2fb1a75064619c888903761e82034c339051e01a2030c2ed00c104d69c881a5032213440d3835d01e2078c631828104ee34ec5518b6f05f60bb409a8c8317da072464341e384ee126c5b2835d09a2069c13b828123ca1d4c3d1888909e61f6428787511de63ba40a580f10936123c0d081e3086a12740fb88730be60df414c82010102046c1df8186840340ac2f9928b0cd22ae20fbc4f30fb2143c21a817b0cb22fca0d3c03d15b213cc01e80cf0a1e10d45d98bb90302361413b848f093a2f243a980bb177a2f1c0bd8d9f179506469c881a5034e07dc1008641032108060d281a703ee03c46438135032309dc5b7413591ae0ce4268835d09e6092c10087a10f463bcc3a98ee90342064409a819284030a044448aa317da1e941928b0883ef13441ee835d09e603c48f2848f09361d443a98ef30f461f6413b8ee90342222428781e3809e10fc3de800f8e761d1400741a7807a2ee424d803d1755033e19c84d1007a1f5c3ec8ef30ea63ba40c8814b0262033c1fb8ad8834b018c390415182a2276a0becc1102722e620bac149031641ea0b5c16b06ea17d401141698dea18b497983190aaa11d2031c1ab00c5051e0c4850b04be0dfc0a3863105ca0c620a3c18909ca0e1c228837f0fa604842d0406380c64a3c0d4803a81db139426483d50d01018e0d58175028e03b40d4806303120f9c2828169201a15ec1da91ed02fa00a40d281a7087a10ec450828515fd069e268864b09e2143c9a6938f0fb20da445d8753104e2d6c337917915f106960ba806301da06a41f381890a0a05a4806857b076a05f426891ed0052192c0a381a703c619bc4bc81a50902085a0f1c4f11176254c370883510761d4c393888909a5069e0ba806301da06a41f381890a0a05a4806857b076a05f4325814709a24d340d2c32f12c5051e0d5814701da06a41f391ed034a2bf413f8ace834b05d40c4806301da06a41f3850502d240342bd83b502fa47b40a391a10eb620bc0d2878104fe0dda0d2c285183505f622688910e2d05d607681a900c60624672881482cb13940c4850502d2403445486bd07a61df20a3c1a9007a24c44a781ab02ca051c4c2416580c606a40768771131d057e498843b1625051e4b78d8504ee1d4c4a087a322a622244af414189a200f44988b1315be04f66dc850e81db03b427781a9007a04f40d58141028e36ec21d919f15b1051e5878285182d050663b8b2f05ae467a09ec1a9007a06ac4cd8949125625a4024827712b6454c49d40ed835603b40a0813d15d20a145ec413d835204f20a0c1ab01da06a44ad813da2a600ea076c1a9035604f407681410f120a141964141892e267c024896a81db06a40d58063057200f428680ec827b018c23d803d0a1a00a43f281ab027a1c3c6758189000a408c0a040ed81da00ea09ec1890a12097c35b862d02423abc0a390d106260c7c6c18f9d104604f42e2840508ea14ec81283b71ea9051e35b8509031218b40908eaf02ca05fc8468475027a0c5c81283ff20de3f3a09ecf9d07fa208a076c1890a12097c0d5837b19d6484c0af829f01da1c3c1aa813d231e0e8c8119223028321b4357413d88ea001435888090742164484240eda42633ac07683d10a1213940c486b70c5a048423a908d07424a041ff92f4824305141d1847481b3125462c40bf8f462222034c2ed0d51018e03180bf00c606a44c382851629018e03181a900d206ac06c849d23da34845ac40d9835201a403180d9005234848f287530f461274469893d06b609dc9bb892c81b347b4034c1a900d101b601e8ad880c7018c0d5806d027a0364278812115e6467c21e8c0481b30364613413d80da06ac03181a9126e0504493406da3da01b403180bf83563082036c06303520e0c1f3806d017e0486142827f158d036658c827716e502fe0368063035224dc13b892680db018c01e806d017e0a14569804922a62b8a05fc285163101b603181a9007a26344a2804922a6255a031c063093606ac6044069891e2052031c1a9070600ec0d48383091e47b41f340498f763bb44444047831611441c3403d89a20a8401e8049008e00a40314049835e0d240248aa106920a8401e80a501b208840238049005201a40369009146e0a34359834514720da41d2890a80db0a8401e818f091e011c0148a1c80c70544052404789a2036402382a1007a063c24a80a504ee3022023c06d01b2011c05f82b9027a0a8401e818f091e1254052822100c60d9c2778afb028e071436285bd0b7209dc359806315f60a8401e80a506ce01240c784ef181e30846a381f70296067c7fa93870ebe195c329811502421dfa0a3c2a1007a029413b82a1007a063c24a80631819050613b8964827b0a8401e8047103102fe150803d031e029403180d9008e123c024847b0a1a1c3c05f81470c6a351c35586b1158a1644965905a808f036403182a1009200f40c780a5027a123c0d7834905264024023898b0402263209ec2a1007a063c247834901b2018c02480a5027a402414681af04420d9c0a086b3068a1dfc3af8e6f2386256a0a0c047266e2ff209ec047035e261a06cc2a1007a)) (q (ReplayFast.packedGroup 6 0x11a02ec47b00b908b62798670844f062c3534217831223ca0fbc661084d077e05d8b3683a308cc0e8418f8542063a096c12d0c09029615080a4815302a411341d980721f8423280590e6215640ec83ac82e30df40ef415f86c20932036c43b233a0fe2031c06303a209c4036803d138e13cc0b882170fb21d4c3c883f902bd05c60e881f7161d057e6978adc8283053c3a9882702e101b60fb827127260744138806d051a139c75681f700c60a7c2798141227e134401e850f0fae3dfc116815f15a908b626884f30a1e1f643a987d7106200f414c8497045a34bc56d429f807a26ec4e089cd1b7623f214cc497162107de0fb81d1160508b64989379125907de24a8005051a07440fb406ba0ae01aa0e8c1d109e60a340028271053208b44bb919f05174e4c74781c8845b0a640e8806d051a018c14f91a10ea23bcc419913f000a08b45b28e8f256e0a2c0dd8c5c853f09c44bb829985320744138828d09e6060435f87c513020c6c24a830085330a640e88271094213cc3e289968533074427987c5051a01b489f827113310746138828d00c6001414c8a0d146e060424a81d114310a6614c806d0c360a3214cc27100c628344858a39087a13c48cf428d851a4e42062cef306d6373c0628796852b10ec8ce415f931e36ec585414182be0502146c28d04e2018c4c38a1d09e6467c21e8c4c851b11c4031806d04e200f424d8bab091e25dc1458d4b141a21cc279846f23c90a2e25b8a85141509c60d7806c84d728f42598a28846b16fc61e4217899a143c21d892a842b123c50e42118b4e17941e78804840307a401d4169834a2ba20b0cef3019f1e8444440b185da080a039cc43184e4b945d1406d80da01cc0618063016205a406f8a0509e62d5c1b381a10ebe1d4c06740b180da01cc031803d01622bdc5028ba1187a13cc9728c2102c225a48cf843d1811058627280ab000a04fc0238e8f0eda2f62058c06d00e6030c031803d0d6e28145d080b118423a3c0a8c773185502c68f2849d0ea230ec77992ef1b9e30fa055c4430161029e7628eb107da3932036c0630a1a06dc03980c302a202ac06f84f306ba06843af8ef30f4205843a984d1260e01b442091e526ee080458a8b2b09ce1d4c775813109a2440431680a708e611245878b2f07be46a20b0c7531b0a09dc5b540ab89e6030c1ae81a10ebe3bcc3d0876301be058406f835d09e6030c0d08ef30f421d7c036884126ee08040558b2a84031d7456640ab89e6030c1ae81a10ebe1d4c268930700da47947758131086a2c54058845101550586268875322020d7419c932b1dd6080413b8235017647949bb82a306221ad43b58b8916de15b45c5413f82c204fa100c4d10bfd078e8f28a2082a301cc03180df02a106968b885df1b9904f621d813c82d32bdc50284f312d222848cf407380c6143403981b680d30d64034414d8ea220946bd4135a60e095c99e412f976a12845d2400d89a23bac88081310132003408d807500f6060c011813f08a204bc18e832503f5029e6ac831302d1002e00590da80e7029c2798073026a134457b814d182e36143a987d90a1e064621b8c08829b1dcc71d8c2a81db1254607922d179d033e57b8d85182d02ae316905a814f018c5028073826a00f403984f309a202ac56c80cf165e03b458780a7163a36645748b03111210dc48340ed814e1e1c58e40cf89a213cc1008b0f014e2c747bf88e9160502ae09a807301560d740c8814d01da033c13b8b6b16ee34ec6cc82ed1691053635c81a51ada05320d2c03d02d61f0422183d10a0e10cc2f6849508f603645f0935d104219a41734191832209dc5c58b6b1b0a1d4477988311efe08420c8c0ed1c76053613b8b7681db125413b8b64815f063407640ab80e60d74279813501e200f412580ab067202bc56c887b161e029c58e8191165e366457482ed1112080c69b87a1029a028c28f4191807a2b64125819115d205bc92d8a4d05f24cac7bf87a0815f0d740f180cf015e085410b826b17c2366463481a5192909ae906822c842f128410b920d039236645fd42178a1a09aa10ac33906ba13cc17682031a76052c63486c118e6128462340af819e092c10b80af04e205bc92d8215094226dc1408ab884e331a432c8c98815f2ffc5f48bf3015e0d5a10bc35d05da064469d8c76819f1344279803d1766033c28784371755078e01e850d092a2eac3e0821703c64834135cfbb17d206045fe422d988e060462d41e3892e31cc0f18d8505021d4455c8ef305c6496a10bc03d092a2eac3e08215988e317432c8be0815704d40558201800a2c0c24a8d6d163907de7478b1c815701cc09a86410155078e24b87c117f507263d680d9892e0362090cd0118b502ae00280ab03c60724125835d09e635b464c8c9703224b7c5f984c705022aaa055c6b703c602ac7478c5281571adc0f180ab0392134412584a1088635b464c8c95032218b40908bf283c7072424a81e304960d742798c5d18b6064496f8be1098e0a0454841e3892a125c055844309a2092c62e8c59032218b40908be0839300f40b5831b177905ae24a8baa824304840b5864b0a4a4d1c04c936d106901ce0318151026a018c01e89e9138e072450c81811b0a28dc3a984e70f460a0444489b113f202040f48b0923761e341378317045a01cc26241c9800a) (q (ReplayFast.packedGroup 6 0x1c7c696870f1dd63be4304845f0fe23132045c0bb25ca2dba038c063009e110c0f7805508b24bdc2da8e3b06ba0ce427984d100e21acc6cb8031104a071417c82a31de602743cb81a10102093c52e407198b6125464b404f80aa02c4045804f00e20adc6234071886e01c40948c4c81630154027808b002a2b140bc824d00e22ecc19c84f3188e12546348d9b0d822fa40a580b080e30d7419c84f3086e316c5d58b650d6601c408f417982f2311c5b58bb318ea19cc24a87a11efe31a20bcc43718b62eac5b281990ce504a6247818e823f0bdc3af87a303424cac12782a30f2d013e045806301520d7419c84f309a24c1c28787d70fb21f7c7798753104e1c9c77491011dd64cac027811f005a021c09482a9049e09ec16686b3053e3be41e281bd0f2e182c33f82bb052104a600a84f309a2143c3ec87531dd604c43eb8ef31dd2052c1ae8ac5043e061c040807500f6008c09f81791791022e00a806304d209bc045812885bb321c09c8bca825303c40e88129031e123c24a8c4c825309340948437056f126c6314129989a003c5d5408b84de018c00a83531f3a18b421a826902521144005808b028a0ada137c01500c609a427984d101e2143c13784f309a2143c3ec87531dd6440401687d71de63ba408f930705ba04d443942dd911a001a166cc85157604e40df8bc885531f643a98eeb0176046409c8b7084a7094c5a2864682331f643a98eeb0fae3bcc774882706ba0ce427984d102423be422f83c4801b018c112801509e61344983850f01861f5c3ec8ef30ea63ba48808eeb02960264098818700f60464154809700190aa625f84b1151a4d42137c063002a0d4c7ce85d10c5a1f5c3ec8ef30ea63ba4775814b026211d417581868157141c059844309ca4bdc0238ce30b9202ac16e8fcf0bda09143318327159101560d48055140902fe1a982b710b2139c7ce8f671eaa0edc391405580c6005402a80df22ae143405f81e3816607bc221870f02360a34040807b220e202205fc06300aa455c0d4847700c6005402a81a905c602fc06f915709a2143428787d905e21c3c0f182a906be372c9c785df0c9609bc7c286ae83c71f643a982cd03c50bc62688063002a06a4171850f0fb21d4c77581312202026406f822506a60c1c39c824905e2113c1f242f193d21f7c39387d90ea6479444489f4817f018c00a805501be455c28680bf05df02cc0f781a38886139408d870f19c6020403a807b10122294310813f0e8d02fe031805522ae06a400a81a309e24d946cd8913066227f451f89ef043e02fa0d1c1a9002a1344171850f0fb21d4c10f8eeb02620adc51b405580aa06a4390405580c601540599373035233945068495144d01560d48a05035201541778a1d25ca068c4f442ef80aa06a400a84d1043e2b1417187a30fb2143c27782ef111227a2177ca271b3627e2172c34f20110b5e19c82a304a20a963a888251fe63baa151c2a3054a473202ac1a9146e018c0d482d7002a09a426882e300aa143c2788dab0936284a02ac7d90ea6018c4ed8a1d04f647944d881bf00a90b5e0d48a3700c606a400a826909a2244c9b282d70a1e0b8e50c843714190b5e3ec87531dd604c415b42cd83524b9450e421f8ea6209c10f8eea856f18b499d421f9df23d9c7cd41a380ba081a0bcc3390fbe04843938889070a0be453c4153979604be5d087591729048619f87d91f561f7a04ec825105a3bcc39281a10ac6204202ac1a913d10056031801522ae015462c809d00aa04bc0d7815302423022097c1af00aa04bc0a9c497031e2eaa097c09d00aa03c40978c09013a0d9c19f806306a613cc02a801509a2236c17d84970f4e4c0c3cf80c30a1e10d462981ef0f9e0ecc0bc85da825f0cfc27984d111062d341ae88db05f61e8c101905326061d4c21240ff82a61e8a04ec2b700ab0054031915700a901ae5d08699172901560d7806b0542125402a406b894230ec03584a1178e03fc5c38ca725ca0a7c24a8c83013a38ec64a40ff80d613cc250801509a2018c24d80ff17f622240f787a7013a4c3207fc229190501ae25081a9146900560d7812f18ba04bc62c850d0e2204bc0358063035213446048a0d0672068c240835f17c2316c07f801480d706bc0978c5d025e31640978f2b0a1a1c4403182cd092e063c00ac497118230245d5806b002a316c10f8c46859b04bc15bc1a9141904be16b81af025d072627884d10b0904be09784a100c606a4278800509a230ec51a8339056e143c0e485db1ada027215bc7d711a247bc5fd412f835e04ba094c4e7025104be16b82cd094206a461d8005146a04bc0e48e8f0bb504be097809d056d0b3616682d7894232a2166c0630a1a1c4410f84a1035202742688a35187604d45c3409d886e31ca00ac75909a2125c19c84f10d6a0bec0ae90530726080c98187a1013a028c099804f206a06f400a42b789e2134409a850f11c62e32097c0bb09a204d421b8495031e04ba154ca3f23d227ba128c3690d6a0942045c0a901150a7e26786b306ba13cc19a93070a1e093c3ec87df0efe209c3939217054a471214cc2f903f90a362448225069e02cc1468739037e39043118808851b037c0df928a84530d4c273865f0a860d4c11442718d72140c22686c102c605b4057c0af0d0109361778c7680a74d0c029404789ca) (ReplayFast.packedGroup 6 0x185c13a40db81ae005405289db00a2157c12092e901b5036610a824080a300540068a39014a286406c80d7002a05e4513800d1472029405f89db06d22864266938f0cb627e40288dbb13d103662c78a3681af00540bc8206814b242c00ac015007a0d3c052818f01ae1254081922d022a0364804829317c1045618188330ec620e4247875f092a040c91683672266045401e834f17da320c45f84291909045601e834f17d2318c0ab8c728207003462e40d7802a063c006899b245a256c149803d069e125c4cb90090da5005600a80bb01ae04540a0848f16de04d40818b88826b125c5c392e900c504560c880d789a202ec41987631072035c8b880c913221d7c00a8729087a05ec2f085e30d6a074403182410ca6045435b92e9051504565d5882706ce0f7462d83410d86365c08a813482f720cc3b1883922e217842f180c913221d7c41383dd03a2018c1208003091e088c3298bb911ae069c642834102f5069e32e842d0199035e05d84d1001a1ca421e8c5c8177050424a8976802b005406b80ba8347168c38c40bb83222dac6dd80ba832300345c540d782f2035a0bdc6c30d8a04d630b87f881af0c0c6348495188d005649d898102f2263c06b8367026a13cc09b922d0d6625244ad834106da005417b4135899e04d44b440d79276035c4cc899702f625a489f88ce82f726042668135826e4e4c09a4137801a266a06bc179092e263a060c699132d01b64ad81a317b10036006806d007a3d4c0c8408b869e03041498d2b0fd10036007806300da00344a4808b085a3d4c4f4408b801a04dc5d0406d801e0034014817a801b06440d38137001a018c12084ef01ae3d4c26881bd0116051c0f0806d113907860318137001a0904277893b06b60484186408b826e00340318241037a123c7a9898704fe022a0dec06301ae09a409b800d032e16a42c141a7832204dc00680630482035c0d381470f8d069e09b800d00c609040d384ef0331069e09b806301ae09a461e4199899e25a40368c1682ab0a144e340e790fe266206bc00f00c605ec0f080d7034e07840bd8063026e066409e817907ce134406b84e7054205543ef8727111206f446980e717f506f609b817907ce035c0aa87df0e4e22240cc81bc827b05e41f384ef09a225ac09e8c1883c304dc0bc822307cd073e611856100c506f6114895c834747fc5f44189a3fe2daa073c22524060d4c1bf81891fba089c39e80e70345069e001838e834715d436c87ab11090666007849702810646007817b826e3de20bcc00300c5035e0bc813701ad05e60bc8137001a018c00183e70e821caa0bcc1370c39057e1b981510bde07820aac4ef092e00bc2874151844a0d2c799937313c904de28d8136828309040314137801e018c001830106962a8406c41298ae60b9a08fc0a115e103b66f886ae817f10ec50c40ab930e0abc4ad405d867e0a8484e939b00b901c633386ae80bb1d549ba4055862a4daa027ce6f02aa0cd4176828f02bd005677988310d9e068412d9170801f06bc006c01500c61434007915701be078c031800f22ae013c0068055015630fc031805d00e2309424d8c0c8157018c0079157009e003402e80ab26820054317800f00aa13cc268850f0fae20c4779836b271e33e43258f850d5902ae02a84f309a20034031800f00ba143c3ec875322ae013c12580f111f2242424d87d90ea61f5c77984d1115e30445cd881126ea04cc051823a80e3089427984d10a1e07241f887d8809f018c00a800f01be455c112850d009e02cc6a181a2809f018c00a800f22ae02a4112800d00aa13cc268805d017e143c61f87d70fb207248f78ef31efe0c4c78d8bda801f01c4031804f001a015400a92e9000a3a3c05592f70b6a30fc00780ed1855003e00788251b2e30f208cc7f10c1218c46998ef91be22094357857314dd0336610848f185502c66a48a6e813b48b45e8404f809e01c6006939c80bb064460b404f802a0154006805d09e602745ab8c17181230fc1b380711de6067c0a586c1009d027600a8055001a017427984d106d62d5c60b8c3d116e302403884371de63dfc2878445271e372c0cf8c2b0fb203342b3814080e313443eb850f05ee10dc606405d80c6244c0a8404f892a30aa007c82114dd003602a801500c61434027915701be003400780b303de110c08d870f010201ec14688090fc2094c2e78410801f01c4031915700ba02744328063002a122427981d101e2003c8f78bc905ee2eca04ec4f300c6318c64383e9190901c6031830700bb018c8ab824b067213cc26880f100ba01c412688f5026e143a038c06301520744078800f00e20ed404e849b175502760e58e83004501c6247849b18a501762798bed18c6313464388d11e2900360318015009e037c8ab80550a1a0bbc031801501be455c11280a909e6134405f8ac5001a087c08c88350ebe1e8c2878ee9265610d4126814b02f6347c8b881a7177a192c16185df054a2fcc95f8264801b003463a843718b5013e0388063009e110c1e881ef016601541ae84f30462022c05888730a0e02740e792e50342030c13d8433023617b4040807507720174535409d80c6110c00a81ef046202a427984d1189a12540c78c791772199c1da8d93004601ec1ae840d013a33f2058c05500c60054027807103de08c4045850d0db6))))) (q (q (q (ReplayFast.packedGroup 6 0x6c40158c9f000606c45e0800303620174046d2e518f9003e001805d036200ac64f8c8d1782328463e86b309b213d4007405d800606c40158c9f000606c40d492f100ba04dc0158a2d191a2f04636870f194208b491692df17ea315c37181190bbe360459182770119017600181b10056327c0018ca1000606a40a892f109b6055c05882d90726082c153860900b902c600181a925e20ce40588a2d15620a645bf40b18352000c298824b0ce602c43d0415180063284001815902a23234001804917e9056600192f102ae059c646800325be020427a915b0c9607540ac8b7e82cf000c516415989ea0ce40ee871f0ce63be491387a1054e09420a8c0031776279c9168b92811b13d435a84dd021e060477988312542373c68f91710cae11fc3cc808d0421050619c89e9179213740e28d96826f000c0a88003026e06c40158bbb19220bec0a04137826e06c40d480030056055c0ac81670006420434d4159800600ac0ab815905f605ac518800309ee0d7401583372656080c3d0814b1de63e34061925b05022ad20b5c00305f63c244178727265628b20b3ca31059e2fe20acc0030056056413b8b8282b3000c893869a82af000c5e04137800604dc0a8c1b119390506784882f0e4e4cac0d48a24826f000c09681370362327a09bc139026e06c40d4800305f63c24417872726562714519869b22ae449a09ec9b901fd04e600181b1178103fe1ae84dd06724cac10180ff0f4104de001812d036204dc64e800306be0e6c34d8c90826f000c1af8bbb11322f0c5e2864d09ea44cc12a883510721d4c3b181db068e13741af879b1321003e09c844b1afa209441687990e4a003c0ca412d800606c40154041808210aa090c37d0be641c48d34115822a278c30789ec822b18444d441038206358474f86971db1040e304868f1ac21a7475040e9a4b600ea071c0a51875036e25c8fac81b3000c4a3896705f6265206bc85d147503360018158817f000c88940bb80063cb2052c2851655027627e84c88137000c8184063800630ca030c7010fe501460018176807b000c6e8402f8006264a00ac003170a4de45c0400f89aa18641f083e308c61572006cb7f0007003401e8015044a003c001802f06f601440df913c80a30d3c3dc8eab02ce10bc6a7924c805f0034007803d002a07947bc40298d6e089c045400d801a05ac06d400d801e003400a806301b61254017802900a206ac0308aa91419018651b801506de134491681bb1de21d445fe81f5102202640a84051801a00bc05d805109a2036c24a84ef002a04f41af8049085a0484287811522a62f82028c0db002a30f4024842d146e454c5fe4029805e134406d84ef00c6003400a805100c200a41a58aa91e3606ac3ec80bf0a1d00a601780611b76134406d8063002a00a4024842d17d2454c0744061801a00bc0288063002a018455481ab12150186006802f00a2036c27780150a1a06648f580cc80a326646dd8c74805f036c24a8102801b003c028834d002a0dbc96c809b01b6125c028801500c6000c006806109a200bc2e88f33035602644088751106206ec135402f80a2036c24b8063002a0184112836f035600ba04dc0db092e014400a8063044a000c1b7822723ea06ac030802f1e16050465e86250c6e0704163402f805e07244868dbb14350146007809b00a2027403180db092e123c02480a517da4ba40668dbb17d10336024895a814b01245fd409d826e014404d801500c6036c00180cd09ce18b4974809d042e04b40ab409d814a36ec04e80e2814b254491689028137003c268801506ea014403180db06a6089424a80a5027a036427392e91f3a18b416485c71be243842ba939303ea026c06b8a0c81b3005403180db091e261c216915301b104f63b980da814b036c24b806300a204dc11180a509ce0d7c00a822506a613441ba800d0a1a1c4401786d51e82372c31283db0ae904de06d849700c6073c052813c80a3003c06d8179092e123c028848f092e05e400a806300c205ec10b812d026e139c3168157a42611ca09bc00d190d01860068ca880a313bc0ab806300c24ba409b805080c300340308c2682f305e400a915302f7003451c417989e6018c06d848f02f204de216813682f3003402880a5184d055e0068c41085a267a0a0c34d001a018c112865d1e1617448d188850386410414d8644826b0f4481440e9817e0d7c00a8dcb0bbe0a1c8fe89b081c700344ff89f11f16368a04dc015267a3d74983406189de003419a806117fd005604d80e3002a03c40bc86ed07cd038e00a800f1275036e0078140802b026c00a827f002a03c43bc806281af059c17340a5801a143418740299b76305a00ac0d7002a00a435f80a506d2003c031824109e2003428689690e1e01244ad92df02ce1b8416b86c681af029400780630482125c00a802912d226644cb804912b64b8c07480e3091e261c316813f1eaa4bfc88a803908e9029600a81ab014a003461f4051801a003c028896e814b09fc0078136813706ac00a4051801a003c70f8c1b09a20a544084015801e005405289db00a2035c06d8a37099e13941ee800d14720da4278885f00c6090408a850f271e026c3ec865b13d21d844fc4115887a283204dc347099e0da4278850f1b964e3c3ec85e30bc2194c3a988270e96064c77c84490136) (ReplayFast.packedGroup 6 0x3a0c6a480650c0d005603a800f035202cc0158339002a0a340ea82550392096c26d8759049e02343d087a31de620c48f787531b9e09bc0c98d290196028c372408d8056471417f81bf042100560d4800f00ea0ce4152834f002a08b4058823b0526346c3d1838505fe06fc10a4015801e01d40468015038a09ec0df820681631a6482e87a2802b01d40d4800f011a137415281af00561c341a782a1015213e400a8293037e0a6c105839301fe118422c90c51d29005668d88350ebe1e8c8b88dcf1bd6095c0f2801505fe07bc10b8e83076a181a046c00f069e06fc1848b47053501d609c81a902ce003c03a827b037e07f203ac00f069e06bc059808d026205040e6800d037e037c2448746801f06bc007811900560994031800d06b601ac34d81db016613740d4816701520234972813103c2366c03a81dd030e342442d860901c9003e0d7802b22ae037c0d480b30466059c13281e300c601ac0e7836b068e003c96f92e5016207847bf80cf03b901ee0ce901880eb02a41c8807b10b6115403d8075030a044c8bb8125062a151c12440b38152037403d839101660a7408d885b030a45da08dc0dd016601d429b83b8816702cc221814d118a453c08d414d81ba020403d814d0a5e075a06ec14d035e046428080dd0766046e05993730886198c46280b3218a104206ec14d088602cc0d781190a024dcc01585330a6e097c06e85dd0e260aec2ca8edb1da638dc1e581bc81bb053422180b3035e046c06f81190d764dcc229813501521984464885b038203720a6c0a90166053406f81af02a706fc06e414d8886046c0c183911d064c5485b84af05a20b2a0a0c29723b1023609784dd0056489c037875305461e8c002932b028203740df808d00d64b941f5888903c2076c6cd81dc8283050403581bf0ede07f417981dc8283222417c81dd09da07f209cc1af00c504be015826481ef1a7c14c406b80d606ec4f4406b82ae068c5d08141029a01ac5de8bc70df62f2c9168b9501ee2ee409c8949031e09fc142917116722b642ef91fd032103de09781408027113427186b709f637dc00981d3099216ac07b887125b615dc3464141827225240d18ba1034e068c0a0813902a619245e541538db6054a0a0c157027225240d18ba102821d7c3a991ff05ad05060ab8199177a068c5d082d915b20b8c5e583b300c22f240ca814117710b8e0d18ba1027225240cc8bbd06ba055c343869514922ce216cc1391292068c1428ba0833304e44a481a317420d7416c8bcb05c64a447c68e6f01862e540cc8b39043a0642171c1a3174204e44a4875f0ea647fc5d98cb902ad0b6627b81391292068c5d0815709fe0b643af875323fe2ecc17184e10a310b8e3af875323fe2ecc220815685b304e44a491d10b810b5e65c8bb28007000c17e40dd80060372015c00300550b360018ea8858f000c3e142bb80062eda15bc00307310aa600192d4854b000c97842a3800611b214fc00325a50a6e00191888533000c3d7429580063d0a148c0031e8d0a3600188ee8517000c4ac4275800624e2137c003170509ae00188ea84cb000c64f425b8006328a12ac00318e1094e001896684a3000c5eb424f80062fe2126c003185109060018c8c8477000c4fb42318006280a116c003145d08a600188b4844f000c61a4223800624a210fc0031645085e0018a5a842b000c4d7421180062ad2103c003156d07f60018ab083eb000c48d41f3800626520f7c00316e907960018b8083c7000c63641e1800631f20eec00317e9076e0018c9c83ab000c51841d1800630e20e7c003194107260018ca4838b000c5c241bd8006315a0d1c00303662f02020c0411ded06561b584f919ce20d43af8d1f033e192c315414d80062f0427d8ba100d62f1c38086fb17922f2c0a08bb909be11346ab814c8283137419c889b02722524422827f14ce45c42b38195172a478c32a8ef91b2e18540d1412f8272000c22c8bc1113625240dd89e9025e1a4c27b81bd174201ac1ae8339178e1c0437d8bc902822f2c26e8845038a299c32b86531df217ac8b841bd800613dc5e0889b0e0a1bfc3838bc917962f1c1a384dd06d619348998991106a20e43a987630f3504be00181bb13d22f0426f8459113613ec226812f17421c1437f8bc917960d1c26e84f906d61d2c6ab875f0ea220dc0cf412f800611345e084fb037627a426f845907060d740358bc706721c0437d8bc91796137427c812e8377000c0d68bc0825f07146ab87511af501ae09c800317422f040978bcb0dee2f244a4828515b20a1c535806b0302069e13f8b3880d7000c5d0835d17822e54035839f05ea1e8c5de89b919ce2ee20ccc28515b104be0978ba1032a25220a9cba117962f1c4a48153032b09fc1428b3915b2494c0c8c28714d5063e5d0894909ae299a0c0c1c1043a44748384107811e041c938417b86be1eca00ec01d07b20e9a0bcc54b210d05de00181b1186d05ae27187010a310186271806082b30df428e4151800603c45bf8bf51942327c5168bc125ca1d949168c7d18da339434941379ece21ac86241198006023461940b1800607f40d282f903e6292a046c003036200ac64f8003016206c40158137035232345e08a2d0f822fd4334808d0a0e3eec22e85e70bda34cc35690e10fba164c06e408d800602345e040b18006)) (q (ReplayFast.packedGroup 6 0x31d40d68a190362004438084e30eea31dc02e8c6323ca1d4477992a1050a052c03ac075161d01760f1870110b203b2016c1e30366021c03581e3182e00b43ba8be9018203a4631402d982e31dc043806b06be0d041c287a3104e35f463187a11de61acc46681e309ba05ec1c9820b0062339c0168133054e31a402e877f035a13d400880890472169450c91d10189021e08d8087182d046e0d981e281d3078c0fc8bf718ea18248a28b0f050a0392043c1e30a4231d40438011050a09fc5878b6b069e06b41848a188183305c06081e3023603960d88010818303a403580c1143203943e08c6881d3078c1ac83390c6a2a6463480e91ffd046e17682f300d6045654e81bf01db0a1458740e99de6078c73780aa81cb078c0d88011048631d40ca8c770d0e2272060c1ad03c5004e60b8be918e60304035835903c61a6c009829118ee1f34055401386b21a6c63a81e3035a28643ac82cf18ee004c63440c197d2305c63982f506b2078c04380c1035a1b5c50c8c7504160e7c3048a9907cd0306639808703c602ac60b833905ea49fc3d181e30eb20e7c63b83e719ce0a42055c1ad1431021e0d881e2809f06c424981e0804b0d7c8fb40118022242c0d6802e802300bc0d98011005e25a419a804f133613e4012899705f60e6c1018cdb0556263c0a5864b1c02261a012c02f01ca266438080e51332013c4cd8969002200bc012895b05da34e44c78243130e2fdc3048087228a24aa043c2ed051e35fa012c0e51332013c4cd89690022021c4c3802510b2199418a83131256260416f828104c61d4448e893b1de633446894087805e03944cc84e3009e266c00891e50ea23bcc9508dcf0296030c03a80e90e6d01d63f982c90a6a19b409480ec809f004401786b909fe013c4c78075132e1bec343866704e60c8401d808713324b944c384df201a3da46764087805e1bec1398313063a138c0fb811b1e8101d6027898f12d20d74008802f0d36266437b8fa3002602aa027c02f12d20d74008804f132e1a6c17d82cf092626644ad89870dee44e4495803b0d0a34ec4c0404f805e13fc00887750df6256c64092fb0c96261c3778159062624ec012804f0d662662008c0750022266c1b584f90182265c035802f10961d6419c895b022a247417f932b19b6080c3d0864b0c9a052c7798831131e373c700898709ae414c1c98893005a021c372893a822b04544958125837e01aa08ac011133603044cb875912b601ac140891d023a09dc49d4011805e06cc4b48011005e01ac0d981150182265c27186f706a237d47a0863b0c4e261c249898f0076046e01786f7061615d208ac075005e01ac08a80118022266208ac4e30ff90306035802f0a4203044cc40e5802225a206ed2250cf6199c35786ab0a9a0912060c01100eb25a40d9802e802301d41ae838300221afc01792e50d36261c4cb80dd133613fc8b4895b11121f043d18ce7060101d626e834700d601d43a988270ed21b1404c823d0b6a24ac88481bf0dd624ea03ac06b06ba0e0c00886bf005e1d7c3d1932b00ea067c0d0814b018603044cd80e521361dd44cb82ff123a06fc07440c18ebe0d7435f80110f4601d40cf814b106a0e0c06f83810dc2030449d864b21f6256a072c14b005e3e8c4ad8695018101d61c184f909ee266c1808fa30c92256c01d80750181004626e8347005e00444cd86fb0dfe265c4b483eb00d603943af87a307ea4cac4ad82ff052624745d6898f09ee05c4089c1bf00750396017801113361bec4cb84dd0dfe25a41f5806b068e1d4c41387690d8a08f482e892a80231afc01780110e0e037e06e898725ca01ac4b480df12561cdc01d848b023a256a06fc34f01be37ac18487a11b7a24ea06fc36b09f2417441a875f07021b84950893b058612244ad40dd92d213740178195131e48b44ad80dd00d6037c3a887a1104a4dd47f9932a81bf36f4904893a81bb00bc0ca898f245a256c14982c105ca357408e803a80231b6c4cc84dd068e00bc38589970022261c0ca898f14fe1fbc916860903463ebc4ad4011868e4b94798806b104a209c41880112292256a06cc0d900c6099438181da81b3036461d8701187903663838705194d035e0d98c16819725dc059cb6504fe3022058c21f016206b44e340b181622bdc58e821f036224ac06580b315d1033e061814b17c60b8418a84a9155d032e19c821f1cde1d7c3a98417161e48b46f78b2e816724ac57b835d043e1dd459780b3165a1484380806b050e2934065875f0ea647946978b150cca2c3a065c4f71f1a4a440cf80c325722b2a059c92b15ee137413f8a67159606941438a4c816306cc10f40a98882138440d8766814702dc837409b8a5e33c2046c4e1219100f608a80d68007000c028802e8007018c01e808d01b2000c13f80a91056026a01ec29f007a0a7c05880b3053d0236051829f011a02ce02881f2811b0234051829f01630bd4028828a8147028c15b80d88153079417d81de8147014404681f305fe07d40db82bd04ea09dc0df8222811b0adc1294075a44a0b143e5400f801e06bc00a915702a50056007834f054206a40d780a9005601d400a8229046205dc0e8822709ba0d1c27c808d04a21d5c3278835107226443a988270ec63b8c159408d86d60a4c68d88350ebe347c89992a10c9609340a5889305ce) (q (ReplayFast.packedGroup 6 0xeb43c983aa805b1f842ac900b1ef60f4c1d6402ba18208243fb4015838241c2007d1e51e3a1572006c06b01be329c30c8c828007003c01681dd002a018c1ac800d01e200ac05d80030d7e2a4c009804f050a0a52027c015001a03c4007802b01760144031800300d600b40ee83591526004c0ed82af03c202fc14382851e9207f410f8d531f423c2a015c0510056059c06686f504ca00b40ee806306b201ac14782ed1e4a2a4c0f08147002500ae06686f504ca03c401681dd00c60d64028806b051e0bb47928095152607841f382710025003600881a9025e1374015806b002a018c19d802d03ba0d64027800d03b60fd401890530f4608f482e821e801b013c00a8167005601ac0978063001a01a40fe8281043e0d3c1844069801e00340b3802b00d6071c034400d802a0034031404f802a059c015806b00c6003c01681dd05ea0bcc0ed81fd038e01a4006c00d04ee013a034c12f005a07740df821f021e3bcc737824120fe48941b8402b802a018c01681dd025e01a4027401581d2003c28d8265068e00b40ee80cd0dfa076c02882ad00d5003e01681dd039e0054120800f00221eec41d8727005600b40ee806300a22224035402b839e005412081ab005a07749168166801f06bc00781cf002a090427a802d03ba196c031915b025e20c4087821e802b073c00a802b025e018c0d48167005a0774245804f801e087a015c1af002b0054006802d03ba073c1b28011019a00ac027816709f2021c03181a113221d7c327875301b22aa46fd821e810f00b40ee80511f060584035404f805a07740e783650356018c15b805100d60bb44448a930f46021c3a9816523ca0782015c011019a005400681cf005a077403a816701ea014403581b707060dbc19f904b0cf214b406c4015809e005400880c901d9005601581af002903b603a8166809f013c0318015005609fc008401580ea073c13282cd0022005410f822100c60cec0b3802d03ba04ec087404f809e0aa2074c1af0021013e0e780750706013c0d7801100a20044132807502ce092c0e7802d00d64b943b2815103c208dc009404f82ce00b40ee86bf00560044066923701b100b6074804f036e04bc027816701d2018c1ae802d00d64b9434d811903c2366c0ed40e9835e0044066804f02ce00b403580e903b603b406480ff039e4a444c8875f0c9619343a9869323ca41840f040ff802203b407481db019a013c0b3802d00d61be41328f0925ca20940f08ef31b32470c12040ed81d2076c066802d00d6003407681cf0df209947848611105a46fc392821f1a5e1da4009809902bd03b600680e9009e059c016806b0db648248c082c70ea207f469780130506087c1128cbc81d303341c1804f02ce00b4035826b0d161bf406c81cf09ba03a4006920915521d448cd821e81d34a4406482790eca1d7c83b88270bc2178c6cb8ef90a8a170c306871c809f454c0d48011001a06ac13f8062805b014400881af00c60a4c016816706ba03b4074804f039e13e49508dcf1a3e1b8c0a5864b21f6095c006402d80a200b2074c051002204bc41a883101d103b6028801101da04ba027c051002206bc031812f052606a492e816704820d7402783bd02963994076c75f1de603a668d810f069e087a027c051002204bc0d4816724ba090427b81af00c600ac15081db0e26013c22c80ff05fe07f40e38d6e81cb01d40db40df8c22184c642409d89c20f4404e409f8466027c08840438086220206bc09f023d010e6c380432711033e26f908a818b07c42ba87aa818349c447340ab8b9636d203ac1ad035647b401680bf00c501761da8082805f1c6c20f83aa805b06b40d4802e801f06c40074025a29a0eac3f082da8027078c08d81b1002203040358c17002631a4012802d00ea2fa2016c1e30022004c6348025182e02ac0f180c100d600b41798a9d0a4231d426e8e6f0ebe1d4c8cd80ce804b305c639802518ee017406281e3018201ac0d68379143211ac1ae84f7027a31d2012c33909ea1934012805d85ea0bfc142827f17d22a74587818116d5004e00881e3182e0174639801318ee02ac060806b06721d6427c8be904fe05bc1498b6b21f6344c3258a9d05fe0092009cc7303c603040358c1724ba2fa4009835905ea318c4dc8c7506a237d444e405d80220304035802d00ba2fa41798114819f06fc58740c18542021c06b81e2810f01ac0f181b10022033c0608c73010e2272060c0c118d2078c0d68a1906ba00441cd869b04fe31dc63a8ea316d5033e0608c6907062fa4176802d18e60316009849318c503060608c7303c60044142827f050e2c3c5b58a9d018a31dc1be81ad0752286463a835d0d350316639838303c605743d087a310621d4c8f28c63002606b40d28a18818300b4176805d17d102260f483752542033c6e74087850a00b458782f903022a7203ac27f050a2dac2448b0e80bb078c3ba8c77035a286402e806b0a42046c1588c75182e2dac0d8827f01bd01760b781e309f619bc8068c63199a06b450c877518ee47943a88ef31b9e035c0f181ad14320be454e81e916d60324072402d83c6021c035802d18ea138c380811b182e017412181b118c600440748be902de0a1403a405d811201745f4408983c631a408d81ad1432021c03580c125f6318a02ec11b182e021c03581e3005a) (ReplayFast.packedGroup 6 0x332a02ec29302de1cbc0d881b3101a3fa401b811300b905360348ec0821704cc00941059ed24d7207cc517000503965af801081c3004c099805a811b023400140978a2e0322032c0651f0e014a032c4df01c9014e0298eb7025638a2029c115009238ba017c0030362000c26f816f0a26138401780f90192061c25a805300ca1efa029c00309be12bc0b784ad091a144c270802f01f203240c3866f0366192c33e925d035a0a4c2588a8b1fd20c7c07081bf017a23fc02989910186025c1da825881f3000c05484df02de12bc256848d0cde06cc2708293030a46c41a780bd1d0603e403f80fd829a004207cc059004603c6940803a81771a448cd40b989f63bcc0f38dce81232254502407b9e7a01ec0488063029a02e45af843101960894136831d06260df420980f101923d9c05d85d10e1643c2078c06301960534112807b012202e45af843104da104c001859d203203c4660819c81e3018c065814d044a01ec04880b916be10c4136831d0626167405d80e99ec6000a05dd09d218a2b0489140b981e24c6a04ece31026e38a2048c0630196108c0ae407b80f603c499c8063012202d40a6409181e201ec001805f0122023c011800501d20272048c03323bd01ee078807b006643aa03dc063019605740318003020a0534065915909fa03f407c80f1198e3324945807b09c232e405d8f3d0e16385c3458091115a03241028d750aca40bc3d48e2d0fda161a048cd790216432203dd28b0be2089427e8b33012207ec05f80c9062605ac03d8599039a48ea048cb33007e3f8c05c81510122033a082c06302b20414065815d0092047c72e8d791cc1056603180cb02b2382c0aecf3d0ced056608a811d1c1235e470641579c9204dc7264153a7124ccc253415189fa41bc85240cb81e2288c065414d9aa20a1c1418af6811700e41d687b70a5e022a0a3d3231aed05069338528827b00e4027413b80720eac026c4df009904e608a8eb881972a0c065801080930f0c024413787820122099c439009104be24f804882570f24024412789320122090c4910091047e1e68048823b0f1c024402b8aca00aa029c0531935046e00c81208233148400140dd87ce0fcc1804071800606c400186871a9600ec134800300e219ec37d84310842106c00840718006345419086fb01ba140c333807d00e2150425784bf089a280208ac3bb0091037600186fb01b904462268a1f201a058c057410f8cc222c204ec18b013903fe2708002808b00140228715026d03b626f800281d304ac09340df813a000a06acd030005033627e800281970a1c13e8b56819311a402440bf8092167423440a989c6000a045c0590832033c1dc4069872a01260248c0900c706cc001405187a2110427e85f3205610cc0758ce88093012404f83830195012604f8049050a0042024cb0301662834001804906fa0ea403180f107060d7403483e7011601443d08ef31cde2f843ba8c5918b61a6c5d5408b800a0d3c8e7808b0ebe3c6c62d408b800a39bc0458be080d3000c1be83a9000a1a1c62c80a900d21e8c064875319ce47fc05f4069800a1a6403440c980060df41d480a90d0e316400287a30ea6209c8ff80bf0ef6313205fc37d0752312c27085f31a06072c3da40a980061a1c62c80510f461d4c41380a90f623be41cb405180a201aa054c0030d0e31641ae838319622f845c8869915261e8c673831b189501260248c5c80c701240018063036225f2034c76f17c10146001888911b60142031c01122ae2c0a028cc590eea2f82024c05b050a2c0c02880490249014602d82871521012602d809f00c602cc0248be1141a09fc5b292531e1a2a42024d2e500a2000c024888900d21e8a031c05100c602cc508406380a2016c13f8b6700c62f8492982871529018e028809f00060e0c17687c111120aac1f387a119aa313a02dc09f00210146001809f070602cc0548063188e283402d8c4d0006027c02840a9816602a462c809f000625dc506875904fe2f845b287d10f420a1c0ae8a91023a01aa054c8550005028e22080a92106028c68140bb87a21adc78585d106a6420c86480b51ef60092059c1ad0005027e0d8800280b7000c1ee86db18b2016c5f0864f245a347c1f388390ec64a840a58e010b3e15ec966804280b7316400180b301761e8402d809f02ba302204fc09f1246250c4b0827b037e245a04fc0c91322192c32683e702de380202dcb6518b2000c05980bb0ea200141ba80bf013e47fc5cb805b15dd027e15c8923013e250a05fcc59000602ec3d080bf02ba258205fc00318b202ec3a88d2e817713e41b58ef310624a8437093790296192c70083e68167000c99087a30ebe20d462c80b32542052c27c836b26f21b84325864f1c022f840da8c0711b609dc1408ba916c6035454740b3a6421d7c950814b106a13e41b58c5926f21b848b8864b0c9e177c7008be1131e47445b182831b622a3a04fcb4717c101a66298c4d19ce316a028c06318b234c426b875917c21adc0288751220201a4077839d012a250c7808932812b0284009405198b21d645f08dbd2412014449940638db606b40d88a0d00c60042044ce65257a3e32043c4af272901a604f892480c7004c62e80f123fe1d447799291050e2d94548870109c60e0c0448be11cde0f9c78883b300c101461c180b2809f)))) (q (q (ReplayFast.packedGroup 6 0x614089403d801e010401e8453076602aa020c557001e010401e8453047d0106031815d001e03fc07780010e16175400780b3013e00f43e78051028100a607f818d1e1d003e007800100c6027c0188041263e06a401b80c91d32116c611400f813e00440858001035200a40b78031001e000474c8035002601b61ae91ff15261d44654929d17f500a6018804100021764014931f0216004c050824702ad00a60ce88f6801f003c01e80b3006200a4000809f08a60ecc24188f7118a040c4868285139100f61e880ff02ba0ed400282890991003e03683b500620104000931f001e060c06483b311ed003e98f80b3001e000404f8187035204e401e816f147100f62ec803d03960c12036c031008200040c2931f03550106076844d1dad00c6000815d00620104076844d02f60ed436485d91d4a41940e591c88083269c03b80a901dd00c62a9800102ba03fc0b283d10d920c6c9858f450c7e114c7d6807d11ee044a014c00f0166018c04f85b5120628240b78a070b6234fc04c89ff01d20c6c862400f8166018c50286db000202cc031809f0b6a057400786bf06761c2c07781650996176478f882d105e1c9439380110122218c0c08a3507ea01b2007c09f00220d7c00080b3146e003c51a8a9302aa218c17a82fb13f200a4035400f8166004c2e88154801720c48b885df0171000602d80710166018c2da81af00e600040aa8a3901220d7c0df803100d60bb400589f8800306bc02d85b501ea01cc02d8285050e06bc2da800100e22cbc55e800f01ca01bc0df813100820b72007c05b00e60a140388b2f035e0a1c55e85b502f6321c007812481eb16c46cb80f5110d01ce0d7805b00e205740b580b300c616d4012807b036601cc2ec8a050a92069457e407380e216d40be831b00e606945024073837e01ca0becc1b13fe065403781bf02f906ce02d81af0b6a34fa0d7c15d02d6018c61e805b02ba05ac04f80e7050e0a1455d8b2d044a05740b580b3146e01c4655925317fa06bc3d081b1911204920d7cef31062355c3c58dcf19f212fc06182670865058622681a68273058408e8138835b01ec00841ab819206a62b888f680bb319469f8c8880070174001405780ae000a09ec13d0005022e0458002809b0134001413b8276000a0d3d0bd000505460a88002817302e400141418282000a0a9c1530005014602880028147028c00140dd81ba000a043c0870005013e02780028087010c00140cf819e000a0b5c16b000506560ca800280c3018400141a58fd6000a0d1cea3000506862938002833f17f400141998fce000a0c8cdf70005063e63f80028317377c001417b99da000a0bbc775000505ce3f1800282e31f44001416f84c2000a0b3d3890005059665c800282c71d9c001415f9fbe000a0aec4fb0005051e37b80028287110400141298e02000a07bc6fb000503be28c800281cb145400140db8a26000a065c51100050316096819c817f0c8c7ac409788421b32049c1c30f09023e7b880171f7d01763b3838708820f447b185fd10161ccc0288f27028e0e3202bc35322863d042ba85fb116100d60b780030016009409481b30882027c01a837500ae08947ac4057822e03f49408800806b000c00585130882027c69a816f0afe06cc280803b01de00d41a991431e8215d42fd80da806b027c00181b3006a032c0084035800600940d9809f007622cc0b780030016009409480350882431404f8d35013a06140b980ef000a144c03c81c1037e008c2ee83d90efa1602012c0030016144c220809f1a6a05bc2bf803503661404666866f1b26043c96e83b50842106424686ab0986153429d859917c608640c38025004605240258119037e176202acb0d187900960a18a0100c200ea005c50102de0094337848d0986002c6868ccd0afe3e143568057019100de0858010804b002c01b8024805f417c01f80e4804b05bc094800b02de3434064400b876a000c0178087006a002c0128ccd00ba43140c28f85012d0096001816f025200940c2805c804b000c0438035218a025a005c003005e021c01a81b3013e03dc380800b010602fc012835301f9002e0b78003005e03dc22a802308a606cc04f800b011e024c0ae8353049203143a1400b8006021c37b8701097e00d4280816f0866120c5f182e700aa002c92c858d18fd057601d907124b503de01784af006a130425f850102ea000c22a84530366027c0b780f70eea3334337818700aa020c84f8be30d5a49b43238fed1bd2083401d40f782de04a401a802f095e130425f850102ea115401180030366027c0b780f70bfa02b4241818705ce080404140f7806a00bc1d580c9013e05bc07b880d129903de0018bdf010d00be1da802f23920572032c18b004500be001850102de123433780350366027c65c8519075600bc032818502be03da0b0cec7026e3ad207bccb90a0214641d584e30bba0584204810b1d3a39b475b80f71d95058676d811d1da5057e280816f091a19bc0ac406580ca03220aec0030a0205bc246866f076a00d428a8005026a1df41d583d9004605cc0c28159012d00d6001813f076a001401a8023031a0f6406740358006137c0b7844d028a00d40c341298aa204a204ec09d023e012475d412982b204a42ca41598aa23c82016c0c9005a044e0898dc3023e331a089c12b023a) (q (ReplayFast.packedGroup 6 0x9a400c403f80b6281436d836b09f200fc08c812900d634bc1d88006806f281407f8c3b028605940c580d9034a30fa005cef32542052c005402f801e00bc01b403f80b630f461f803f14090106447805a807f1d9402d8d3f07f222dc61f8a050b6e16ec3a8875b09f20dac418882f0dc61b843a78ef8807b016c8ff87530f4602440c081b113f100ee02d809f23fe1d4c3d188d301c628d45fd822500da22248ac91b500d500ce02d86bf0e1640ac469401f8296001a00ec1a31165006e11281eb04d9000e04f8143003a000c75380e900660164059803d02a2020c7f28feb1aa60ee2001c09f028605bc07f818b03520324089902f229a01a400d8485003e114c1d98d19118a000a00ec09f02861ae40268163265a00fc1d7852f0082044c034804300a211541da801d114a00ea039c0cd013e050c1e8806904be0144424404f8286013a00fc483003d0086010811a80d303fc1c340678286338a032c1432105004604f80d70021015e6858007000a060c06d8e07023e01a472940539de61e843af884122ba01aa005c0370015012606680a90d6e051c0c881a3061601bc7b4805680732ff42df8ae88033006420b403781f2001a00dc01b002e0e8c98c4027813e01cc008401d807e048a00cc33900cd001e003809f00320074031800d104201e480180970d5e049c4594019813e0064003801d001a061404381a700f2400c3578121024e320a00ec065000d00660038019030a021c0b2813a8033050c003800d00720eb429782e8800f001c0298019003a3b2c0958e30803b047c08e8e2e803300640ae817b01de03fc7c3401982ca023a003c007013a050c7b34007800e005c20c81431ee2108c04f801d004e343472f8011013e006407980c11c95009e0028cdd006e38a2003c027000e0076024807d02ba06a403a807f0d46388c71c900d0586050c012801c80ff012403e81a9000a337420c80db0efa1aaa03ec4231c1e027c03a88211ee2386c0a184211c6a15a4030847d1c72201c59981ff2216381a03cc06307cd009e0a18fbe800f027c03a8e29084606a472f81430842018c75f807910423dc41f38e89166611f40dc825d1c963b0c01380f3100e0e2400381ff057e053c0694079883203346df8005019e036c0028dbf0efa06a40c3800502ea0ad4355407580ea39ec0a180791cfa01d473d8d691ad604dc08f8e750116384a03cc06500ea39ec7098d691ad6012473a8f87011e01de076931080eb01d408e8e7c80eb059408a8e75086a033407790a90a9e057c709803f1c7e040402d4073965e0a1461f406f813e00ea034c5710209019e1a38c3c808b1554033402b80d207fc6bc802b008a3852034c1ff00d101160ff80448057027c0154045808a01a60268d2701d101960069078803f33a400f916a805f01940a2815d005d01960ae8161074600be017811080c3018c02ec09f07cd015600680c88087010c6fe404f87a203343ed404d81fe050c864404b81f6033420c8f7a8087058c06f803f075e14cc297885708ad00de0678f868063033407740018002010c01b86c90062032c07280f90226032498f846520c9000607c8000808700dc3648059033a0ee201bc03101f200dc29785550192010602c800d077100de01880f9006e3d9c064403781f2010c01b80f90086010400690028087016408680c5077204b42e99087103d010645c80310d5a03e474c800d030a1a4c23a8121190500c606580f90ae2152c47b81290ba605e42d580010fb500be0ae885b090e00a2015c03921d50076009806917d900360068035013e06b2006c00d0056050c00e402b801a050c00680ff02ba001403c87310212000403f8063013e00ac0b181d908aa120c01186ad020602b40718010803b0004046800d80fe007400680f9005e1abc33586b10062018408c918e806300c403c807f003a0104011822b01f2003401786af017e012a018c00d003a03e401786b1030a01fc027816100c6027c01d81bf0ab500be0c1815d001a043c00e80db01f201fc03c8063013e154410c8591081614ec1eb8415004608bc21184210096025c45e85b30d56026408b85b50c1215d458680e700a900360d4809f003a003406d80f900fe01e40c1806302ba01041d9802300ae00ba006c031003a03e40c2807f009e058404f85dd0026010c2da804d001a265c0a6805c809b061403f804f02c200c42ee801d006a040c688804b81b601e403f80410832471c3be4043803a036c03f807900c6027c0ae84210082008c0c6804b08320ecc002802f0992114c39f404181b6060c0c2815d08320b52018c07900fe3a0c0118063013e06fc017c0bd01e100b6723869f1ca5007604f8011030a01fc0278161003a004a015c15d0052019409a401d84360f743db801d010204dc406800102663acc743853f1d261a7c01581831ce5007600083dd0f6e04cc00e84310102029c7588e610dbe49c405e8069010a01d450e802d101a3a2a016c0c708f606e4758807f037e3a5c0a48e69030639dc87782bf02b500761ee87b702ba00b4099808107ba49c400e402d82660f741ec8433020e00760508156801f057418d800f030a05fc0a2900d0af600140d4802d0192010c1da801d1ea9003e22681a70636027c0768005035204f40268113005d00060ae8001001e00c401e844d271a059c00281a905a6) (ReplayFast.packedGroup 5 0xd740388012800705940318015004a022c07f80030ba23c2c026806500f63842001c0250e16022c0018047004617cc02880d5005203ac3404023804a0054045870b000600bc0238197004603a401580d5009e017c03f8ce908ca040a015c00301fe019c122802b00e9008e012804707a2050c05a80ad007e008c1098059022603241d0807280f700bc093807a804b1a2c00a40098832033c0c68009004a0582047c14b02fe39940b0805c802b02cc00a408d802608d457b4049809205ba045c6b90d6e1c2a014c0cd0051022604f80fc80b7025402d4087813e028a042c09f01b9020e69f805a8103288c02d407f819a02ba03ec20f00b501ee04f869280f3027c1804075819a097a038ca9300b501b68ff805a80d3027c05b4053813e46d2021d23500b500fe04f80cd080d00ee04f8d34806732bc02d402b8e9a016a012c09f204d0076142805a8037028402d4019813e02f200ac09f00b600641c1801b002a007406d80f902860014003814b004a0f9c1078f68804b016c009835d1cca1d7c3a991fe803b027c02d80150706007407b807102ee06840b283e7002647fc13f875109762d2200ec0cd02d6005400e80250066004c0158abd034a2aea019c03300b601ec90487348067016c1438abc803b005401e803b002600cc020805b002613e413f801d111a062469f88450eb616dc2dd8567105e1c642fc8ef8807b21fc02d403b834a0102012c0cd00b605ac00a803b004a00f40d28285165d00f602d828516590096066803b02d600540128cab02e2494c3d08bfd007e4caa012c03b002a069404f835d070605cc029803f17fe009404483e68077033402d816b002a0d740098033030200ec01e8bff152600fe1768124807b0604009805b09f2136412580a11a7e014c0688845003a299c2da85b70b7633e4453856703da1c642fb80928077016c655860317f900ce02d8015050a016c59780b123fe002c3a84015819a016c01b814302d628dc01589b103320a143d189c704fe276c019806b11124b944fc8a1d027e005410e403780b6004c13f89db070600f40aa4033870600f4009802b0f2900761af86e3106a4b7c82e806a8037016c00c8a35003632a413f8b87003a00cc009828700da494c55c4033995200ac0b88ab90f42494c0d88bfa803b029402d401b80b600641c180e3013e00641c1801b003a329a00dc05b00320e0c00d801311a60a1c69f85f3157216d48fe803a8037016c066838301fe00ac1e88165157200cc13f86e90dce2e1c00d91fd0512180200cc063013e016c61d8a05006e004c26d803f187e01c40bb81a107ce2f645ab84f71cde02ec3af8af70ea6))) (q (ReplayFast.packedGroup 4 0x1e07f808702860354837801700d20164074819f006601d40224005804a050c01481a9218a0152000c063000a00041ae8025002a0004003814700de022400e805b004240ac0098b2d1a6e056404182f5100200e2003c64900dd000600880e10032001c0a38001007602347274005800a038400c805b000f015c7284005804a0054385806f0112009c0028023003a1d644188168800b00540088c1709b6001c9bc8d1f00ba193c0024007906a1d4c0c9833300760032002c03517b1000e00a80030012001c0318005024e04bc03c80251842003c03e80768013018c1a98007001a004c00d8015004a03e435b8127025e018461081a9001200b2006c025015200c4000818f001606a401480fb00a9002e00a812700c1001e0068007028e002c1c1801f0092021200fc35d003e3992006c00706ba00343248001002a0894009807105f601ac029915880530094007400d802a00f426e83eb024a0202005cef30045001e012838300161c2c0118ef3000e007c9504007800e00540978c86800f00941c1800b00463bcc385835d032e03b400380050296066c73280c300f200c401a800d02da023c0bf81530012010c02540238ea201b4009400b802a1adc01182f505f6004c036875100d620c40149379001500a6020876f17fd002e00580608047) (q (ReplayFast.packedGroup 1 0xc00080368007050c00180290015000e00a8001016604bc50e4001800600540008063000a017400380c3247203fc043814300be0ee404d816f004d) (ReplayFast.packedGroup 0 0x2cc0008063140a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35245 : (runProg 6 (evenMask 217) (s35245,get4 s35245 0) p35245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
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
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h56 h64 h76 h80 h82 h92 h99 h100 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s35245 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3821,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z994 24),Z5262,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1964,Z5705,Z1964,Z1964⟩,⟨(R u113 Z2933 113),(R Z6710 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z184 76),Z4371,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u24 Z1212 24),Z5368,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2215 u35 35),Z5845,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3047,(R Z7580 u92 92),Z3047,Z3047⟩⟩,⟨⟨Z366,Z4771,Z366,Z366⟩,⟨(R Z1437 u12 12),(R Z5466 u100 100),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6084,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3302⟩,⟨⟨(R u76 Z593 76),(R (R Z4872 u56 56) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1604,Z5578,Z1604,Z1604⟩,⟨Z2628,Z6434,Z2628,Z2628⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),Z5296,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 (R u99 Z2009 99) 103),(R (R Z5734 u56 56) u120 120),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2975,(R Z6835 u92 92),Z2975,Z2975⟩⟩,⟨⟨(R u14 Z262 14),Z4467,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1307,Z5398,Z1307,Z1307⟩,⟨(R u44 Z2259 44),(R (R Z5865 u56 56) u120 120),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3079,(R Z7721 u92 92),Z3079,Z3079⟩⟩,⟨⟨(R u1 Z414 1),Z4802,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1491 93),Z5498,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2494 49),Z6140,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3325⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4903,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1755,(R (R Z5604 u56 56) u120 120),Z1755,Z1755⟩,⟨Z2681,(R Z6524 u92 92),Z2681,Z2681⟩,Z3614⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4011 u100 100),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1128 82),Z5313,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨(R u103 Z2058 103),Z5751,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2994,(R Z6960 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4573 u56 56) u100 100) u120 120),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1369,Z5417,Z1369,Z1369⟩,⟨(R u109 Z2323 109),(R Z5988 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3180 u64 64),(R Z7767 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z495,Z4825,Z495,Z495⟩,⟨(R u29 Z1507 29),Z5523,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2524 49),Z6210,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3413⟩,⟨⟨(R u82 Z921 82),Z5213,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u44 Z1832 44),(R (R Z5643 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2756 u56 56),(R Z6567 u64 64),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4239 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1187,Z5338,Z1187,Z1187⟩,⟨Z2156,Z5797,Z2156,Z2156⟩,⟨Z3028,Z7146,Z3028,Z3028⟩⟩,⟨⟨Z340,(R (R Z4677 u56 56) u120 120),Z340,Z340⟩,⟨(R Z1407 u92 92),(R Z5444 u100 100),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2357 109),(R Z6028 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3234 u64 64),Z7846,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4849 u100 100),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1564 29),(R Z5544 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2576 49),Z6278,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3463⟩,⟨⟨Z958,Z5234,Z958,Z958⟩,⟨Z1931,(R (R (R Z5668 u56 56) u100 100) u120 120),Z1931,Z1931⟩,⟨Z2802,Z6664,Z2802,Z2802⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z998,Z5267,Z998,Z998⟩,⟨Z1968,(R (R (R Z5713 u56 56) u100 100) u120 120),Z1968,Z1968⟩,⟨Z2946,Z6738,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z200 1),Z4397,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1222 24),Z5372,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u99 Z2232 99),Z5850,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3051,(R Z7596 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u80 Z381 80),Z4777,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1469 29),Z5474,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6096,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4886,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u80 Z1648 80),(R (R Z5582 u56 56) u120 120),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2651 u56 56),Z6444,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),Z5300,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5738,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2982,(R Z6847 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z276,(R (R Z4499 u56 56) u120 120),Z276,Z276⟩,⟨Z1323,Z5403,Z1323,Z1323⟩,⟨(R u45 Z2299 45),(R (R Z5870 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3099 u108 108),(R (R Z7729 u64 64) u92 92),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4808,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1495 93),Z5502,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2502 49),Z6152,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3341⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z5198 u100 100),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1759 u97 97) u100 100),(R Z5611 u100 100),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R u113 Z2708 113),(R (R Z6532 u64 64) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4027,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1145 u88 88),Z5320,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2083,(R Z5758 u100 100),Z2083,Z2083⟩,⟨Z2998,Z6993,Z2998,Z2998⟩⟩,⟨⟨Z308,(R Z4587 u100 100),Z308,Z308⟩,⟨Z1380,Z5426,Z1380,Z1380⟩,⟨(R u109 Z2328 109),Z6000,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3195,Z7806,Z3195,Z3195⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4834 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1527 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2530 49),Z6218,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3425⟩,⟨⟨(R u82 Z925 82),Z5219,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u44 Z1836 44),(R (R Z5648 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2770,Z6612,Z2770,Z2770⟩,Z3726⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4261,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1193,Z5347,Z1193,Z1193⟩,⟨Z2179,(R (R Z5803 u56 56) u120 120),Z2179,Z2179⟩,⟨Z3032,Z7266,Z3032,Z3032⟩⟩,⟨⟨(R u103 Z344 103),Z4691,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1411 u92 92),(R (R Z5450 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2363 109),Z6038,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3244⟩,⟨⟨(R u76 Z545 76),(R (R Z4855 u56 56) u120 120),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1568 29),(R Z5550 u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2588 49),(R Z6290 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3501⟩,⟨⟨Z967,(R (R Z5243 u56 56) u120 120),Z967,Z967⟩,⟨Z1940,(R (R Z5676 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2828,Z6674,Z2828,Z2828⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3847,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u24 Z1008 24),(R Z5275 u100 100),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1973,Z5718,Z1973,Z1973⟩,⟨Z2959,(R Z6763 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R u65 Z227 65),Z4423,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1278,(R (R (R Z5378 u56 56) u100 100) u120 120),Z1278,Z1278⟩,⟨(R u44 Z2244 44),Z5855,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3056,Z7625,Z3056,Z3056⟩⟩,⟨⟨(R u80 Z388 80),Z4783,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5478,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u80 Z2471 80),Z6108,(R u80 Z2471 80),(R u80 Z2471 80)⟩,(R Z3315 u120 120)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4891,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5588 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2663,(R Z6496 u92 92),Z2663,Z2663⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1091 u81 81),Z5305,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5742,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2986,(R Z6873 u64 64),Z2986,Z2986⟩⟩,⟨⟨Z286,Z4527,Z286,Z286⟩,⟨(R u82 Z1342 82),(R (R Z5408 u56 56) u120 120),(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨(R u109 Z2315 109),Z5956,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3104 u92 92) u108 108),Z7742,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z459,Z4812,Z459,Z459⟩,⟨(R u93 Z1499 93),Z5506,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2507 113),(R Z6166 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3355⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5204 u56 56) u120 120),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1763 u97 97),(R Z5616 u100 100),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2720 113),Z6548,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4043,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1152 24),Z5328,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z2116 109),(R Z5773 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3009,(R Z7015 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R Z323 u39 39),Z4615,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1384,Z5434,Z1384,Z1384⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6012,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3205,Z7815,Z3205,Z3205⟩⟩,⟨⟨Z529,Z4838,Z529,Z529⟩,⟨(R u93 Z1533 93),Z5535,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z6252 u92 92),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3451⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z5223,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5654,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2780,Z6620,Z2780,Z2780⟩,Z3739⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4297 u56 56) u120 120),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1198 u88 88),(R Z5353 u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2184 u108 108),Z5809,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3037,(R (R Z7352 u64 64) u92 92),Z3037,Z3037⟩⟩,⟨⟨Z353,(R (R Z4711 u56 56) u120 120),Z353,Z353⟩,⟨Z1417,Z5455,Z1417,Z1417⟩,⟨(R u45 Z2385 45),(R Z6060 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3261⟩,⟨⟨Z551,(R Z4859 u100 100),Z551,Z551⟩,⟨(R u93 Z1582 93),Z5570,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6410,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3519⟩,⟨⟨Z971,Z5247,Z971,Z971⟩,⟨Z1947,Z5693,Z1947,Z1947⟩,⟨(R u103 Z2832 103),Z6684,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R (R Z5281 u56 56) u120 120),Z1025,Z1025⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5722,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2965,Z6812,Z2965,Z2965⟩⟩,⟨⟨Z247,Z4449,Z247,Z247⟩,⟨(R u93 Z1292 93),Z5383,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2250 44),(R (R Z5859 u56 56) u120 120),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u44 Z3066 44),(R Z7709 u92 92),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 Z397 80),Z4790,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1487 93),Z5493,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2482 u108 108),(R Z6128 u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3319⟩,⟨⟨Z741,(R (R Z4899 u56 56) u120 120),Z741,Z741⟩,⟨Z1734,Z5599,Z1734,Z1734⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z6512 u92 92),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R (R Z5309 u56 56) u120 120),Z1105,Z1105⟩,⟨Z2043,Z5746,Z2043,Z2043⟩,⟨Z2990,(R Z6883 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4539 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1360,(R (R Z5412 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u109 Z2319 109),Z5978,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7756,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u14 Z478 14),Z4821,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5517 u56 56) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2515 113),(R Z6192 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5208,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R Z5634 u56 56) u120 120),(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,⟨Z2743,Z6556,Z2743,Z2743⟩,Z3668⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z4215 u100 100),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1160,Z5334,Z1160,Z1160⟩,⟨Z2136,(R (R (R Z5783 u56 56) u100 100) u120 120),Z2136,Z2136⟩,⟨Z3017,(R Z7120 u92 92),Z3017,Z3017⟩⟩,⟨⟨Z332,(R (R Z4659 u56 56) u120 120),Z332,Z332⟩,⟨Z1402,(R (R Z5439 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u45 Z2337 45),Z6020,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3209,Z7840,Z3209,Z3209⟩⟩,⟨⟨(R Z535 u12 12),Z4844,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1554 29),Z5539,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),Z6264,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3456⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z5230,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5659 u56 56) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2784 u120 120),Z6654,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4347,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1204 24),Z5361,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2188 u108 108),(R (R Z5839 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3043,Z7374,Z3043,Z3043⟩⟩,⟨⟨(R u24 Z359 24),Z4723,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1424,Z5461,Z1424,Z1424⟩,⟨(R u45 Z2398 45),Z6072,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3294⟩,⟨⟨Z557,(R Z4865 u100 100),Z557,Z557⟩,⟨(R u93 Z1592 93),Z5574,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2614 113),Z6426,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3546⟩,⟨⟨(R Z985 u81 81),(R (R Z5254 u56 56) u120 120),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1956,Z5700,Z1956,Z1956⟩,⟨(R u49 Z2895 49),Z6696,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z995 24),Z5263,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1965,(R Z5708 u100 100),Z1965,Z1965⟩,⟨(R u113 Z2934 113),Z6713,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4381 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z1213 24),(R (R Z5369 u56 56) u120 120),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u99 Z2229 99),(R (R Z5847 u56 56) u120 120),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3048,(R Z7582 u92 92),Z3048,Z3048⟩⟩,⟨⟨(R u24 Z369 24),Z4773,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1438 u12 12),(R (R (R Z5469 u56 56) u100 100) u120 120),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2420 109),Z6086,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3303⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4873,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1606,Z5579,Z1606,Z1606⟩,⟨Z2648,Z6436,Z2648,Z2648⟩,Z3560⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3868,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1065,Z5297,Z1065,Z1065⟩,⟨(R u103 (R u99 Z2010 99) 103),Z5735,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2976,(R (R Z6838 u64 64) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u14 Z265 14),Z4479,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1310,(R (R Z5399 u56 56) u120 120),Z1310,Z1310⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5866,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3080,(R (R Z7722 u64 64) u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z420 1),(R Z4803 u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1492 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2496 49),Z6146,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3326⟩,⟨⟨(R u80 Z755 80),Z5194,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1756,Z5607,Z1756,Z1756⟩,⟨(R u49 Z2682 49),(R Z6528 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4013,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1138 82),Z5315,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u103 Z2060 103),Z5752,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2995,(R Z6970 u64 64),Z2995,Z2995⟩⟩,⟨⟨Z300,(R (R (R Z4575 u56 56) u100 100) u120 120),Z300,Z300⟩,⟨Z1370,(R Z5421 u100 100),Z1370,Z1370⟩,⟨(R u109 Z2324 109),Z5990,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3181 u64 64),(R Z7768 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4828 u100 100),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5525,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2525 49),Z6212,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3417⟩,⟨⟨(R u82 Z922 82),Z5215,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u44 Z1833 44),Z5644,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2757 u56 56),Z6606,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3696⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4243,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1190,Z5339,Z1190,Z1190⟩,⟨Z2161,(R (R Z5798 u56 56) u120 120),Z2161,Z2161⟩,⟨Z3029,(R Z7151 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4679 u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1408 u92 92),Z5447,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2358 109),Z6030,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3235 u64 64),(R Z7848 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z542 76),Z4850,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1565 29),(R Z5545 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2577 49),Z6280,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3465⟩,⟨⟨Z959,Z5240,Z959,Z959⟩,⟨Z1934,(R Z5669 u100 100),Z1934,Z1934⟩,⟨Z2805,Z6668,Z2805,Z2805⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3842,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z999,(R Z5271 u100 100),Z999,Z999⟩,⟨Z1969,(R Z5714 u100 100),Z1969,Z1969⟩,⟨Z2952,Z6740,Z2952,Z2952⟩⟩,⟨⟨(R u1 Z206 1),Z4401,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z5373 u100 100),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u99 Z2235 99),Z5851,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3052,Z7606,Z3052,Z3052⟩⟩,⟨⟨Z383,(R (R Z4780 u56 56) u120 120),Z383,Z383⟩,⟨(R u29 Z1472 29),Z5475,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2424 109),(R Z6098 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4887,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5583 u56 56) u120 120),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2652,(R Z6446 u64 64),Z2652,Z2652⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),Z5302,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2019 103),(R (R Z5739 u56 56) u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2983,Z6857,Z2983,Z2983⟩⟩,⟨⟨Z277,Z4507,Z277,Z277⟩,⟨(R Z1328 u18 18),(R (R Z5404 u56 56) u120 120),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5871 u56 56) u120 120),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z7730 u92 92),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4809 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1496 93),(R (R Z5503 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2504 49),Z6154,(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3351⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5201,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1760 u97 97) u100 100),(R (R (R Z5613 u56 56) u100 100) u120 120),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨(R u113 Z2713 113),Z6538,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4033 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1148,Z5322,Z1148,Z1148⟩,⟨(R u45 Z2084 45),(R Z5759 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2999,(R Z7000 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z314,Z4599,Z314,Z314⟩,⟨Z1381,(R (R Z5427 u56 56) u120 120),Z1381,Z1381⟩,⟨Z2329,Z6006,Z2329,Z2329⟩,⟨Z3196,(R Z7807 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z512,Z4835,Z512,Z512⟩,⟨(R u93 Z1528 93),Z5530,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),Z6224,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3427⟩,⟨⟨(R u82 Z926 82),Z5220,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1837,(R (R Z5649 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2777,Z6614,Z2777,Z2777⟩,Z3729⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4263,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1195 u88 88),(R (R Z5348 u56 56) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2180,Z5806,Z2180,Z2180⟩,⟨Z3033,Z7269,Z3033,Z3033⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4693 u56 56) u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1412,Z5451,Z1412,Z1412⟩,⟨(R Z2381 u78 78),Z6050,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3258⟩,⟨⟨(R u76 Z546 76),Z4856,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1569 29),(R (R Z5555 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2590 49),(R Z6292 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3503⟩,⟨⟨Z968,Z5244,Z968,Z968⟩,⟨Z1941,Z5688,Z1941,Z1941⟩,⟨(R u103 Z2829 103),Z6676,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3848,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1009,(R Z5276 u100 100),Z1009,Z1009⟩,⟨Z1974,Z5719,Z1974,Z1974⟩,⟨Z2962,(R Z6778 u64 64),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z232 65),Z4427,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),(R Z5379 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2245 44),Z5856,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u44 Z3060 44),(R Z7689 u92 92),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u80 Z390 80),Z4785,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1484 93),Z5480,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2476 80),Z6118,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3316 u120 120)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4894 u56 56) u120 120),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1712,Z5593,Z1712,Z1712⟩,⟨Z2669,(R Z6502 u92 92),Z2669,Z2669⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z5306,Z1095,Z1095⟩,⟨(R u103 Z2027 103),(R (R Z5743 u56 56) u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2987,Z6876,Z2987,Z2987⟩⟩,⟨⟨Z289,Z4531,Z289,Z289⟩,⟨(R u82 Z1351 82),Z5409,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u109 Z2316 109),Z5958,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7743,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4816 u100 100),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1500,Z5514,Z1500,Z1500⟩,⟨(R u113 Z2508 113),(R Z6168 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3357⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5205,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R Z5621 u56 56) u120 120),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2731,Z6550,Z2731,Z2731⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4197,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1154 24),(R Z5330 u100 100),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2121 109),(R (R (R Z5775 u56 56) u100 100) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3011,(R Z7026 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R Z325 u39 39),Z4619,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1385,Z5436,Z1385,Z1385⟩,⟨(R u45 Z2334 45),Z6014,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3206,(R Z7816 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z530,(R Z4839 u100 100),Z530,Z530⟩,⟨(R u93 Z1535 93),Z5536,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2553 113),Z6254,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3452⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z5224,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u109 Z1905 109),Z5656,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2781 u120 120),Z6624,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3741⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4319,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1199 u88 88),Z5356,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2185 u108 108),(R (R Z5811 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3038,Z7354,Z3038,Z3038⟩⟩,⟨⟨Z354,(R (R Z4715 u56 56) u120 120),Z354,Z354⟩,⟨Z1418,Z5457,Z1418,Z1418⟩,⟨(R u45 Z2386 45),Z6062,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3263⟩,⟨⟨Z554,(R Z4861 u100 100),Z554,Z554⟩,⟨(R u93 Z1583 93),Z5571,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2605 113),Z6412,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3524⟩,⟨⟨Z979,(R Z5248 u100 100),Z979,Z979⟩,⟨Z1950,(R (R Z5694 u56 56) u120 120),Z1950,Z1950⟩,⟨(R u103 Z2833 103),Z6690,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3855,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z1031 82),Z5282,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u103 Z2006 103),Z5724,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2967,(R Z6817 u64 64),Z2967,Z2967⟩⟩,⟨⟨(R u14 Z249 14),(R (R Z4453 u56 56) u120 120),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1293 93),Z5385,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2253 44),Z5861,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3067,(R Z7710 u92 92),Z3067,Z3067⟩⟩,⟨⟨(R Z402 u88 88),Z4794,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1488 93),Z5494,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2490 49),Z6130,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3320⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4900 u56 56) u120 120),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1735,Z5601,Z1735,Z1735⟩,⟨(R Z2678 u100 100),(R Z6514 u92 92),(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1110 24),Z5310,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2045,(R (R Z5747 u56 56) u120 120),Z2045,Z2045⟩,⟨Z2991,Z6893,Z2991,Z2991⟩⟩,⟨⟨Z296,Z4547,Z296,Z296⟩,⟨Z1363,(R (R Z5413 u56 56) u120 120),Z1363,Z1363⟩,⟨(R u109 Z2320 109),Z5980,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7758 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4822 u56 56) u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1504 29),Z5520,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6194,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3382⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5209,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u44 Z1829 44),Z5638,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2751,Z6560,Z2751,Z2751⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4219,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1164,Z5335,Z1164,Z1164⟩,⟨(R u44 Z2150 44),(R (R (R Z5784 u56 56) u100 100) u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3018,(R (R Z7127 u64 64) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u103 Z333 103),Z4663,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1403,Z5440,Z1403,Z1403⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6024,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3211,(R Z7841 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4845 u56 56) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1555 29),Z5540,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 (R u82 Z2557 82) 113),Z6272,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3458⟩,⟨⟨Z936,(R (R Z5231 u56 56) u120 120),Z936,Z936⟩,⟨(R u109 Z1917 109),Z5661,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2785,Z6656,Z2785,Z2785⟩,Z3762⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4353 u56 56) u120 120),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u24 Z1206 24),Z5362,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2189,Z5842,Z2189,Z2189⟩,⟨Z3044,(R Z7376 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z360,Z4731,Z360,Z360⟩,⟨Z1426,Z5462,Z1426,Z1426⟩,⟨(R u109 Z2409 109),Z6078,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3296⟩,⟨⟨Z558,(R Z4866 u100 100),Z558,Z558⟩,⟨(R u93 Z1593 93),Z5575,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6428,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3547⟩,⟨⟨(R Z986 u81 81),Z5255,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1957,(R (R Z5702 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u113 Z2921 113),(R Z6698 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z996 24),(R (R Z5264 u56 56) u120 120),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1966,(R Z5710 u100 100),Z1966,Z1966⟩,⟨(R u113 Z2939 113),Z6723,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z194,(R Z4383 u100 100),Z194,Z194⟩,⟨(R u24 Z1215 24),Z5370,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u99 Z2230 99),(R (R Z5848 u56 56) u120 120),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3049,(R (R Z7587 u64 64) u92 92),Z3049,Z3049⟩⟩,⟨⟨(R u24 Z372 24),(R Z4774 u100 100),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1439 u12 12),(R Z5470 u100 100),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2421 109),Z6090,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3306⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4875,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5580,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2649 u56 56),Z6438,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3563⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨(R u93 Z1070 93),Z5298,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2013 103),Z5736,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2978,Z6840,Z2978,Z2978⟩⟩,⟨⟨(R u14 Z267 14),Z4491,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1311,Z5401,Z1311,Z1311⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5868,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3083,(R Z7725 u92 92),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z440 65),Z4804,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1493 93),Z5500,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2497 49),Z6148,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3337⟩,⟨⟨(R u80 Z757 80),Z5195,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1757,(R Z5608 u100 100),Z1757,Z1757⟩,⟨(R u49 Z2688 49),(R (R Z6530 u64 64) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4015,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1139 82),Z5316,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u103 Z2065 103),(R Z5754 u100 100),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2996,(R Z6987 u92 92),Z2996,Z2996⟩⟩,⟨⟨Z302,(R Z4579 u100 100),Z302,Z302⟩,⟨Z1375,Z5422,Z1375,Z1375⟩,⟨(R u109 Z2325 109),Z5992,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3182 u64 64),Z7803,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u76 Z500 76),Z4831,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1509 29),Z5526,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2527 49),Z6214,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3422⟩,⟨⟨(R u82 Z923 82),Z5217,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1834,Z5645,Z1834,Z1834⟩,⟨Z2768,Z6608,Z2768,Z2768⟩,Z3710⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4247,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1191,Z5341,Z1191,Z1191⟩,⟨Z2170,Z5799,Z2170,Z2170⟩,⟨Z3030,Z7165,Z3030,Z3030⟩⟩,⟨⟨(R u103 Z342 103),Z4683,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1409 u92 92),Z5448,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2360 109),Z6034,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3237,(R Z7852 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u76 Z543 76),Z4852,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1566 29),(R (R (R Z5547 u56 56) u100 100) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2579 49),Z6284,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3467⟩,⟨⟨Z960,Z5241,Z960,Z960⟩,⟨Z1936,(R Z5671 u100 100),Z1936,Z1936⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6671 u64 64),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3843,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1006 24),(R (R (R Z5273 u56 56) u100 100) u120 120),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1971,(R Z5715 u100 100),Z1971,Z1971⟩,⟨Z2953,Z6742,Z2953,Z2953⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4405 u56 56) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1254,(R Z5375 u100 100),Z1254,Z1254⟩,⟨(R Z2238 u108 108),(R (R Z5853 u56 56) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3054,(R Z7611 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u80 Z384 80),Z4781,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1473 29),Z5476,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2435,(R Z6100 u64 64),Z2435,Z2435⟩,Z3313⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4888,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5584,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2653 u56 56),(R Z6447 u64 64),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5740,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2984,Z6858,Z2984,Z2984⟩⟩,⟨⟨Z283,Z4519,Z283,Z283⟩,⟨(R Z1329 u18 18),Z5405,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u109 Z2313 109),(R Z5951 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7731 u64 64) u92 92),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4810,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1497 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2505 49),Z6156,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3352⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5202,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z1761 u97 97) u100 100),(R Z5614 u100 100),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R u113 Z2714 113),Z6540,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4035 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1149 24),(R (R Z5323 u56 56) u120 120),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2110 109),(R (R (R Z5770 u56 56) u100 100) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3005,Z7010,Z3005,Z3005⟩⟩,⟨⟨Z317,(R (R Z4605 u56 56) u120 120),Z317,Z317⟩,⟨Z1382,Z5429,Z1382,Z1382⟩,⟨(R u45 Z2331 45),Z6008,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3198,Z7810,Z3198,Z3198⟩⟩,⟨⟨Z524,Z4836,Z524,Z524⟩,⟨(R u93 Z1530 93),(R Z5532 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2550 113),Z6242,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3428⟩,⟨⟨(R u82 Z927 82),Z5221,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u44 Z1838 44),Z5651,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2778,Z6616,Z2778,Z2778⟩,Z3733⟩⟩,⟨⟨⟨Z164,Z4269,Z164,Z164⟩,⟨(R Z1196 u88 88),Z5350,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2182,(R (R Z5807 u56 56) u120 120),Z2182,Z2182⟩,⟨Z3034,(R Z7271 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4695 u56 56) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1414,Z5452,Z1414,Z1414⟩,⟨Z2382,Z6052,Z2382,Z2382⟩,Z3259⟩,⟨⟨(R u76 Z547 76),Z4857,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1580 93),Z5557,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2602 113),(R Z6406 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3505⟩,⟨⟨Z969,Z5245,Z969,Z969⟩,⟨Z1943,(R (R Z5689 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u103 Z2830 103),Z6680,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3849,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z1018 82),Z5279,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1975,Z5720,Z1975,Z1975⟩,⟨Z2963,(R Z6807 u92 92),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z233 65),Z4435,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),(R Z5380 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2247 44),(R (R Z5857 u56 56) u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3061,(R (R Z7696 u64 64) u92 92),Z3061,Z3061⟩⟩,⟨⟨Z392,Z4787,Z392,Z392⟩,⟨(R u93 Z1485 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2477 80),Z6120,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3317⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4895,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1723,(R (R Z5594 u56 56) u120 120),Z1723,Z1723⟩,⟨(R (R Z2675 u100 100) u120 120),(R Z6504 u92 92),(R (R Z2675 u100 100) u120 120),(R (R Z2675 u100 100) u120 120)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1098 24),(R (R Z5307 u56 56) u120 120),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2030,Z5744,Z2030,Z2030⟩,⟨Z2988,(R Z6880 u64 64),Z2988,Z2988⟩⟩,⟨⟨Z292,Z4533,Z292,Z292⟩,⟨(R u82 Z1353 82),Z5410,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u109 Z2317 109),Z5962,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7745,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u14 Z476 14),Z4817,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1501 29),Z5515,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2511 113),Z6182,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3359⟩,⟨⟨(R u80 Z823 80),Z5206,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5622,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2734,Z6552,Z2734,Z2734⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4203,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1155 24),Z5331,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2122 109),(R Z5778 u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3012,Z7029,Z3012,Z3012⟩⟩,⟨⟨Z329,Z4651,Z329,Z329⟩,⟨Z1400,Z5437,Z1400,Z1400⟩,⟨(R u45 Z2335 45),Z6016,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3207,(R Z7817 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z531,Z4840,Z531,Z531⟩,⟨(R Z1552 u78 78),Z5537,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2554 113),Z6256,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3454⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R Z5225 u100 100),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R u109 Z1906 109),Z5657,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2782 u120 120),(R Z6626 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4335,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1200,Z5358,Z1200,Z1200⟩,⟨(R Z2186 u108 108),(R (R Z5812 u56 56) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3041,(R Z7361 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4717 u56 56) u120 120),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1420,Z5459,Z1420,Z1420⟩,⟨(R u45 Z2394 45),Z6064,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3291⟩,⟨⟨Z555,(R Z4863 u100 100),Z555,Z555⟩,⟨(R u93 Z1590 93),Z5572,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2612 113),Z6418,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3525⟩,⟨⟨Z980,Z5251,Z980,Z980⟩,⟨Z1951,(R (R Z5698 u56 56) u120 120),Z1951,Z1951⟩,⟨(R Z2835 u120 120),Z6692,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3857,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5294 u56 56) u120 120),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u103 Z2007 103),Z5732,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2970,(R Z6831 u92 92),Z2970,Z2970⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z4455 u56 56) u120 120),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1299 93),(R (R Z5386 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2254 44),(R (R Z5863 u56 56) u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u44 Z3068 44),(R (R Z7711 u64 64) u92 92),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z406,(R (R Z4795 u56 56) u120 120),Z406,Z406⟩,⟨(R u93 Z1489 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2491 49),Z6132,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3321⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4901,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1736,Z5602,Z1736,Z1736⟩,⟨(R (R Z2679 u100 100) u120 120),(R Z6516 u92 92),(R (R Z2679 u100 100) u120 120),(R (R Z2679 u100 100) u120 120)⟩,Z3596⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3999,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u24 Z1111 24),Z5311,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2048,(R (R Z5748 u56 56) u120 120),Z2048,Z2048⟩,⟨Z2992,(R Z6900 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R Z297 u78 78),(R Z4563 u100 100),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1364,(R (R Z5414 u56 56) u120 120),Z1364,Z1364⟩,⟨(R u109 Z2321 109),(R Z5986 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7761,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z488 76),Z4823,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1505 29),Z5521,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2522,Z6196,Z2522,Z2522⟩,Z3384⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5211,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1830,(R (R Z5639 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2752,Z6564,Z2752,Z2752⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4227,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R (R Z5336 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u44 Z2151 44),(R (R (R Z5785 u56 56) u100 100) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3023,Z7129,Z3023,Z3023⟩⟩,⟨⟨Z334,Z4667,Z334,Z334⟩,⟨Z1404,Z5441,Z1404,Z1404⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6026 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3232 u64 64),(R Z7842 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z537 u12 12),Z4846,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1556 29),Z5541,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 (R u82 Z2558 82) 113),Z6274,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,Z3460⟩,⟨⟨Z941,Z5232,Z941,Z941⟩,⟨Z1924,Z5662,Z1924,Z1924⟩,⟨(R Z2786 u120 120),Z6658,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3763⟩⟩,⟨⟨⟨Z179,Z4357,Z179,Z179⟩,⟨(R u24 Z1207 24),(R Z5363 u100 100),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u44 Z2199 44),(R (R Z5843 u56 56) u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3045,(R Z7387 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u24 Z363 24),Z4769,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1428,Z5463,Z1428,Z1428⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6080,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3297⟩,⟨⟨Z564,(R Z4867 u100 100),Z564,Z564⟩,⟨(R u93 Z1594 93),Z5576,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2616 113),Z6430,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3550⟩,⟨⟨(R Z988 u81 81),Z5257,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1962,(R (R Z5703 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u113 Z2927 113),(R Z6706 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z997,Z5266,Z997,Z997⟩,⟨Z1967,(R Z5711 u100 100),Z1967,Z1967⟩,⟨Z2942,(R Z6730 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u1 Z195 1),Z4387,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1218 24),Z5371,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2231,(R (R Z5849 u56 56) u120 120),Z2231,Z2231⟩,⟨Z3050,Z7589,Z3050,Z3050⟩⟩,⟨⟨Z380,Z4775,Z380,Z380⟩,⟨(R u29 Z1468 29),(R Z5471 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6092,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3309⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4885 u56 56) u120 120),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u80 Z1642 80),(R (R Z5581 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2650 u56 56),Z6440,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5737,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2979,Z6842,Z2979,Z2979⟩⟩,⟨⟨Z270,(R (R Z4497 u56 56) u120 120),Z270,Z270⟩,⟨Z1317,Z5402,Z1317,Z1317⟩,⟨(R u45 Z2297 45),(R (R Z5869 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3089,(R (R Z7726 u64 64) u92 92),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z441 65),Z4806,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1494 93),Z5501,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2500 49),Z6150,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3339⟩,⟨⟨Z776,Z5197,Z776,Z776⟩,⟨Z1758,(R Z5610 u100 100),Z1758,Z1758⟩,⟨(R u49 Z2693 49),(R (R Z6531 u64 64) u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3618⟩⟩,⟨⟨⟨Z88,Z4023,Z88,Z88⟩,⟨(R u82 Z1140 82),Z5318,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R (R Z5757 u56 56) u100 100) u120 120),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z2997,(R (R Z6991 u64 64) u92 92),Z2997,Z2997⟩⟩,⟨⟨Z305,(R Z4583 u100 100),Z305,Z305⟩,⟨Z1376,Z5424,Z1376,Z1376⟩,⟨(R u109 Z2326 109),Z5998,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,Z7805,Z3183,Z3183⟩⟩,⟨⟨(R u76 Z501 76),Z4833,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5527,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2528 49),Z6216,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3424⟩,⟨⟨(R u82 Z924 82),(R (R Z5218 u56 56) u120 120),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u44 Z1835 44),(R (R Z5647 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2769,Z6610,Z2769,Z2769⟩,Z3716⟩⟩,⟨⟨⟨Z141,Z4257,Z141,Z141⟩,⟨Z1192,Z5345,Z1192,Z1192⟩,⟨Z2171,Z5802,Z2171,Z2171⟩,⟨Z3031,Z7249,Z3031,Z3031⟩⟩,⟨⟨Z343,Z4687,Z343,Z343⟩,⟨(R Z1410 u92 92),Z5449,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2361 109),Z6036,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3242⟩,⟨⟨(R u76 Z544 76),Z4854,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1567 29),(R Z5549 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2586 49),Z6288,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3498⟩,⟨⟨Z962,Z5242,Z962,Z962⟩,⟨Z1937,Z5675,Z1937,Z1937⟩,⟨(R u103 Z2827 103),(R Z6672 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3845,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1007 24),(R Z5274 u100 100),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1972,(R Z5716 u100 100),Z1972,Z1972⟩,⟨Z2958,(R Z6747 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4407 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R Z5376 u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2243 44),Z5854,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u44 Z3055 44),(R Z7622 u64 64),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z386,Z4782,Z386,Z386⟩,⟨(R u29 Z1476 29),(R (R Z5477 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6106,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3314 u120 120)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4890 u56 56) u120 120),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5586,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2654 u56 56),(R Z6494 u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1088 93),Z5304,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5741,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2985,(R Z6862 u64 64),Z2985,Z2985⟩⟩,⟨⟨Z285,Z4525,Z285,Z285⟩,⟨Z1330,Z5406,Z1330,Z1330⟩,⟨(R u109 Z2314 109),Z5954,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R Z7732 u64 64) u92 92),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z455,Z4811,Z455,Z455⟩,⟨(R u93 Z1498 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2506 113),Z6160,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3353⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5203,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z5615 u100 100),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2719 113),Z6546,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4039,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1151 24),Z5324,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z2115 109),(R Z5772 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3006,Z7011,Z3006,Z3006⟩⟩,⟨⟨Z321,(R (R Z4607 u56 56) u120 120),Z321,Z321⟩,⟨Z1383,Z5430,Z1383,Z1383⟩,⟨(R u45 Z2332 45),Z6010,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3201,(R Z7814 u64 64),Z3201,Z3201⟩⟩,⟨⟨Z525,Z4837,Z525,Z525⟩,⟨(R u93 Z1531 93),Z5533,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2551 113),Z6244,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3430⟩,⟨⟨(R u82 Z928 82),Z5222,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R Z1894 u39 39),(R Z5653 u100 100),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2779,Z6618,Z2779,Z2779⟩,Z3735⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4271,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1197 u88 88),Z5351,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2183 u108 108),Z5808,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3035,Z7285,Z3035,Z3035⟩⟩,⟨⟨Z347,Z4701,Z347,Z347⟩,⟨Z1415,(R Z5454 u100 100),Z1415,Z1415⟩,⟨(R u45 Z2383 45),(R Z6058 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3260⟩,⟨⟨(R u76 Z548 76),Z4858,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1581 93),(R (R Z5568 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2603 113),(R Z6408 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3506⟩,⟨⟨Z970,Z5246,Z970,Z970⟩,⟨Z1946,Z5692,Z1946,Z1946⟩,⟨Z2831,Z6682,Z2831,Z2831⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3850,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z1019 82),Z5280,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1976,(R (R Z5721 u56 56) u120 120),Z1976,Z1976⟩,⟨Z2964,Z6810,Z2964,Z2964⟩⟩,⟨⟨Z244,Z4447,Z244,Z244⟩,⟨(R u93 Z1287 93),(R Z5381 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2248 44),(R (R Z5858 u56 56) u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3062 44),(R Z7706 u92 92),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u80 Z394 80),(R Z4789 u100 100),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1486 93),Z5491,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2481 80),(R Z6126 u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3318⟩,⟨⟨Z724,(R (R Z4898 u56 56) u120 120),Z724,Z724⟩,⟨Z1733,(R Z5598 u100 100),Z1733,Z1733⟩,⟨(R Z2676 u120 120),(R Z6510 u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3589⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3883,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u24 Z1099 24),(R (R Z5308 u56 56) u120 120),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2041,Z5745,Z2041,Z2041⟩,⟨Z2989,(R Z6882 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4537 u56 56) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1356 u92 92),Z5411,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2318 109),Z5966,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7747 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u14 Z477 14),Z4819,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1502 29),Z5516,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2512 113),Z6184,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3373⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5207,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5633,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2742,Z6554,Z2742,Z2742⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4211,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1158 24),Z5333,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2133 u97 97),(R (R (R Z5779 u56 56) u100 100) u120 120),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3016,Z7045,Z3016,Z3016⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4657 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1401,Z5438,Z1401,Z1401⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6018,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3208,Z7835,Z3208,Z3208⟩⟩,⟨⟨(R Z533 u12 12),Z4842,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1553,(R (R Z5538 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u113 (R u82 Z2555 82) 113),Z6262,(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,Z3455⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z5228,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5658,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2783 u120 120),(R Z6627 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3758⟩⟩,⟨⟨⟨Z173,Z4345,Z173,Z173⟩,⟨(R u24 Z1203 24),(R (R Z5359 u56 56) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2187,(R (R Z5813 u56 56) u120 120),Z2187,Z2187⟩,⟨Z3042,Z7371,Z3042,Z3042⟩⟩,⟨⟨Z357,(R (R Z4719 u56 56) u120 120),Z357,Z357⟩,⟨Z1422,(R (R Z5460 u56 56) u120 120),Z1422,Z1422⟩,⟨(R u45 Z2395 45),Z6070,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3293⟩,⟨⟨Z556,(R (R (R Z4864 u56 56) u100 100) u120 120),Z556,Z556⟩,⟨(R u93 Z1591 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6420,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3545⟩,⟨⟨(R Z983 u81 81),Z5253,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1954,Z5699,Z1954,Z1954⟩,⟨Z2893,Z6694,Z2893,Z2893⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,Z5295,Z1042,Z1042⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5733,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2973,(R Z6833 u92 92),Z2973,Z2973⟩⟩,⟨⟨(R u14 Z261 14),Z4463,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1304 u81 81),Z5397,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u44 Z2256 44),(R (R Z5864 u56 56) u120 120),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u44 Z3072 44),(R Z7720 u92 92),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u1 Z408 1),Z4798,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1490 93),Z5497,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2493 49),Z6138,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3323⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4902,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1737,Z5603,Z1737,Z1737⟩,⟨(R (R Z2680 u100 100) u120 120),(R Z6520 u92 92),(R (R Z2680 u100 100) u120 120),(R (R Z2680 u100 100) u120 120)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4003,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1127 82),Z5312,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5749 u56 56) u120 120),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2993,(R Z6931 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R Z298 u78 78),(R Z4567 u100 100),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1368,Z5415,Z1368,Z1368⟩,⟨(R u109 Z2322 109),(R Z5987 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,(R Z7765 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z489 76),Z4824,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5522 u100 100),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2523 49),Z6204,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3385⟩,⟨⟨(R u82 Z920 82),(R Z5212 u100 100),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1831,Z5642,Z1831,Z1831⟩,⟨Z2754,(R Z6566 u64 64),Z2754,Z2754⟩,Z3691⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4237 u56 56) u120 120),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1186,Z5337,Z1186,Z1186⟩,⟨(R u44 Z2152 44),(R Z5788 u100 100),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3026,(R Z7136 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R u103 Z336 103),Z4671,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1406,Z5442,Z1406,Z1406⟩,⟨(R u109 Z2356 109),(R Z6027 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3233 u64 64),Z7844,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z539 76),Z4848,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1557 29),(R Z5542 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2575,Z6276,Z2575,Z2575⟩,Z3462⟩,⟨⟨Z957,Z5233,Z957,Z957⟩,⟨Z1928,(R Z5666 u100 100),Z1928,Z1928⟩,⟨Z2787,Z6660,Z2787,Z2787⟩,Z3764⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4363,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 Z1209 24),Z5367,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2205,Z5844,Z2205,Z2205⟩,⟨Z3046,Z7390,Z3046,Z3046⟩⟩,⟨⟨(R u24 Z365 24),Z4770,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1431,(R Z5464 u100 100),Z1431,Z1431⟩,⟨(R u109 Z2411 109),Z6082,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3300⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4869,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1595 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6432,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3555⟩,⟨⟨Z989,Z5259,Z989,Z989⟩,⟨Z1963,(R (R Z5704 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u113 Z2928 113),(R Z6707 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35245 ok35245)
