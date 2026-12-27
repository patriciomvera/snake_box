import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s32438 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 8707800028486463782924) (lf 57349)) (node (lf 253981) (lf 900827139535339566) (lf 253981) (lf 253981)) (node (lf 12685058205) (lf 7822239229252087496734) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 1130511267736879112) (lf 15101321431) (lf 15101321431))) (node (node (lf 83572078723204) (lf 3211591) (lf 1107975676206039076) (lf 83572078723204)) (node (lf 59926672416805) (lf 7895909108658213191704) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 112163608428616) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 85222083837972) (lf 7449927751) (lf 7449927751))) (node (node (lf 10035389090457404407816) (lf 3441023) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 1080969475564880044) (lf 7896107267041817853976) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16040730827) (lf 9371765740242601426990) (lf 16040730827) (lf 16040730827)) (node (lf 17114718443) (lf 1130517867491098672) (lf 17114718443) (lf 17114718443))) (node (node (lf 118208171532435) (lf 13087522846) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802505322663) (lf 7379517370382741323804) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951382) (lf 8265105215404137693238) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975031351) (lf 1130538762775740532) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1335435) (lf 3522845) (lf 8707655914397899292686) (lf 1335435)) (node (lf 6510092313) (lf 918839882200645667) (lf 6510092313) (lf 6510092313)) (node (lf 17114341567) (lf 7896125284738862252062) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 698139315498287116) (lf 843877) (lf 843877))) (node (node (lf 3020136461) (lf 3342681) (lf 7231952435987167510576) (lf 3020136461)) (node (lf 130304007577741) (lf 100065759117336) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047094345) (lf 139653010145376) (lf 7047094345) (lf 7047094345)) (node (lf 13282160193960349040712) (lf 137998776188950) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 83418980840616371656237074) (lf 819738699561877528) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 31339638464533) (lf 86871887822876) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965261) (lf 8265105211006091182126) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695729) (lf 1130533261190987832) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1677910025) (lf 963877533244899358) (lf 1677910025) (lf 1677910025)) (node (lf 106115288719541) (lf 9371864809538799108124) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549285556453179416) (lf 8265096213702441074752) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 2023609) (lf 6789140484234552836104) (lf 2023609) (lf 2023609)))) (node (node (node (lf 9463472261) (lf 3375405) (lf 9076536757075279380502) (lf 9463472261)) (node (lf 125906229502117) (lf 918844286085726280) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 109962706092076) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 1044920335097200652) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 3342697) (lf 8560226095687728234544) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 6641611576436974796824) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679563) (lf 8855256905078282829868) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 936838892849070116) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670533) (lf 1080947480969371672) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702591025317) (lf 112160655638556) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309199059) (lf 7822320306140008218676) (lf 16309199059) (lf 16309199059)) (node (lf 16175177961) (lf 114354578571291) (lf 16175177961) (lf 16175177961))) (node (node (lf 828746454143238280) (lf 13087801408) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516123) (lf 116558836432926) (lf 516123) (lf 516123)) (node (lf 1827027) (lf 8855401037858544992332) (lf 1827027) (lf 1827027)) (node (lf 1720444884563640414) (lf 9076626821371245559816) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 9076897045045469675542) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 1080980469741125716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713432342661) (lf 116560312827956) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 137998239318030) (lf 15906709733) (lf 15906709733))) (node (node (lf 122889) (lf 3252619) (lf 8560226106682844512324) (lf 122889)) (node (lf 35737416622125) (lf 9371756720948718764056) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114897932) (lf 8265105209906579554348) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080994218402152620) (lf 936839992360697894) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 47832446984199) (lf 878307490923020316) (lf 47832446984199) (lf 47832446984199)) (node (lf 65424633159703) (lf 6641611578635998052380) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 7379562420672666271798) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056519836713138) (lf 1130534362313244752) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 121506572181645) (lf 16107724912) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056363) (lf 7084333437505344225310) (lf 2056363) (lf 2056363)) (node (lf 761933) (lf 1130480481410842632) (lf 761933) (lf 761933)) (node (lf 1843393) (lf 9076861008551869251592) (lf 1843393) (lf 1843393))))) (node (node (node (node (lf 155659) (lf 3244303) (lf 6051198666989325418510) (lf 155659)) (node (lf 4362330137) (lf 864790088998453300) (lf 4362330137) (lf 4362330137)) (node (lf 4362592303) (lf 9371765731446508404766) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 1130517864806744072) (lf 1827031) (lf 1827031))) (node (node (lf 109961364447366) (lf 3342663) (lf 9002947946860493013028) (lf 109961364447366)) (node (lf 90673421184014633310388236) (lf 86871619387416) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 40136939708425) (lf 131954818023496) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1130531059751780372) (lf 6912794663) (lf 6912794663))) (node (node (lf 10134659219) (lf 702645109250031640) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 7896125281440327368728) (lf 3691421747) (lf 3691421747)) (node (lf 16040681615) (lf 7896071250339426730030) (lf 16040681615) (lf 16040681615)) (node (lf 140203773452463) (lf 1130533260654116912) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782210711) (lf 783715955963707422) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 7379562406379015110684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272597) (lf 7527172407557188288576) (lf 6510272597) (lf 6510272597)) (node (lf 16577880247) (lf 7674476113383164837896) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 7674584206371291693076) (lf 7158066364012550996100)) (node (lf 1351843) (lf 954868679756505152) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 8265096195010743402526) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 1130493675819008012) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049483) (lf 3490139) (lf 9076626843361478115376) (lf 95118293049483)) (node (lf 8707655931444491223180) (lf 116558433779736) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035269) (lf 8264925065921484406828) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145191) (lf 1130533258909286422) (lf 16175145191) (lf 16175145191))) (node (node (lf 99516071190675) (lf 900803493190197272) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 7526983236581629083676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027432137) (lf 9371954891426951331886) (lf 14027432137) (lf 14027432137)) (node (lf 13577312605488510795824) (lf 107762541969476) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 204821) (lf 1080950779504255006) (lf 204821) (lf 204821)) (node (lf 12953526455) (lf 8265105201110486532124) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 8855401031261475225664) (lf 761931) (lf 761931)) (node (lf 16443580601) (lf 6789194527430081380360) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 6789194535126662774806) (lf 10000375941)) (node (lf 1026919682161262724) (lf 1080973869248479299) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663171) (lf 131952938975276) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1071941932861472780) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938911371) (lf 3162479) (lf 9003074054247129382960) (lf 96217938911371)) (node (lf 105015240155279) (lf 7527055291976643887128) (lf 105015240155279) (lf 105015240155279)) (node (lf 1679437) (lf 7896071249239915102252) (lf 1679437) (lf 1679437)) (node (lf 62129722662957) (lf 1130533259848810532) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7822122132367603810436) (lf 1144021517937393688) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 131951865233436) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929188018558074372242) (lf 9371846808334429126708) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175177905) (lf 138004279394374) (lf 16175177905) (lf 16175177905))) (node (node (lf 101165338624136) (lf 13423370312) (lf 101165338624136) (lf 101165338624136)) (node (lf 1548467) (lf 139648580960286) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 8265105231896812109908) (lf 1728715) (lf 1728715)) (node (lf 14093884494345342271550) (lf 8707745983091911983112) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 7231916400593078714404) (lf 4765048839)) (node (lf 7181017131) (lf 1080981569252753494) (lf 7181017131) (lf 7181017131)) (node (lf 117111747289221) (lf 109963377180726) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 1130533258372415502) (lf 15906676933) (lf 15906676933))) (node (node (lf 663567) (lf 3187075) (lf 1044949469739221062) (lf 663567)) (node (lf 62126769446959) (lf 8264961083723387158552) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510062301381) (lf 9371954890327439704108) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080994217999302828) (lf 1130533259983028262) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 84023517546404981246148614) (lf 918841536836894748) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 7822203199355556839452) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364884) (lf 8265006136212335362102) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852433461) (lf 1130533264412213352) (lf 7852433461) (lf 7852433461))) (node (node (lf 990895282651873420) (lf 864785690951942188) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575917) (lf 8264925058224903012382) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 1130484879457419272) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 8707502790911056789516) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 6789140487533087719438) (lf 1204357)) (node (lf 6510092319) (lf 1144013269854871604) (lf 6510092319) (lf 6510092319)) (node (lf 4228309023) (lf 7896071241543333707806) (lf 4228309023) (lf 4228309023)) (node (lf 1826975) (lf 1130533257969762312) (lf 1826975) (lf 1826975))) (node (node (lf 11476770955) (lf 3457357) (lf 7231916401692590342182) (lf 11476770955)) (node (lf 97318390292621) (lf 7084261376612771282968) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028807) (lf 131955086458956) (lf 7047028807) (lf 7047028807)) (node (lf 16577847527) (lf 1130537656821645332) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161207443) (lf 878288798956634136) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 8265096191712208519192) (lf 12282388627) (lf 12282388627)) (node (lf 1071978771065159822) (lf 7822320302841473335342) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1974385) (lf 1107982275759226928) (lf 1974385) (lf 1974385))) (node (node (lf 7896026205551489900690) (lf 864777994370547742) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1515577) (lf 8265006121918684200988) (lf 1515577) (lf 1515577)) (node (lf 6510272537) (lf 8855337980866691924032) (lf 6510272537) (lf 6510272537)) (node (lf 16577781943) (lf 5534689829625983565832) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 8707655917696434176020) (lf 2483101701)) (node (lf 1351717) (lf 1008911880586788928) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 8855401012569777553438) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 828747552983023628) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835717) (lf 3195235) (lf 8707746005082144538672) (lf 112711552835717)) (node (lf 1433647) (lf 139648178307096) (lf 1433647) (lf 1433647)) (node (lf 127557309112516) (lf 7527082324569524437036) (lf 127557309112516) (lf 127557309112516)) (node (lf 15638241481) (lf 1130494776941264932) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136283283) (lf 918841536568459288) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740181) (lf 8855148809891132719132) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948553) (lf 9371765743541136310324) (lf 16174948553) (lf 16174948553)) (node (lf 16175194349) (lf 1044942876092203076) (lf 16175194349) (lf 16175194349))) (node (node (lf 3825410057) (lf 1144021518340046878) (lf 3825410057) (lf 3825410057)) (node (lf 12416622745) (lf 9371954881531346681884) (lf 12416622745) (lf 12416622745)) (node (lf 680011) (lf 9372026958916594040896) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 8560081958509419560968) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 8560117995003019984918) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 954875276826345539) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042086981) (lf 109962840309806) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 1130484879860072462) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671480967) (lf 3375473) (lf 1044936275599605816) (lf 10671480967)) (node (lf 131403384938639) (lf 8855220865286147522584) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 7527172396562072010796) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 1130538757407031332) (lf 7315497005) (lf 7315497005))) (node (node (lf 7822230220957885309060) (lf 10940022812) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 6715389547731715719196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704818709) (lf 9371864822732938641460) (lf 5704818709) (lf 5704818709)) (node (lf 132506789224625) (lf 138004682096710) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1286299) (lf 14228414548) (lf 1286299) (lf 1286299)) (node (lf 1564851) (lf 7084324430306089467934) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 8855446079352376918102) (lf 1663131) (lf 1663131)) (node (lf 2089201) (lf 1071931485487415304) (lf 2089201) (lf 2089201)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 8707655926492527198244) (lf 10134610055)) (node (lf 11611234443) (lf 1144046255204073539) (lf 11611234443) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 131953610063926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 1130493676355878932) (lf 15369543845) (lf 15369543845))) (node (node (lf 5435924489) (lf 3416479) (lf 1108013059601662022) (lf 5435924489)) (node (lf 7583703085) (lf 7527136356769936703512) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629957) (lf 8264952088618760306734) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574767) (lf 1130538757541249062) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118207768879251) (lf 1008895937198424092) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091751) (lf 9371729701549977747484) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 8265042165009354391606) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 1130534364192292972) (lf 16443547861) (lf 16443547861))) (node (node (lf 86441664369572064459407374) (lf 954857684640227372) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499765) (lf 7379508364282998194206) (lf 499765) (lf 499765)) (node (lf 14832738461) (lf 1130493675550572552) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 8707610877302113878028) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 8560027918612425900046) (lf 1204359)) (node (lf 794653) (lf 918834384642531382) (lf 794653) (lf 794653)) (node (lf 8523341855) (lf 7527172388865490616350) (lf 8523341855) (lf 8523341855)) (node (lf 794705) (lf 1130537656016338952) (lf 794705) (lf 794705))) (node (node (lf 7453250302387237781643) (lf 3178841) (lf 9076590809066900946982) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 8855148807692109463576) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874309) (lf 131955623329876) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 792718756635082774) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 783715955561054232) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579237) (lf 9371909843336049639448) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843418185) (lf 7896161322331974303790) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 138001057890360) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1253401) (lf 918841536971112478) (lf 1253401) (lf 1253401)) (node (lf 35737953542169) (lf 7822338307344378200092) (lf 35737953542169) (lf 35737953542169)) (node (lf 5704851481) (lf 8265060184905422045248) (lf 5704851481) (lf 5704851481)) (node (lf 2023669) (lf 8559955857719852957704) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 6493992586751244533782) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 1080971125838446656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559217) (lf 9372026940224896368670) (lf 12953559217) (lf 12953559217)) (node (lf 1892547) (lf 85221546967052) (lf 1892547) (lf 1892547))) (node (node (lf 918828891447050372) (lf 3178857) (lf 1044931877553094704) (lf 918828891447050372)) (node (lf 25841409253391) (lf 7895981166252251250712) (lf 25841409253391) (lf 25841409253391)) (node (lf 127557309112456) (lf 8855247897879028072492) (lf 127557309112456) (lf 127557309112456)) (node (lf 7449976939) (lf 882795697320525860) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190661) (lf 963853888912908312) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573461) (lf 98966515908636) (lf 134702322573461) (lf 134702322573461)) (node (lf 1080987069898653896) (lf 7896071253637961613364) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192074417) (lf 1071964473856475204) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84122774184073) (lf 13087653934) (lf 84122774184073) (lf 84122774184073)) (node (lf 499755) (lf 100066161770526) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 8265096220299510841420) (lf 1810643) (lf 1810643)) (node (lf 208914994659388) (lf 828737102924939272) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 1543577607) (lf 3178809) (lf 1044917583901933590) (lf 1543577607)) (node (lf 127005875364007) (lf 1144026463994478659) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 100067638165556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 792718756098211854) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739465) (lf 3195253) (lf 936856480001867844) (lf 1006739465)) (node (lf 8781505959783715651726) (lf 7527082313574408159256) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344237589254090412032012) (lf 8265060173910305767468) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 882796796832153638) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47832447000599) (lf 819740898585133084) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772698647) (lf 7822194192156302082076) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 8265105214304626065460) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 138005219033158) (lf 16577896691) (lf 16577896691))) (node (node (lf 1286173) (lf 15033720928) (lf 1286173) (lf 1286173)) (node (lf 1466539) (lf 8855211861385427648542) (lf 1466539) (lf 1466539)) (node (lf 794717) (lf 138000520839195) (lf 794717) (lf 794717)) (node (lf 17114734785) (lf 8707800026287440527368) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 4899151881) (lf 3260741) (lf 7674674287159932289060) (lf 4899151881)) (node (lf 1417261) (lf 6641530511643681980440) (lf 1417261) (lf 1417261)) (node (lf 12027664485213765386246) (lf 117660629778496) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986815079) (lf 1130500273425743892) (lf 7986815079) (lf 7986815079))) (node (node (lf 401417) (lf 3539325) (lf 9076861048134287851600) (lf 401417)) (node (lf 132504104607919) (lf 8855301930079440338968) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707800064226900869260) (lf 7822239238048180518958) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192090799) (lf 1130511270421233712) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615582834823) (lf 1080971123422527516) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669479) (lf 7822230220953321111580) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 8855355989767643299894) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 1108015261108060268) (lf 2023543) (lf 2023543))) (node (node (lf 999903581552459926) (lf 1144008871808360492) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559221) (lf 8855247890182446678046) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 1130500272620437512) (lf 6510338079) (lf 6510338079)) (node (lf 3482023) (lf 7674674273965792755724) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 8781587004781436207116) (lf 155653)) (node (lf 4362330141) (lf 918829986596020270) (lf 4362330141) (lf 4362330141)) (node (lf 12684992669) (lf 7896026205547059920926) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 85221278531592) (lf 1843423) (lf 1843423))) (node (node (lf 900803497552822404) (lf 3227975) (lf 8560226089090658467876) (lf 900803497552822404)) (node (lf 59926672416781) (lf 8264843990133075312664) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453701) (lf 116561655005256) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 137998641971220) (lf 7449927719) (lf 7449927719))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 131954281685166) (lf 8265042148516679974936) (lf 131954281685166) (lf 131954281685166)) (node (lf 14027415695) (lf 7379562416274619760686) (lf 14027415695) (lf 14027415695)) (node (lf 140203773485231) (lf 1044931880975925296) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782145171) (lf 774708756708950046) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 7527091322972686172188) (lf 135801968320663) (lf 135801968320663)) (node (lf 135254360342678) (lf 8855401025763917086774) (lf 135254360342678) (lf 135254360342678)) (node (lf 13798732086116386390102) (lf 6051162634893771505672) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1597579) (lf 3359007) (lf 9002803819577788989454) (lf 1597579)) (node (lf 794689) (lf 918839888039215168) (lf 794689) (lf 794689)) (node (lf 12819292335) (lf 8265060166213724373022) (lf 12819292335) (lf 12819292335)) (node (lf 942181) (lf 1130484879725854732) (lf 942181) (lf 942181))) (node (node (lf 5167620109) (lf 3359067) (lf 828759093157494832) (lf 5167620109)) (node (lf 130303739076749) (lf 105563317338136) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416009) (lf 139654083887216) (lf 5436416009) (lf 5436416009)) (node (lf 1621353597059760200) (lf 1130517865746268182) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 83418980840614172431630340) (lf 864780748853870616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 6346391615862070296604) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223433) (lf 8855401021365870575662) (lf 6510223433) (lf 6510223433)) (node (lf 62129722499121) (lf 1130534360702631992) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3825410071) (lf 1008893184392323102) (lf 3825410071) (lf 3825410071)) (node (lf 101717107974297) (lf 7896161312436369653788) (lf 101717107974297) (lf 101717107974297)) (node (lf 1549291054145536024) (lf 8855392024062220468288) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 16577798329) (lf 738665110377365512) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 6494001593950499291158) (lf 10000343173)) (node (lf 810742502000967812) (lf 918844288233209928) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 614467) (lf 112161729380396) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1130531059214909452) (lf 1990851) (lf 1990851))) (node (node (lf 2080497671) (lf 3178861) (lf 8707800048277673082928) (lf 2080497671)) (node (lf 97318524510351) (lf 6715398552731947221016) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 7379562415175108132908) (lf 13758980235) (lf 13758980235)) (node (lf 7584194667) (lf 1130517866685792292) (lf 7584194667) (lf 7584194667))) (node (node (lf 117110136348821) (lf 1080971123154092056) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025301) (lf 116558702215196) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916691) (lf 7896107282434980642868) (lf 14295916691) (lf 14295916691)) (node (lf 132507057856721) (lf 114359611818054) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84122707067016) (lf 13422362659) (lf 84122707067016) (lf 84122707067016)) (node (lf 417835) (lf 117658348077086) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 9371909871923351961676) (lf 1827019) (lf 1827019)) (node (lf 1720444884563640382) (lf 882780298453483528) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 4764852231) (lf 3473723) (lf 6494001601647080685604) (lf 4764852231)) (node (lf 1400875) (lf 1080980466318344259) (lf 1400875) (lf 1400875)) (node (lf 125908377215173) (lf 123157382692916) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 936833944174329870) (lf 15638241477) (lf 15638241477))) (node (node (lf 3288457225) (lf 3277175) (lf 8707800059272789360708) (lf 3288457225)) (node (lf 3288719405) (lf 7084369463003828371480) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082885) (lf 8855401020266358947884) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855504637150434525356) (lf 1130517866820010022) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84022336846697872777953286) (lf 900805692213452828) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855654) (lf 6715398554930970476572) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 7527136373262611120182) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 1130537660848177232) (lf 2007157) (lf 2007157))) (node (node (lf 846763051944411276) (lf 17046986878) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9224227824150015983770) (lf 7527055295275178770462) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 698136016694919176) (lf 6241755165) (lf 6241755165)) (node (lf 139654084690112) (lf 6051171644292049518604) (lf 139654084690112) (lf 139654084690112))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 6051207674188580175886) (lf 77978150488493595035746308)) (node (lf 6509813785) (lf 918833285130903604) (lf 6509813785) (lf 6509813785)) (node (lf 4362592287) (lf 7379562407478526738462) (lf 4362592287) (lf 4362592287)) (node (lf 17114587351) (lf 1044920334828765192) (lf 17114587351) (lf 17114587351))) (node (node (lf 109961364447364) (lf 3293515) (lf 9076734923155465437220) (lf 109961364447364)) (node (lf 90673421238059478307651596) (lf 6346391613663047041048) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416071) (lf 139651399532616) (lf 5436416071) (lf 5436416071)) (node (lf 16040927463) (lf 1062934734143586324) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013707411) (lf 878287699444989976) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 8265060162915189489688) (lf 12282405043) (lf 12282405043)) (node (lf 130856783577290) (lf 8265006131814288850990) (lf 130856783577290) (lf 130856783577290)) (node (lf 16040911023) (lf 1071953478740197424) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145159) (lf 878297595452440606) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076626847213796245654) (lf 7527136358968959959068) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839167561) (lf 7822320312737077985344) (lf 5839167561) (lf 5839167561)) (node (lf 17114783959) (lf 8707493781512778776584) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1089541) (lf 3178789) (lf 7231916391796985692180) (lf 1089541)) (node (lf 1368227) (lf 954870336271843392) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 8855392005370522796062) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 747682759690207244) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093899) (lf 3318163) (lf 882802288686039088) (lf 112710479093899)) (node (lf 8707709976289488486540) (lf 117657945423896) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455598217) (lf 8855220876281263800364) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 1130537656955863062) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117108257235091) (lf 900827138058944536) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 7822131141761518780444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206733) (lf 7084369478396991160372) (lf 15101206733) (lf 15101206733)) (node (lf 13577312605488242360368) (lf 138001863196740) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 31337759285257) (lf 1080971123556745246) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639129) (lf 8855401011470265925660) (lf 12416639129) (lf 12416639129)) (node (lf 761883) (lf 9371909865326282195008) (lf 761883) (lf 761883)) (node (lf 1908921) (lf 7231916385199915925512) (lf 1908921) (lf 1908921)))) (node (node (node (lf 11074117765) (lf 3408175) (lf 8707655918795945803798) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 1080973874818842696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 139649520484396) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 1130534357749841932) (lf 1876069) (lf 1876069))) (node (node (lf 10671480971) (lf 3285391) (lf 9076861030542101807152) (lf 10671480971)) (node (lf 131403519221903) (lf 7822203197156533583896) (lf 131403519221903) (lf 131403519221903)) (node (lf 42336231399437) (lf 8265006130714777223212) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 1071946881670430756) (lf 7584194637) (lf 7584194637))) (node (node (lf 7822230220957885309074) (lf 734173611149213724) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 6936804533563976614036) (lf 139648446742556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 7822338320538517733428) (lf 1744981) (lf 1744981)) (node (lf 132507057660081) (lf 129752774836294) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 237595) (lf 13690830883) (lf 237595) (lf 237595)) (node (lf 1548459) (lf 6420241643651337650206) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 8855446078252865290324) (lf 2056403) (lf 2056403)) (node (lf 17114783983) (lf 936823494653034504) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 792723699068698660) (lf 9597689991)) (node (lf 3154468875) (lf 1080981565829988419) (lf 3154468875) (lf 3154468875)) (node (lf 125907840311429) (lf 112162400469046) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676901) (lf 1071941932995690510) (lf 15906676901) (lf 15906676901))) (node (node (lf 5436219407) (lf 3219847) (lf 1062963868517138502) (lf 5436219407)) (node (lf 7583703087) (lf 8855256894083166552088) (lf 7583703087) (lf 7583703087)) (node (lf 130306155323589) (lf 6715425586424339398702) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 1071947981182058534) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279848181766) (lf 954848888547205148) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107957927) (lf 7895990175650529263644) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098995421161226388) (lf 8855301946572114755638) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724904574675183108148) (lf 1130534363923857512) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 8117414155484147122316) (lf 900827139401121836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 532541) (lf 8855220868584682405918) (lf 532541) (lf 532541)) (node (lf 15101304989) (lf 698140414741495816) (lf 15101304989) (lf 15101304989)) (node (lf 3219847) (lf 6493992581253686394892) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 7231862345302922264590) (lf 1335429)) (node (lf 237593) (lf 864791188510081078) (lf 237593) (lf 237593)) (node (lf 8523341879) (lf 8265006123018195828766) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 1071941932593037320) (lf 17114587295) (lf 17114587295))) (node (node (lf 13624254603) (lf 3490125) (lf 792724798580326438) (lf 13624254603)) (node (lf 95119232770189) (lf 7526983234382605828120) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899528713) (lf 139651667968076) (lf 4899528713) (lf 4899528713)) (node (lf 16040911015) (lf 1130538756333289492) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 10939990040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 8855392002071987912728) (lf 16308953267) (lf 16308953267)) (node (lf 130856783577230) (lf 7896107279136445759534) (lf 130856783577230) (lf 130856783577230)) (node (lf 62129856946281) (lf 1130538758212337712) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7896026202252887867526) (lf 878307491057238046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558581) (lf 8855301932278463594524) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839069209) (lf 9371846814931498893376) (lf 5839069209) (lf 5839069209)) (node (lf 16577650871) (lf 6493920521460625080328) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 8707691946493453205524) (lf 4630585349)) (node (lf 29140078338053) (lf 1008913531800387648) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362543153) (lf 9371909846634584522782) (lf 4362543153) (lf 4362543153)) (node (lf 1876131) (lf 1130504670935449612) (lf 1876131) (lf 1876131))) (node (node (lf 112711552966797) (lf 3260771) (lf 9002893910262034235440) (lf 112711552966797)) (node (lf 26941189316623) (lf 6420241640352802766872) (lf 26941189316623) (lf 26941189316623)) (node (lf 114362699776136) (lf 7822230229749414133804) (lf 114362699776136) (lf 114362699776136)) (node (lf 16175145161) (lf 792723704772952100) (lf 16175145161) (lf 16175145161))) (node (node (lf 86321931657349) (lf 954852741401444376) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025331) (lf 9371657643955939688476) (lf 134702591025331) (lf 134702591025331)) (node (lf 16175079633) (lf 7379562419573154644020) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107217) (lf 1130531062973005892) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 204809) (lf 11544059948) (lf 204809) (lf 204809)) (node (lf 12953526425) (lf 94568603549726) (lf 12953526425) (lf 12953526425)) (node (lf 614427) (lf 7896161336625625464904) (lf 614427) (lf 614427)) (node (lf 2056427) (lf 8707655911099364409352) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 9076626829067826954262) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 963882476215304259) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115943860034904130) (lf 117659421818926) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258149) (lf 738675560569667598) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745222791) (lf 3408241) (lf 1107986671322316856) (lf 11745222791)) (node (lf 7010555477762724118670) (lf 9371729699350954491928) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162573) (lf 7896107278036934131756) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016382146554406048989228) (lf 792724804284579878) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1237015) (lf 13087506460) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 7084324429206577840156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852433429) (lf 7896161325630509187124) (lf 7852433429) (lf 7852433429)) (node (lf 16174948529) (lf 134150821412934) (lf 16174948529) (lf 16174948529))) (node (node (lf 1302683) (lf 14228676692) (lf 1302683) (lf 1302683)) (node (lf 1564843) (lf 7527046288075924013086) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 9371954913417183887446) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089185) (lf 1098953083654291464) (lf 2089185) (lf 2089185)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 8781442902787499622436) (lf 11208351879)) (node (lf 15772000427) (lf 5829873772398985314328) (lf 15772000427) (lf 15772000427)) (node (lf 8412670170696942895236) (lf 109964048269376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 1130494775867523092) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 401421) (lf 3441021) (lf 1108015258624950342) (lf 401421)) (node (lf 7583834161) (lf 7822284261949826400280) (lf 7583834161) (lf 7583834161)) (node (lf 130305886822541) (lf 8855247898978539700270) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324271) (lf 828759098861748272) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 87421443301511) (lf 1008913529384468508) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015777091735) (lf 6715425576528734748700) (lf 105015777091735) (lf 105015777091735)) (node (lf 7986667591) (lf 8855337975369133785142) (lf 7986667591) (lf 7986667591)) (node (lf 16443547829) (lf 1099008061853302892) (lf 16443547829) (lf 16443547829))) (node (node (lf 105014031999119) (lf 963864884029186092) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094009373) (lf 7527082316872943042590) (lf 4094009373) (lf 4094009373)) (node (lf 1008927826794610844) (lf 747682759421771784) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3326211) (lf 792710504929165324) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335431) (lf 3326231) (lf 9002749776382260445198) (lf 1335431)) (node (lf 6510092317) (lf 1080963977066709046) (lf 6510092317) (lf 6510092317)) (node (lf 12953575607) (lf 7896107270340352737310) (lf 12953575607) (lf 12953575607)) (node (lf 15101321425) (lf 1107970729612066824) (lf 15101321425) (lf 15101321425))) (node (node (lf 1155085) (lf 3211609) (lf 828753595599355942) (lf 1155085)) (node (lf 130304007577765) (lf 9371657641756916432920) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028805) (lf 123159664394326) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243913) (lf 1130500273559961622) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 46732801155093) (lf 878297595049787416) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864371) (lf 8855446045267516456984) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448841) (lf 8265096203806836424750) (lf 5436448841) (lf 5436448841)) (node (lf 62129856913457) (lf 1130517868027969592) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 31337759301653) (lf 954849988058832926) (lf 31337759301653) (lf 31337759301653)) (node (lf 1405154423445291032) (lf 7896125283639350624284) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510157849) (lf 8855355995265201438784) (lf 6510157849) (lf 6510157849)) (node (lf 16577896681) (lf 8707529810309797806088) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2483200005) (lf 3260711) (lf 6789140491931134230550) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 1144019869408149568) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953526449) (lf 95669054717996) (lf 12953526449) (lf 12953526449)) (node (lf 1892515) (lf 137998105100300) (lf 1892515) (lf 1892515))) (node (node (lf 918828892453707914) (lf 3211625) (lf 1062946276331012144) (lf 918828892453707914)) (node (lf 61026049777679) (lf 8264916047727113371672) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249731208) (lf 9371756731943835041836) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040960235) (lf 1130511269615927332) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235077) (lf 1008895936929988632) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916265447573) (lf 100066027552796) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 8265006135112823734324) (lf 1728595) (lf 1728595)) (node (lf 16175194321) (lf 1130534361507938372) (lf 16175194321) (lf 16175194321))) (node (node (lf 101715094462613) (lf 12080930868) (lf 101715094462613) (lf 101715094462613)) (node (lf 499739) (lf 105563719991326) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 8855392030659290234956) (lf 1810635) (lf 1810635)) (node (lf 208914457788476) (lf 7674674271766769500168) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 2617319431) (lf 3211577) (lf 1098960780235685910) (lf 2617319431)) (node (lf 819750800901554310) (lf 1144026468625399884) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115943859833552900) (lf 105565196386356) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 882790748645785614) (lf 7852564549) (lf 7852564549))) (node (node (lf 122893) (lf 3277173) (lf 1044942872669372484) (lf 122893)) (node (lf 8781505959783715618958) (lf 7822230218754297856024) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827885064449117683724) (lf 8265096202707324796972) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057823917) (lf 1130511269750145062) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47830836371475) (lf 878301993364799516) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424767508519) (lf 8264916049926136627228) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 8855401024664405458996) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662547) (lf 1130531063778312272) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946329101) (lf 15033172035) (lf 1946329101) (lf 1946329101)) (node (lf 1466523) (lf 9371720695450234617886) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 138004682096667) (lf 6241820749) (lf 6241820749)) (node (lf 17114603713) (lf 8707908112678497615880) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 9740205143286557491204) (lf 3293509) (lf 7674728330355460833316) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 7084252369413516525592) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027736542807803314182) (lf 123158187999296) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 1130504671472320532) (lf 7047274567) (lf 7047274567))) (node (node (lf 663561) (lf 3359103) (lf 9076861061328427384936) (lf 663561)) (node (lf 132504104607917) (lf 9371810764144247308312) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898132620) (lf 7896026214343152943150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194343) (lf 96767425691696) (lf 16175194343) (lf 16175194343))) (node (node (lf 118207768879239) (lf 1144000075715338268) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669463) (lf 8855247889082935050268) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 8265096208204882935862) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975260759) (lf 1130538762238869612) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 999903581552459918) (lf 1144021519279570988) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559213) (lf 9371756724247253647390) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 828747552714588168) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 7674728317161321299980) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155655) (lf 3293449) (lf 8781713105571002810380) (lf 155655)) (node (lf 6509813789) (lf 1008901984982138926) (lf 6509813789) (lf 6509813789)) (node (lf 1564735) (lf 8264961087021922041886) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 137997836664840) (lf 17114603743) (lf 17114603743))) (node (node (lf 109960357789828) (lf 3260743) (lf 8707800041680603316260) (lf 109960357789828)) (node (lf 59926403915789) (lf 8855139800492854706200) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899528773) (lf 117661166649416) (lf 4899528773) (lf 4899528773)) (node (lf 7986798663) (lf 936833944576983060) (lf 7986798663) (lf 7986798663))) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (node (lf 131954281685164) (lf 9371846792941266337816) (lf 131954281685164) (lf 131954281685164)) (node (lf 14966988943) (lf 7527136368864564609070) (lf 14966988943) (lf 14966988943)) (node (lf 16040943791) (lf 1130531061630828592) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985488007) (lf 774706001822973982) (lf 100615985488007) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 8855256896282189807644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135254830145686) (lf 8855446061760190873654) (lf 135254830145686) (lf 135254830145686)) (node (lf 13798700558169410289718) (lf 6493884492663606050824) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1335443) (lf 3408159) (lf 9076861011850404134926) (lf 1335443)) (node (lf 303139) (lf 918839882200670272) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 8855355976573503766558) (lf 12819292319) (lf 12819292319)) (node (lf 827427) (lf 698140415009931276) (lf 827427) (lf 827427))) (node (node (lf 5167751181) (lf 3391835) (lf 7674674293757002055728) (lf 5167751181)) (node (lf 6936768500368374268044) (lf 109961363914776) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874249) (lf 7084333445201925619756) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621357445551800392) (lf 1130531059885998102) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 83418980840616371656237060) (lf 864774695835664408) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64325255864341) (lf 6420178592157042720796) (lf 64325255864341) (lf 64325255864341)) (node (lf 7583965257) (lf 9371909855430677545006) (lf 7583965257) (lf 7583965257)) (node (lf 62129454063665) (lf 1130537659237564472) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1677893641) (lf 1008895937332641822) (lf 1677893641) (lf 1677893641)) (node (lf 12416639157) (lf 8265096193911231774748) (lf 12416639157) (lf 12416639157)) (node (lf 1549291054011318296) (lf 9371900858127027437632) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 2007273) (lf 7674584199774221926408) (lf 2007273) (lf 2007273)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 6789149499130388987926) (lf 11074084997)) (node (lf 1026919682631049378) (lf 954873077803057219) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 680003) (lf 117659287601196) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1062934733606715404) (lf 1990819) (lf 1990819))) (node (node (lf 3154370575) (lf 3244397) (lf 9076734929752535203888) (lf 3154370575)) (node (lf 97318524477583) (lf 7084333434206809341976) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925323) (lf 7527136367765052981292) (lf 1925323) (lf 1925323)) (node (lf 7315742797) (lf 1130531060825522212) (lf 7315742797) (lf 7315742797))) (node (node (lf 117110136283269) (lf 1144003925751349272) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996881045) (lf 117658213859356) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309215443) (lf 8265042163909842763828) (lf 16309215443) (lf 16309215443)) (node (lf 132507057856689) (lf 138002668585030) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 101165338640532) (lf 13423108168) (lf 101165338640532) (lf 101165338640532)) (node (lf 11584834534455200006170) (lf 123155906297886) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056415) (lf 8855446073854818779212) (lf 2056415) (lf 2056415)) (node (lf 1720444884563509310) (lf 7674728314962298044424) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 2617434119) (lf 3522875) (lf 7674593222366639472676) (lf 2617434119)) (node (lf 3154485291) (lf 1144030862041055299) (lf 3154485291) (lf 3154485291)) (node (lf 117111478853765) (lf 131953475846196) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 1130531059349127182) (lf 15638241445) (lf 15638241445))) (node (node (lf 5435940873) (lf 3309943) (lf 8707908145663846449220) (lf 5435940873)) (node (lf 62125695688749) (lf 7379517368183718068248) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724082829) (lf 9371909854331165917228) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994218401956012) (lf 1130531060959739942) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 84023517438318590189256710) (lf 900827138327379996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855638) (lf 7084333436405832597532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364932) (lf 7822284278442500816950) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852679221) (lf 1130538760359821392) (lf 7852679221) (lf 7852679221))) (node (node (lf 990878240020267148) (lf 783720904101576748) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548349) (lf 7822203200455068467230) (lf 1548349) (lf 1548349)) (node (lf 761885) (lf 1130481580922486792) (lf 761885) (lf 761885)) (node (lf 3162371) (lf 6493893502061884063756) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3522833) (lf 6125057700878335901710) (lf 1106053)) (node (lf 532511) (lf 963869282075697204) (lf 532511) (lf 532511)) (node (lf 8523358271) (lf 7527136360068471586846) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 1130531058946473992) (lf 14967038111) (lf 14967038111))) (node (node (lf 1006739467) (lf 3375437) (lf 9076861023945032040484) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 6420178589958019465240) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874311) (lf 116561923440716) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 1130533258775068692) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161191059) (lf 734173610880778264) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 8855355973274968883224) (lf 12148170899) (lf 12148170899)) (node (lf 122059750981774) (lf 8855301942174068244526) (lf 122059750981774) (lf 122059750981774)) (node (lf 17114718383) (lf 1130534360165761072) (lf 17114718383) (lf 17114718383))) (node (node (lf 6715326495144419672198) (lf 810734798842003486) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 7822284264148849655836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839167513) (lf 7896107289032050409536) (lf 5839167513) (lf 5839167513)) (node (lf 17114783927) (lf 6493893499862860808200) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 872488965) (lf 3195173) (lf 792714902975676436) (lf 872488965)) (node (lf 1400995) (lf 963875879145463872) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 9371900839435329765406) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 792718755963994124) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049477) (lf 3514795) (lf 7674728336952530599984) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 123155503644696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 7084360466799689891884) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 1130538756467507222) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516339626131) (lf 918823944382414872) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025196665124454420) (lf 7895918118056491204636) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16174948557) (lf 7896026217641687826484) (lf 16174948557) (lf 16174948557)) (node (lf 13577312604388730732592) (lf 936856485035114564) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1677893641) (lf 1144003926154002462) (lf 1677893641) (lf 1677893641)) (node (lf 106115288703129) (lf 9371909845535072895004) (lf 106115288703129) (lf 106115288703129)) (node (lf 778315) (lf 8855446067257749012544) (lf 778315) (lf 778315)) (node (lf 135256306679992) (lf 792708305905909768) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13221601413) (lf 3457327) (lf 9076590800270807924758) (lf 13221601413)) (node (lf 1368103) (lf 1144024264971190339) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 100067235512366) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1098963530625744908) (lf 7315726437) (lf 7315726437))) (node (node (lf 11745222795) (lf 3309935) (lf 882806686732550200) (lf 11745222795)) (node (lf 96218744414351) (lf 7895990173451506008088) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710733) (lf 8855301941074556616748) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194605) (lf 1130534359360454692) (lf 7584194605) (lf 7584194605))) (node (node (lf 7822230218758660702340) (lf 711654507528044572) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 6420241642551826022428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241820693) (lf 8265060178308352278580) (lf 6241820693) (lf 6241820693)) (node (lf 16175145169) (lf 138004547862598) (lf 16175145169) (lf 16175145169))) (node (node (lf 253979) (lf 13691543628) (lf 253979) (lf 253979)) (node (lf 1548443) (lf 6641602572536254922782) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 9371954912317672259668) (lf 1728667) (lf 1728667)) (node (lf 17114718399) (lf 1044909887320539144) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 7674638258362913259556) (lf 10134560903)) (node (lf 7181033515) (lf 1144031961552699459) (lf 7181033515) (lf 7181033515)) (node (lf 8412670172896167502018) (lf 117659958689846) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 1130534357884059662) (lf 16443547845) (lf 16443547845))) (node (node (lf 106505) (lf 3375485) (lf 1062977062656868422) (lf 106505)) (node (lf 4362477613) (lf 9371765728147973521432) (lf 4362477613) (lf 4362477613)) (node (lf 114912724033677) (lf 7084360467899201519662) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574827) (lf 1130534359494672422) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 87421443301523) (lf 963856087936163868) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107957911) (lf 8264925057125391384604) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 9371810780636921724982) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662549) (lf 1130537662458789992) (lf 16443662549) (lf 16443662549))) (node (node (lf 1302559) (lf 918828892922937388) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 9371729702649489375262) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 1130485978969063432) (lf 14832804045) (lf 14832804045)) (node (lf 3285391) (lf 7674584201973245181964) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 738668408912248846) (lf 1597573)) (node (lf 6509797401) (lf 878307492667850806) (lf 6509797401) (lf 6509797401)) (node (lf 4228243487) (lf 8855301933377975222302) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 1130534357481406472) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 3539277) (lf 8707655927592038826022) (lf 11476787339)) (node (lf 130303739125925) (lf 7895918115857467949080) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 117661971955796) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 1130493676490096662) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 13087473688) (lf 1220629) (lf 1220629)) (node (lf 8929043885775664726162) (lf 9371900836136794882072) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130856783528078) (lf 7896125293534955274286) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856946257) (lf 1130511270958104632) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7896026205551489900678) (lf 900806791725080606) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772813337) (lf 9371810766343270563868) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510256201) (lf 7822338327135587500096) (lf 6510256201) (lf 6510256201)) (node (lf 140204310192311) (lf 6789068426640514777096) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 1044916484390305812) (lf 1409392645)) (node (lf 55528894341157) (lf 1080969474624847936) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806208975238779568176) (lf 8855446048566051340318) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 882790748511567884) (lf 1925351) (lf 1925351))) (node (node (lf 774704907278172292) (lf 3309923) (lf 9076680886557006659632) (lf 774704907278172292)) (node (lf 61026184060967) (lf 7084324427007554584600) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044949476249731208) (lf 7896017206044386557996) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1080992019110461640) (lf 1130500274499485732) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 99516339658901) (lf 954846689523949592) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517816152213) (lf 94568469331996) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 7527136372163099492404) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194345) (lf 1062957274601717828) (lf 16175194345) (lf 16175194345))) (node (node (lf 466969) (lf 13087637548) (lf 466969) (lf 466969)) (node (lf 864792845495992472) (lf 95668115193886) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12765570287955020955674) (lf 8855392028460266979400) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 208914994790492) (lf 9002803816279254106120) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 1105927) (lf 3408183) (lf 882787995034877974) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1080976068271767619) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 123156980039726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852630117) (lf 1130493675953225742) (lf 7852630117) (lf 7852630117))) (node (node (lf 11745353871) (lf 3457393) (lf 8707800052675719594040) (lf 11745353871)) (node (lf 8781505959783715651750) (lf 7084360455804573614104) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 7822338316140471222316) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 1130500274633703462) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 47830433718291) (lf 878296495806578716) (lf 47830433718291) (lf 47830433718291)) (node (lf 9002857885867424645268) (lf 7379472334386467536924) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 8265096207105371308084) (lf 64327135043605) (lf 64327135043605)) (node (lf 8892402629997261095088) (lf 138005084799046) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1269907) (lf 14362894422) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 7895981169550786134046) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 9372026976508780085344) (lf 1810525) (lf 1810525)) (node (lf 2089153) (lf 1107960283043250184) (lf 2089153) (lf 2089153)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 9002803831672416895012) (lf 11208417415)) (node (lf 11745452171) (lf 85772107743256) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172895966150788) (lf 112163071557696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 792714901499109396) (lf 1892455) (lf 1892455))) (node (node (lf 663565) (lf 3473789) (lf 1108019656671526982) (lf 663565)) (node (lf 106114751783085) (lf 7896071238244798824472) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132676) (lf 9371756733043346669614) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503521126143666995246) (lf 1130504673351368752) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 100615985504407) (lf 1080953531236483100) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505339063) (lf 7084360458003596869660) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839052823) (lf 9371846809433940754486) (lf 5839052823) (lf 5839052823)) (node (lf 16443416757) (lf 1130537662727225452) (lf 16443416757) (lf 16443416757))) (node (node (lf 855771350710796430) (lf 1080958476085649452) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499757) (lf 7822230222052832739358) (lf 499757) (lf 499757)) (node (lf 6510338135) (lf 1130494775062216712) (lf 6510338135) (lf 6510338135)) (node (lf 3350935) (lf 7674638245168773726220) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3391773) (lf 9076536752677232869390) (lf 1597575)) (node (lf 532505) (lf 900825483422752832) (lf 532505) (lf 532505)) (node (lf 12953575599) (lf 8265042151815214858270) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 1130538755527983112) (lf 15101305041) (lf 15101305041))) (node (node (lf 3020005387) (lf 3277145) (lf 936839987327451174) (lf 3020005387)) (node (lf 103915728511117) (lf 95667712540696) (lf 103915728511117) (lf 103915728511117)) (node (lf 4899512329) (lf 131955757547606) (lf 4899512329) (lf 4899512329)) (node (lf 13282160193960349040712) (lf 1130504671606538262) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 46732801187861) (lf 810737553325326360) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 9371954879332323426328) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 8855392014166615818286) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 1130531062167699512) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1677910037) (lf 963859941058854942) (lf 1677910037) (lf 1677910037)) (node (lf 1405158271937331224) (lf 8265060165114212745244) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12691792315561036808216) (lf 9371864829330008408128) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 16577896633) (lf 6789077433839769534472) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 738672806958759958) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 1144019866924638272) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 869299194305118384) (lf 98967589650476) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990891) (lf 936833944040112140) (lf 1990891) (lf 1990891))) (node (node (lf 7527046286980775231620) (lf 3260777) (lf 1098975073886847024) (lf 7527046286980775231620)) (node (lf 91276186993368266130636814) (lf 8855211858086892765208) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663051) (lf 7822239236948668891180) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 90170355925028) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136316053) (lf 1008913529116033048) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859493557) (lf 105563585773596) (lf 134702859493557) (lf 134702859493557)) (node (lf 5839167571) (lf 8855301945472603127860) (lf 5839167571) (lf 5839167571)) (node (lf 16175194289) (lf 1130537660042870852) (lf 16175194289) (lf 16175194289))) (node (node (lf 101715094462601) (lf 12215148598) (lf 101715094462601) (lf 101715094462601)) (node (lf 516147) (lf 109961766567966) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 9371900864724097204300) (lf 2056413) (lf 2056413)) (node (lf 1711431637323710524) (lf 8560117987306438590472) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 4764803079) (lf 3277113) (lf 9076843001849941131286) (lf 4764803079)) (node (lf 1035923583015338118) (lf 963886874261880899) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747322053) (lf 109963242962996) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 1130511268139532302) (lf 7852564517) (lf 7852564517))) (node (node (lf 3288457229) (lf 3342709) (lf 1062957271447289924) (lf 3288457229)) (node (lf 8781505959233624260750) (lf 8264952076524132401176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 8855392013067104190508) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057627309) (lf 91269867552806) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47830836371463) (lf 864780749122306076) (lf 47830836371463) (lf 47830836371463)) (node (lf 65424767508503) (lf 8855211860285916020764) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470319253) (lf 8855446060660679245876) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880243) (lf 1062963871671484496) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663780156267462668) (lf 15033983072) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 6641611579735509680158) (lf 2056371) (lf 2056371)) (node (lf 761941) (lf 138005219033115) (lf 761941) (lf 761941)) (node (lf 1974497) (lf 8781695088973470040072) (lf 1974497) (lf 1974497)))) (node (node (node (lf 110511187370119) (lf 3342661) (lf 936838887815823396) (lf 110511187370119)) (node (lf 59926403964965) (lf 7379400274593406222360) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217821732469624815622) (lf 131954281152576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 882786895388696596) (lf 7047274535) (lf 7047274535))) (node (node (lf 5436219401) (lf 3383707) (lf 9076870070726705397868) (lf 5436219401)) (node (lf 105564995961004) (lf 7527172385566955733016) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854107422429315212) (lf 8264961095818015064110) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058031) (lf 138000521019440) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782161559) (lf 1144021518205829148) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968418983) (lf 9371756723147742019612) (lf 135801968418983) (lf 135801968418983)) (node (lf 135254830145746) (lf 8855392018564662329398) (lf 135254830145746) (lf 135254830145746)) (node (lf 69826975260727) (lf 1108016358136594459) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8191210140077751713934) (lf 864786796906020910) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559197) (lf 7084369466302363254814) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 1130504670667014152) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 8707745985290935238668) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548871) (lf 3326217) (lf 9076861010750892507148) (lf 548871)) (node (lf 253977) (lf 1080959575597277230) (lf 253977) (lf 253977)) (node (lf 4362592311) (lf 8855256897381701435422) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 936833943771676680) (lf 15101321375) (lf 15101321375))) (node (node (lf 900803497552822404) (lf 3293511) (lf 8781587017975575740452) (lf 900803497552822404)) (node (lf 90673421238059478307651620) (lf 9371648634557661675544) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259987013) (lf 123158724870216) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 1130517865612050452) (lf 7986798631) (lf 7986798631))) (node (node (lf 82814444134824463330082835) (lf 3539327) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1466419) (lf 7822338305145354944536) (lf 1466419) (lf 1466419)) (node (lf 16040730767) (lf 7822284274044454305838) (lf 16040730767) (lf 16040730767)) (node (lf 17114718439) (lf 1062946279485440048) (lf 17114718439) (lf 17114718439))) (node (node (lf 118208171532423) (lf 878296495940796446) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 9371765730346996776988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 9371954895824997842998) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880279) (lf 6789032397843495747592) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1597587) (lf 3473695) (lf 6493992585651732906004) (lf 1597587)) (node (lf 319523) (lf 918841539252813888) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 9371864810638310735902) (lf 17114325175) (lf 17114325175)) (node (lf 942183) (lf 738675560435449868) (lf 942183) (lf 942183))) (node (node (lf 42334217805837) (lf 3473755) (lf 8707691961886615994416) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 112160387203096) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028745) (lf 7895990184446622285868) (lf 7047028745) (lf 7047028745)) (node (lf 1621357445551784008) (lf 1062934734277804054) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 86321931657363) (lf 878307490654584856) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987297813) (lf 7084261378811794538524) (lf 64324987297813) (lf 64324987297813)) (node (lf 7584096337) (lf 8855446057362144362542) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488510992464) (lf 1130538758749208632) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410069) (lf 1080953531370700830) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719513) (lf 8855392004271011168284) (lf 106115288719513) (lf 106115288719513)) (node (lf 778333) (lf 8265105220901695832128) (lf 778333) (lf 778333)) (node (lf 2007225) (lf 6789149491433807593480) (lf 2007225) (lf 2007225)))) (node (node (node (lf 13221568645) (lf 3506477) (lf 9076545764274534137878) (lf 13221568645)) (node (lf 1026915284114751620) (lf 1008916278633300040) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 123156845821996) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 1130533258238197772) (lf 1597603) (lf 1597603))) (node (node (lf 9961448981879698046982) (lf 3309933) (lf 8781713125362212110384) (lf 9961448981879698046982)) (node (lf 131403519221927) (lf 7379481339386699038744) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663115) (lf 7822284272944942678060) (lf 1663115) (lf 1663115)) (node (lf 7584194661) (lf 1062939682415673380) (lf 7584194661) (lf 7584194661))) (node (node (lf 6641530511650192507012) (lf 1143997876692082712) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702859460757) (lf 123155772080156) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 8855337974269622157364) (lf 14430134419) (lf 14430134419)) (node (lf 16175177937) (lf 127553751547974) (lf 16175177937) (lf 16175177937))) (node (node (lf 101165338640520) (lf 13422362691) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564861) (lf 131951999451166) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 9371954907919625748556) (lf 1826971) (lf 1826971)) (node (lf 1720444884026638398) (lf 8560172030501967134728) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 6789194542823244169252) (lf 4764917767)) (node (lf 3020251147) (lf 1144030866671910996) (lf 3020251147) (lf 3020251147)) (node (lf 125908377247941) (lf 105565330604086) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 1062934733740933134) (lf 16443613413) (lf 16443613413))) (node (node (lf 401423) (lf 3449251) (lf 9076861041537218084932) (lf 401423)) (node (lf 4362477615) (lf 7896026202248525037592) (lf 4362477615) (lf 4362477615)) (node (lf 112713566560397) (lf 8855446056262632734764) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 1062940781927301158) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84023517546408279848181778) (lf 918820090991370268) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 93696104703966975552176150) (lf 7527055294175667142684) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 990909030104334484) (lf 7896071254737473241142) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7852564533) (lf 1062977065811017832) (lf 7852564533) (lf 7852564533))) (node (node (lf 990895282651873428) (lf 878297596391964716) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575925) (lf 7895990176750040891422) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 698139315229851656) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 7674485122781442850828) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3358995) (lf 6493992582353198022670) (lf 1138821)) (node (lf 794655) (lf 1080962874132160564) (lf 794655) (lf 794655)) (node (lf 4228309039) (lf 7822284265248361283614) (lf 4228309039) (lf 4228309039)) (node (lf 2089183) (lf 1062934733338279944) (lf 2089183) (lf 2089183))) (node (node (lf 9597722763) (lf 3391821) (lf 6789194543922755797030) (lf 9597722763)) (node (lf 97318390292645) (lf 6715326495137909162008) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453641) (lf 123158993305676) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 1071941933398343700) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 711652308504789016) (lf 12013723795) (lf 12013723795)) (node (lf 16308936883) (lf 9371864807339775852568) (lf 16308936883) (lf 16308936883)) (node (lf 130855844003982) (lf 9371810776238875213870) (lf 130855844003982) (lf 130855844003982)) (node (lf 9372026984762366017710) (lf 1130537658700693552) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7895918115861830975622) (lf 864780749256523806) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653868811560468630) (lf 7896071240443822080028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510272585) (lf 8265042170506912530496) (lf 6510272585) (lf 6510272585)) (node (lf 16577781975) (lf 8707502788712033533960) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 7674638249566820237332) (lf 1409359877)) (node (lf 1466531) (lf 963877535526600768) (lf 1466531) (lf 1466531)) (node (lf 9371810785588483047582) (lf 8265105202209998159902) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990885) (lf 1130500272888872972) (lf 1990885) (lf 1990885))) (node (node (lf 112710479093893) (lf 3162467) (lf 8560172052492199690288) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 131951596797976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035209) (lf 7379508371979579588652) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145189) (lf 747687708499165220) (lf 16175145189) (lf 16175145189))) (node (node (lf 117108525670547) (lf 918817891968114712) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740197) (lf 8264852999531353325596) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206729) (lf 8264961099116549947444) (lf 15101206729) (lf 15101206729)) (node (lf 132507192107241) (lf 1130517868833275972) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3825410069) (lf 1144001175226966046) (lf 3825410069) (lf 3825410069)) (node (lf 12953526453) (lf 8855446047466539712540) (lf 12953526453) (lf 12953526453)) (node (lf 778267) (lf 9371954901322555981888) (lf 778267) (lf 778267)) (node (lf 2089211) (lf 7674638242969750470664) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074183301) (lf 3391797) (lf 828744799506333718) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 1144024269602144328) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 46734412161093) (lf 105564793733166) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 1130537656284774412) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938911367) (lf 3342703) (lf 8560172056890246201400) (lf 96217938911367)) (node (lf 105015105872015) (lf 8264925054926368129048) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162629) (lf 9371810775139363586092) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 1130537657895387172) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7822230220957683957892) (lf 878288799225069596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 6641602571436743295004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7852433477) (lf 8855355988668131672116) (lf 7852433477) (lf 7852433477)) (node (lf 16175145137) (lf 130852286480454) (lf 16175145137) (lf 16175145137))) (node (node (lf 221203) (lf 13691805772) (lf 221203) (lf 221203)) (node (lf 2056381) (lf 6715389548831227346974) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 9372026969911710318676) (lf 2056395) (lf 2056395)) (node (lf 9408965512754617893054) (lf 1062924286098456584) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 8560081973902582349860) (lf 11208302727)) (node (lf 11745468587) (lf 1080987066810892384) (lf 11745468587) (lf 11745468587)) (node (lf 7822338331541218279556) (lf 123157516910646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 1130485979774369812) (lf 16443547813) (lf 16443547813))) (node (node (lf 3288440841) (lf 3391869) (lf 1071984262045827142) (lf 3288440841)) (node (lf 62126769446957) (lf 7379562404179991855128) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306155323533) (lf 7527082325669036064814) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574823) (lf 1130537658029604902) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 100615582834835) (lf 963877533110681628) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669491) (lf 8855220867485170778140) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653250196) (lf 7896107283534492270646) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443662517) (lf 1130538761970434152) (lf 16443662517) (lf 16443662517))) (node (node (lf 2080563215) (lf 918841537910636588) (lf 2080563215) (lf 2080563215)) (node (lf 4094074909) (lf 7084360459103108497438) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 738675560167014408) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 7674593209172499939340) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3293461) (lf 7674584203072756809742) (lf 1138823)) (node (lf 532509) (lf 900819991971561526) (lf 532509) (lf 532509)) (node (lf 8523341871) (lf 9371810767442782191646) (lf 8523341871) (lf 8523341871)) (node (lf 794719) (lf 1098963530357309448) (lf 794719) (lf 794719))) (node (node (lf 13624270987) (lf 3424597) (lf 9002803832771928522790) (lf 13624270987)) (node (lf 103915728511141) (lf 8264852997332330070040) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416069) (lf 123159530176596) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365787996326) (lf 1130494776001740822) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 46732801122323) (lf 774702703288090648) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482805) (lf 8855401009271242670104) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 8265060175009817395246) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 101165472202808) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7896026205551422750854) (lf 918821190502998046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558553) (lf 8855337961075482624028) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510256153) (lf 7896125303430559924288) (lf 6510256153) (lf 6510256153)) (node (lf 9372058511608756486326) (lf 666607516339306504) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 9076861015148939018260) (lf 2483134469)) (node (lf 10773348927599370608674) (lf 1080969471201927232) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575601) (lf 9371954882630858309662) (lf 12953575601) (lf 12953575601)) (node (lf 1990887) (lf 1130511268005314572) (lf 1990887) (lf 1990887))) (node (node (lf 918820095354028164) (lf 3342691) (lf 936845484885590064) (lf 918820095354028164)) (node (lf 61026184060943) (lf 7527046284777389129752) (lf 61026184060943) (lf 61026184060943)) (node (lf 127556839309448) (lf 8264952087519248678956) (lf 127556839309448) (lf 127556839309448)) (node (lf 1925227) (lf 1130504672546062372) (lf 1925227) (lf 1925227))) (node (node (lf 117108525703317) (lf 954870333587488792) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322573477) (lf 95667980976156) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178579145) (lf 7822284277342989189172) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 1130533261996294212) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825410057) (lf 11678277678) (lf 3825410057) (lf 3825410057)) (node (lf 516157) (lf 98966650126366) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 8265105225299742343240) (lf 1827037) (lf 1827037)) (node (lf 208914994790460) (lf 7231952413996934955016) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 9076680872263355498518) (lf 1006706695)) (node (lf 100617059360903) (lf 1080976073842098252) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 131953073193006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 747682759824424974) (lf 7315693637) (lf 7315693637))) (node (node (lf 783713206178758790) (lf 3482023) (lf 9076861034940148318264) (lf 783713206178758790)) (node (lf 8781442908838841073806) (lf 7379508360984463310872) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 7896125292435443646508) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873069) (lf 1130504672680280102) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47830836387863) (lf 783715955829489692) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 7527046286976412385308) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 8855392017465150701620) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986913395) (lf 135250333057094) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269899) (lf 15033172003) (lf 1269899) (lf 1269899)) (node (lf 2056383) (lf 8264916051025648255006) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 137999715434523) (lf 6510321741) (lf 6510321741)) (node (lf 17114734817) (lf 8560226073697495678984) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 1122313) (lf 3227973) (lf 9076590807967389319204) (lf 1122313)) (node (lf 15772016811) (lf 6420169582758764707864) (lf 15772016811) (lf 15772016811)) (node (lf 12027736550504451858498) (lf 116561118134336) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449944167) (lf 792718756500865044) (lf 7449944167) (lf 7449944167))) (node (node (lf 5436219405) (lf 3506557) (lf 9003074071839315427408) (lf 5436219405)) (node (lf 132503030849709) (lf 8265006119719660945432) (lf 132503030849709) (lf 132503030849709)) (node (lf 8117504253868195217548) (lf 7084369475098456277038) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194347) (lf 882802294390292528) (lf 16175194347) (lf 16175194347))) (node (node (lf 118208171548823) (lf 1080949679992627228) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107859607) (lf 7527082315773431414812) (lf 101717107859607) (lf 101717107859607)) (node (lf 7986667543) (lf 8265060179407863906358) (lf 7986667543) (lf 7986667543)) (node (lf 1103514964915290292) (lf 1108015258624950299) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 999886538786652302) (lf 1080971124496269356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499741) (lf 8264952079822667284510) (lf 499741) (lf 499741)) (node (lf 8523620447) (lf 792718755695558664) (lf 8523620447) (lf 8523620447)) (node (lf 3416479) (lf 8707655913298387664908) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204363) (lf 3490077) (lf 7674638246268285353998) (lf 1204363)) (node (lf 794649) (lf 900827140743299136) (lf 794649) (lf 794649)) (node (lf 12953575583) (lf 7822338308443889827870) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095056) (lf 698136016963354636) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 42334217674763) (lf 3293529) (lf 9076861025044543668262) (lf 42334217674763)) (node (lf 130304812916909) (lf 98966247473176) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729259970569) (lf 131956428636256) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621357445551800420) (lf 1130511268676403222) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 83418980732527781374738436) (lf 810731500307120152) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64324987412517) (lf 9372026936926361485336) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223437) (lf 9371900848231422787630) (lf 6510223437) (lf 6510223437)) (node (lf 62129722695761) (lf 1062950677531951160) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 204823) (lf 963857187447791646) (lf 204823) (lf 204823)) (node (lf 1405158271937314840) (lf 8855355975473992138780) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1549291054145634328) (lf 7896161332227578953792) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2023657) (lf 6493992579054663139336) (lf 2023657) (lf 2023657)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 7674584207470803320854) (lf 4630814725)) (node (lf 99517413499013) (lf 1144021520621748288) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 105564659515436) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1130517865075179532) (lf 1925315) (lf 1925315))) (node (node (lf 918828892453707908) (lf 3309929) (lf 1107982273275805744) (lf 918828892453707908)) (node (lf 91277957943850287122169894) (lf 9371720692151699734552) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12175328511995280900106) (lf 8264961094718503436332) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 9224444023324234301610) (lf 137999715713060) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339626117) (lf 1080953530968047640) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 109961632350236) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150867) (lf 9371810779537410097204) (lf 14430150867) (lf 14430150867)) (node (lf 132507191877809) (lf 1130538759554515012) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101715094446217) (lf 12886237248) (lf 101715094446217) (lf 101715094446217)) (node (lf 516139) (lf 112160789856286) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 8265105227498765598796) (lf 1810587) (lf 1810587)) (node (lf 2089087) (lf 8707691939896383438856) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543626759) (lf 3359035) (lf 9076861016248450646038) (lf 1543626759)) (node (lf 1035927981061849222) (lf 963886881576763476) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 112162266251316) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 85221681184782) (lf 6778560549) (lf 6778560549))) (node (node (lf 5435940877) (lf 3162487) (lf 1107993268392083524) (lf 5435940877)) (node (lf 1450033) (lf 8855247886883911794712) (lf 1450033) (lf 1450033)) (node (lf 100344827939107644646129676) (lf 9371900847131911159852) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080994218402152652) (lf 137999849930790) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 47832447049751) (lf 864776894858919964) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633258023) (lf 9371720694350722990108) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206597) (lf 9371954894725486215220) (lf 134705007206597) (lf 134705007206597)) (node (lf 16309182643) (lf 1130533262801600592) (lf 16309182643) (lf 16309182643))) (node (node (lf 103914386137229) (lf 16107462768) (lf 103914386137229) (lf 103914386137229)) (node (lf 1400987) (lf 6715398556030482104350) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 698134917183275016) (lf 6241820701) (lf 6241820701)) (node (lf 1974465) (lf 9076842994153359736840) (lf 1974465) (lf 1974465)))) (node (node (node (lf 110511187370117) (lf 3162439) (lf 1044925280483328036) (lf 110511187370117)) (node (lf 26941055082509) (lf 7526974227183351070744) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736550504384708614) (lf 139650862661696) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986864231) (lf 1130511268542185492) (lf 7986864231) (lf 7986864231))) (node (node (lf 663601) (lf 3408255) (lf 9076897092324469669996) (lf 663601)) (node (lf 131953275027628) (lf 7822320290746845429784) (lf 131953275027628) (lf 131953275027628)) (node (lf 8707854109071898083468) (lf 8855256906177794457646) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194287) (lf 936845489918836784) (lf 16175194287) (lf 16175194287))) (node (node (lf 100615985488019) (lf 10940039198) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 7084369465202851627036) (lf 135801968418967) (lf 135801968418967)) (node (lf 122060220809366) (lf 9371900852629469298742) (lf 122060220809366) (lf 122060220809366)) (node (lf 65428660084791) (lf 1130538762373087342) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 2080612377) (lf 864786790463569966) (lf 2080612377) (lf 2080612377)) (node (lf 12685058221) (lf 7527091324072197799966) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 882790748243132424) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 1044912086343794700) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p32438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2040cac017017106460ca80190321492e114804b04854926260850ca48f04240a346e98bce187a372c01f01564492316c6e90c5a1b92922c5e1014a16a4368828b248723d4422c8d71089490633d86a2a47f0994160523d850a32ca91dc55b0ba548e604780b483f70f341e3860703f50dd6065802886df0dd41b783e2a46f02948005233a4662be41068a98a46b1b34885490da46a248c106890ca46b081c10e898ea467081c10e8c14a463108c1c2522f8212063a916c62b0c5a1c3a915c66909e61ba2567cacf040e087c5f44acf959e48a61078a8ca41f17142865117a22e0b02460c8671181210e9078842a13b1a8c80fc7e711713fd633d867d213908e61128037050a08e27f3c10902993f967f28ff51fce03cc80f522782860d3a912c08f01ad488e30485d2a443023c05c521f811e00a2907c8f111fd44e60e991390ba504be097920e9637487c58d820f1531487e103821f1869487611582618d2a098290cc5b72431486e301861f243316ec2855217888e179c2f4847483f318440fc4a8397222a0a90ac5eb236d484e4838865878a21c4432521186ca240442bc8e710ad2a0e9088a8304022a5a908c20704262cba907c5ef22014836906920f0446083c548520fa41a2a5c1068af6a41b081c10f821d1825482e3ee87d30e1e4596214916483d307440f447cd8f9a1074387415182a24826111821f043229ea903c6070c3d4816902821d041a085c5395205a40a29ec1008a90a40b081c1098b269feb039c06d8ff4a40713cc36f5201811e02da8ffc1d703a202da8fec88111b323ac46c4fe581d203d407f8fe4a3f708b41388028a3f30d6c12951f7883a10f28fac7ff0fcf1f9c43f847aa3e7006c32451f18d1211ee220847aa3df0b2c18151ed888201a423e51eb9062236e46588daa3d308ac34986488fe320f43f8888708fd479e88c87fea3cb180c28651e38d2601bc12e51e18d42477e12891dda23222e2252c4a5091a38128edcf2506423a428ecc8f3112f239c44b51d7967e08646434baf975e080461a51d5881210d28e9c3eb0f6d47462ec87b488af10fc22b51cf888211da8e6c82b239723a443f51c98b7e174427b51c786b631a28e2c2250471470e0368082a38303b407d80f91fe946fe035850ca37b0fc43db475b8f621d6a8ddc43f0ca2126422b51b9898213da8dbc6030c3d1d6e3ad85d2a36b0c84329803b047546ce328849b0d4546c6113806506b209448d7c39b106e23a442c409584de025406b40bf8212052205dc0bb001e02fa88ec425223946b62f6845d09ed16a61fa86d10f7513860e981f889b7136c2d484e0a3571784365910a9723087c10c820f14e505460a88a83042e2bda0a8c213043a2e420a5c14b002205428d4c229008a19bc1a082488117022c0068088a2fb01b404447eb80a211ba3f4c00b0fd61fa2272c09309ca02e28a3c2f5228d001e003800122f910ae21587cea34f198c23651a58cca1ad28d1c71b0cee1a928d0c6530471467e115825c902f08ac1bb825e8abf1fc440b45598ab2157c2e9519d8d1e097a46fc22b0d1e09723f6c85910ba1f9c3f688df117a1e1431186a2a2ff001c000917e86270c4c1f1519b8eea1eb28ccc30b070d465e028814ca32b20b442d519391d222e28c8c7ed113a16828c7c279060145de0e89176a31b04240c947cf8f5e1f3a8c5c8cb10b94626115825aa30b111c8c25187888e08a40298028a30b11d4294847289e319a42788474a30717b42e94e6da3021a8a091c0050002048a409c8eb1025232647488c89cd739b473585d2a30320b445d51538ce2014c238487b915621ea091c12322a61682416c8eb10592a7e1c98a9e906b042c1f147f58fea20d204cc1d7013145fe32886a3229e11628bec5a122aa11628bdc8bd22f3232c44e51778ba60f3c0f551758d2a097a8b9c22b04c145c6084818ca2df14d430f481f8bd6207a8b6c40303cd45ae0a0812f005145a6095813b0051079e2f781e6a2cf17b42b351658c22074c06a81faa2bb07448ae51638bde04dc2b7515b83a2456a40ac8cb1029231647088c4a2a7454c409516191d621d28afc8f1108545762f8915b87fa07a28acc87b115620ca8abc5a122ab21d48a9c8eb1135440e2f89102a2a3001c000865108ae1a8c8a7c87511d622ea8a6c6bb0dc123ee47d8728a297214447388f291df09bc16a47f791de1b343fb88d30e5923ee47d88fd11a123560a284690add1fe63fc88d4a2630fcc8985149a20e23b28a3c3fb087945161d69104a2870f6416e5141815e07a289fc22d045e0f8a89ec26f0555448e2039122903b23c440e513ba25210d289cc11103f1213e478884ea26f112422585d2a26b02c411f82aca213442439651338d9a0a2a898c5e5225f1b343dd512d861644ae13783ff07c544a6482886aa24f100409a910094fb087410b8a7ca24b07a40f284010299448e1848364a24317943dc511f827a072288ec1d302ea07e288dc66d08e54466474883690df241c21a87fd8ffa21ba457c7e7115e18a288bc7c7222b240c426c8d71099444e16088d1109323f44245111821200a2887c1d303f5443629f8568a2171ca43dd910991a6241647888ee904723f44114829920a22b4414510791fa23ea882c3f90879440e0e880b3103f100c0f447fb8ff6207a0f3c1d1026e079a880c1d103cd) (ReplayFast.packedGroup 6 0x49bc0b28ff503da0314965529d844e4af415d929ca5130b1c28751f58cf647d2130c07504560e0c1304ff5a5ba41b404492891fe94b9e403886711120224972c67b08f54b8e017926ca5c3033401452df8aea11f296ec0f91f49487e024921ea4fb089c93e52db8126174a955c6510cee1c6c35052a98c9e490294fc69525554a6635e85d2a4db069403d5087a29e4902841c6bb0dbd2306460880682d304140ce8168833701940cd48cf8bda15a2239c56308e5144e1ab92a88113420c83e84410a26015494c8fa500da01bc81f90650d12022483c87a30f52422c844857506c249b23f8c7390d69022683e851325323e9403790650d12089c035901700da40fc02a844121060d64044868b0d1a421c84582bb0af21fc2044c51325323e94037906500da40fc1ac907d0d12089c035901700aa11040448481210612142ba88cf20f641b433186b50e72421c15d87f0a4db1d5c3c2926d11c54a6683e84930111233e289806f20ca01b481f88cf20f9144e289907c8fe31fc412a45138112121483d8481092649dc7d2450f8a1e170c289528186b646bc343526d9196221423f509d8506195c26a86d2919f01a41ac81a30b0a20dc47488592551227e37a883f10ce233a42fc8fd10be0f12401c85d1196200a044d08301121eac44f4fed844e4a7a450c15908f9227e83e844100aa41e444f806d00de01ac81f9065202e0d6434481a30aea11f444288cb103207bc0b5489fa0f241f402a889f20ca1a14942903e8d0b15d4342489f9f4a01cc94048758c4211ea23cc44108f11a162208684903715e41ae926c8d0b1a24945858586b24a822b7c43f035e21d2044d09d1f4a420c3d5907d20f2161440d903f01120204256804320f640a40d786850ade419240dc0670112020444f84ad008641ec81481a30aea206a2c2d07920fa06647f684ad20f616140dc902925321a16220822b0d1e097c1ab838321161a142b988748b0b41f47f684ad20f6066483c903f00ce15d444f85850d0a1e7c8454585888211f443f88a111d2422c44c879b0b0a168244fc35706b2227a7f6d079010a01047f680f301b641b480b88df253341943cf92daa33b01a494c92a095b71e4c1c548eb8372021a44fd065045646722b7d07b20f240a42a8889f21161e6c8448351064a2b6c2b5c56b0b7215ba44fc689088215cc1ad88758aa200f42d0889b113e23ac455887511ca11643118784a5b74b6c845529b80d24a6a94cd299107d4b6e34480690ae60d6c94b88a1910e22ac47287850eae228296cc043010122863d29088903704142a881690b42206c43388a0a5af010c04352d58f26160a969c1a92051047e01c81050aa2076c08f52d1888e11ca945d28b08f94b3e2f781e4a59b17242e1857ca55f21d44758069255d4b2e9129016a5870f2c169509da13a420a312c6250c424b061ac8252a57717242be433b888e0134960433186760cc41f1529ba52e4a2c3435273a53601ea84ed09d0f5641e284ed09d20f91a1e1138686a13b4aec02e909d21164b0c832835b254220fc4338889256542760db92cb0d1a0174115825f06ae0e0c84e903f10fe22142ba88e911961ffc40c9272a597419402d929b23e2221c455883d25420d6481f81b71d8601ea964c8750aa223ac44d85a48da71ae436941f983f2489246fc2c511bd4b1e31c863b00514b161b683e2a4d311041b0926925424a2e9458886a5874aec46f82c525014b062798470853b0a7443f52bf8d021bd284ed09d210e4af6340847aa57703e483652b991d621d493d52b782fa071a95ac35704bd4ace02e92968703183c3e7437d86fa0e041f148b191d622c431452b18456097a957c88123e147e6113805b0d0f1a1c8fc52ad8d761b8a955c37904bd46360dd918ca55310cc1ce52a784ee0f8a952c03324f54a8e0f79016a543089c3448252902f1a3c40b529f8566094294ec8872516094294dc8072533219c44491f0a52f1104342857308f9427616388de9feb3fd4248907c9feb015484e8fa500de3fd284ec05501c2405c0398ff59fea427483e5295885a184c27052938f42422a948c8bf0d45498e8d79262a51f19f41ac926323ba4a1a14ec8e90ffe01ea148c29d05220f8a946d16111014a2e455883ca4ff221c93f869ca513003400b864d210a1944150907b09e602e2943c64d0d454a160368fa5250701c4940c0e1202d48e691c86a2a4ff22ac45f5239a39622e2761c02f20520424019907b088e49bc0158ec31d8203e4070906d202e023c014822f045a48e41f181f30592489291cc29d03be48e293ec2b504a149ee21f865b0a9e11622c2c54f2111160e2c185c10b0949e629f8580a4ef011c04247598eb219b432452758aa21162936d26924da05a288dc447223549ce02c8169000601ea938c36124c549be018802d1fd90596220847d02ca49b61aa8884a4d706842ba8b00a4d31a142bc847ca4cf490402e88bf100b01ec1c6c8ab10090e2e1c583d1071949960209220a36b08948da5263844e4972470c22706b6094c8ee86a4901323844045261802200340c6525f801a063a8f3c22704a2479c03d525d8cfa0194129419b844e04140cd835904a605a492dc83b06ab232c40c435186aa0f241a852598c1215f292bc5e724ab180430f525382ee18342c05251826e17bc2b4524f87d60fd4656524d8082)) (q (ReplayFast.packedGroup 6 0x89c127447d888211f2128c22704a111fe220847e9033126c40c482190e22082406c87110192186456886090cf22b444947f390ce1fca403c867100d12fe45584be8fdf22ac3f748879156221a448c8d71121202e46b880a90a3239c428480f91e2203a3f2c8f10fc9223e478888e90c723f4431410791fa041a429c8fd10a5229646588e2801723a40054629916e18a2451c8b50c51222e45986288b6b229c2da4863914616d2430c8a90b69203e45285b4897f222c25f43c590c60f123f2c8610789041e407810680171f9400547ef8fde002a3f9c7f30015448631e86e0a1170744967508980c64af283ec5eb240d419603492a0a02f124c9594fa58456478a11cc65904713b0e03491f08fd7111c3f548e5883a451a46fc447234d21fe34791a4903f074440f411383aa044a3b0c7b10ec1078e0e881e283cb07440f241eb83a207aa125c229049509261148248848b08a412242478452091a237c44708dd11d622384748d7f1ecc35f4315845e0c522a4c44b0a91090e114824283ef074c0fb41fd83a607f20fac1d303e921761fb912088e3111c238446d888e11b240bc07522e91e0e03a88168c6f01cc46f4623888e454a12fc06300d2403212ec4ed08e102fe014863904b9022612f80bf1f4a3b0c03680890d324bcc25844778cf6110491c8476859f14fc2be425f817e217212dc16d005102fe83e80bf00d241947618fa5011212440cc822b00c6405c33d844100da45d4845857308ee221c43f88ab11d222fc472889924824aa435285a10b46188c32590890e22152c30a87850f060d5c3df825f04b61f8c31b82cf058a45143bb5085862e491a83dc49b25d141e6036906d837a021a81fc1bd22f9094e33e822725ba094a19cc33907c50abe037822b058a0972154c2a907960aba814c5bb0a213b0e81f80bf00ce41f2760c7130d3905a6032822702d2496c92e468589361a1242ec08b1f49206601e8684817f02fc969885d207e3e94021806d10312bfe2db88a18b76143244ec67b113a464c920485d833e02fa19dc669067520de113867b0882490445c88e9106e21fc4508252907f108c8964819817e066404047ed862e05323cec867107d02fe3ce808920fa19ec2208fa5092202fc0df81b920f240fc2ba847d110e22ac41e87ed24de41923f6cfa50f3a02fc83e81b9207e15d404484910cf6110423e8887115622fc0df907910321fb483648199f4a01bc115808920fa19ec22084910f3a02fc0dc903f0aea11f444288cb1032217434a825f04ba0d5c16292a302d521767d2808920fa12443ce80bf037240fc2ba867b088211f443f88e91132168c44288cb103206fc83c908b06ba083c0b547ed8112124421992a90fda4bb484440bf90ba022483e84910cf6110405f8aff207e15d423e8887115620f4044927125252bfe7d2879d0086144e036808089e316e42be40bf90ba022483e84910cf6110483c80bf207e15d4945926e817f41f4044849110ba3e943ce80430cf63b0403681090a2641b444e88e9117246cc95492870d4a41ec84490850e22111c915856309e2449405f489d844e110441b887f113a094a289c79d02123e94036907920fa0224248885d2536422c33d84410a263b0a44ec47d06ae15c40c9485da0ca3e9403792d90f390dae1b583e28a2722e445e88e9119621fc42e847d0ae2144c0c9481b844e468c15a91de8f3b4bac832881b205241f47d2889d207e06f43ce489d8112124433d84410aea11f443f888511d2232c44c88190b4205a42a9836125951e76044907d0922206c8148fa50d3201b444e908b0f3a42242a98aff25e7011c0404aff896215ac57f489d913a0222978c4c109f5478611382b50e364782977d1dd0d414bae40d9029011241f47d2806f24ea422c44ec4910ae64a5c43f88e9113216842a987a72111206e83e881b20ca022483c849120524bbc84492a9064a154c45e88cb10ba227497552ef8112124494d92ed8f32422a975c39f0446169295ac67b203d206e83e808920f21244814867b08823e94115806f25d640fc0828575103611f484588850d2a4ad2975d07d1f4a01bc1158089092219ec8ba908b0ae64a5c443887f115623a445f88e511321a8c35292870b46188c3258711210a18543c187850f7e0d5c3f1825f04b6107431a91470dc14ad64658819256a05a2974c03d2366453c34252e780de020296fc06f01091a1e34392dda3ba1a8a8bac22b070645d240dc44110351fb633d835d0af21fb41ce529f8c224a26260850a8dcb17c4372527584564a7a7d2cfa50112129c2394685887e194493a44738d0a15c47d280890d3241f425c84410cf6017423e888710fe22ac47488bf0ffe4aa49719089205249048d9864b20f6111c02884728d0b0224342908b0d3241f425c92858ae63212342d2890d0a0dec96e9029250a463296ecfa520fa017497392e2a5134a2481f52cba1161e74844528981121a6483e84b90aea3212941c44125bd48ee3ad85d302221522915c2a124553fd608685d28ac3158491d4ec381121a8c327879921111a167d29079036e41f402e8685207e4b9c03d92831d851a167d2907d00ba022434c84b9036e4b7483686850aea41947fa8d13058a4a2222cc43f08b14b061138252a4df089c33e92c09feb0ac4044867b08823e9402e847d10fe23a43ff807b0006) (ReplayFast.packedGroup 6 0x17c02184910cf622940b28883110a221c0818009101245e445f845b0956439c328855f0d4e4a74063899d152a268461782b100fa0bfc01480db200e08640548b2c8d4f18542d1455f8e221a7222dd29d1835047e00580e92049027e30884e0801701ac353903718da43ec31b909f20fe439c01e8551116a0114020908d200e197c8d2808b0332002c86b8321047620c440a81db0249002e32f8551007a10fc113903f20be0414032811f1022157c40a800b106621e48e2809f08b546962408459255e43ca45ac06b010a120445a507f808e12b40424c6da0fe401c8f786a7206e01ac83d90e7008e021425580f521f11a9e0358043010a02042408199037222d482f90e7095612b487c90f30d4e43ea45ac06b116a469487d8637213e021425790f323c64c0c439928b206e06e482f85830aea4b8c1c8838b06b231b2945c03d0aa2115422c84c90cbe499414c908ca3df19d433e82af213d478e94590f8a34b43cc45a867b25fe472c452905f03724b4a83fd1e321f247bc047804100d602142409319211a194c83f90e7088e43cc33d86a11172472c98188a5213e417c11582c5234a462283fd319211a01ac02080850902478c87c91ef20fe4c0484f8675055d4c660358041010a12048f190f9011e0a6405c82470c56117c15790e720fe427a98bc135080217c488051e380d601048f18084a60300fc32986a1117645844168457238a132413c9264a3c701ac0208f79090212ac87990e725fe4c0c84f82af058a18e48f152ff8ca24bfa971c1bf21ad4b4e83d9036a3df1c94865806b0e3243f416592250e22023c0208f7b1ef24b4c8738447010247bc21b843903f244fc12d52d38e4a432c38c90fd1f4a427c879848d260141fe33e907f089a021428b869909614a2e07a9006a0ff01140218041211a40dc803925b207a21f438c87250fea43f486591b5059641fc86b47ed807e116411d854b0fd94a0633e928089ff016c97144f989f216ec27f52838d1201a415a9244a3c74624115808f234a478a93fc6dd0ea945ce168869322e5451e1689146a08315d482051e3a312489421281f8a34b00a40bf80d6a07b4a2c92d425f84be022481e850ea2a74c448e7503d9f4a4492452c06725051e163ab927b0f0a229443c503b874e10f280ec30b0695406613b8648a02b044c014501391761a72808d27f08f540363309082a01701bc8a95009836a40ea7f1c6350dbd2c2e840903c9277453c34e489b8eea159244cc5f125790dce26791ba84bf4064969900d202a097c344837290eb15440ce85a086e7469480a848101120dcc8058575262e4c4423e43738112469430c84ad20264054240806d10ea22dc7f1803909a222640da81a9202240248c68373245e478c1bd910f203a16dc2e1857309ee36fa44cc06d1ca622642a585512012010c8f18109029224ec49e8b0b0dca00a244cc5a522aa115243ac1990372402401e85510b4a226c44c9161239621d422c53178c32067c2d1531585620bfa989c42707c54bce158871105fd41fe21d873d0605406e21d8304a033469425892d3201a406480a907f04be469424080890c32406c805819f0aea4bca988d1791109406e02391a5090201b404081bd20364042976d2970ae64bb2987c6690dbd4c36326871f0d3949be032926ea6170d0c2b252c9a59220620b4c3610aee05a2984c5e70acd4a06934872525014c1e23d871924fd406e80d930591724c0e8e58ec2a0374a6c80e88b30f32406a91cc67b08f6194491c53019d8619448e592ff9172490297ec65104a54bee32786a2a4b700e492d52f98e4a188297bc65b08b14bd6023866308e141fe33e868920fd4af61fe9100a543107c0fa51a5a5a640548d2900b0aea4a8495e50418ae64102979c47d25db22148bc85a2a5d7024c05b52e9861a044a96ec04101094b662a8926aa543022495092d381d20222967c31102254b2e2f881e4a10315d42bb90809f4b0b1c7d252bd811218644508db68d4f019c2ba867b08fa22148bc86190b451a96238846f0cda15a2310c6a70c421a92959c60703ed4a8e33492f0a237158c88d52a189164052261c4c301313af675e8ebf0ba54a7630881f6a5270d641ad9040a34b02248d0804123494a2e8a7925ca503477492e526ba4ba194401e88bb22c21162934c0610566499e33e8250a4bb1944350525b89a246ea8f3c06323cd49168c98ec2a47719a4238522b8b82172428651f18c32321a8f3cec30d120acc8c951e3821248bc0c9842523c3181c88751df86ae1e5a8d3c5eb03c9469607480f51fc546860368084a32722248bac79d04a1454e28782c7228f1a4c8cf51418c2210b48875133831e064c212912d8c22443a892c0e901fe403a450d1b70c062282891d13724750596033816491c319f4470509d80b6479a47ec49524cd23c60e8912491d319f48f0481b8cfa206a343c67d0d0d239e340929c91c7016c940411f8352047a46bc49324d523561fa924491970fd4899425d888e097245bc041010122d603580809167124495447f18d161fc2456c7172139189603286248eb3111c3ac48ab80d249a22c2c0690b0922a611291a0914f17b446a48938be2450211bc225046d08f6112823c8477089411d41dd83960772229c43f08a5115621f845488b710fc22d48718726448a0f8c1cd03e109561138254849f))) (q (q (ReplayFast.packedGroup 6 0x19f432987250d410026004900b0a0e417a8f7c55525ed451e0399146a3c70e3445f90ff8cfa1a8a87ec67d236543ee42f8841051543e639b86b4a1e7012c12350e790be23b43db50d78d161ad20aac67102a9427e027909e8fdb197c3f650cb8c1a443a846c04f0cde0d241245037809a11ba80dc6531eed4046338805308e93f86019807a9f4b194c33b871b11063dda017c109067e0532004c0091fc200bc7d247e9868209220aac05325a1015e220822500b200b445d88b9117e20b48e5838d115211f403d8155013a1fa2017c05721f600247f084a7005d401e03d838d252100be87980091fc2017487e805721f619dc017802b009a012c02490e7211a40dc328901100123f8402e9007071a49b2803c05721f643f438d90cb0e2219444198e6d1152435c13c901a805f43f40048fe100ba015c87d867708f6478c87c80091fc201744448887100e22fc803805721f600247f08031006600bc84690e7206e19c427684750ac622cc87f51e380123f8402e90fd00ae43ec8f1864b0ca603f484686a72195478e33b930680af00247f0805701f2432a8d2c6630952097288dc05122350976026825ca32b22442da513d8d0649f284fc66521130cfc12450138646404a812c65f08ad404e32e823aa00f06cc03d4fa581da401a02bc0572026401a082c30b0711015e0048fe100ae00ac0188fa52119015e89e805700123f84812909f020a1ffc8ca807a820b43f43418057239643cc082847aa04b44f402b90fd00123f8431b9025232a01ec3ff91cb211243ca8cac10521e5464611d91950735015e0048fe100b6015c84f86372049157e2a8855ea27b00240d98fe0820b00247f0810509120134873505fa1f2002407d8fe0a02700240768fe0820b00247f08481091e1224082500ba04a00240708fe09f4b0a6445a4f7b899211ec9468456927724ec22b4f77806e09fc8e24e6d807a0c8411d4c6d80ca0d649604513807e121c289823a965b16dc2c049a187fe44f24cec171022522d63328246910720b48094513905a22ec92042cd8a7e488a08fc5c10c3d031e01f865f18360c8443e87f50475002600490cb21e60b3484680c70056011c021804121ce40dc80384850aa209fc2af40c7818e43cc166888321f60024865811f0902122c24290f921ce198c12e80f3200d047e06390f3059a220c87d908d023e197c596411f910643ec846806d023e26744d090e7021200fc81b88b51835047e846800921960c5c2898199037206f481b90d7007610cc08f823a9837154422c49a180da2674873803f134222d643e87f5047602040dc81bd11692cb64ce90e6934300fc22c854b0aa240dc0dc814c933b01b483f48b5a1ae0c8481b4883a11a19ec248865311060ae486b86a3117622e48b0882d239646d481b81b902121fb487388b5062e0c8c0a6856321fd22d611d800108f5220e00490cb0056011c021804121ce40dc803855104fe161240ad3050d410b3687980c7102a43ec33d804500da00248658085010206e481b907b21ce12ac1664815808a031c03680092196021425782cc90231dd42b545858936157a0b2c321236a047e8ca839e820745243e340c7818e040a082d0f921ce198c12e410382064092063c11f200e010482f806b010a02042408199018e427c03290f30aea1a2423e88890f3a161486b81bf206e04140b281ed244a0ac412840c7818e43ca166c0ff21f1031e035914721fa047c8038041010a1204047905f00123dec7bc80670aea1a0423e85831102221c8b088bf102243ec25680c70d1e439c846919f0cbe00fc22b82cd099202e49008403054d204687e806b0012432c34c871b193a49743aa87f321cd1a162ba848b08f9157e32f91c522b2116208fc00901e6432a081c00901ce432a063c68f0cca4ac48cf8249107e091a046c671049100d61fd843d00170f4c1554009811a427c037800902061fcc08f4009801640942af9007018e023484f806f0fe6439c00490370abe401c01a800b204a3e9487e90f3211222048b085510d0a116487d864b0d1e12bc404c7510d691fce02384ab0109157e0059025011a427c7d290fd21e64224440916100de002481b8041010a040c25784ab21f6206487344558ce2091a081c00b011a402c84f40c781be43e2046c08d001240dc06390fb0abe01b483f90e7007a154408184af21f243cc761888122c2116422a864b0cbe13448469007008a1a9e14c82468207157c036800b020640922afd05f21e6002481b819d020a023400590250d1215d40f7816488ff22942ba831da322221215cc06d037a0202063c67d011a002c8128009206e0ae4846804520f6439c33882470532031a15cc67d00c20b7c7bb803b0ca611fc454823b04f20fb418e86a3117244649608251081e0ac415d82b905fe43f442f873f108243e407a828a88ff19f4736445b808a090a046c08d21f61244879408d811a047e873848521e5040e0428041018f036c803408d818e43e43a88481001640940308227001240dc023866320fe097435a806d200e19d4879905f011a00d422081050aea1fcc444847e818f122c87940098086002482f805f80da06e4040400982a6010c005902503de047c87c90f30b0615d400490fb095e4b7c045909f037e435c1c58359253a300a004d0f30aea054c2c1811f21f2002c81281ef033e) (ReplayFast.packedGroup 6 0x3ce244fc1db1c9109163f383cd07be0aac2e881d503a216fc0eb9187009e13f41228f391c923a3c26a82830d07076c5ab42458b7e17440eb81d5230e13f43f38045079a0f7c15586b90e2e227c71a8ddf0cae1a0c715919f0cea1a3c1228e40913f0a0c44f89e589aa310a44fc0ef1bfd1a0e15a868300b6227c12847e7879a0f7c15593c30fce0f341ef82ab03aa0f540eb8f0b13ca395c9e08e6b05aa08ac01484471dd64ee49d28e490e2e27dc4f3874d1c814e960e880a312a93bae72b81d112aa028c72240bf845602fa735cfed0ba2171c28a4e579cd64ef472249e59e161f9c1e683df055617440ea83d50b7e075c27e8447005208ac16a8fed1cae279473593cb1c8939ae13f82831d8d395e72b82b705663baa72bc5d10b8e16fc2e68e57056a39aa7f6c1d703a6035a785c7e7079a0f7c15585d103aa0f542df81d703a63c1c7168f0b1d664e9414284fd088e00a411582d51da6279415d80d71cb11f9e1e683df055617440ea85bf03ae1f9c7838e2d1fda3acc14293a5279213f29d2ceb3050a07540eb93c109aa4f2477b4fed879a0f7c15593c28fcf0f341ef82ab27860f541e683df05564e943f382d31fda17440ea85bf03ae4f2c14193c713ca00a422384fd2782135476c82b31cb54f2e7158e1f1c4e0acc14089e4a78f3fb414183cd07be0aac4d953c383aa075c9e147e79fda0f341ef82ab274a17442df850709f6141c0ea81d7278e0a0c9e093b909a6111c8c38ee11e8600a4044868900d218cc11c8471105612043f353c78a0e07540eb93c71c4e0a049e093b92793111c4d98028a78f141c0ea81d70452461c01493b9139d4f0e12382290c6200a29e0c1d503ae27b44f78028a7734ee426984cf1c694ee671e84d51e593fb61e683df055607540eb8e451fda00a41148ec704fe26ca7f6c3cd07be0aac9d28ee71c8a17442df844709fa3cd47a580390d1201a49dc8ec704fe197c4f791c509a220ac7ae91191fda141c73353a583aa075c11580290c624e9472293c1048e3b1a9e0c27f13694e962df85d1088e13f49d282810cb227bc9e08e351c7200fc9e18e410e4219ec24393c5910622a29e1c5bf0ba2111c27e828113de4f0471a84cf278638f29e0c281088e00dc26a84d31e5a4f0479893c38e6e1b2c4fb53c18502111c79486590e4219ec9dfc8a9277720b445d869ea74b18c422393bb050627bc26a82471d71279e1e683df0556391434c8e2d1c921d549d289e6a777091c71349e79c92391432683cd07be0aac71681d507aa075c71582d5056a27941408e27230e38d471c8069090e23a24f2c1d503ae279c4f28028a74b193438881d503ae08ac01484471c6a4eec9d293bd8502389a9ddc1d703aa19dc115824500524ee63188246848b075c0ea91871c6a00ac022804f1bbe388424f926b0d42155445f8e4d071a19bc9db81ab048a38c29dbc07b00ba38e29d2ce39090e14c44f5431d8ae60c7494b46d984464e92122c34104891b5636a86d90c914ed6225857ea76719a43338564a76308b411582d2812f17bc04b808f0ba60f3c0f44811828a20429d7c181030e00a29d6c4250c1a062427053ab884a05d40fa53a98c1a05dc0fb53a78c1a05dc270428d815e07aa144c28d07720a229d2c219041e2c9a9d1c21912b94e8626084fca73f43847eb848921d14ab639992aca73b04d41a8539b8c7a1dda125c66f04950b6e304851485af0b6c1e982d6a73318240b88580a72f04dc845538588024e129aad3550f754e560a980c103e14e4e09b8566a71b05ec0e353598bd6449a5ded38d26b22ef29c8c26505c623529c7c54702254e365de87e1041e321a9bac5ff08321e049ba538b80e646229c4c4190bfe1f1a9c3c4c701314e1609a81e291f71b2c28e88faa70719ac12353818bc21eea9bfc26521f54df692187baa6f70ddc03a9170a6f30b9499853778eba042a9bac15f0f9220a40f8537390be21041435371822a078a9b7c26505ca0a2a9b6c6d10bc21ef22d4c5e10b514dae2f59344a6d3130427a536786124d963b4832aa463095c91846d78db61b5c32453638ec6217281dc41b20754d860358086a6bf0fc43b487b8a65723ec39485ad2656234a9aec6f123554d6e0e2804123414d661068c72a6af1bc43e3535590c223da9a9d13b0f714d4621a91290f754d3e98f84d6a69b04f42b453498bd64d229a5c6cb09ad4d2640f9101009202a4093802886570fc419587b8a68f19b423853458c064d0e299861ea683150c089533f876610f299ed33905494cee88487b4a67319ac1245337826a0d3a99ac53f0afd4cce09e834ea6631bc447d527d8a9249f298cc62f26314cbe29091aaa65b1b2c47dc8fb0f8d4cae44784dca653181c88e52138d9636228a5c7810612484a195d14b06554c9e29f8564a64b050c8805213a4261f22991c7810f8946568ca84d6a64304740ee531f90ce23da98ec2730dbd4c6e028923aa63318f436f510588360e848825307809e090a980c66504894bfe2f581e8a5ef108c1b582dc9eef197c7bb52e38aa216948bc803d10f2306a8abc1af0aa200f48ab8458a5a71994948c045048d4a2e01f901322b249ea93ec049029e07440f085d2a22301c4888526d821a00a2911c68904a1042e0858314a2e701cc8b9505f8c1a13821e2c67d00b6499c9608309081e0b0442683c4a017)) (q (ReplayFast.packedGroup 6 0xde46ef8dff230e37bc80d882d1176075c0ea91871bde194c9208e0286f30de40768e3486f3063c0ea81d103ae461c0778e270ca600c41bc88bb117e20b41c6823b276e0c5c0cc81a1035a38947108051248d0de60eb81d5230e389c32992411c710d0e27592ac856f03b4463419d833a063a122c05d08f906761228801071a458445f819d2365091615b82450ca20d0c8b088bb255646cc72b92410cfa3c5c71c8f4f1eae3b7406c837922e6397a1a1c0330ca2206422c927b0a960d0c0768e30868703bc0e88e211c9a0d0c0a58199037601ec02c8e2491af07540e8804f02910ade1228ddf1bf60adc33c867d1c3649d46f942b7807219440ea81d10d4641ec45d8de722c220b422c927b1eee152c70b8def0686013c0a742458ca207540e882b70d4641ec45d88bf22c220b41c682451bbe379c01c8f7708b249ec6f7854b1c2e013c41bc349029d0ade33d883710020ada41bd16103390ade7018245806606dc07693b6833b19ec33c8e031eae4a943cc8f52831f38b415b82451e06038c41b818f045208ac7598ed30ca619f435188b913ca3bea0c7c18f11ae0f341ea843d0339235e1228f0301c6196441bc49b1e724afa0cec1d103a648140ea81d103ae01fc0148953042e27020c7ce2d03aa07440eb818f106e067474c88d71dd606fc73b81db1e1600a44b785751df53c2e0e889509dd70adc7164937888e12da46bce2d031e06742e385cd0afd20de1228f031c5a3c2c76992751e2220dc2488efa906f3b2c7758e56833b06f415b418f83aa074c0ce818f031a0dec2e69258833b07540eb8e9911ae06742238837005208ac769419d83aa16fc2e681d71dee4b1c73b85670aa2067449b893300514b1e0ea81d10b7e17340a4930b028d20de74c8065048a3c0c07188d7257e07540eb8447230e00a47598653122620dc77d52bf8902126c25091c99dee3bfc7a1c6691199235e12288d71c593c2e78584a7093637dc79cc0471ded3c2e33e8ecb1c5a1a8c775c8bb22c23bac15b48d79df63a6478181d10b8e173433d84910aea22942bf888122c23bac6fb81a111ae2a0425b846101462c22775c04700863bdc40c8e769d9719443298ef700a63aca72bc6790d4523362758470848b038c2e881d50b7e075c12288cd0052111c72b84f70c7e19843a086de9caf38b4122868301c619843a18e569d1f01747244e578d6a12bc15b4e49836e01ea4f2c22b1da601a434481d503a644648e588a508fa3a642b8819706ae4192466ce2d04520f341ef82a503a2220e4d980a112a11a0e0ea81d7258d09167168245056d161629486b4848b16140718ef7008a010c73b83cd07be0a9471681d10b7e17342a8856711063bfc8e484d10d060912441c6610b8e17343a184af0d6a1a3477d8f110afa12142b98db28b0b038c71683df079a014c15285848fcf0d6c62c45858b0a011c6fb84a901e23bfa2c2c0471bee16143a184eb0c59161677f84a30cb1038e3f380e31c5a16144418ef6913f1c4c34f4883808e0ada2c2c0e31c5a3c1c3f385d103a216fc2e6844d09aa13f42c282851d66013c73b85670aa21a0e0508b988b0b16fc2e8844d09fa038c7168f0709aa1f9c1e683df0556091415bc0ed1bed09160e88b570086076c73b40e38fce00ac1e683df055617442df80e31c8a091427e8f35056e383c02280431cae3b1c745868301ee3d742578f670aa21612341cf4b03a212145aa80a319a119660e98bbc856f038c0778e44848b391402380ed1c1d038e3f383cd07be0aac2e885bf048a038c15b88cd008e13f43418883113e3a3c2578f310cb23ca2441c28313c91a0e2df80470086174427e82b70506220c26a86831c923a02441c04711063a3e07b8f2c9107141c06e8e5a8cb31964390867b0922220a724c5d10b7e113424284fd19a1220e4418238919b1f9c12280e3079a0f7c15582b71192141c06e8de2919303dc703468383a21a0a15bc02b1bbe011c02280431c6a395c71388c91c821e947108e271c6a0f342df83db0b9a39341a9856d056d232632b8721115220b445d8e39090e19ec35048c781fa38f2071c0ef048a231c0718e1e918f03f42838e3c9187124c2518f42905f1b2c65c46f5918e21ec22b42b78aaa0c9c6594245848a1f9c01582b7105e227c1408659238a20ac46486f51c26011c79c46f585621ae438b86f50d02380c0238f28905f0f341ef82ab056217442df844d09fa20bc46686b90e2e39246ef88ad1186232495f8e029c9301144f3c0f31c4d233670980451d9520be32b802b05024714415882f1192231446689e51c91233635c87170dea22b4466489f913e014c0238dee913f37fc0228eb8856f09143f3802b113e395c15b8659238a20ac46482b101de392435c87170dea23363408e38913f091415881d503ae461c0778e49113e1ae438b8e390d02017437a847b110e233244fce35091238e215bc0ef1c4d091612289e703ae074c06e82b701ae378a15bc0ef048b0f341ef82ab0fce091444f8e57056d39ae02d913c856f0f341ef82ab056d279e1e683df05561f9c122889f1cae279c15bc1d103a63fb470f82b7169a08045e549e78b7e17443f3804709fa0f341ef82ab048a227c72b81d703a6279c11c882f118a22b406e80d71cb5279e02389e51d71227e72b8e490ba207442df8b35113e3a3c02884fd13ca) (q (ReplayFast.packedGroup 6 0x52402b8f351e9619ec3288229090207541e683db03ae074c745803d183621cc8e588a51d4e01b4014863104920d3c0de83a5031905267a5867b00ae3cd4846907b1d15051e02b80770d3212dc071405781be3d7473180df1eba038c2558e0f028e3a2c0d680571d8e19c402981d703aa461c0168f4b00ba12a47b3867b0902074c03d87ff071a44648e588bf048a229445985711d4e3dcc03a8ee720ca0d5c3f481c90321051e02b8ec700a6037c7ae80e30956383c0168f4b00ba12a47b3848103aa07440a3807b071a22fc4598f730ac620da0a3c05301be3d7407184ab1c1e07540e88199036e051c19f8f1e80af037c7ae80e30956383c0168e2d1d16014406f8f5d01c612ac707802d1c5a3a2c2548f670ca63d2c33d848103a205247b988b31176015c47e882d1d4e0664842823a829338b474580df1eba038c2558e0f09523d9c3298f4b03aa07442b18149033223f2716c0df1eba038c2558e0f09523d9c3298f4b035a23f2071c0e30cb238f4733806b1c5938f671e8f3501be3d7471c80db1c89398e71c8e449cb307bc5da4e2d9c5a3d2a71ec1d31c7a2ef2404c665101138f62428f4a9c571fc428a40e39c563d9c0718f3509361962071c0e31c1e396404240e39c563d9c0eb81d5088e3964014822b1dce19f471e80e300b6398c7338f4b092a3902731ce3d01b23912720c1d703a6390272cc1d71c563d9c0238e0f1c7a038c72281d31e9619ec24a805d01b2399c720c0d705620b1423d91931dcd38f67a58e2b1ece074c71e8bbc9c73013471c4e3d81be3d7424a84871c1e3cd40208e3989da47fa71ac48908f538ae7a581d3177a38ac716c4931c1d38ae83f84851e69389e95790249c430b7417f40df8ba2171c28b80df0a19387e7b9879b1ef1037e28b80df1e0e387c03580fb1c1d387e2e885c703ae074c70f80d681bf388406f8e450a2e0f7c1e682df054e17440e885bf03ae02ec05a804d09e9388606f8e450a2e17440ea85bf03ae012c71391871c41389e28b85d10b8e143406f8e45009607440eb8e271e0e0a6405a4e2780d603f47074e2189ea47fa626c5c7228e142a06fc0df01e2383a06fc0df1cce145c2e8809b0b8e01ac62680e31c3f0b2c2854e17893240f26fdc3772311377e3f4824919f70cfc2b44c4d83ae074c03580d6980731ec5a382031789279e2f283f70f752796422886c919b0e141ac8c4c8d03198435a456f8f1615f20ffcc03018a33ea0cec18f033a38b407680db1bee01ac72c419d81f203cc0738ddf00d6387a0c7c0e3033a07fc0c783d58cd2011c25588cc831f07fc0c783df079a0f542b7822904560a944d9868104fe27947f6850705a927961158e2b07aa4ec470f82b3136d1a060e8895104520284713456f833a063c4f2804513ce06744f283cd07be01141528dfb0086063c2b7827f1c4115be1e683df033a279402282a5008615bc0c781d103a61a0471a8e1700fe38c624d8bbc9c2f38d42df85cd0ace06a42a88aa89bf707440e98bb304022cd2340c27f0d0127960ea81d713ca00a268cc57514bd27960e9898103a208044a9456f8ade3904079818e8adf07fc0ce80e30ba20f7c2e383d50cc21d0c25786b50d161a3c16a8fed0a2907fe0ff856f1c7a23a40c7914701ba398a2b7c18f01ee063c0ff88e9228e15ba464c0a318851a0e02181c483ff07fc341818f01ee38e22b7c0eb1c3d07fe1e683df03fe0a94341818f01c603dc2e885c71c56389c4648e410ade142a464c48d260a402a3c2c6410dcd07fe2e885c70a1a1a0c0eb81d5230e17442df84f704520674022802903fe063c07b8e351c56120c344806903ae074c06b82b1248907fe0ce83cd03a20f540e98e391e5213444b4899903b607fc1018e811262289c0df843c8d07067407181d503a20f540eb81d30d0608a43358045005209244a9898103fe080c48a914513811a0e71e819d031e0f7c1e682a5011209fc34181d503ae26cc4da80288d0707440218e850d03076c59a4585864630f22b7c6610d761cbc3704343854a18b215bc1ab06422b5a0cec19d031e23240ce82b7031d06760ce8e310686063c07183df079a19843a18585054a27946ef86831c06384c34081d703aa461c6ff803907be0f5406e8de31fda0b5495883570ade1e7c70d456f8d6a12042b987851c2e1ea48468dfb0ade379a341ce1303ae07548c383df07aa1a3c34686831be60b5402782b51bce386c7018dff0b8e16fc2e6857d0ace15442b98d189da719847f186b49cbf00b40198e348b0b038c33087430c5a1b8431a85848687038c35d87330686397c33086e09d33124c24e8f289cbf0674718c18f1c8203bc705434381c606741ef83cd054a38c4399866b0686075c0ea918703a612dc5de4e4d8a0e0b4a718c68b01c61aec39983cd07be0a9433585850dbd38962a789d28687075c0ea918709020d0c86b8e0a868712041a1848921ae3d1a1a1c48121ae3cc20cec0e307be07541e681d7033a38947268e31230e0a941a14e319c62127c24a8f289c9b06740c784a7119323246ef4e25833a129c712818f1bbe384c6f7871b0cee194c9dd901a9c4b06740ea81d7230e3894718cdff090e380a712c1d703aa461c0c7849f01de38d21a1c6690685279607c818e91d317442e3850a918f01a44744379887a10cc0ed8b3c833b063c0ea81d7033a) (ReplayFast.packedGroup 6 0x3b1e20b93789d83120c95a4369890e0da275cc4af25bd025e0e880969c93016c7244e8f89263a3a289c65f0a253ace24c92809d5f126c9644ea789364bf274cc48724711b9600786e49d17105c9ab4deb8bde37aa6f1c4c11bc5157e33b855e9d0b193c72b418f8cba063a71ac05d1c693a062a393989cef14fc9c94c1b88024cda27fc4a709fd073e01e8c1a820f073c08344bf888612fa6fbc5ff1bed37ce2098df29cdb00fc8124e6780d2488a731c5dd26bd397e24e92a49cb700f48f74e5383764dea722c3f526d939062f793249c7b107c8f04e39a27646f2449c1d11125389e1fe81e69c3718446f7445580a61152709c4ad25e9383e20f93a69c0f188c19d82a49bff44040f4808f22d537de20c87c49be717ec9914def885203540fe4deb8286379e3ba85689bc74a8c27b48e788064d222d7c78d07110d7e88387c70f8616bc1af885e91572ef42168804911316dc2e0887d8eea4d3241bc175084a0e12402d10f17791fb65c480a31b111e76039921c86d300cc32888fd0cf619449208033117622e48b091cb08b21634122436786d20ef41b34685877616d232cc0310ca623f22e8c05b24cd171e8b0882d0fd9157e3268ec089e700fc32f845883af17b426082cc833b01b408481b90325063e193823a828f4bbc12840eb8a524922071c35904a502f627586de80af02f4071818f1c0e37dc02b80eb1bc5015e0ce805703ae00340a380bd01c6075c70180711bd601cc6f9868900aa37dc02b8e0709164a0c34288ab1c26222470d879d0d22488c158883683af02f4071819d03a64894158818f1c0e075c6f98e03091634620ebc5d1031f02f4071819d00ae074427781471c7202ec01580490096380c6ff82791bce37bc242855e81c7391402b81d103ae038c24085c7031e051c8ff80b51c821324279827911ce20142e88658900b39140eb81d10b8e063c05a827900ae47fc27984c91c82038c24081d3100a48941588e0f11d2389a402c5c7031e391402b8e4101c612048ff84f311ce075c0e880b504f213240a3865990fa23a440245c781c6120472280570b8e1734037806b00da15fc0ce865923fe39042798e3d04bd038e071819c9c7b075c0e880b504f247fc26480571c82239c4748e3c81c73914071808491d3197c47440e39c8a015c0a380e2989b065c0e245d18ba23132722c00d0082063a720c1d103ae0a8c05a4e3d9e523b648f38e5a9c4f3ca468c8ed89c1f17442e385bf0b9a3af47578d1980d238f2474c03f1c81239e7598ef7007e3912461c06911cd21f679680eb1cb5201604480eb1ca5123e01f865f238902f602b8805017a21f474c8e2d118511ce3a186de817b201405e8d19033902f62e885c70a1602f402b887d033a198435d872f08e601dc0e9844d09662ef2239d2031e510b4633086de817b067402b887d100a0b4405e8031091e11cc07e808888e70f7c02b40bd806200cc0e881d71c5a397c75c84ef01790b464028057033a051c474819d091e015c43e86610b8e1aec39786df0dc2132427782a308e6492416880fd1dc2389c70742d183ae074c168807301ad11ce03b80fd08e5387e00e91f2891f015c70f848e9c8b015c0e881d7016e02d4264827905463acc32f8e4188ae45648e24e1f9c8201dc259819d00ae201470f4e4180ae201432cc1470339123e4028efb091e1962716c4a91e85123e2408489091e4722402c00d031e013407c8ef7093a03e477d800d031e012407c8e7700963acc0268ef7005621f402e81ab0f563bca0d5ce2d035620144194e3d8d124912716c65f1cd921f643e84a710fa067402b848106761274798487d90fa03e47814e1f89e647fa68cc14700ad21f60ce80f91df6017402b81d103ae346402b81d103ae387c05b8147016a13242798eff04f20a8c77b91bb1d6621f43fa88a89c3f19ec0e8804b1d66387c0268ef71d9619ec7bd4e1f817609e445491cd08f5383e27784f31e593466015803300623bdc75984f3017b0a8c05e48d78ca2115a41bc6bb0f961cc4387480789d6188a1efc04b07bd1fa602780de8e8b014c06f46818e8a1a3c34043df8cd60a8c123414f829e080c1088972829f25841028a32829307440e981491326085c4a74149840208344b0414789de47fa071c5d10b8e46fa06fc29b2705015e07180df1eba05247078f4b095e3d9c02b8f35028e3b1c32f8481210e038c06f8f5d0292383c7a584af1ece015c79a81471d8e197c01f848103aa074422c8c1b0a963a2c021814f062e144a0a4cf4b00ba015c79a81471d8e00fc071848102923a9c0d0807b01c601dc02b84b71e963cd424088010ffe45848e592a5202e387a0a4c0e300ee015c25b80e11cce01c40a48f4b00ba038c24086371dce1a247204149828e038c06f8f5d07be0f340e882a7031e14a405d4147828e0114707804b01da39120a3c149211a038c24081471ece037c7ae8f4b095e383c02e81491d1606b402b8f350aa21e6c18e80088293037c7ae80e3028e3d9c2578e0f1e96015c79a866509020f341ed8f73254a21cc8e590171ef2052412487a3069d052607180df1eba3d2c2578e0f0902015c79a8f73254a21f4403805d0066427c7248f1e828f08a402b8f3501c607542e385bf0b9a075c0a38e0f1e9605247b985650a9e1fa446b807d037200a475393b51a311fa607181471c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x51a61f587baa8cf013491054658f0e15142be54639f6212447d654618f0e1e3c36b417386ea05cc014545f8a8e044c1ee85d2a8bb09941f687e49e171b74785545b8ed230a23dec3f10f795166007801f0299457e05681ea8f6f24143db831fa2be1f9418f8286a4731b341fa8905247216ac3dd5447a29a1aeca23523984ca0fd48af87e5063248e283fc75b0eed37166e286cb20fd37166e28ce6a8af18440e8913f0be2224c260913925e94bc628392f0a8ab19ac36f54538042006c06b53fb87860c1c9fd82bca8a31e2c93c544f8f1a1f3a3afc75f0a8e0c52194c309065140a62db90288f93108c477416b8ed2177408d832a82cf17ec3e4400582d600140b3544d87e23bfa99fc41f267d512e02080b6a8931b2c99554478c561c3aa22c1592421510e1888388a8831e04438543f89261a2484e4795884e1e528a5c40f0de217ec8a5521188261e049088df2a87b0a943359438a87719941245439808a092296ac17d25a950de33282a8a6cb179408e9364811b014c04654358022006404054338ee21922a18c44b088e1592384c04b00920d2a381c7030e114db6a14936d017150be1f4828aa85b1af428a542b869e013c1a65429802e003405c54278046005405a542580824b7aa11c5ed09fa17242b65421880243caa0fd40b008a0d2a879c13521e64e12a0ec4db263e16a2991d32318f506560208195010937163688dc4898709d405584c284fb09f43db541b889a137aa0cc45509f14bbe30492eea2cf11748b354178cce1b82a0ac07505ad504e13a9386a82308b411582d4898b1314166540f87ea0bc436688cb281b490c3db540b86964fd412354098cd61b823e4c7810f91501e18587730ede3bca953c7b3254d5016382870b0c91500e0c2817f00515006918807505a53d4e3d88f52a7ff01240258350a46348c416c428d8be2100414653fd8a8e174a97ac611226e4bd29fdc24d07093fb6720840103a217c498b88930dca3fb476c53f98de23dc2879d3f521e60d2a9fbc5a924864fba9fac34b0cde0d3a97ec61125f94fce200813f06a2012c0f153f1869a0f8c1188263050d4fbe05286d105114fb61328e44a7cb4f943dd42bf882e212415f53eb82620d3a9f4c4170de20b029f3c41f221d4f962d387c6a25b107c8964e4587ea39149218ee0a7c7103c20b8d86a7c3184488e512d818244b29efc41f22894f763ef82fea7b7172c2de8566a7b3184c89b532b8a420bac20b86f1265505ce0b9929ca4631c2c95882d29e6b05e4918432f9e6a31ea151c2a303d50a561ff832f05294d261ff823f26914f5e349870ea7ab170c9e9c0a901314f463ba9184a79f0dd494e47618a8a1e1c3b787608d7f1afc32453cd8f423c7a9e5c52109b90a5614a83e2a79318449e3c4e100e2443a9e1c3ff027e02b40f153c1810222dc02181e2a77b23b49dcd1071be54ede2e084e0a76b0dd40fa53b18b6e16ec28a53a5898214529ccc6090a154e0e0208082a70315242e94335866a0f8a8cfc175233e20da963c61109c24b1c887519f87121a548cf807303e94dee185878d070d4de6036819286cf215c1b3536d8022064a9afc2d905a61a4c9abc06f25614d3624086a2a25717ec7454ecb885244aa36dc6db1d954d2605682a4a66f054c27041438bde050a6f5c53f1bd54c9630686b30a6212e42588047010201b406892efa45615fa933c30b24ce20fc3d892eea6174c2c0c95323955a0e5c637530b861a04241a547958f2a1f3a923c8470a36491a97ec3d1061a4bd61ba910ea5df0c2c41f84230f663bca970c17703894b263ba813d06a13bae1ff8eeb06954b1e0b6837484ef09dc35f52bf8ec6479a957c06b00e2070a956c17b0b054a9628d8125889e136a090c12500060482951c5b90b9213f2940c22f2079386e0bb8e1aa4eb1ecc13983e2a4cf0ffc12087730699491e227886709b50afe1af82be84b705cc12d524580d6021291cc6cd04ca0a1a805c0b32015489e120877306a1488e0b6934086eb03441ba521d839246868d081c4a40714fc92851ff920a1eea8f9c0d325c147be0ea830d2255435e06790d6a3cf08fc09c8350851b04fc14651cd8a6e49fa8e4d225001a48828dec2ad0e920a928ddc613223946b6096813f00513cb62f68f2ca327100491351738812102c5f4515985ce0bcc693512f8d2601d48cf50d7819200a2843c4b909d612da842c4e12272064a3b0c30f0ec141fe3668cd88d7f131435f503d861a00a2812ce411b4140662f6845d1e061592805c5f103d53fb609680289ee70b547b982d89ecf44047b381e89ef744fc80c83e29ef3102c2038c049eef012c45a4f5788123d5a7b9c07325613d9e02480b89ebb07a4880804924413d5e2038cfc9ea70c3c1f14f4f888e12c27a5ceeb06a53d0e224850a9e530ffc7944f39803e064a79ac2e718a93cc603791889e5b117427a4f29854e0cbc1f14f1f8c2610b43e74f178bba44ba0a1c14303d51c2638486489bff17bc6ff4ee18da23b82788c52923593c2e20180b305551a9e02586a69c8310047204f078d9614848848efe9e07172427a4eff8d964e0277dc13d0ad53bde22e856a9de719243c48259070d3bae1ec82ac9dcf0aa4156826f06051e263c487910c913b86052828a9dbb1bdc37d86489db310048804ecb87fe0bdc120826f054d1be637c86fd0c91) (ReplayFast.packedGroup 6 0x39941eb85c503fa1ecc3d783dd0b9654d439f870f06061a441d6838f1ede161c78e857906b607faa9ac5c50b9e1452715d53300d612042e785c50cca38aa466d53300d61714036806f0b9e54d446694a58d161452466c3d707c20b4c2e281fd1cca3c147728ea5056623341d681ef294923367528ee507ae0f744668f1caa6b0f5c1f0953300d601bc169801d0f661ec411486490cca09047829145187d54ce0228481010954c6250848b1e9113ee2e785bd0e8a3ddc27d52b9a57222ea8d1c573239d02f63d992870c421c44a98953323463d8405e8f70aa671ecc78480bd1e0154c639287191e19407e02e901ea5531ec43d7869507061e5a017c04f005d47d63d987110e4a1c8470480bd1c2113fe89e805b1dfa4aa478791f50ce21ec41a087770ac613fc73c513d91724c0c77e483d9dca016c7828f6b227a20f44438ec31e9154be4618e6500e204248c3808f01da390a025c04b05324882a04c74b281154b6038889ca56b125402d92b4aa571ecc3d7870f0562346226ac4d508ad50263d9829b28113f8624f8fe0aa53125424f8f2a913f193444f5527aa4e38042498f2aaa4f121424e8e04aa4b124478c4c038db2300aa91c78f0af91236a91848d09323caaa91cf45090e3cbaa90c49109363caaa8fcec31eb1547677180691e89546e3d987b10452111c3388648aa3319542a784cf08a5545e33d867d1dbd54567a683d51e89544e7a48f3309123832a88c6510c9e3cf2a87c66d29d9543632884872481542e1fe81e2aa13153c32d876aaa0f1a2c39a86b4828f19f40a3550589c22ef2a81c607083e13828c1c4c12305216e2ba800490b3528ca3c462780da010c475462586b20e6c42c862722321892313c85b10b2236488c8626a35f46bc83251ed937a26fc1c989ba9eef0a6422a4c6d85323dda456c68923d91bd626a80390dea22b2313c76b0c4e31b28f5d1eb047554060cf8f9c847b00fc11e54ff91fe24144f354fd872e2a92a7dc397155d53e62f684fca9ef3eac2428faca9eb3edc2428fb89b7733743688dba8523172c14850f7a1ee153c87154f38bda1592a78cb49040a2f1aa77c41b075210f271cc3e705de1b3471c54ed8bce4432a75c00f001a01fca485299a7661b7c3d99298a88b0c24a2254318a5e46daa09d1650db14e4e1c98434a6f71ab425842a3883207c214ac1d1052a16f41515355874a4dea747c5ef27251b960188e8e88230744372415f8822057a911c12b2445063e01d818e8e0b0334a0942778e0a09da44ec06911390d7e209835ea5030fac9aa4353880246b49408352a4db104c67b489b8f2615f2408c7752862204444d926d0ad54aee30492ba9a03103420484071a0153a6318863f0dcd539e1a694e5a2360d2a964c3f50f71053e30a814e933b1e5c3d6494f87624b22094c1291339053e0a789930436253a288c5c50b9e1442a71c6090afd52662e09498861f08bc18746bf809a11c2187c3d9061e1afaa70c8170af9537e7db84871f71433e867848921a15376a6e8c830b123212a6ec5950b1e32527a5cf4b08dd536e11194d9843e2a8aa6bc86b08690a8e1ff833f0545535600f80110171533611494cca9a715cc23b54d18b8a173c28553eb87f247da0a2c3ff27d60d341a8822f028a4bf29f5c3ff01a2032c114823f06ea4a049f541438802050a48ac91504422702a67d1ad2201533611682a6a99706c455254c9a7fe4882a63c6c100ad26762a3899ca98b53145a982e71699531617682e316c9530e24e928aa983188c23687eb0cda0d42a5fc21f043229d26cfcb950146367257acaf515e616446cf4af58b2e162457a4f4b80a63d2aa5ec219041e2c829c0c21f041e2a228e0c04d03c53e267c491c101ea03fc7c2430d861a0f741879380a97717c427a47858c661e12a5cc66b25212676186899c869311542b383490ac952de1118219171152d61118219167952ce4db82e113654aee95d850aa96319a42365015837e06f480a54af808a4912989c7af06164c4aa56c21916fd52ae09c812906e93d2e1ff804d00a23d2aa54c21712a1529e0bb857e987f525c61f503da27e40f41f14c3f989e0b8c61f54a597760b9c5da54a38446083c5dd54a1a72230324c3c9990b52261aa4fc615241952762dc8112a9372ed41708bb2a933172428a549785da0b9c61d4f39802e3ce2a4acab528672b149c88af082bf17f40af81f08edb1db4a194843a6de210c745549387e25232a48d1690391523e745948da2923bfaa45d1490f754e6e333939b0dbd522669d820d17ed521e0bc825707155216925930703c551f61f8932e9cef17bc73b41ab806606aaa29d45328fa1922a41c04103913fe66378c63072631ea7ddc5ef0acd3ebe056813303c53e268e08f8901e63eba7c3cfbb01ea03ec7c34fbb9ff203b47dd497192e2085c5185379a86a4de2a40c045010151fe00f801901ad51f670f802301ad1d763ae8314a6430fbc2ef9320a8f716e492c547998f651de1068bc4a8db17c4099946c90df21bc6f9512987d60e4c731912923a94cde9088611266d4cce3ba9332a8eb490c144547397d208045b6514b84ca452aa38c15f242151be0bd806b038d070602081c0a017100c80550e7a206353213dc41f013d059e209816684cf0fb413d83230632439a04ec267013a0a2aa36c0af03c951ae678839319f9)) (q (ReplayFast.packedGroup 6 0x1acc64c44d58072135232dd08d1ec6196c0ff87b307be19ac36f8e3f0e2200e43a08f5b0cf64ae4350433f86f2423406c8e5d0f6621e426784d1067e199422886df0e5e5342228c66503fe1ecc3d882291eea391c3538f091c4a1924347868b1dd24a0c7b8433f89a2133c0ff833f1552320c2288c951a32390c6f0805d1d82543268cc3df1e423da42398e10992b07fc2e283d718db189ca824aa981b212c219fd08d01b207fc401833f0cd63dd44dc88fd0969299e79289cf0f661ec41eb83dd04521994324868f0d1a0e1c7778f8106b631aa43cc0d91cba273c0ff8c810f661ec411484b10cca2b9a1bcc0d91cba07fc743887919024f6c1bc8c8d0966153c8d48e9090f3133c2688e8d07be388a1bcc0d903fe0f3c1ee822927b60de4337866527ea3a4425889b886f31ecc3d885c50b960de42be8e930ae627546428875a6f619221bcc8750aea0de47378689102e39ca43ad3db0f661ec42e285cb10ea15fc40b8e7310f222b47448887117e43f243cc7b30f621a3432489d30f36153c748487593aa3214324868d09610de63d887af0ae215d473788171ce601a423d919d110e0d5c45f879721fa1a3474441cf8d663d3a06cc1ff039e19ec06c908d06f246cc83d88b92396229473788751d26205c7618e7290eb19ec8d1437981b219bc3d8908d27b61ddc1a083cf03fe39fc78a81af062e073c33d85bd22020de479b9287117a462c8bc839f0446168c3cc85731e7d0de678a83cf07ae0f7ca048e3706f23be206cc1cf0cf603640ff87b10b7a1ebc2e582290aca544443c8f3d0d4622e445e91cb2316229474f8a670aa639fc43a84b71c0226e480b8245062e0cfc79f85710b1a3c544e0839b0c56477a533cf3d0b9616f42b281ff079e0f7464184b710ea39fc5548a671e292aa60de81a9155121e60e783690cf607fc43c854f0aa23864748887523663aac45c91cb114921e60e781ff0cf645fc74c41cf81b207fc2e285bd0b963ccc43c85651eda153c64184b7039e31b443a857f1d4a15d464a4c6d9e3a3db41e783dd1d12299e1a7832518c121e606c81ff0f6219bc84693db0eee0c5c1a0887894bf19bc846834127b61dda43ccf331d123c742a881230f323dba091c1af0ae6048c18e487580da06e4a4041cf8cb607fc47e8e89039e21e48bc8a5f1d4a15d443a4a5f808a0ae2003c573000e0c7223fc1a308fd1cfe39f82c69383472c3d987b11392192434a8ec31db526e6641876918b923f6022833f037e50d40a6487f8b8a0f5ca824811870e471a163c7b30f5e0b1c9eb48099c2250246fc4803809e4222252c3cf07ae10f2239c033036223f206cc4a501b211cc2e285cb0ef215f433287b30f6216f411486b30d5a192470f8023002a50ec40888031df215cc52f85510a9e39e48468f0e900720241d783cf07ae10f4404447381b21294239866503fe1ecc3d882290d661ab43248e1f002a50ec401879f1e7d200e019879f100520264f082f31381200e18b805d10124ac41ab83a51e4e06dc1cd880300f5202678983e107ae3bc44f0952b05d60b544dc40d998da1d44a0484a508e619940ff87b30f6216f411486ad0c92387c0118015048e50ec14c881113c221fc40480d90d96273a06ccf711c8e141c06c8e6890ff1ebc52d8a670d963cdc2a8854f1d1a42347ba48098dd61bc42e785c50a2a18dc68c89ce894b07fc3d784a5101250243a88c6d10fe322c6448c810de234663658d191dd120263328e6503fe0f841eb87af101221fc6f3c2d519f7322c64486f118a1202633281ff0f661ec411489c90d521922252c4730cca399479d803300ba07fc5de80f91e1a50243a888091ee219d432b916508f60bfc440829922c21354725447399f6199425284730e8650242948df90cca07fc1f083d71cca21fc70a8df505aa36ce15a8c50894b33ec2528e1099f719942e785c5095e3994a578514894b380432b84a519f61e7c70e4cfb9c32380433281ff0f661ec42e285bd0b9608a43bc85650afa153c2b98db314be2b9e3568648894b38040ff908d1bd21ea43cd8dfd1c3a15cc8ab44738f6611ca0ffccfb094a546c346868f011a0c5c240815503fe17141eb83dd0b96379c84f813d070e15f487c8ae709263872573c4931bfa37d42b981b506b62b9a87cce051eb23b7c78c88e38366238a732c68b21f131b672e85cf0b7a502463684fc9cbb173c2de84f707be13d272cce591c0a128c7a24e598926122c7044de78b7a172c6f34cfb99f607fc715ce0d09263d2267dc1ff119b129c42dc4911c0915e6a948e05090e3802252c1ff2a4d0ace2528e09092a3d120ffc04503fe50ec04682b32a423d22159c1ff011a0f5ca99806b0b8a01b40fe806f0af212141598e9e8af307fc04680452876090ca99806b053215e42438e6501b6390a2bcd5211e6507fea99806b0b8a173c0ff850c85a713ec31141ff890207fc04542b387ae0f841698edb1cba3be41598e5883ff54cc03585c5003a1ecc2e787b1045207fc2bc8f490cca52943244579aa6601b4750806f1dbe01ac7308199062e17141eb83dd2a2e15e40fe839106b20e145dc80c5236107fe24881fe8af312042de85cb2a4254940aa91a919f507fea99806b00da01bc02a88cd1c5639947728ea503fe0ac42bc83b11e3915e6344819906b2095441d835503de216a0ffcea51dca) (ReplayFast.packedGroup 6 0x4747ac8edf1eaa47e41a08f1881b300e428b8e5d007a07fc11480dd0cca3cac06c80f71e9a133ca6887b30f621a2c324824314ad03de01c85171cba1d0408c40d9807a036477e80390a2e3974388872302323d3206cc0dd007a381496982791e56199401c85171cba07fc3d985cf0b8a1ebc11480d90d4e3d3471d8657099e135443b88c5067e1c4438a80f71ea10cfe3d987b10da63d44345873914ae192206ec039007a381406e80f51c7509062e785c5237d037606e80450072145c72e85bd0481037601c803d1e563d242288f4d099e011428b8e5d03fe0f3c2de82291dfa037471d83791dbe3acc4e78e6100d60cfa1bcc0390a2e534401c85170535037638f86510dea03741bc8f51228e3982228c03d1e56194401c85171cba07fc1ef80d9023238ec77e871124b6458445d80dd1cc20de48a38f510cee1a721bcd5171c2d0ae615c9518867f023c90080810052049c88042b9a2c222ec986403985720cfc01e8f490f5600e208ec6750d161a343478f511eb23b7c35c8757044e22ba01cc03d023a1ab401e811d0cca00e40ff87b30f6208a4324845113c21b2c29489ce823b19940ff87b30f6208a408e83499e320f5c1ee868d0d1e3d644088ede857300f47958349067e0de401c84d30e421c44326803d03fe16f43d785cb1c0a3d4477e80450e7e3b7ca8b85551e32114c21d82b90aca1f8c75088fd0c2a067c9718e828aab4a3c83d8ea100be3a0a269c03d03fe16f42e58f510c4222ec8b088191d0642347aa85650a9e1cec64c437986920cfc01e8f5106f200f47a880770d3207fc25b873b19110de601980390c9a00f40ff87b30f5e1c443908efd0e7e3b7ca8b805b06f23c643438f590d221c3c15881b721390de601e81ff08a60dcc7aa4349867e0de41a444538f62297a1a4c0390e26193401e81ff0b7a172c7958efd0abe22ec8b084d5103238ec7418299211a492c1a48f550a9e114c368875319b90de601e81ff1e564aac45d916106f203e47024379807a3cac1bc84d31032423474144d39e323cac16f83cf07ae16f42e58f550aca10f42a7843318ed0de601e8f2b03fe16f42e591a91eaa396c741856511f900e601e8f2b1e9a0f7c71d803906f23d24a048efd09a63d440ff92ab1176458446b84c90e8e0462269c3df1c7600e41bc8f490ca2502477e81ff0e66046426488d722c222ec06e8e61228e43fc76f4379a8123bf41ef8e3b0cd61d0c1bc80ef1c090de60ff83e107ae1ebc02284af1d7239946f38f5086e749ec8a791b2867f00f47a242c7917643fa14dc5cf0b8a0cfa121c6b31485090614c8e1f0486449c05d41198f66515207bc68b0e1e0b2c28640df8b9e483a06cc7b30cd60a6c373403d81b200f479780df01fe3be206fc03d01be38dc1ef8f37048239fc02780d91cba0a6443c865a81bf00f408c8f33048239fc02780d91e5e397407b8ef901be3cdc269871f19221cf4a6840f7807a036407b8f2e823300f406c8e5d03fe1ecc114866502323cdc22886de8483036401e8f2f1cba1ecc1208f3707be19ac3738e37053603dc77c4241822a036401e8f2f1cba07fc3d987b10f5e08a436081191e6619ec326871f0d4222e41b989c91902322436884d3188238dc14c8755048227048f48f3f058e3b6a120c1ff0b7a172c33782410ada26e479e437382322aa219fd1470a190b1e8e591190882089c83288ad0efe1e0445786c51925046606c81ff0452199408c87b30f62272432482478d16534208cc66501b200f479781ff0f661ec4114845102321c543918f3b1df21a2c163952b1db5046635989e115cd00f606c8e5d03fe1ecc3d88229023200f43328247099e34646404247807a199408c833f022a036472e81ff0452091c9ed87b10eee1e6c3d483171eca3c6c2a88122848f04543d987b10b7a172c2b68f63192a155468c89d30d9619243558c98807b046419f803d022a036472e81ff0b7a172c123866f0ada0de433d83731ec6155464686cb24d50dce1b9914f1c9d0de67ad8f6d099e155464642478232195c19f803d01b2397422081ff0f661ec43d78229048e0de47ad84cf139e272c649845719221b0c32488730e2a19d488c8f6b115e47a43488ee51ede1df48324379848e046406c8e5d06f2133c38f8c9086f3046432b80d903fe21d43538e3f06f2135243ac247023203640ff8f010e4212c46444247867e07fc38888750e22046432b833f007a036472e81ff0f6208a47ad84cf1902273c22b84b510ee0114462824704f21b4c76e8f6a82330cfc06c8e5d03fe1ecc11481191ebe19ac36f871108a23d6c43ac67b25b111463d987b108a1046619f811501b207fc3d987b104524f6c08c866f0aa2320c4e9887488a31aa4359811d9392192208cc33f022a4f6c06c81ff02321a6425885511905046619f811527b6036472e81ff023238942aa8c8313a612c422887b30f6208a41ef866b1c86192435586de823304541e785bd013613440f58c8d1682155408e81191eda317c55383b114cd39a68f494d086f3458445d950c867f16f42e58379211a159419f4e4f8cf61c7c92e4e259eea0f7c7274e1f8532493268cc9cf15cd32562a78c828cb7036472e81ff0d4e0a6433284b519021b44620433f867e196c1bc48798486493409a80ba8cb7036472e865b1ebe42347b181ff0a9e320c64684b10d96))) (q (q (ReplayFast.packedGroup 6 0xd3c34c8f1b0cea22ec45c88d923961dac3ab8f650d2a3d14771951d08fe094c46388ad1d460d5c7808571033a12e416940f7807200f4019808d062e546c338845503fe16f42e5834110063d8c2b48e872022154c27d8f0100a63d6c32780811ec21c6c93f83b103522c4a040c6930d223d14a8e80f71ec9014e01e811d006500f6019808d007a19c402993d0807b00cc01e8671100616f42e5856900a6461201ec033007a014c3389184807b00cca8d808d062e07fc2a5803d095612a40408dfd1e3a3c9478c864f00ba03dc79386951dae4ad445940dd914a3a72040c033007a117425484ab079e02341ee834f026204f48c9854b2a3619d40ff80810d221a5406e811904ba38647028e151bea193c23f88c31bda54b46f2425d8f5e06dc5538ab114ea1e443c783f715422aac3a98df3291a2aba08cc0332a361a5434883cf011a0f741a7867503fe38347a48f6b1dca11fca978ea481bb00cca8d80810d2a1a4401e84a9095607fc06e883d1c190376019803d0956546c04086950d2219d433881ff01ba02f445c911902323b7c7a88e6b1df90466019951b0cea07fc80f40dd81ba3812040c033007a12a404040879c3a15cc702403d806602341e783dd069e04f4a8d867108aa07fc1f0880704ba0aac0458087007a0a548cd803308aa201c1f083cf0ce20974155808b03fe532c3a980332a361a4422a880707c20f3c338825d05560b7c0ff88090232385214ac3cf07ba0d3c09e808b007a3c848cd86910ea63c8c08cc7131911021e019808d079e0f741a7813d08aa201c1f0867104ba0aac045951b0cea0c5c0ff868b0d1a1a3c3a880871bfa3c647908f231e4e3b5c22086b9202e089c4408f250caa1d5c458408787ba0f5c346868f070e1ebc043833f18d22a9467d839705ea31ca043c5c50b9615f46fa8e1d1c0a0d6c2b98d6e807b0f3c1ee834f027a3c74a658e0c807300cca8d80390a2e046201cc03d0072021c34c80330103466c046403d8072020401986710b7a172c8d4803c848f3d342b980088073145c0198671088e1ecc3d88e690071090e30f87e282873d442b98f7e81b33bf42b98f128073145ca6885c5006619c42e5951b0d2215f428b901109f6021c34c803908aa03641238243211a200c3d640d9806619c4040951b0d22145c80884fb010e00e433a808d062e115422381ff0f6208a40a191a906f23b7406c42478b8a00cc04085cb0afa145c80884fb010e00e422a81ff07ae0f742a68553048e46a41c38379052a1b747a68f211dd24a6c00443799dfa3bd476a929b1e250a563d78725193a31c46518df322921ed2121ce831cf23a341218e92848f3d547ba8f0f1f02090e36e872508a1050e0a18f751e1e1b7406c41438c9e050c39280d90d3a1b7445c8f4d1dd200248e58069252d050e77e8ed51e2601a407bc757252e47f43b540d98e4a3262043c081007200cca8d808d0ce2115422385c507ae16f42e58087095a3da47a483df0e8a390c06c91a910060a547b685691d1240442a986dd01ee050c3488f6f0afa15cc0ed8ba282873b9478283e107ae0b547b5871d056a347207bc5170f661ec473440d9810200cc04384ad00723da43a28f051e92145ca8d8671088e07fc3d987b11e3a03dc7348ee4810f0204019808d00a6055406c85170b9e17140a1813d010d050e1e783dd0eea0d3a07bd29b25063dbc3488f6a81b300cc0aa8623010219c42e591a901ed021e8df80868103020470280d9010200e401987451e99020601c803301023ddc3a28e1101e2391a040c5170f6600cc22387b10ce239a4019951b0ce2020406c8df923ea1c74706868b1c290206019951b0102036428b82471c1902060ff808101b203766fc8df52506385206cc03901fa03c478483df1c5d020604080d901fa3b5206cc03300ba546c34881ff01fa3c4c47084ff1de90206019951b0d2202340ff8df51c3a01a44708dfd068238649828e848073145c019951b0cea07fc2e785c501ba050c01c8e0d0e3e1934702850b0d2620546fa40398066115436083e1079e03641558517007200cca8d808d00a6111c2e785c507ba172c114850d0e1601ac04780d70102461ca55825b0225050e0198517023b091ca8d40d98a2e00cca8d82470a2e17142de861f006602347bb851709f640440a182d32a360f3c2e283d707ba036425c933323361e443c7948126f201ac0fe8a8282331a44a6840dd8d82145c019951b00ee037408c82d30d5612e208cc0330a2e546c12380330a2e19c422387b104523b743aa40dd80ee145c019951b01ba04741bc824309720462228c57319390de639187151e0a1a2c786433f8d161a343478f7f1e46238c776411d8066145c169951b023a090e3458038823b01dc25c40dd8e3e037408cc1ff191103de40188ce81bb1a6403b851709710366019867100a616f42e58dde807b200c2b440398a2e5342019c0d900ee00e428b8e5d007a07fc7958033096a03747a683df1c76134464040dd807a3cac01980390a2e036403b84b51cba07fc2678c808067036401e8f2b006601dc01c85171cba07fc3d987b10452199407b8f4d0cae133c22b8877118a037413c81191ea21a2c32484b31485046638a86d281bb00f4795803901ee3d3426780d9006607fc32b845710e64464332843f0f661ec41149301116a0054324868d0d1e) (ReplayFast.packedGroup 6 0x107c06b41498bde07440aa80b713ba18840a48647004e005430241558d0e001c0aa93ab0a0a44720aac6871c1e190c05b89dd0c7e18c4371854d284e1f7c37086710bb20f3422488ff04320552371c0b713ba1a1c70786c593aa16244e946b98432254a343c0b70d0e2772335c3ad2739121e12e802327623d9a224c9050891001e3ef866b000d11263dd89e707ea25520e7c3fd2075001e05b89dd000e1b14003801d002a111c35c94e921d6438c04281cf09123f620e7ca4313d6005401180b9246d001e22384b10c7e18c43ef86e3039e120422384b325a602241e690eb21c61eac3d2879f0cbe435487b8009036a001a157c6cf1d8d073e05b89dd039e196a0a4c25d29a2171412e84490a2a1ebc05b8487024227740a482478a2e14a44f58a4f149617dc3668ec7177a45945004149816e121c31f86310dc2091c090825d0c72111c37a83cd02923d3479b8f690a7224dc1578e9900d23ba2243c5310a5a04844f582470c7e18c437386f514861b44243436b80661c4a123c36b0c7e18c43a686e1048e14a41e647139d76153c76742478b8a112c3cf857d048e27521b5c74d06d5121e2238f371e9a09747b484870ea6052237ac015004602e236ec03301120a0478046a187c21a8235cc9cf0da226d212ec25d0d1b02dc4ee425d84461ae436e825d0d191b763ef868c8d27087c10c890a8493107c0e98631002a1a4c13782a71e520922369c3a711c91b1628f852314851ae639d868c8d5b194401f893a8d57522c9c446718892111ca7c466b8c7e18c422484470ce219aa350c033054d15e62bc95128d3b17dc2fc89b08d2700cc1f083cf05ea0a9a348c20f13611a3631c863f0c861c3c05b89dd22ca1a1e10789808abf088c2af46718dc252ea335c63f0c62111ca1386e109f1196e293851f14ad19561fe843c8c8702dc09889dc8c43083c10f8910826304c411187d50abf083c4c941318abe1f5411181308abf074c2af4605883e4bd22d7c42502ea04122b7c7751df515b62f6813d0ad9157e3d793d88a9b04dc2a6455588960b4a23fc47f219e3ef22a6c44708963eea27fc42d274d13ee77f86cb11ea224426d44958616109c2d7447fa9be125424f90cc88b30fac9a9445187e244ec73142d38c1a529a165c2d30596242a169c219042624f2165c21f12e505564ad897d1be625ba0a7c42726a904c60aa8a39016e28cc2db844708960b2c51386cb026228bc2c485911456249c747896113ce053c476911d220e28546f982d3147d04c605b815502621f8a169c0b71466111c2258131145e16242c88a2b124e3a3c22842cb816e28cc2f8845084bb04840e78a1e82ab04840aa8a1e816f1f7409080b704ba17ac4b282170fc2287a12ec121016e292c0918a43177a1b2c31f86310dbe459450081d30c72180c224844b0fa6174c527870f27f1048e2f4852b236d02de30181230d3218fc318801d002a1124011852f2862143416985eb0bd21bac36f80b709f6035c165870d08fe116412e447f8c62005415489a1049111661e6847f08b21c9c290845888ff23444699107120a11fc9c4898689f718fc29782d30c72482a269c4d301da03e47fb44d39f6603cc7c544d181b603847c544b59f1e03b47f4447f94b616a44fd425d92d208044cc414980663b247b48f711c8e3e947844123824211fc3f08a1f0c7218c400e8643177a052410e82170c0e24ac4b2932926b217ac83e8123226e09741eb81e7220254149d38777231a267223fc4470a5e12c222cc9ab040225e21e6c3cd14ae1b444fb43cd8d961b344f7425d879a0f3c12e44578c0215fa229c41f2195114610c8960873f0eb49f5431d8b6e4402090c1210902007400a80848243111c18e8341090218e431886b5088e048418e874d0683124c253849d21b50c76090831d0e9a0d021bcc60b0ba50d06223834106e312142488fc686d718c431c86b4863b18c431c848106d6121418e436b888e120431c86311f86124435a8fc68263182c09843419f860cfe24d8fcc863b126c35a8fcc85a7180c7a142958c06174a12ec4490896186c0ffc61d0ba50486090844703fe3f0c2458fc483ff125c2428fca82431274090419d8bca4d3c4f341558d6614c47a74131889615ba091c7af0c0a44da090c4470946124c86c411da53e514a08cc37106d503de32e803f23d6542205ec6530d4102061fa86cd0bb21eea029c567268e15a201ec4ad0cc61fc201cc03f08b100ce2e585c50f621ecc0ff8033088e1154338951b007200f407b8f1b0102152c0aa901109f63c040298f5b017a47a434a8f451ec247347b2857d0e36114205ecee31e8a547494d881b1eca1a447b04081807a00e407b8f1b0066546c33a808d062e07fc2e283d707ba172c0408f5b0d1a1a3c7a28f650afa0e1ca8e847f063a048c75181b71d0e06747044081807a00e407b8f1b0066546c0ff8081211a3a1c0d780bd1ec21a4c3488f452a3a0c747b240bd807200f407b8f1b0102423474381af0d3200cca8d8675011a0c5c338845503fe1ebc3758119017a22f48c59179073e169421886150fc61dd493f9010823300e401e80f71e3602048468e87035e00cc046831703fe3ddc3a28e3f1ebe157c45d881303b60482040c03d007200cca8d867503fe3d8c97d8039007a07fc019951b011a0c5c7b1864f01023d841e780f707ba)) (q (ReplayFast.packedGroup 6 0x3b7c702806f0fe65482039c5c507ae5414039903f1bea0e8432c8ede81bf00cc3d78eb508761d4c3f187a10c2a039403980df1d61039601984911d7d037e0198ed10b8a0f5ca82903f1be206cc02d80de80e717141eb88052a0a01cc1628dfa81bf4bb475f40618566018405ec7a709050186030829b01e20acc05e813100b60e4401980df21fe22ec45c88bf105a44641c685d1081e1e847688ddd006208ec454807b0612517442a81a106c9037e159829b01e2018409882c7028e0394159829b00c204c433e8227105a037c458414781e2271a072c0f1017a1ebc3be8c8a81bf037c14d87ab048603c4159806102621ebc645867d00661a8c45c91190ba21bcc1368f611d9a376c018823b115203941e2413181f63b8a05ec061056603c43d580df0536090c01980bd1d9a3bb4329805b04a502f603082b301e200cc0a3805b026202f43d08ed0828f0a6c77180fb00c104c633b803300b64b0488c88b91d0a02f43d38ece817b194c1294061828e0acc07887ab01be0a6c12180331bf238246fa8e151be21c6432980611bca001c0198df10cfa02f445d882d0262023c45c91191c1217142de87a11c3a49c46f687a71c32187c0c786191bd2291c2234131806637c43d985cf0b7a378401b82391152384413c874902621b820a3c0f1090d018615d8061028d121e2e283d7207e5412159c7ab01e23d6c2e285bd0c3e47c2078c7ab01e254c47ad40f181be03c421d85c507ae0acc2468487008e41e42708858890f17142de861e8487090c7828f010942090c7808f0500663ad43298ed50cfa1bac3d387a10d463c3c78988bb117220b488c818f24e239e474d86271172446445d882d1e0a00cc75a86531daa37646fc80310ba20394454823b04ca0f161fa83c4848717142de87af08761cf412144838066194c3278ece889343fc35186791de10a6e14d94d081e3128478040df81e2173c2e291bf01be49dc07843438b7a172c35242b989423b8a078c0df0f5600cc07883430572022407e8df085730ae41598449117622e441691cb1152000401892e51c09112697c8f5f1e8a1c8433d80bc86870b7c12087b30cd21b8439894d081e300cc224833b068602246f880f11c510d0e13f83431c7d112616f844901fa112e0198df105023842224c6dd1ebd0f360198449079a3b22224c28104fe391a1a1c0fd1bc10ae61a18f5a848300cc1f083cf054a0cec35040df8f56037c7ad8f3304820ae41a1c0fd1c190ae61f082df079e00cc15282791d8a197c01f94251dca47144158f4909064c0a120c7ab01be3ccc7ad84970f56037c79980331d8a3d6c15c87b30b7a172c1a18f6b0e3a112412086e7099223a43d38f6d0aca153c3ef82ed1b1509063d585bd0b96199c12044498f6616f42e586e1282e4ecc7b6854f1b690d0e3d985bd0b961cc48a6941704834ecc64a8f6c81bf0ae416f80330f6603fc0448f2f007e037c7b086770e36090424686ad09921b9c33383731ec5090601980891e5e00fc13c88a9105a22ec24692aa81bf3cbc01980890f661cc406f8e09093e090413c862d282e13247b18e6d22c222ec74287a11ec9090624f87310066022401f87b311d222a426488330dbe21ec3338e5f1ec5037e12087b301be18cc8a686df04f2132424688e8848300cc1f085cf079e16f427b834281bf090406f800700820f742e5808f202a020a223c04922210ae63d582b91e6612340198ebb1e6e0a041f082df079e0a9c62042b98b7a173c27a82df0f5600cc22386570f4e19cc22584870e420ae404486dd007e4efa15cc4870066126422482b91d9d121e01983e105be0f3c1538ec51eb60a042678cd109063d22225c0070b7a173c27a803307c20b7c1e782a70f661ec433a864908963b147ad8281099e27b2225c22b0cfa123477184cf148111263908657007e0a049e244479ebe3da424c87a7000e3da401987b30f6219cc7ba84470cea19f4324822b1dd1111e0198ec9007e0dca1e6c2831c510dae620836b050236cc774436b8b9616f42b280331d620dac15a8d10874306cc6fa42cb80660f841e782a70b9617142be8f0d1c2a050c12e849319a509760198ecd05023dc2124c2b10b9e17143d78cfb0ea2142a11ec7570cba542446e86af0fea355c366823c848f01b4475415587ae0f743bc88108293043489c83c7220104c6316866909ed02de57a80b6817f004492f40b79b42369c2c68af6800f02dc4ee82230262001c05f8447089602dc4ee8e8f0abe28ac2aa8589145d04c6003896104321a3205fc0bf0d190486179872c817f001c48a401587ee0772003c0b713ba005431080150fbe001c05b89dd0d26087c88181310cb6252405b89dd0bee24c43ef8943000e0fec31f86310dbe1b2c06b80bf1235035e17584172661005605b89dd0d7202dc4ee8131000e440c12e80150242035c05b89dd0d3a1f7c32d820f0d2226644c589ab05d6105c378932c81af02dc4ee8e0f1c4e1b1205fc2f504922392013c41b01ad008e1d09198803b17dc7454015800e097431c8015083a0bd413786d31ee50056013801d002a008c05f4121883a0bd44774007800e055405b82ca81af0e8408240078fbe035c00380b713ba04c44ee8121048d035e05b89dd02aa035c17f91650c41035e1fe848702920ff40aa8027003a005401186f52a1605341d793eb087a) (q (ReplayFast.packedGroup 6 0xd246428c690f02050c7938ef1049206dca1f40f78b961e942de856500660f741e7834d0f3e17141eb818f01ee3cf47c0849d100a18dc0aa8eee81ef549c4dc40d98076036407b41319e360c8c7b140f99e2a0c8c79e40f7800603dc3d2803307c20f3c2de85cb01f2198c3308565054e04c478781ab1bf23be42a7849d1a8104c62e585bd0aca00cc098818f044e3b3c75d849d1371063e2e585bd0aca3c940c789b8844f089c1408f3729863dd2113cc41187a0c8c24e8f3c826300cc6fe8df10896161470c40f98f3e03dc01983e1079e0f5c1ee950701f208ac31d9411070e1ad43a087df054e04c4a5989be826347b477a40f9800e1ec43d995070f3e192434786a9044e0904098824107c20f5c34782d50d52172c2e2857d0f5e090c72c91a501f2312c61d8c49188a1bc40a142438d521a3c1f083d705aa1ebc1a48cfb0595089e1f0950701ee1e9401987b30b9e0f3c2e29527044e1b7c06f82a509de142a113c3e107ae0b5401983cf054e31740d58c4106d609720c7cf15093a37f207bc033079e0f7407b40d98076000c01983cf07ba036407bc7a506990366001803b01b201b43d285bd0b9603dc331804725a223ac2b440f78f3e1e9411385cb0b7a15940c780f7048e090c2198f24848f10cc78a42438a9e350424284331e3103de0198eb51e1e3c4c77c875701ed063e1eb83cf087a316a0b1c2a7187d03663d28003044e0f5c1e7843d0b8a16f43d785cb0f3e063c2c087e30c3e090c2b2816301b234cc69c858b1a6d036606c824682c7172c2e2858107ba0f5c1c48ef51d36058c78942479ab600cc1f083cf0a560bbc12382a7196903662e587a50b7a159401983e1079e03642958247054e0bb4657858b1965091e3d982d08487469412083d501f232d46568cb905e60362113c7a5028e010c3cf82470f4a0f5c1ee8389031e03c42e585c50b020f741eb838903560f3c21e80330486089c74a8eb1210210cc9498d668487172c2e2858107ba0f5c1c48e9d1dae3c9c1b085771b060bcc6b342278b9617142c083231d563bbc7c0843306b215dc6b341ab80663bd475a83231e1d063e2e285cf0e6a1d34285416386ba15dc69641478066051c75b8ecf064a39c20a3d1db06460c9c73d41318cc2037a07cc033079a3ad471782851e1103c6347935681db0d7477840df8e821b82030c0331da20c84749403b8006018406f80331d8a3c742e283d700763ccc07680f118ba0c846368e8881e300ec79980ed01be00cc1e785c507ae0f74636834a807700cc78e83cf07ba03c4a73803a81e300cc762832306423db488d8e8881db12147a440e5870e1f9a01dcf0500663b141208c3d050209fc01d40df9e3a3c141e783d71c5610f42198c7280c3018471580031e3a018406f8ee500663b14706805b00623d240d8927281bf17141eb80df1c56541206fc075045600cc7628e0d00623c747a4805d1c56037c0cc807b10021ffc41691cb20263db43cc92971edd037e78e8e2b1c1a037c0198ec51e3a0f3c1ee80e522360d347b68323036e2b5a072c0331d8a3c741e783dd06960adc74440df800e38347a4805d00663b142e283d71e6615e40d58e89021203b47218049017b00a4047880480c3022c00180611eb600cc7628f1d079e17142de83dd017a06e41a58e890c3e0c8430c95311a8902f600180611eb600cc7628f1d0b9e0f3c2de83dd017a1d2439e8f690a224914021804700820d2c74491011e6613d4721832103b6133c5bb40bd87ae1714a82800300c23d6c0198ec51e3a0f3c2de83dd017a3ccc30f81c50c32446c1a68f6d064614946ae40bd892e3d6a030cf4900663b1478e83cf0b7a0f742e5806103720d2c7449101064202f47998567090a15446a040bd9d1200cc76283e1079e011c1ea83431ed213b472182ad03b60a145a740619e9200cc7628f1d079e17141eb83dd0b963a942bf81c52a0a15d4021848525be3ccc1c28ee522360d641a68f6d064634b2001c0330b8a16f42e587ab00c2000c76280bd1c1a3d24045903f037e3a942bf87a707623a242ba8f6d0ad20c9c2a98d52817b1ebc07c8f0508761d4c3f187a10c2a3dbc0d98f4900e7017424992ec8077390c19d8f688007000c07c800300760b7c0308073017a1e9c241885b2a42545c019804707aa124475f8edf1e9a1c8434f88bb117220b488c901b24d238ec73084ed244102f6120952080e7000c01d87a70f42120c22488b9239601cca8f8ef080e7172c2e2857d00e6172c2e2857d0066112445d88b9105a44649428ebf1dbe406c93492711c763984750804100d641b2039d2851c0900ee001806100e617141eb803b06ee2334a82403b81f2381424887a10b8a172c2be87af18d2322c642878101f23872001c061000600ec76a80bd1bf201ce06f808b2a4201ca06fc06f0fe502f63d080bd1e26129c72b88b92396405c77e40738b8a0f5c0de9504807702f433e803b227a1a8a01dc4911df9000e03080df017a10ec3a987a70f4201cc33e80e5094e216c0458199037a06fc1818305056209e40788839107620b41aa91c5000200ac001803b248a3a4c7378e5103de0d840b140f19cce09440328ea081cb19f42e283d70d4622ec45c882d22320394402950500e240fc70c818f1bd204240dd889d1c09039601885d111520ac48c7407380c2037c0398491094e) (ReplayFast.packedGroup 6 0x38e0198eb71bfa3b5c3298031036619f402d9006814f1f8416f800300661ebc64583cf07ae0f7463983eb081a029c62e834d0eea1d8c3cc8c83070e177463487b908b22ef447694fd274e441c6f98c84814f00dc05380d901bf085c59f40d9800e00dc00189c5079e17141eb85bd07ba0364634838502122ef440281e9278e487a06cc31700761a6400180050f5e322c20683eb006e045416f830907260cac6fe84350ec626e443487ad026e214c3bc8aa5034221c2053c003000a17942ee8b3f190604dc5528399036637f201bc2df000600cc3d78c8b079e0f5c1ee834b18ba051c3b18799070e31a420980371912029c3f08c730726116471c85e50bc2310459f900b1901029e0018005079e16f464381c922022a9410a8b3e806f1f743ef8c8718e617641c98458800b001401b8753000600ec1e785c50b7a187c053887f0c4e44048eb40a7891a011c06c86272236021401985c50b9601ac2bf80a704bd036602391a1011500de00180330076001401b80d90c4e01b41eb83cf087a1c4407180ed01be10cc75a8ed51cf2194c33e93bb236903b601983dd079e0d2c1eb8c6718b60e1c3cc814681c70f3c2de910100660f74001834b07ae10f401d87af01c631fc62d8b3d028e0fc42f287630f721f744768c7b220e1b6410a8df315464e9c63c40e386ae0f3c2de910100660f741a583d7087a037c1c98b390fba086c7fc40df9dea128424d82470fe63c6a06cc3d7079e10f42e283dd070a138406c80df1dea12840718f1a81bf037c07182b906b2128475140e380660f841e783d70e761d1c16a816281bf3b541ac8e9a81b3319c1068bb8806f0f5c00183cf087a00142e28c7318da0f3c2de9101167e1f7410d8c86800b00ec00187af006e036432980050c4e1e6406f8ef11dae39cc33c91b5035e41ec41681651db622ec218804706861a8c3f1852b0571037e00286270f32036433e80df1e4e038c023866d23864b440cc95250a96194c87f88bd22f216842b98f1881bf0f741eb80050c4e00cc1e7834b0f320e1c06c80df01da03e402391c3026212447414131800e0f5c50b92c7177903e633e87b10b7a172c73f856709363a9c8a887771ae6199c3658e8c81db0d6c3cc8e9281bf194c8da81af064220c4416918b11760e6c87f835b092201963cc8f58800b0f5c06c85c5000a3b5c74b81a300ca39cc88d80df1db501968da83211062462c1cd879901d9001606c80051d3a019473d879902d23c9a071ce7b20f63c52032c5c507ae446c06f8f14800b17141eb800500ca39bc88d8e9f01bf126ca824065a36a06bc190883123160e6c3cc835b1d59001632987af03460d64032926f1d4e038c41c883b094220b41aa918b236a0e7421887e30f320014023911b068614ac74340059e7e15dc106800481b300cc758867d1d6e173c2e285bd0f5e172c06c8e950c4e39c40d7907b1d76011c1a187991da20d6c06f883b20ca3af2072c0f50111037e8c580df0739036633e803306b201947538ebb223639c40cd87990aee3b4201bc03b000600cc2e785c50b7a172c24180371d6e3ac407281470c4e3a5403280d901c503960198eb71d62039474a81a306b2498a072c0331d9e0f741e7834d0b9e17142de85cb0c4e15a473885531a8203662488ebc806f000c01d80d90c4e051c07280371dde154c73940e58b7a172c1ee86270ad2051c01983cf069a03946a04037807619f400180d9090600cc1ee83cf069a1ebc07290ff1a92351c45d88b9105a446411d8237006e0fd4366800104a2094c9b782650de20d7c42040e580660f741e7834d07c216f42e59521094212440238f451eaa470c1ea81b91e9a15a41a18e8309da154c71d82ad2479037e21881230fc50366001803b0b8a0f5ca8280a78b8a172c2bf83d707ba0e1401983cf069a549401e8491036a3d5476f8ea10c4a0d642c58d2c807b12440c7403b800617141eb803b01b21d3c07287a50f3e029c06f81470c4e050c0c795050916121407c803d0261063e7aa83231e31050e01985c507ae3afca82848b090a022475d803d87aa00f206fc003007603643a780e50f4a1e7c053803307ba0f3c1a685bd0b96050c331804725a215a431380df031e00f6023803d00660f841e783d7234a49141568e20831f17141eb84e10b7a1ebc30f87e30116389c0aa40df8b8a0f5c2de87a50b96198c02392d10ad2189c2708e1307ba00cc1e7834d0f66037c716861f22060556a5e8c6282870f7401d80d90e9e03943cf80030f4a029c01983cf069a16f42e5856518c20f741eb838700660f3c1a681430a9e3c9477787e71f01050e1ee83d7070e3c5476d87e71e7d029e01983dd079e0d341f085cf0b8a0f5c2de85cb0d1e50949ab86810d6a0ab41c486630c4e159427e814722ee03dc79b8e47014e153c7ba40a799662de40538d4a81ef03dc4178cb081ef1b443668d4e81cb00ec06c874f000600cc1e785bd07ba172c07b8dfd1be21e7c3d28e1d069a386419180e50d1e1a0435a8e110cc61594700854f0479039670e8dfd07ae0f740728df481ef00ec06c80030f3e00cc07b8eb71da2050c2498ebe828700cc2e785c507ae16f42e588050c6e3ac494d8ebc81ef1d3c3d2879f006203dc33195070d6a1a3c0a1815509263c620aac4931eaa0c8c87c414387ba0f5c34783870b9617142be87af1916)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x874496438387060e844c7439b873625443f08217137d0e6e3e987e10fba26fc4ef82f3073608344bf439b93c626fc20689bb0026008499491ed08a20e6c4e843c58de21b3486343a1842e252a1cec4d109690e6e8b69397024602e21c2d04116150e0e106820112b90dde305945086eb14d483e436b86e23f0a1b4c2d9282203b2075c60901d50d962b78623129d0d7e18583a3069d0d2621491e085670acc6c28349044635aa163c613085a450407c84c122710ace1a48d6b0566087457542c588520ada159c3491ad60acc1068c0685670d246b5907d05660f1c21492ff058e33fa159c60720fa286c9e380c719820b14159435585c247521a4c3490fc236121a4c349041e301a1a4ca1b061e0d246c2430f87fa17ac97f830f22010d4e30880d9a21e4f1c06c434987fa087c57581e71c1e35f42c48d828687151c0c08580861f540c1368e3c85a309bc05480cd270d0b2e1d881c4858f08346038a1b0446085c6c28b85058a330406380ad015200640b942c5a72214ac6bc42b9889e135a15bc60723c2001c27042b3a2ca33fa14dc7070e0200c213fc35d06b2426213cd04d06b6410a03ec07f00fa00a202dc65100b6478c7f0426d811e01240034261a21e0f1c0f4425d88aa52e427c425b8eb615643bb42538a5641f2128c601059d001e00391108493001ca754247800e533a122c00706a5090e003830e828b001c0a24241800e52aa11ec007292108ee003903c8473001c8d64237800e1db2113c007280505ce0038172842b001c12d41ab800e51820d1c007279d066e0039406831f001ca024169800e1c0a0b2c0071fd9058e0038edc828f001c9da4143800e4b1a098c00725f903f600391f281f3001c1ba40ed800e435a071c0071ef50376003926681b3001c6ff40c7800e239a05ec0070dad029e0038ef280cb001c37c4063800e1e22030c007275d00f600391688077001c36a4039800e45aa01bc00723f500c600386488053001c014400594fa2bbc1098b888007011c2374001800e00dc0188005045600ec34c800300661ecc2e787b10b8a16f42e580011d7a19ec01c803d062e018434a86490eb2192c0a3924100a222e48e588a5048a11f474a8df100aa018c1308383021206e472a90d722e101862e585cf006617142de8ebd00723adc3d887ad0cda446c3bb8e710a9606bc8a985a0807b001400085cb0b9e00cc2e285bd1d7a00e4001803b006e00c434c83cf07ba00f43bc857d1a8653943d6403d800e001400085cb0b9e00cc2e285bd1d7a00e401d803104561ecc3d88ed10d2a19243258476807300cc2b885730aea3b449548e948003000c01b803100660f3c1ee800122360d2c62e80070076194c001800500621ec43d9822b006e0004336864922361a5401c94d31e320c84741403980c23c9a000c0070076000c002803704561a643d987b1000219a432486950f590006001803b0ca60014018869900723c847a68f750cf6490419188bb117220b48e587ad047622940008ea908fa15c49544039800e000c01d8653000a00dc018822b0b8a0f5c01c818f028e19ec9208051117622e445f882d23960e3411c88a5007a38cc74e8075021202f201ec3230dca3aac70c807511d500e601983dd079e000c1a6803118b900de01880050076000c01b865300723c54795867b248222ec45c88bf105a472c1c691b5114a1b9473f8e9f0c4e380201cc0391e3219ec3298369248241ec6fe88bb117239ec01e91cb01b900e6329928b014e031c1b48f5500ca00fc32987b122c220b401c8e6d091e08ec2a583170eee199c3688f4c818f194c3d88e051c32144c92083171176458441680391cda123c2a587770cce1b4470840a7a516194c0538f55018e019645d8e5700c9031e06380d91d05029e063928b0ca6144c92083171176458401c854b01b2509405340d98b8a0f5c01e9504814f1ec47488e230eee13543338e8c807b04240dc80430b8d00de01985cf0b8a16f42e58ebb1d7a19440198eb70b8a0f5c01b8eb52a0a2ef44028473058a37c48be911d1e6100de33d865100663adc1e783d705be49041b4907b117237c473891cb114a10f474a81b5086606e4577403180765484001803b000a00c43b1803307ba0f3c1a684a70922128475f803d1c0a3d141ea8f4d006e3d4433b889f117620b411c94251c7500de0198ebf0e7e1cec77e824105021c8465c4031aa4a129c42d8491094200dc01895152a4100de24880070f661ec4a908f551ea219b48f44031892200cc33b95211eaa3afc88d8e83113e46048da400580760014466803b0d32000c0198005079e16f43d783dd0b96270c4e38c8b006e029c1a684830f5a31743bc814703560fc401889b90eca1da42b282411882038c19180d91be23ac42fd85f7036e43fc8bd859c81c700cc75b8dfd050203f47908f1b09d64c6a06cc03306460c6c6eb8df11d6219f402d90ff1036094c45d87c1082622c4483826910c900c624180331e4a38647678eef006243fc4608e48814f00dc0538c73000600ec00283dd07ae1e641c38c690ec61ebc64585cb01c653f41c981c918ba04d459f885d11da441c6f98c8524a62ef2053c003094900de05380370fba1f7c6438c730bb2086c59f80d918ba04d41108aa4814f00dc01d8003000a1ebc05387e301c6321c5de81b5154a383ca6e813723ad) (ReplayFast.packedGroup 6 0x4062319c7e10406264429787dd146e41f44af86370c66289231bc43f088614840ce46338406264430386208c63084c4a346258c42259a2d0c5eb24a9080e3ee820302461682302ca370b7e257a2d0d4310b7216ec2ea85eb0c6217fc2fe85a10c0a189452c46058a5e1f6c3028a2c8c4b0fdc21f8a710a421892318c1cd087e11142218863111a18c410089770a424d2a318c7e11449189605184fa8c4317a48b74605a7321f2c92c45d18d96298a101c203039a11142219431024617542f589670fba1f4c4bb897b0d9617fc94045c78bca17844b345bf8d96279a2d0c95f0fb625ea0cec6cb033916362f394308b0b04540e145798c1a4cd2031c30b074a4fd403181048adf0a4c05c455f89c63fd48cb45598c120b3a2aacbfd041e35a2279c069090a4a5c94684f28a9b181c11384e089d713aca5841498c2213042f880f902920f5c1e784e1000e44020a4c1d10292174a247c5770ae6413a225c40303d10e861e89142873723444699107120a4f921c1d16517790d4e301852b25110c3e827857320a50b1e35d942c858b01040359201018e4e0a15dc6670d7a00c2009c01306a509b6009826c80fb004c03e429b80260a6a15bc013058d0ad600982c484f3004c15b40d980260362124c013061d001e0098006848f004c12442458026091a120c013048908f600982408473004c11e4237802608e2116c013046d089e009822682e7004c0b94215802608520d5c0130355068e00981a28337004c0cd418f8026063a0b4c01302d10596009816482c7004c0b141478026051a0a1c013028508ae009848e81fb004c07e40f9802603e2076c01301d9037600980dc817b004c05e40a78026029a032c01300c9018e009806280c3004c030403d802600f201dc013007500e60098038818f004c0634031802600c2014c013005106ee0f181e5078e06362db84e081ff1e2c78f401b882e445a009c01b137e004c10e822b1225006e3f0801393b208b44ec818d13b2006c009841f07f609e421e80ff0b8a138410f8219122625440dd92bc8457112c9ac94a881ff16f42df913e8037006c3ef80fe84530c243f240ff81fe27640c6c223137d04762f58753240d03fe3ee801b803603fc51a8223042e08745378975057624fa07fc01b01fe1f8453740ff8432087c1078975127e269c7078e2714d21624530401b8a9a0ad4320863301fe085c4a8840322061b7c114809b003615540c6401b8fc6006c08e418d842e25441cd801b089639049ac83a10d96063207fc54d056a1904319838313fa03fc20191030dbe288c11486cb0bc2026c9958a3b00361f4c08e40ff856a0e0c4fe822b024625742f28a230d96028c99580fe87070ad41c182b522ca04742aad165073724349ac839a8a9b0ad41824383a2ca0e0a15ac4390aaa0bfc21b854d227e0004320863b0aaa0ad4387863313c626dc37885591ee21b7c15085291c9603d47b045598b9e171436589cd0a52142a2a6c54d03a625fa2aac54d22ca25fa2a6c7e1041e2762116c20f12fd08a6116822908060ab22a1c53f0c12548a29ac5e726890c7618e84e08a270c449c745118a82460a282c6d1283913e6008800d032513de08a81dc83370e940cd44f583a63b2a1b8c49306e113be1ca944480bf010c02f43438c1a0d0a011c41b004513562f39326892b0e9424a402f837600ba151c5ff054513461598b84899f1994a1c44b580663ad218fc3ed063d099e1428266894b4f1c84243bd877a4fea24cc2e52471123e0e992f4814f108c053448d87da452a243cf3926d9066e211819a87b752c47a542478802091a186c3db0619120e1fa8ee081bb0e9406e422f87624cca098c22f026110862a18566878b09bc7854361929e11542b742bba6b2112a15ac22d045e1ebc21083e284ff0c24a3842798906004a115c97104464e8a102c5f701ad0636218821d0742251448c89330bb64cac49f416b82ee160a08ec11d131e088c4d2411d841e083451840ff8fa628ea079c77924b102d6184816a8037074c00d4025857641ca010c5f70f8d006e3d7842d227d004e00d8013083a1f7c4d989b705ca277a00dc013083e106c05a83c7045e08a41d7834d0696006c079822b0f3203fa00dc01b004a06343f081350042254207fc0ff023a09e4824411d86c209fc84740ffa15209fc82640f38026106c4de40e78bb24b2205ac013083a108420f86410c7618cc3ef87cd0dc202d44c189a7135a262417283c4816b083c22589d88027004c1d980b50896276410f89128027004c1e7843c816b004c1e78057875e10f2010c97f040a2762009c01313661b343ef89de8027015c89f83fd0026008405a80e701e6220c7fb40f3a27e0ff40098021016a190431986e10f0a14b4320863b0c6608ac11686451fca1cc416a811c81cf015c89f83f907fa112c0098021016a190431980e70dc21e14296873101fe08ac0798fef045a0b5415a900281cf039c07f80f320023fa4283822b01e63fc411682d5200a0ad615a8a050432255a241c22d045e0feca6694c707c511ce0d481b3036a3e52225c7e1073511260d481b3033e3e42223c1b3036a53d21eac8f511f221143fe942f077e10d21cdc7dd07350f362f5943087370e6c1e687d307aa2474491893f128a0f9c179812307424cbc8b286f112310f5610e89be879b0e6c48643a19446)) (q (ReplayFast.packedGroup 6 0x26448819317039a27a4504886307ea1da447687b888830f0452c8a3d14ca17c4a36915d0b2a4af40558a4d024e01f41d9938d00510f061e087d514da162453241d783ae137c22084ef0b1216442fb85d90c32171c11186448b8f389c2e387df0ba2135a322ca29144a45b42c289e889df16442fb85d9125e186426b86cb1282088c3ef89248883137c2c485910446083c32284ef13221104713890e8c8b45749658a29026e2492277c4df0b22163c2c482230c8a24d427789248c8b02ac05785f1042a191452283c1257a0ecc093807d038d191671381e7026e28741e393b722cd137e2fb84df14a6191410f8223127228b4713931714ba398c50646458bb210fc222844311da23cc4318897039a267c32e80af0156087c1118939145a389c98b864514ba283408a87690aad19768ae865c89bf17642fb861909ae1b2c53587df0cb9135e21f84450886135c44888f50d0a1eea220c99f0b12266a1e0ca2d0b1228a20ebc4410bee17640e8844508860f040f3916d272e480c1e383e5079e026c3b193a70f7223b443181cd03ae137a1e0c4410d0e0f047078177274e101432885f70b061de43e288ff120a398c1118a088c87023c0e192af008200a21e0c595078204a41078995270a026c98b81350bb2137c1d880a900fa07221e0c5f70bb2111422183c10d1a398c4768863039a190a1e0c5f70bb210fc22284430d1a398c3b488ed11e6441c43188970782155c3e281150ef251ec95e468d841e2632343c4410c92383c107899a8883087c22046818f8a1f1c3bc86eb257519d63068e410a7e17bc0e88673221a44042b381e50ee20f1c1e7846504b6138404980608ce7183429f81410ce2025c03085788ce3183429f85ef03a207dc887826100c20f5c96d4667a8ca12c422f81628c77099400d45858da21612079c0f30f891106333860d04461864492841f08a6080c27089350b2a24a4220892f0be2457413692bc888317dc2ec84450882110c33888630c763d02338c5d9087e110c44684d70d961f7c4a0463b8bee1764222844310c60eec31d85311281052606581488ccf083c4874665844228a232ec2231459196e13684e08cb34f0c07c4657812e178a310c51d0c4119460bb81350595193e1118a3c8c97151c0c0812d25d119261118a2889bf10fc221898509be265a322c21503b9190e111899083eb04dc0f3946d03e9190620f814283eb4e5c1e480ab2446085401483c7255e07d2319c42901da07d2318c21525290846108890e8c0b184c10145e38072422a277c3fd083e004a101c3fd083e03620eec41f031a4af20cec58b177903463f0819d03ba03441018a1d0b1628b20cec7e101a206743e98a3c833b178c06887e11452257c068819d1322180c0e681dd01a228b42fd86e90fba145c51b86330a5628920cec0d11c822824303907d0fba145c51b84ef124a079c9cb819d078e07ec0478a2509c251b410a44efa0fa145c30381dd01a228b42778a13084a13848f085a113d21b342c286308bc71f840ec81cb03ba03442228443145a17ec0918a250bc6218447b80d10fba1812319c43f088a110c2f086328c63048c512419d8d9606742c2895f22da27a22e3ca511c4e24ba0eec7e103b9161621f84430bc24d3c2d441dd8c0207742f5861f0a6603442c282071322048c51281dd146e03448b289ff0bd6178431d93910b8e0f944f48a0925fe44049e180a9025a01840d1458582460344512860103ba24949ac8a090b0a28dc2f085c787e218ea2c2c5eb2685077609180d1040610fc22185c70c621f844af8a1d144a084c100851b014624944c884d902ee4e9c9d4888d112a10a40608849101a20844ff81dd0fba28da0eec2eb27d204041dc80770b0a0772318c0d10c821f544bd86310402383c4d7464192be28f41098201124a13fc4c846338d964652318c63112f5059e300927881a31f740688167043a083448740d182ce0344319821d125d18fe03092b28c67059c12986328b6b00042e9416781a2059c09187d314b114d6216814282cf14d417985b5042e10348b28607223a03440918a191406259c378935914160f9c1c99129086a29444348645220e059c52945b581a2048c10689968a6b03440918a5481a31f4c068437588e21352068c0d106ea190c2da8535135208244a045b58c8603442f383750c7e179c320939722da026c21f85b5130a191c28245b58bc210fc2228443039a17fc2da889109b2191e28b91b68c8b05dc99a464381a20dd4321821712ee4594503939113ea45b410e89408c87181c06885330dd10ad6201881f0152440405682b481a3190c32283750992191c2cc858b0fba2504535821727524e9c4bb83c70bd63d7406880c68c8f0dd410187dd149119161ba87dd14c5190e1ba820d0fba26a2320c20d042e253231fd34514e118ce10e82171211188621f84430c4118960938172833b10fc221819c840714bc101462187d6178431045a18bd6100c40f826d22010dd61f585e10c75080e31982170b1a0dd410185a10c4a1f744bb46258c6618041f586250c7710fc22185210c431b2c9a78efe84070f343e9863307d6080c4a6897b12da181c31d89092652256431087dd1be6259ca4689768c770874319463985ce47521bac2030bca17842ee8a5112d60dd44cd44df8b521b4447a889109bd18de3b187bb0d82) (ReplayFast.packedGroup 6 0x85c5d583eb175a2dac378932f02462e6a26fc6bb019e13646848da91b562e3c37883f7265e048c6cb40cf8d7613641b493590bd618c4373820d02461a84903851709be033c69193911b81033e28b83eb0c42033c29786f2819f033c1f58d151b861bc41cd87288de74e4405285051e0e126c68944df994e338c67284df19ad1b9e09186e68c634d642f586e12206100c063844b2202005c04d86e7041a189431846e79a1236a469c8dab1b2e1bc4a3e46bb8fa6136626c8c9a8d3b04ec0e244d9841e2f0c26c843122ca1a7226cc4d90de61aec37346f38446136235dd1650d751b9631985c1024e4b3a26cc4d90d7731e437286bb0dcf083461746bb8dca31e41b482171752348435d916d1b9206349f08d592252360235dcce127221aea372c22318f1033e20680ce8dc710b40a186e188063eba36ec3b311c913666d3820f09b11a7663c869d19351b5e89886d5a486232a362d1031b7e1f546e987df0ce2374235dc2971b7d1a7634e852984322d12230c1430a52118403f84ba8d3b083c34e86ba8d7b082c8ae46bb97860ff41b493dd267d1a7634e86b997ce440c61087d518661ab43ef8c308d5b147c36582048d530074352d1491cc512fe05485b902e60854089439f85ea0e7a068c4bf01a1193e32780d089b3459460842978c2251b42f88149253a1364130406387fe074c1858175084a4eac93a823d00c50a3e147829707c51a8e2db8f5c8d3b107c34e83688d432f9c610939117a91a7e20f869d8c0a050a348c1350389188636586cd19ad181609980ad2a150da6302869106d218845848217041a2a041298a948c4318841068a948c430fac10b8a810bd6188455c881f08060ad405480ad22022b3413c82e7085a2c642f594311602146c9ae869c8c434e44310469da6d62c5a347c76b11b61a3a189c7b106251a4e1798c9c856b17ac15a4691843a0da2068c0d1114518a606886288d1f0344445464f81a21fba1b4caab0c9e0da2346c41d07f609bc96288e48d0f1b2c9e546858bba1da43de467584ca0b8c14546718de20ede365852105d646ac39483b9076e444a241c2e304ca120a332c76f0ee6058a1b4c36904262e3a32ec52f09750da632783688cb70fd478b464f8fc21812318cc33186230845f385e128910da61b486308c9340dc3f591a68c63081c6084369a2ca18149b58368878b10042a643698c0a092468482491b520da4664939104a6365a1b4c2490bd6100c881844b2202365c04d80a9015a17843658279265610b46d5431f920a51a48e985ab063d0b6617b83c4819f1024692406585ee09bc201842903a61b6c7a9934900ca0b641b480cf019218c48f744c381da130a322c4c727a518de3cc8f1e8c6316f41224621a2ca2b3230cc2e718a5181664d821f155517e69e481648ba318dc3dc45c78ed239122cdc5f711f5165e9c5918900ea4a822c8c429069213840b680ec8a9b17ac97f9101009210942a6808f23c116161d78654831b4f0c8939385026a16e40548215031a0f4408981728af30ec491344df8de2075a26cc0ab0429135e1d793ea83af0fac17491aa81a3075c10c80d089931e3c3c38030888b1304788437782ee0dda221c4c10a524e62220c6092a46160c9ca949883af075c068c0d113b510fe20f860d0cb6114a1f2c17904150f060a0867104da15e21ddc6ff0fc508862bb90de83fb183403081fc842314a479641d78422075c107894d044225b42c4858f12d6258c111895f056f107c1d98247028508860eb820f129a0844707822312bd08460eb821f1211082e05580af0051075e0eb82b7041608441dd85970faa2992108c20b0442251c49289350b1224e4108860b085a4eb49e387d1124225042038621125e440c0b28917123e0bbc1c984508443165c332420b8442082c1ddc7d5128d082e2cd859104160eec3ea89ae877718141dd42218782166c2c8822104162874516867513210f0611189248777293433a8a6c856f088c2ec8443088a185c0eb83e511da218c0e683bb078217bc71381e70c9e28944c883cf28da0ada1f2c3bb0bb210fc71381e7026e0f943dc87632406088c5128a2d1dee163c50e443f8776088c1e043bb8c32185c2ec843f088a110c2c284d70d96171c1dd8863111a136404d9397270a197432243bb8882185c30c85c70bb2135c36586c10b0a13240e686490d0a1a1c0e68649202217e402680a9077618c44cd43bb8bb20eec3dc87631cc6137c09a85d08d0b27c44fc89850b1213fc4f94649a2da389c11189e88883185c30c85c70bb2135c365843f088a110c324809b09b2223444888630d0a1ee43b19163039a1104343ca65135e16247318a6d0ca22842220c43f0cba04d473e8553088119762208e6309bd192630b86190b8e176426b86cb0b0a4e5c9c286450c9216247318a0d09fe1a32324d39714c61f6432445c78bb2135c3658585087e110c47a889109b2026c9cb93850c8a11042ec84df0b8e04540f187d1080627d22fcd397202217e2322ca65142219744fc45f9a70a07342ec85f90c8a26144c6865d88064dc42e346458b1210b49d387d114d517e69cb89f11336100c156929503c609c409982148ba30ec41a845c7887e11143b48e6309df47642ab44df8fa2283a220c7d114c50f061e0844109fe137c2fc87d51321137e27f85d9088a110c3ea8a29144a))) (q (q (ReplayFast.packedGroup 6 0x3cc8b2949f0faa083c10f8a9b043229cc1fe87df1532083c10f80c915161b3c178851f0bee086453985d701020fd446a88ed22160efc88386eb0f8a1de492c94990b723d72116c54304591f2e3688bd88f8302945a847a9889e2fc23bbc6cb166103ce3bb87d501e6087c55342af841e087c54940f3855e03cc10f8ad281e70abc3bb85f701921e249d68453043e2b0c5598413043229dc1fe8f5d0b7216a4476910701e51e26107821f15190abe3d48777043e0abc22980c10f8203243c447c1819219c43cad39115790abe10f87910bee087c3d480c90f2a0abc28ec61516350abe28e82ae8f7b086453c47a98fbe1dda3cac20f15151e461078a9a8f134e4455f47878b522f620c1c1890306051a3b5cb05089e2c523aec0c127cd1cc60ea945e85170bc414546878bc21a1a162c2c524c9189609986248a271d743b543458806144a19ac34506691a461d686908a231ec4288440b88161cc2336c06b116d096e336825a87ab0fa41ea437389360dca3c2c409081a102c5f647578d9651a2264c79309911a3e3ab868e8eef088c3bb477f96262b7c89484d08efb0184270435587d20d523bbc21f019252523b6c401027e078a3b5c76b1a1a0bc4652476b85d60b8c6664761994a02946824099a21e0f4c04c82608ebf1d843b980308ebb0bcc17382ed19551d6e3d08582893f1e84966405b893e016a26ec75d09b913163d984c4854f188c70382a68eb3086453b475582e2538a3a8c41f0e9d0de63d783788cc31984a1b4513825e14a20c1c1830a2515a63cc85688e9f1824270818101f119161f186450eba16023a6c5b90b6e548a2e1c5b70b8613f23a5c62b1fc517362e686448e93075441a47458a02174a231c463096d1d0e91280710b0519162e5875f07c509c61388644899313243ae92748e83129c24d8fc48e7f35946b1844f1ac11ce61ff91348e6b16e4781473382ee4ea411e82ca87b711b433683da8e6310342038c088e4f0bcc1738c56840b149c10247258a4e147c5cf46678a5a1824359866708851c8e023923a8e3f07549fe471d8982142c6f1829a8e37100c2948037026607aa38cc2ab0552013c01b47158d8a078a389c40322011c1e3f5903703c51c0e17382f315a1062e0c5818300511c062dc8b2c866b00cc19a46f9881a105c93646c581521b12373c6e715da0e4c57046f58e9614e2379c0f90a8e538a373c397073234c2364c03305591b160568060813316ec04c46a9a932538a0b8c17b02e114a605485288aff05ec2bf410b9b2a398c69a40ed8c1a10a488784e1030203b2064c0c9021652f232cc53f0bda21f2085c0c92702042c36e86588d0300a495687a10659196606494a282e305c4014432b81520a92094c171024e0712085c10b0192087c10781290c320caa26ec03707c504a6107821f02160324094832b951a087c107910315261f5454d86150d5a1f7c58d412982161f7c71387d5041e440c064812917c630946138bf30d52307a094c10b0fbe389c3ea820f019204a46168c2b0d5a2f92094c0c902161f54107832b17ba2fb473185f711da441c96a8bdf08261f143e387790dd64ab492c85b902525262196c02900fa4e32195c10b0fbe083c195810b0faa03245e4432b8c12083c06485f70d5a105c5fc8e6311da441c3e287c70ef21bac966857d255a0b6c2dc8129a44a112a085c0c9293e1b84094820f044603245f7949f0216305c3059103181a175c28f840303ce303c5f0861507e2398c3b488f311ea214444887d1182a1b2c17591ab26761bac34c87950aaa0c2430584030f161f3c1e9832b09e24402195ce8107e21b8408a832b065a0e4411887ad0cb2026c05484dd005212f4a3782da8cb3100c0f3910327360ab2085c20f2206088c606840303ce303c5f0861917de083c11184170d5a042c60a46198dc204a68938129270a16e4054802902f6538a085c5f71cc623b42ca91070d022ef2064c1d30c1a4eb430c840322061964214826f221e13840648061015a4f0c0f1844b009e16f415282ad07c60bdc98c810a8d270a9415486612639196610f86930cb2383c3ea8ab08cb3087c349861908a61f7c32c8e0f22061b1456c8adf0d5a2b02362c5f70c1a107c270818108a6080c70793ad0d922b0c56584130d891b2630682031c1e440c3648b070d5a2c4a364c4170bee183420f84e10302114c362ce6311da441c3e2877901f202b4a3d915a8783100c2f7844b0782440205ac39501691a0629886808d73192c9e181a301f2061c03080370c891a4e34994da8cb3192c32c46938c321b84327d3a707a24ea40bb80cb02e618949c74619a96a383ca5f4529815a00a211ac6c9046a0a22119c233046a193a145c0a50d9e0a2a1b4c0cf0fc2033c30c86930a661bfc90c9344819f1b9c3ef80cf06d231141788c9c86d3326c29483690dce181432086b9185e1b7469080c50d891ae61b486e70c0a190410786dd0d711b9e64d82230dce369c1078c108d27033c3498c788dcf459430c46bb885209bc20186e1063a18cc076821527aa443a18ec16d024e0c7230cc0cf0c3231e21b3c36712011a863b88637853618da318c62f22410afe3788265057e23b2310c30926c913660708fb4819f13643f080cf18f208348b28bc289bf17ac3708403018e440400b8624819f033c3ee84d8819f136406786bb09be) (ReplayFast.packedGroup 6 0x9041b485f5076614241fd841f0c2219049e3910f001e030411d852701ae1bc429a86c10d0e091c11c8263295e010415645358b1208645bc4509820a0564111801d01921a7c12042bb82b20324082801d04461f7c120cd39048245b42c48d3682b30564111801d05760e963ea824085770564082801d04461f546569391052e34d20acc10502b2007415d836104322d3c5be881116f50d861d982ff047d0c3605180a119610aee3ef8159803a088c65682e304ca056446a8d3482b300741118105052e0902082c159003a088c082424184322dd2082c7d5020908ee10c8b7a82b300741118105047609040ac82938c220ff4449814927cd090610f8ad915c21ab456f423f883e195211dc223003a1f7c0824159843e1ef2082c21f15a900760ac801d0af204120acc01d0faa041400e822309fe053c1b08369043217e20a7c3b1026a4e14a418534820b00743ea801d0c2610b43d781d32412450494a93c70802515c06580f3046e078c082814f278608ec14981590f4e0902082c613090e0e9408240e78f0235aa05bc64126c6479a00ec223016e086407385af169616bc20f8e0f075a0fe430a873300c6165c00e86410c22003c09c91e7047e443c3b787750f321e941a581c90be6512c1868eeb0a121a5c15d401d8fbe383c031801d11fe24141d686410272479c11f80b10ec63bac36091d0827b0eb420f813d0eea222488f8ef7114e4f1c04247338fbe107c17f91448b5f0eb48939317026a4e140c685b70f6e4f9a117c26505c639140a2c7631011039e1468b950762039c0648b8f0b1218445c68775028a08bc88740e78bb217dc1d88b53298a099440883f527222e4c5c5852d0b5e2dfc3998b8f1be623fc48280e70f761d8c360822f028604e49ff941906a108be3998b8f07a20f1c11785f98b122e322d7c41706164eac2d7883701821de412687c5222a0af2146c3b1026a4e14146948302610a3620083b1031a43ca05bc223043217e410f8a7b15f60a3405b8af8851b1ab44088af122062ad205bc615051a390405b428d81e6192c14683208bf30fe41d7821f14ea18dc2fc804b883e19541fc861127ce13849e380cb046e542c025901d2615204636682048bf3107c2fc463781e610fe2f892bd087e07a2174c42506160e8c8cf42e185c20ba200ec01d09a237cc5d54579a28210b41d88143047a479c2bc876f0c6d20363db910e9013306c9f981308f6f49940e443218a5a0c82082c78d02090fa63ab86eb247d0c8630684c101f21432125d03106420c94838824b21910ca61f6841504cd09f618483ed10d609f4427832884fb21a4435885f120a09f218dc3f10f6d0c66476884b10be183c91f83090dd61d5c6b4428782de510a133c2650d9a0a1c18c826707d10a1e9b9831b281a0a1a402c0510891044e1e481129007004400681968fff3efc0d290328fdf1e7c78f47418fde1d049cf47ef892e12842518fc68f9f3f5c2488fca8f2b01442384311862204ac9a0451998c60c2463743e985ca4dfa0fec4c703f90ae628c82b886ab0fa41aa477f90ce506a3b5c3a30e050c7e1f58393063e535a206c40d10dd1d5e213944e8e070c2ca104105884e4664082912f0f9d049628c812481bb2ab43f080dc8dcf14bc1e0468785d6006a2d6c0c526e912f68a48e8a8783486492a439b9be620a40af40dd81ba1f74556412fa77a16a206ecaa7155a0e6c06e812f0fa62bec57c916501b62b120ebc5fb291d04be556839b01ba04bc10b8a85056a100c56887030a9a10243e98aeb163e075c6f98b1707821ae43bf41d787d6241c3fe94fb086904be06e91650fa6075c097840d0a42085c53b85eb103e100ca18809b0a9a2b1c1f585e10eae1e5427d88ed0b5a113c88387c515960f043ff41d781ba45943f78409097a1a1c378852103ad1a1e3e988090a4217ac40f83eb0bc21d5ca18809b11f213ec3fe876b086a390437344bd8fa6181c21293ad23c213841b480c10b42202437885fb00360ee4a47412f90120ad456940dd90062bc43e98a9115f648cc90285eb0806207c056809b0c0650c45de85e10d96036c56280dd15e639040978ad501fa0fc4a2686ab11ea1bac4488687097a145206ec81f013617ac29086cb0152074422792a509f622341f8910715aa37dc9c480dd048a1de43758ae301a61e041b492cd05b51e561f58687263e3bfa1cdcaad100a0e6c586879522ca2b421cdc39b15e220348b28ac4901b4e4455a439b87d60bcc4068ab70d9a085c53f85eb0fa62c3c206916515921bc41cd94310e52149457e480d8fa6203455f80db22ca2aca406d39122ca2a723f8c5210fe1202610b8a8686ab0d549b74805955a48cc4028af1041a2a4a402c803156a0bc4052852107ea48142f58f070a0a50c47184803841a2a22400c6f10d550d564f283548efb18343be40db8bc21b2c33880db26551ffe561878115991fd654f8aa08fe70f2c13a8f668b4f029436785a710851fc606b85a78b4e4caa1b5c34106d51fbe1758703158908a61f882288fcf4594a1947e58a52207a3edc5e10ead12565ab86cd173d0566309842d252a4f1c985415782b2055c5fe414f8f1a12540a7912f1e3d0ba61748b5c817f0f641e5834e804f1d240a64023804e008c05f8075245e502a3e6c3fd29dd150e8b28b6481e7150c0799165055d175e1118ab48a87)) (q (ReplayFast.packedGroup 6 0x8ac007804d0082086e11c81c18f4e15aa081c2970037086400d810300420adc10d410384462d4a00dc2190042185400d858f056e475a00dc01b04462e2c9c8854280370864081801b04462d4c0e0821b8b1e2d52081c103003618542c791d70383107c13a4103804607041f682190042006c11193e10bb2040c2c788ff296e241429b85d0838308641b3401b8042185400d8e270fc5012e3658cc4803708648b2804b00362e7c5ae939116dd006e10d804b22ca0074308911d003607043568b4c83830fb42d3812f16c5006e00e85f516ae2d9c5c182f10de209940e0801b0eba2e2a10dd16500962d7c5d0939116e1012e14b8219043617d4025841f0c2245949f0910f170e2d442688b63018209de17883608097086c025861122ca44745b18b511022134210dc219004217b43089165003a09dc20f83b30c824f1c0078469027608e402093a1288e1e6459b8b4b04362d2213bc277009504ae319812b038904ee09d84690ad5086e3c086f11efa123459a41c187ce0d0410d82e0820b0f9c1a040218042041414b81c122ca1f541d2831d2722088c663431d84463652082d16500420414010831d03760da218ec1c10822459418e83a5003a4f842218cc7197a0fac17383408887088c9c88d94874b088c683431d99be36f49c88d1e838316241b4802103774ea40bb864f002204cc32181ba82db44740ba83ab074a16dc09981c103c9044ea36811302da130c10a4113885218cc2708127063a17040894411852e00821d2d11d02ea1b921d1c6a51be5040e5ca8df316fd008601083a3020608645cc916527222da21d1c2190042088c8b283a31c1e05621d1cb8b16a64e445b2434187261032010c219004109d635984608043008413a87d5077d09d601084ff02b100865a1802127c22d2c8b2801d1c1e0da473188ed220e37cc59d402186820da401085950cce52da010c34106d24e9c202804b04ea23b488380210dd6110c2ca94b68683012c9f0834086cf088c5ba4341868237cc47f890522ca398c00e42779be623fc482827584461a445a940238bb20c5c01182750b2e4594a4f427584ea0c5c34f427586ce4c5c18b8275074a4e14a1494d5026a0ec43818571189909d61b39317270a449c2db85b9026a10041d886510392010493280b904ea07141a3841106ce19441d88135038a0d1c9c2931729aa072493291270b76008c31683b105b609dc385875f0745104687994e107a210421dfc21904462e3209cc13900fe07221b3c023062e1a7c36c4341844652b2025c21904462e52011c3170096165c8b2802281030d9c6f94023862e012c2cb841d07f2083c30a8579172207441d787d50fbe4fac29a8b1b05be0fd4366808111da23d48838845077e0da46f9859b00460c2c3cc834127e1166e10f8a8e877f020447a884511da441c5c880f322ba026c46583bf00421bac72083170b2e03cc12284c101a60b6a025c3170d3e012a081c21916b1012e1078317297a04d498b950b01361f543ef8103009618ec612856f17a5040ea5e87df0faa4c5c09a950b224e16dc2dc83ad07f2083c20e93eb0ca218bc87982df03920b2c1ec926529c20b74375859b0d0e1b5461c82b30cb217dc20981028dab0fd491a459b97b62f3c5ec8bd30826166a34fd16500391a5e2b8862e8d2302045c946878a2e2bfa32cc7871849194609a840103a20c2c211819b06bd18be1d881352a164c5ca1494d50e06065c34843a3874604d4200941f273a02fc1e88045252203f4315935f26ae0c14208c6ff05b90e8e09a840106160e8ca0f437180e2505214ec05d053a38d21a3d385262e5354a14819686730d1c19c436b9b3a37cc6b1402386160fe4011421189820842122c5f1082209121a0c03306990cfe1b5834106e20cfa0cdd2a7033517ce317862b0f2d0e961b483a5057600742f987df041e03243ea863ba7222f643568bda8be7083c1d282bb003a17cc2cb45f98fee02022f9c0c90faa17cc5e98c270fbe204461245f38faa4c5c32c85f9177a08642f945f9819203ac22180c10dd608645998b230bee0b8c31d45f38b2a2caa2cbc01d270115e610f8a8a8adf099417286d5010114d610f8a9a874b0e941b4451fa7222f621d2c2230576007410783a48a131b341fa8800874b03245e8949f0db24c5ca5043618de218ea15dc01d0096083c5ee404b8096007410782bb027a389c5f28361019216245f34361a62e2f8c28f81352a16026c7138be517961f7c368850517d618b42a882f105fe40c215dc20f04462f82147c3d1075a0fe48794241a24e16f409a81d1075a0fe420d830b039e0a3c80e413d841e086459240918e1202442b740638dd64e92025c789003b012c00e822300c6090400e82230096018c676869f044600740258063027a090610c8b60827b0074111804b00c633b4082c7df06c1018e09e8105043216bc39980630fbe1f547078369075a2d9c5b78b6316e21b2c6f988ff120a474495f8640820b041420081e70ca2341c0acc58906d104f60ac8219027908ee39c8640827b383c1b49317027a16245b44159a62e041610c8b64809700740ac8105003a0ebc11d80f3043e08640258a768477087c149875882b3087c5604105803a088c10f8ac4803b0564082801d044608ec37183a48477142400e823b04322df211dc15901920414111801d0576) (q (ReplayFast.packedGroup 6 0x32400d81170fc22f8208bc0c90fc217f400d80c907e234343e98d0f0046341429086cb289a23d444883cd1a06045c2898ca50ec23c1c24d8504822f207c8b6809b024a341a00dc0c90fc2006c06483f1182a1f4c60b85fb0046523c606401b81921f8406285fd01921f4c0ad8513060207c49cb81171b623334011862d0036366a08bc123022d07c628981f11b6233346d1802304ca1da47228d9a83e3144c18b812302b207c43b48da483e305646ce93ed199d056e8b6815b1b460f342c58d9082b7440c8b685fd062e056409ec13d1b49056606d8e8b2292042a09ec58b079a364a08bc3010a2618b48e4902100971b3402540c9802603246098be9186a389c3ea8c29186e041e73185fb0979032606480d8813b1b341f8809d0a7a0a2c9f783c30466056c08b81068193004c0e680c5082a03247138dad0fc60bac8b68ccb04ca1b3418d88251096183c0af81588193004c20a80c50bfa07341f8813d040a1f541d980c91cc623b4411910702be07c46c38e8b1b0907c620d81cf05be07c2064c013019237320f8c013082a073447688f91046441c42481f102a60ef4432826519ce3a2c674420580260fc46d687e31b42144c6658e6304ca1b3418d831882b30fa46b4413d8bfa0fc409e87d5220605640bac0131b963734a478db882b3004c3ea8415018a17f473188ed1046441c0f885771bee328209ec013018a0fc46d687e31b420bac73188ed1046057c6b491031b3214848d586eb04e903660098c548193004c6e5827719b5008e88181230026144c6098d0b199636b40628360803b004c650401b8da2472481040138446086400d94bf0036004c8b293808027032400d87df043e04f4149813d01b20da400e83f1083e0ff42c4802302b2004c565415981b20da42fa841f07fa004c583948f1625008e0118013162904f610f851d245214d488182af01b6008c3c840c9a9b2006e0ba8341027a45940ba83410fbe04f400d81590192148c2938725172e2e9c32080b10889032659b820f02b22d0c5a4801b027a17640648369003a17d410883f1062e107c0e983fb0c2a036c37882eb1d1608142c788ff12061b0448287f90f721cac3b1869907664cfc3d68b4123ae13042f6845d1dee53cc27e9377052108460118b4a841f4f8409ec01b0dba1f7c1078159165604f41df8b2900462ccc00d80c906d253c4102858f04210efe011820f16661ab43ef94f0868314dc0ba834102ea083c00d910322da03241b483bf0b12307a1dfc20f003645b40118159185a2f9435687df1855056600d80c902b105d6a5a8537003603242a1836882570eac0ba869d02550d0636e801a848f0e4c21340f38a5a4a7a06cce0f0821008e06c82470faa088c30a8c03004603241b483ff01e60d02123c24701b3036434f424781b21f54111820f17dd036606c87d524121f4411182190faa0364a098b650faa03645c9855f003613fc1b4842d0286091c5c580b10881091e06c87d50abe13fc1b4914101820edc37593cd0b12163c1df8247296d157e06c87d50db103fe17682f317b103ce0f3949e81b3088c3ea80d90c160324079801b0be2527c216929522824f1c07f818104164b2c2af853f0cad157e00d8317232e141c8dc40d98faa0da4307855f085a14dc8a093c7019615bc06c85e3080615e4057c0af029115e610f87e70bad15be3ea83690abe14dc57a455f8faa527c00d8543a2da0d062c483408a6f12fc00d40f381e6032400d45358036083c5458a990ade4e4404d915d055d0d1e1a381c48127049c0e98611034618943278093224512fe25f81270c4a144400b8528897f1b840a183d10806078c25f91008a23184409981270c4a03e404c42f785ee23ba274c5b703d1130e5f587db17c511de37c8d0f081e35b2230c17106cd116e2a387548883163c2c48b89088a2e3221fc6cb07264d42040c78101010ae62ed82b8884f17749b34425a9e22eba188c3e706210916720824488230ff431b4183884a060a1f6c3fd087d0aee15d8cf086ef1e3c220431589d2157a170c60f0e39006e170801b1c4e104211ac33f1779006e107823500362eca11ac20f046a006c5e04235846a1f7c1704235841e006c5e383770822109c00d82e10faa0ecc11a81590252110c30b83ed176a2f24a478bbe846b006c170842705e2149c2fc86cd1cc623d442283b307fa07442408023083a16241b48129088618b430492d528ca0c545df80a511aa08d413184771e9a0f8a221d46d22ba02ac19644278036008c5db437780360dda208c01b29790e963e08b8281c70c540714381a60e116c0e443778b2a2ef21b3c3b3038d0d061078c0e863b0e4c5dc4103826e14fc081908a8623101c9c942e18036528a169c051096d05be0b78310856f15dc1b44275884e1e341c04211977a1b0410840218756521c21182870051006e01087d50035008600d87d1004104ee12590a68043008400d813b085a184c13a813722824f1c9cb821b8286032c932804d043509d6010801b02764594180837706d202ec2168615028609d42c794b700fe3e2213ac42d0286450429c8507279a091a09dc0210036074c30985110d4210b409d81428037008400d83690a7e0b4a11cce0f06d108ae18483932421040e09b85ef24a2159c3b886be8037006c0108103272e50a40f383c924460f3c1e381370bde) (ReplayFast.packedGroup 6 0x9a409b856b24a23bdc23385c10a8230740b4852508561ca409087790cee21c41b1862902c245d2062d1030127006c8b2801307e23de41068c35180a308c1798174810b004c00d816d28f1016e1f8843508b216ac13e402385da1b4405283d50b51006e02d87e100b64d6400d802319da1f4c67a820d17ba4ca46758df311fe24143ee8cf30fb60a5c677402380b61f8402d93590036024c2fd80230fba137c83e85130a2e0a5c20b80f7266232e49c88d4e8047024c2fd805b0bd64d6400d8023220645b40428bef17e60faca47934517f102162fd820d02b20312011c0930bf6016c9ac801b0046048c0424023a6b2493c2f581011a6a1f740114101a91e03169a28d3c8127016c3e99359003634fc04984df19764e4414b8d508127016c3e9801b26b208345fd4091879a1ea2042c20d17e64e445e6405b8026006c02d82bb262e449c68b85b70baa02145f4911d0b5e06340a78cfd1a1632a469487811eae0fac36885fb29161f12042c0131c82346c89385d5262e345c9c2809b041a342c3ea87df1a52349c3658521012633f46f988ff111e241426d854f0f69016e009801b010a024471387d500b616bc3ef8d2f1aaa357c6ae84bf0bba37cc65b88ff07ea1b348ff405b80261f540ec819901ae4c5c9c2809b0fbe016c06280db0de2308c2d68d76818b004c61a84d1018a0e6a02dc01327c630dc6c38dd51b8e03140af8825104e223c482880b109a1fe402d40d78026318a048c0850122035c1d89317031a449c2ea814f020205141f582e704320844083d3bd0f71040600993171b3208bc66540d78026024400d8297097e35349c88cb68123004c042801b01ae100409a80910fc644040f385b70b7651dc0098555182636bc6d080c526ea1bac28585310339024600d808501ae4e1404d9317012208340f84091802606642aa8c131b32103c062815f104a209c4478905101621343fc805b0fa236b202dc2eb0a421b2c77f810109b61cb41dc805b0579021600d80850faa4f843ef8091012709043b540918026389c5fb8d5f1aaa35742ee80db0a12024a042d3e10756006c06b8401026a0c2c1af80910fc64e1489387090b6e16ec332850b038a0724298817901090246200813507560c2c80e81d126264e1498b809081af004ca444093a1ce32da015c0132049006e00d81070492137c3ee85130fa600ac06b9329052e024c09281e7026e4e5c1e381fb2852086a092cd1f020a33e2049cd0d0126524c682409399ee37cc687402b820e17ac00d8249040a1f7428983010ed2152c2b883cd005600040998511024e03e40d18093204606e426c40d7820e006c12487d3040a04940fc87dd0a2641f428b87dd26520a5c1e6820f043e088c2fd810501ae35f2111cdbd2722337a10fcdbb0d9a1b2c66a41f9824a081400d81070fa6092499483cd0fba144c731912911da0acc2c59107225635d2092c2050036041c3e983f1024a1f741248297079a07e4107c1e7026e4e5c1e3942925ba050c0e4804d038107e66d28cc71b46169c6ca4125820e006c73188f3112e23b488385dd0ed214f42a582050ae21f4c1249329052e0f3401581150aae162c39f8df31b2500ae2f583cd00020a5c32482490fba144c180907d2652181c0e88199234e4404a1483c703f607e40a182c50a0600ac891938b024907d695984e102df0f1c7ae41259f6a425c85e90b30d12122414e41078026041c0928d0b041e3d5c18b946b07e2006c25f8ca905da0a5c68b85e10da24d42092c013020e389c68d87d51a52083c1d18cfc820f004c00d812505ce041c1078205044605bc0fa8dcd020a35ea0b7c2e70812087c00983f11b0e371c6e68ce9061204dc0b74223840a083c083812500361da414b82e70432087e08282108433004c6e393ed19d1041e3e881068423004c6bb9391197d0496083801b0fbe0492107d3e10035049600984bf19964e4409241078036041c21887e30026102414b91bb252a45040a980c105ce083c894831110d2212442988710ef23c7c375923f04220edc6e5916d19cd08460098db922da33620bac5e1087d041e1f8801b03b208443f18e2727c2041c10c85fb1be623fc4828e63052e05d210cc013097e33a49c882971b8d041e0098d8709a2041c6bd421180260a5c3ea8d99272212fc665420f802635dc9c884bf197d081625f801a824b0a5c6cc407b890201ea00dc01b26d604920ebcc1f0b1630620b7c2650bc21b440528e45090643ec3b188470b661dfc2b5412582de07c200dc16f003610c418b81d7026e08143e991a722da1e1404d949b0602083c5f68beb179604143668bdf075604940e484c30c5a010412583d4841f1f4c8b6820f18722f640829391180e0494612420f8fa645b41f8820f020a44ac47f89070ffa18e424c8211024a2f3a107c123041d0816009813708620fc48b98be9186a0b9c8b6939717ae0c0404d82650d9a503c1aa83251cea099a0ebc16f176a006c0b781f10fa61e141f882050c72075c0918211841e084428f8c24842344ac06d88ff09322f4a107cbdb2722309a0ebd10317922efc0eb8bc6840b21a44359107120a398c616912b185507c60098bc4824b04dc8d383ab024905be106801b82de4dac00d416f80361f7c064415b802631ba092c16f07ca071208bc5dd0ed2132c26684ef0d0903260098c7a8037))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac8db87dd018a0f345de8c750a2e03f46568ccd198e0fc409086cb089e23d427d889101360ae48d385b1022a045a07ec51707ea0294282844f1b460bc424d8f06818f024c06440c580360da49d4816f274d024e00d8369002e024c2f591b70a2e048c1e681bb020608345de8bb3177e0294282844f1781025600b801b06d2074490181e7272e39dc23283cf09ca096a049c01b06d206ec42c4035898a08b2011c4ed206d005e01087e100360da401092d5076604a43ef86052206100c0e88035086e005c0008539018a456c2dc85b70afe13742be401780360da401092d5076604a43028681002e02a4011915b24b216f404a40358042006c1b483b30fbe181488184030caa0f4c01a85390126031609480a90a5205c4a3792ee806b0ecc09486050d0203140549339006900de20180370a520a92062c605080604a432a832d07a60caa04ac40303a204a4196801709b9007e00f845a81274cf401a40218806006c1b481d103b2079c88186e1012609bc35d8021018a18042f580c7103e1f4c8808017003205ec04d87dd0d0204540008645012a10143bc81010dd603f407f82f3193213441238c6481ff1de41f5820d17921f0c48387fd086a0c745db40fd98fe1f0c47f888f120a042c0908d331a6e34f436592a4818b024c00d8369018a1e2c37082d10f42006c1b48171025203f41dd86a8818b006c1b480930dc2025616880c480431b84201879302fa008438080a903d1024e25f801b06d203fc3c9878b085e04140d586e10806074408980930f4251ba049d47f012a024a089c6e100360da41388171020a538c977873b2931041600d836901fe1e2c20181d10fc6031c00c84c9245a04060bd860929c61e842e4946f0a2903fe00d836902d603fc304874309e2112a07fc01b06d21b8413880c582e2160a049d2250d921372048c01322b1008e20185b90a8e1c6c2e6401b8036008c09a8085083a4c5c893839f075a542c2db880d0036008c042839f0d2d021600d9165010a008c1d8801b0ca204d42b88346810b008c00d93590d762162011c0850fc2021409180850bd64d1404980c50122493c04880850fa6024c2f5801b033245948db8517041a2fe45f98bfb179a03fc052812f00464fdc27d865f007e4642048c0850bd64d14042881f013645b400d82b5012608345fc8bf317ea14841f5809109f5031662d8093810a1f8404285eb268a02140918093010a17ac00d81130f4e04043f98305018a04dc0f393970ad60f1ca14804d244248c2062c08502260404062839101261f4c082812702c20492093c0850fa6024c0628105079a057a082c13d18fd04060898391010a024c3e985eb00360ad4201916d2202045408083cd024e0414092c40b05660bcc228820d180104161068105084e0bcc6154101810a17ac2019101022a45b400d82b502260e4404987d30202102c0928427041a30b2092c2b31afe0bcc2284113810a024c00d8571024a044c8b2815d02b2057c1f3816105662ef41068525179e075c0a78c0082c3083407f810482bf048447691071be635842c58d6482bb04dc9cb942902b9056600d80850226459409287d3027a05620aed1a7038a53540cb41599b2636946d88ccf1b3a14941f8814f889e029427d41458c0e1642092c08501261f4c00d82b5018e45b4089812500de01ac093840b027a051437582d705be0414106831d08a230020a2c5fb0f8e23fc4828e63028a0834615414587ce0bcc997810518d5049e042881f013645b404987d302020fc409088ed220e37cc1b582b30e7e148427d4125810a45b408986490bd6100c8808115018e006c15a80930fa6071c09283e7024e0b7c09e8105056605147838699046905161068bfe827b08345e4412788160f9c0a985eb03b20dc437581270bf61f1c480885728820acc179932f18d5049e3238126824b02140e3916d0226192404987d303b2040409282df07e204f434c8c750bc23c1c2688da30ed2041a09ec33f18e5049604280c700e2006c137809328020dc420286eb0249049e09384d1048e373a093c3e705e646ac10681d6824b02148b687d3020217ec3e388ff120a04860858e63289a368a089c3cd010904068b6813c812702141d5801b079a048c0008093020204dc8b681950391040600d80850756024c09185eb236e180c1e685710202044a049d1a725fe1c1409981270125044e04285eb00361fcc1d584230ae20744a6a942925ba072409981df09ca0c4c93e41018c06108c2f581d1080609bc063831307c6006412b80d30a921d141d04093812600a2062d1650035030e203805a81270f2479a40858026318c04980851c4e1f5404ec01307e231bc64b8ca10ed217740834093803602143ea816d0126004c1f881cf05f20b7c1d3841d1c4e2f1464b8c9f1942275c2fe85dd1cc61b3420c88ed11ea1aac4119107108a1bbc37687c50ef21deca4382870d7a323c04e815d01860a8a049c0130da6311a042c013010a03241f8801b0126031408982d9020230145eb839305da10343e88c368203083406440c5818a08343e89165002630145eb8c23025e30da062c01307e21aec3e8820d186e301461185e1020e45b4a2d40938026006c15887e30126044c7bc80c5041a268c61a80ff180a2f5c184839306221b34228805b10d221b418f8c290ec61d9c3b288530ff2) (ReplayFast.packedGroup 6 0x10e420e8317022e056c009841322ca07c40e6812b019e182404f8e27032a1a14476910710be37dc13187790b9a15f2095c01b013d045e36692d5019e006c08089e70142027c47b812b0ff64c840ca40bf843208040e740b5820200bc0f84063883a0fe4185819b069900ce21d82f905ea00cc0be86cd03ad00ce17a80330872521411882df02024594101403385f20bd416f916500661a9c315866f013e08c420e8063040a0864103831b026a1dac98b80bf065e5324a14820f2562148416e86eb0e52234488393890e1a05b2031c09b1c820fd49fb8063262e2c6c3668289108a23d43dd85dd052e081c14e406387ea0cbc15782890bba4df2019d16505f2089c17a841d05be00cc03181d1270a542c8ae80dd066a081c131821911aa09da031c45504620b7c5418425047e073c36693f7073a06ac948825d2546170c33785170ada06742ee80630da900ce17c83f905ea11540198231083a0b7c06082c3016a0cd41f181e3066e2a0c212823f039e09f436683f527ee06aca11819d0bba1eec476882305961f540a982a3022d08fe10182010d9a086211bc277040206aa101c20104060862113c2f507f21fa41ef81e322ca52e40e48a8284070284a3a89e683bb179408341b1a212279a0b8c0a902e20b2a0d3c6cd16ad069636586cd17a506163e58c24821f2d743688b9e816b1f84059c1d103a6027e0f88201020100be3ea8249005e0072027c2eb05c6081201bd031034a3eca017c09f08a600bc0bf8750805f013c04f8e0f07da0374306841f278e114c9d68249005e00dc21d80b3021e0cbc31681a7019608dc06a82bd016a0aea087c2f901b102ce04f860d040609248b2828a806f08fc04f8e0f07da03743068203275a09241d780d702b602d40ca402f813e107c30684e10302080c9e383ed04920ff436281e3016608fc7c48719005e1d1c29c80370d260b4a059c04f013e383c1f680dd0c1a080c9d6824905ea0af414580b50d720aea027c7bf013e114c06083ed083e0924158874f021e02cc028804f030a0bec1b04185883e027c30684e10d8a114c3a7817f07da09241fe82a91f121d1c34984b70a71043e087824903ad05fe02180412a15043e08782e304ca027c1f6860d040609240c681950b8e035a087c09f07da114c20f874f0eda499408783af047d043e04f84530196107c30693c7046e383c1f680dd087611ca04fc3690036027c13d8f39030a05fc1fe82930c22121c08781e2830b027c1b4801b083e0ff40c284f9015a13a4270418586d2006c04f827b1e720ff40598109021e0d5427440b3849202cca85417f813e0da400d841f07fa13e444992a10d46138204fc41f013e0da400d817f030a44cc1b4801b02fe061435e80dd04920774a85852924ca0ea43ef832f0c5a069e3ff81b1034e3e6a0eec3a90fbe0ff413681dd049205fc0c286bd018207440f485bd0d1a1f541b041dd83ba09b40c28369003605fc35e80dd044e01dc0d88f86844f09241b4817f030a1af413681dd0c5a0cbc00d822701ea03e40218f8a844f0ff49e08fd883bb0ff40ee87df01aa0bfca7741dd84da06140bf83fd03ba1d4c3a3871883bb06143ea81d107fa09b40f485bd0d1a03040bf86bd04920d82087c41f27ce001c27040b3816602a420f80ad0efa0da400d92bd03ba16dc11393c70326043c3ef835e86c300740be80d90ce206321afc26f0faa05f400e80d901b60632087c41f07fa07441af93e709c2043c00383e30b7a4af21afc41f07fa16dc2e2874925790d5620f93c90a510d1e881815086830cbc31690c2863f0324117c217020105a6256804725a105860d7831e82bf08bc0af8bf902d22dec1248d3d02c2087456f4161845e057c5fc816116f605a60b482171a790586124813c82bf057c0b0400b87a650f400540138026146206ec01301b901ce0098072865f004c6e2432d80264c8a195c013065d0ca600993e2863f004c757431d80262a5a18dc01315750c660098ca88623004c5f443098026167216cc0130b3d0b5e00985a285a3004c2d242bd802633f215cc0131a5d0ace0098d70855f004c6dc429d802630a214bc01316210a460098da08517004c68d4287802636da13ec013165d09de0098c2284eb004c602427180262bda134c0131b31099e0098d8e84b7004c6d6424b802632da123c0131a9909060098adc846b004c6aa4233802634ea117c0131ab908b60098ae88447004c58e421b80262c0a10cc01317ad083e0098cd88413004c66542058026339a0fcc01319b5079e0098aac83af004c62341cf80262d6a0ddc013176106ae0098b9c833b004c5d241958026325a0c6c013191d05f60098c9e82f3004c64341758026342a0b7c013186d05b60098ce8806b00d4886415f802635743f08d3d02be082456f416980261f846ae416184022dea0afc013027a35720aed09b0aea41120accb33042e305a0a7c08f289504f62f591270129025e30391e1012e09e209bc5a12529049e3d887b3006104960928b35014a2d02092c0a11191002e1e3800a8243004c685821716d9045e0098c3704022ec2074c0e901f63e32089c01328e504162f58ed88207004c6708ca9225633a2080c013168d03fe3d1907681fb23b49dc8b62818f073419440958126048c063409380360da406386010bd646dc04980950205024e00b8093018e)) (q (ReplayFast.packedGroup 6 0x27a0b8c605002e006c09a938502e20da20ced315006506262f591a722024e0c03581fa83030874064416d82d60da20b1c16d0411057e0ce82170521052e13482170355029612480a5041d051e0a884ff1805046e12586cd02bd03e62f484c1052903ce07986cd0d96310a079cc910da2312205cc095063d029605280a1035501860798374809300c4024850f0a5e4ec430685150172003c03083c707a205ac1a980dd253a03e424f92cd0f3203cca15814b028d03e697f86c51ecd0126024803100c21b9c0f9816b06a603740458448809300c403086e703e602e420f83c70086014402492ff0b0603dc3cf833e817302e4018860d0a2a131c31f40b980c207cc379406180c21d3c030860d03fa1452030c03107824594018860d09c2478429980b901821b9c1a9806102c503de0b5800480c300c43f0806102d600c4373808a80c300c40b5835301ba01843d387a508e6014419f4061a2ca03dc0e9803100c20f3c30684e123c2140c29986e701f20d4c0b5861d0ba615ec08d846d0d6a0cfa08dc0dd02361eac19f80510311046e23987ad00a209b418186610a26073207bc03100c2183427091e10a661b9c8b280f9001a05ac1a980dd0c5611b40c087e10e9603dc0458303067e07343d5851308e60ffc201814a81ef037400284010b42144c180811b25ae03dc0c1c1b31f6503de07b821f0ed206cc7da411ba34e0b1401b80f70306046c10f418383663e4a0c0c74d01f200c437383530c56074c03083cf0c1a478428183cb02d6037483f8339067a051a07cc061079e00c40e9818723c2140c92b40f389aa0144a764061806247840c1905f00c2074c01883e10a06061c1a980cb01e6060407c816b0fc214bc1a981a90a5e022a0d4c3d9000a03740e3818980f206240d48f96838f01440a5833f0f4a1eaca15418988e61eac0d484911f31061e2f382cc83070f04018406180c25344018852f0001058e6458c8918a219c4640406180620d4c8f0860d09c2032c07987e100c103ce2f585a11ecd018601883c10062183403086e7278e4eb40b5835301ba03cc128857d0b9a5304002814725ae111a0a3c08b08e503ce0e980310c1a13848f085030af607fa05cc03103a63c7c2bd921b0a0618741bc406180621b9c9d6916503a60f8c1a9816b000a022c1da8331066653b490d853306061eac19f819b07b6144a01dc51b0a4a3242018d165006100d61cb8399057100c60c3816b264a0914017803101ba00d42f7828901e6091420185b903121c54a714035830e01840b5803101ba4c940c48245005e065430681d3006a0a240798403007607ac0c1846f0d8a02e40a385d30a8a058c35781ce828f1724a7140b9848a062420181eb07ae173c0a3406182d6061c99280b9000201820a3c189048a183401d86c50e62051a05cc16b006203740c39325048a00bc2f7828a80c3062412281c70416079401881d30c1a174c2638061009a05ac0c39325048a062406e802f0ace0a2a030c189048a02e403081eb07920f1c9c78146841706243898244839f022c15141c7831209142e48547038e00ec07c82da838f05ac01880dd048a00bc0c393250a7e0a24079c21d052500ee201915e8063061c29682450be213040b593250c1a074c00080f30e3e174c37b86fb0a8a00ec01881c70641061e122802f0fc61e2c2c1818706860624306857d0b72073c10581e4839f091401780c902d6073a0c4c16b032a09ec12d8189078e0914306829b005e07dc13e889302910a6e1e39459005e0184449827d8516037212dc189085a05ac122802f264a1f8a0c4c16b048a00bc306827d008601440c49325096e519435887e305361fba0c4c18902d6091401782890435062613e805100860cfc13e804300a21e7c3d58245005e05ac2c1818904b60cb4a7a42a3876a0cb423f429382ea0a44134825d04110a2e144821d0b320a42144c21d04cd09f60b5819504f651643be427b8ce6091212dc07903cd091612d816b0489096e0b581508493028c0528b34832b09243ea8249085a05ac30680c9043a05440ca80dc849305ac011824583da026605a821303cd00ae36682bf0f75008e0b5860d03a6054413d864b005604fc0d180f9030e01848878245098e02641eb80dd03c208742e982492456526412d853100464e0c39b833f04cd00ae0b581511db21f8c2f880dd043a00aa13dce4102a1071e235873482ef491428641739ada35ac3388d6282d74ea40b58177038e071402180cb08b605ca0b5c7a102d500ae992826702a2459435c84010056192c0ba820904ba09a4449832084bb029436892470905092638887e284873fcc0ed902c8207040ca7f8b34847f08fc25184a109163f3211fc7cf094e124c874411f8b72047a11ac48f21a5089e2b9857520b908163cf92588407084c06e41cf843a03720a6c53f0a8e053202bc3f900ad0736a7b849d092642aa0cdd4630926129c85c4195a78e09120b6c217166904ae34181c6822f17946f9810711fe1d8c40e84f706a1033e0ce8201053902ce0af865b046900ce01981e70426018e10380b48067036401987d5003900ce17a81d707ea0be40be86cd087600cc08b80d7129e065405985dd00c61eec0ad88ed0826208c8838df3019e45940f8809f0bfe1aac98b866b28421bac316877306ee090a08bc2f503ae0fd417c817d0d9a) (q (ReplayFast.packedGroup 6 0x4de10b8c0f17fa18845f7405b827a02e2022c0b9037a181c95984e1078e01142f584df02463d72022c1bf037a02e4959805b008a068a060cc7d05d6313a022c1bd0172181c270842907a60f1c0228041026e0a9461f80c0826f0c0c8de82fc81830ec402281bd0172181c27083c700820f4c1528123026e1f740b9405b837e06f405c93290c0e1384214840507a60f1c1c887dd06060304104804500820a9409194970c5a05cc0ff903120e2076c1938b3500b60e92104c0b9037a4acc0df81a3834649120ffc217049212520b9c62d01e63fda060c16d037a4a5463f80b9265206f430384e108520f4c1e392b301824a540ff9245295e010409187dd06060a9461f83f106060a941048c4f02e6082c6628ccd039e4d72105c1cb091a31f2104cb8b16ca2e4c2d38b3483ff02e40de81bf00fe068e30384e107a250c4a4e81a283fb424c0c6909081730ec41d980b883f3120418441f389020b5a0f6c48105a107ae240847c83cb120423d41dd8902473a0ebc48108f1001624e800483ab126c00241cf8a3600120e6c5250009071e25180048387164c00241bb8b1600120d2c4930009066e2488004832b122c002418d890a00120c2c4a7000905e6250800482831a6c00240cf844e033a015c02f0055025e0a0809682e31cbc80641699a0211da0b1c66302d10146028847125a2156c000918282770c5c09d415f87320e5c62c414b8fea2a8a0a3c5eb234e010c47841358cc61e52083c005039a237c0cd40c3892e0012018c7d300621f540a381350faa02549064035806a090418d8297045a0bbc3b480c2806b00d40834143a206037209ac7d30faa04d40a38ed90be20324106821d01ba0a340f841358faa1f4c09a8195241904d63e987d5026a051a01bc0f3006d04e62cc8004820730341008b8a81f3085c10687771651036687a905b0b060ada067d0590aee43c205fc1d501f101e603c8004813306940c2403b80764e1409a8ed9013202fc1d680cf0caa00cc15891c901b21cf43a9902881b300ec05f83ad019e067432a40cf80760a3c05fc03b10b2026600d819506d100ee01d81630076300c06c803b2722052a01dc3ad017e00ec11b9391013100ee1d6841f007604e40a140bf817e383c9ef803305621f7c3ea8c49065e040a065c0cb042900ee1b283b102e2001401d80cf1806052c0af825d01b1033e9ef8237019e026201dd4c102e2029405d803b000a052c0af851b089e1b447fd86f51ff900ee3ef803a819f0974067403b800a029405d862d065e14e401d900082e3001405280bb166a02fc1078171042e146c10483ad27be53047fd87530a7105c6107844f03f1051610882bc826f0c340e74111839211cc06e410d821a0444097c1c3038d04863a084bb0009045e17881d68227450494a92cb09f2001a083c22d0726090207bc4b9047e001206fc33f000903668b28120813b113c002402b80560c44019841d0b0900ae10c809d04ea0b94720829d07ea177401580c78faa05ba04ed2f32209026601993eb0225008e1c88231013207c404e802303ae00f405ac20703cd02760f883f9040e027c0f39317026a00f40c6834b03ae4e441e8809c813307b405a80d7013200f40eb83f30142031a06bc1ed27c20262063c1ed016a0e44118815b018e035c04c93df1c1e00cc1b482b105fe1f6408b801c818f07b405a8323072a079c3ea8e0f003a07741b4402381ae0e440f887df02fa0bc404f80c707fa00cc8fb80d8800b04dc0118267000a1f4c6c94005804604dc13380050bce2ef490387dd1b2214ac01180df026e1fb46c481f303d5001609b802304ce037c59f8d8b0bbe05c460580f71b1a0fdc00293290376041c011813704ce05c4605800501be2cfc1fb8d8b01ee36342fd87630ed234cc1d8812f1986479c0a28d0302f23624a4787dd1b2105e609b80230246099a097c023026e099c0bc8023026e099c0b88c0b000a4ca40dd80f7025e3632002c13701be001207bc137004605c460580df01ed05e60918d88826f1f840bc40df81be008c133813704a62ef209bc023026e07945de802f26d636420f2c02303c904de011813703cb037c13341378fc2008c6c4802303ca008c5de860701b64e446c98cc3026e22aa0f9c023242507ae3f881e58706340a06fc02f1779021618182b50609008e5de808502d610c4002821d0046037c5de4085977a008c2188085000a087406fc25301b902162188369010a037a011c431177a085c0f28b3f0036025414384ff0045079610e821a839f09245bb41c788920372010d359004106ee0dd8d610fc20aca0ddc431043a085c5728b81027a0aca0b8c1ed177902de238950f08dd02c6258808a813b00cc32a403d8faa05c404f916502e2027c7078369003a107c05b83fb0376056c009803d087a0e4499b403d82e2007405b80d702020fbc0dd809f1c1e0da40ad8df311fe241420f82fb0c821844007800d221e03041b085e50f76217404e80b108d21b043b1803d284506ee0b893e1013d06ae8b282ba8353190404f40b78faa06a4707836927be00cc05b82fb02fa44ac00e41a982e2027a05bc171016e107c04f40b791fe2414481884d0352451401987df02fa05c43ea83ad013e44b40d586f1016e06ea0d5c7d500660ca416f87df0582098c0b8839f02020d844f386c1047506a60b8839f05d2) (ReplayFast.packedGroup 6 0x19601b840125fe0414096802f027e0f14042806502de0bf2042c02f0109025e61f9221069100de0b7802f006e459461f403782de020408e806b0bd6037401781651eba025c0ef87dd060a18b401b416582de020403580dd005e07ec1a4854d05fa0ed40b2417583860da208ec5eb0c0e07d204bc081234e04240ba8081234e4bfc1e3809700d605bc08e8193034e037a08ec02f023a0c120d3c52f0101025e8cb855b012d064e3d581e502cb06d40b24175a0fa0202035c06b00da017c45b91a680d7181c95984e100d60f1c9e0408182ea05bc10e802f0102079a0bac02f019105be0b79103005e032410e84bf01b905be40f80a9015a100c2f5910104f210b401780212206037415a821d18ea313c63f80db26d631f20b2c1b31f51044e109821d171503fe07f811303364372087c1cd039e324204cc10f04020262076c3cb078e0b5428380ec82c742f40c690b282bf42840c690a282b70a147c2414b8c3a16d20a4c149033606147e741499fb606948764117822e3f3c0c68fc8822f00140d290dc822703fc872410f821e2cd436781a681ff07540c690ec815f1f840f3404d8142045a013c26f084620fc013403589c61582018c0ff0fa600c407f831d041a1f54138403181fe037401887d30faa0d1a018c7d302961f448a080310a0e0132018c7d301ba1f443ea8271085a184c9e3814b02ca17c40be84e1228200c43d7875709f2064c79c84a5006a001c21084e70225013606e85f1228202bc31893690292013497840af81ba17c48a080af05c1052e3ea815081ff037411180ff15f6052c54d821704a62a1a0a5c0ff041a2bea08bc26505ca1b5a07fc7e1044503ee0d2818d1f5503d60ff81d503b503b61e392c280cb019431980ed090d0396300889a805b00b4033409181224812060c14b02be052c633839518b502460338091005b04f400e87dd005902fe022935a81231f84033c0bf00ce00f404840bf8fbe019a04ac0310fc5024608b817c811f006c1b44089809a13b49004081812a01f698b803a80cf019c064407b841606fa027c60324924bac8f2401d809e1f7400e404f809e4594034407397260bac5b240698e4e0302027c7e1003b4594034801d007a013a034c7df22ca0caa027c09102fa0bac0ba401d82fa013c17883188027004c00e921102b5019e03382ed05ce085c21980690202068c59a8b370c0e4ca42148e1b0fae2cec27083691696054c0409211045609341838b3905ee13d436d86fd024d01a600d813d06d20cac70d885880cf01a41798067027a05f2034c069027a0322034c0c122ca00b2033c2f300b3085c5a4402d841e00b41798217166100b61078bba803f007c7cf802d2072068402c806720de061483585750421019e00f8f9f005a40e40d0879f20ee01cc835402d803e3e7c01681b700ce419a016c01f1f3e41ac016906f00e607b2033c01f1f3e41ac02e806720d20014016906f0f06418c344807b03d62214044806880f741ac016906f0ae603fa033c01f1f3e019c0d2906a80cf007c7cf802d20de12a407d402d80fa019c04788bf005a01ea047c08f003e3e7c0c280670d324d34326908720e1023e33e867920c6205c83b402d803e3e7c0168feb09da03ea03dc38d003e3e7c0c2808900f601748354089803e06cc7cf407d8d32007c7cf84b70309019e835801f1f3e05bc012c1b301b9007e03e8feb008200940338089224a01ac3368369011e007c014407d80ce0392034d17903e50096835802500d2419a012d06b0aea40e4033857104be022401284b502c64de400d80f5023e06bc0a7808f017e01f207ac5752072009403f801b00ce15c412f808901ea3fac0478215013d06be07a8fea82c70d5c2ba903900be409c0d7857320ee205c83191af064a087a033c025095e12ac837906b20d2058c8338161204e019c2ba805f2071019e01284af20de058c83384ab20d241ac33d81bd21fa418c0b0902700864b9c02f8199207207cc0338208837b00940b19067117a45e40da81f282c700948358069095e41bc33d84ab20d20da40ee888122c22064813805f0eb501a602285710aea01a42b98575037a41da034d37920710096835819b20de00943d59066804b41ac0cd906f031a41a4331879f20ee065404480471d72418c344806906b6058c12a92451cca00948074163a0d6066c837818d20d21e7c83b857302c6152c41d9179036a0b620f6c79f20ed079609180dc82df069407d81ed20d212a40b740fb81f602220b7c05d20de19ec0f2816f110e22fc83788b3043f1e6483a4211a0de19ec0f98209a62207aa0b7c19902dd07b60cc816f00ee113425b81990f3641d42a78e5f22aa07b20dec37b207105be0399076826f0c3c2ba823481b3082406c40b18162048205cc07903cd02de111820702dd02d605a81f080c70764031405b840e09da022c3b300b601140d180b7008a02e42c6820107220eac1d88136816f011402d81bd016e068c10581bb0eb60da2105c2010415040e10b81028383040c1068b28837f2e341068b2a83472c841068b3c816f06fc0e080b90422011402d81bf0722011c05b836907560ec43e981a31776085c59040538bce014a10dc3ff0555084609180b8841f08341008b3c8417085c60742098aea15cc83041ffa15e063485c41db833642aa0d1c20d04022dd45bf827f1729)))) (q (q (ReplayFast.packedGroup 6 0x1a033d217000d01968db800680c7481c003405f8dd2001a02ec603000d016e2f3800680af1f7400340558c0e001a01fc52f000d00f6295800680771f4c00340378c3e001a019c5eb000d009e2f48006804b048c00340198a66001a006c0070bd6100c8808007002e0094011800d076a001c201826f03a204642e785c50b9617ac30f94310295003600382b5001a005c00c922f08064f04012802304de00dc060842304b200cc00383dd024e0e243cf80010cba001c00b845f004d00ce3a48529006500de00382b5001a005c00c922f08060da4012826f03a204dc34a92b106fa3c642ba8e9c8033440c003801701ba001c00b8023004a095c1da806f00ea00da006c007080617ac8808007004a005c00c800d00ea053422b4019800e1f9401280190a8e042401d92b10f26001c30085808077001c30086950b0d009e01b80dc804b001c20185eb2202001c01d803d0c0200fc01580270046005c15a85eb004a49847f382cf0f3e0304a1881b31f7a066c7dc4025800e00ec01f802b004e008c00b80c10049013660686cb182900f68818007056a009c00b8191004600fc01580dd009a001c00b80dd056a009c011803d06d101360d980c11f3900fe00380170046009c1da403d843a055a01dc007002e050a017c3cd000d00ae0328006804f001c20185eb004e4402014c4b701bd009e003802b000e005c0178fe7004e0744137842308060c4c15a803b287600a42ad866301ca48bc038818f05b900a6003879f00be152c00b910301ba06cc0da80288077001c02f8423002e100c13785eb03a200ec1c387ad07ba158c2ae80b10c3616842e9850105b900ee211831306fe4a9c1f180a708c60002017c007004e005c88180dd005e00de0da80248067207c003402f800e2b6c1b4838b0f3e005c0e1802f011a14bc058402f800e2b6c1b4801708064f041ab82b100aa067c80481c3036a0574828867d049e194c8ee934c804f001c2118017080609bc2f581d1220603740178033004e0f8c1b7836d02ce0da43d587a7016207a401b838501b2033c0cf803d208e415c33e803a807b19e42b99055007700fc1b9403784de0a6472682d48067001c0178423002e17ac2e580330f4e1592017c0070846005c20181d1005e009c019cfe707ba1e841c7402f811a440c211826f005e1e8400381d1080617141ee855b002e03742f5838f00be1f7494c82ad0152062c1b481b3010d00be003910303a209bc2118403062600bc01980bd0cd2420c3e482a1103d00ce003826f0806156c04685eb055a0d148db8007080609bc2f581d10c36034c2e9850125ed00c6a188006805f001c2f5862b286211c2015c0ad103d00a67d08fa71f723f042798fb6804b06cca8040238fc2001a002c00501f642aa002c0fb000a3eb2003c0070fbe00ea007c00f001a01042f14013830a42e2003c03100b602bc00981d9000e00c41d9812b035200c2009c00700620ecc01e806700b60404012808f014200ac1b3812902fe004c260915d0886160c0bb879f09da03d2009c0310202195420e802f0c5a0cbc0f8904b214e05140f7835906ba408484a879d0011001e01883b3007a019c01980130c5a0cbc0118101004a001c7d9817f037204ea011c031007a0cbc316806703b2029405d80371fed004e0188033062e1f54026802902a600c41d9803d00ce00cc18b80370702007c04f8023002608e2014c3fd1c4e00a2026c0310056015c04f403180620322019c0310192016c057805d007a01f40808201006605f40268219006e4f7a019c3ad00664f7c9f5831080bb00c402d817d0466090401e824b00ba04040aa804d03550176018823300b6090401e811b0496009471380b311ea211402e82bb083a0ecc32a405d807a092c1fa93910cea0214123403180b610c43f180950f7e00c4047822e80b7084c0808063030100ae3e680258fc21f7c019817d005e00dc01e910301ba1f5402d80db016d001e3f08007011e0092003c00703321f84012c02f0169001e00387e100ee03140f340078fc20094063800701d602e2003c025005600948ae80ab11320ff4449800729c500ae06383fd112622643f0802b0299009601280790ae21f841fe819900ce00f43ef8539065e18b401b807721760384269805d03ae40844428f5d28ce45e40f090b103f2154481840798fc201dc1fe87df00f2389c033803d01ae043c01b834081af12e4259866308ea04cc8e0407980ee00bc06e8079097212cc33180d708ea498440240d78a7e0812063d15d01560ff4449807708c1031604783a7256d0286304808f015d00a68ae8899112602ac0848fe7005205ec047409b813a025e08181c08093141c0244085813602848ae810081030a0c7c140658bd650c4032406ba05a0634815406581161f8409e4017a6b2005a02bc02127c2035c0a8403b863e008442c402b8056015c04786190075015e0158021241a0374103827700ca1f7c906817d0faa015c05b841d01b62b3a032c207241a1f7c019817d01b6031a015c021262e440c906802b006f1f7c0ce402b880217c40f4809b00424c5c90691031c8200dc0be802b040e0c6c14b86cd07ea17743dd88f5108a19d426b8ace806f1f7c90640218102094c0178037010200842f580c4806f0204032806b006e041409f840125fe0374017816f012e1f7431680f30305) (ReplayFast.packedGroup 6 0x44200cc6cb001a02f200bc0db0b7e4ef467b401380ae00440128023000a02448b2801d040601ca008c025042e003c01d80050022004c8b2800a8027015c106821700262c9406d8b308027015c10e80dd042e05ac9f0836900262dbc5b193bd0fb5004e10b80db0025004610b8b4a801f0094002802302260374004821716810036008801a800b01740028031001a00f402f400d801a022c002805d00ae003406e802300be018405d80210099001602b800d002e00c401280dd00fa0184002800f0106023403685830f3e03fc011804c800b017402b8017006200940308037001a037403e80bb0046013402e803700624594024826103ee1b140024017804a00c40068044800b015c28983010009003e0078040802b179400a401380ae2d22008c057060500360118084801708345904009800e00ec6ce4007810a025c0428b8b0bca0fdc9f08d630826001c47f89050f721d8c02b8c910f761b0c36389030ff2007402a81cb1442459468286f10012017c06285171a6a1cac3b2822904d61a6402d93e100aa074c3df816b00620da400081410bf61eb4068880f0be614ec2b480510ac9002602b8c9122ca34143788085171617941fb800711fe24143dc87630f76012c48187f9003a042c1ff83b123ce00243958131069e0c0c005823d01d1002600e8057060600aa003d3e10f7e0dac0b640018f56000407b80650155000601780010032011a000c023007a001c3d5805d001203740e1836900021e842ac40018052000403c8035240900263d58029000e018c0a4807900ed001e3d5803d0012001c009802d0052013c06e800d04de100c153400d8272006406680d301aa141c28180290c46010ca33800d079e03b404a862d016e005c0a4801f19b900360f180390e0d001e004803d0f5600a400c8305000e013c00684031bd61c1a003c019007a1eac18282c901aa00a402183ab0762001c00880b30291002600c803d01a60354281805d0f5600a4311804306d2070c06e83ab0762023c044806705920c140088ee7079e0024029812e80230064334923b0dbe0a7c008863d0f6618d40714067805a004a031c01900ba0b1c987404f81aa4812023c7ab00460c0c0348012808b05d406e404180220104052403580fa0744276807500e2100401a8314800f008c0038304808701140cd8042808b382c0d28f4680870614701402f808a022a00fc01f0502056a00fc081003d00ae00d8699018e004a00dc01b0a2e015c01580630006009c087807f019601ba015c01b0a2e027c06b401b8016010c00d802b008a00fc0174043805612ac85b807f008e010c1b44047808a027c005802325c202c2021c09f004615c42b990c501624f84031803b0be6019a015c0450056002c023402b81ea006e0058023008a006c1b4802525c2384c0538043009e12bc015807b0f4a01aa027c023013e42b4054902e8087145c0438204803702e400d90ab0ae61e7c85a401b808606ec00d800b0046013c9f0807b0f4a15aa027c043031a03c40fe80450086057c00d800b0f3e02fc85f82430159010e00184af00fe006c02b8025009e028403781710f3e00ec06180cb019202642b990ba805f42b486090a502c240ba005c1b9000500262b087ea8007000c0058023005e02c2001c0030f3e000c02b87ab038a010c96f80251c26018400580230b060e2c1b4808f026e02d404d80c5099e0e1401d87a5016602bc06c800906461e04695821716e5000e012806100ba002c0678369266a000c07f80778046015c05980770125033e00d80ce81af008c05840cf804602c4005c025253a015427083c7001600cc0038f5c801701546f7802300ae0c0c02281c5253a053c270823d0016144c0928172819318b404c8008818f00fc07b40c580b600c40128364811b0234021862726c24a72061c68b0552031426780c30e1d031615489a12875030e139821a808f0724023921c809f480402740c181ce36c2032c02500ca000a05ec0bd034a02f405d81c721d502f605d8fcf032a3f6205dc1490f56052408b803d026a044205cc0251c25005e46f8003002e041a05bc1b7034a06b40d0818521a240d47299058802702dc0d28012816f3eb40cd8fb080c3015c03040b5816a15cc2ba9056816b088482a406180c2022c0308723004602d48b28ed3060600b407a40b5804618b400380b080c30184088931b1da600a2030c7ab00c200a2058c1a3042e02c2030c7ab016a1e9c3d08023100e13ac98d923b0cd20cec2a58061025e1b7c84183690d6e02dc0e180dd0756200c8b28303017215cc0d28fde81733f347ff80ef217102de0c2819b1fa23f547d18fd31f2e19fc1128653064e1a3a05ac12100ca52c2005c3c70015019602d8064809b0874103804c8167068c07c80b184022eea035c1630aa601aa057c159041a08045ca409b813601ea056c35b167502ae0568179015502b605681950186436a056d0e1031a43a2055c19b03aa4362054c55100f5029e29f80a680b3016463e40539006065c237810d00a5005e0a487210e2e43bc0d28fdc800f005c003405380a6001a053d309000d013e0278006814b051c00340a1a436001a04fd215000d01860308006812b061c003408d8312001a043c11f000d021609e800680fb192400340798692001a03bd359000d01d697f800680e3469c003406f9142)) (q (ReplayFast.packedGroup 3 0xa004c0dd042600ec5ca40078066009c089800901b900160008033000a085c0058001004e001410e80dd042e00cc8b2816b27c20da45a082170fb6036c07e40058002009c0029165001a001c06e400d8066009c08982130019001e00291650002009c003816b27c20da400b800d80660032002c0010066009c02d8005164e00cc1074005812e148403d80a307ee16fc27d88f70ff6154400a4001800a008c05880570022003c01d8023000a45940008b93172a003606d8b648003015c8b280130022003c012803100c2000401d80230146084c06e816b27c20da40b480191b6203042fd87c511fe207400a8115001a) (q (ReplayFast.packedGroup 1 0xec5a54003800a000402d85d50066009c003803b001214845ca8d9f1b4a02bc36583f709f600740d8910b089a027434c86eb007e0484287807f0196) (ReplayFast.packedGroup 0 0x8c001800100ae00cc02c4003800200cc0028003042e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32438 : (runProg 6 (evenMask 217) (s32438,get4 s32438 0) p32438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h62 h72 h80 h84 h99 h103 h108 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s32438 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,Z7011,(R u1 Z3 1)⟩,⟨(R u16 (R u8 Z779 8) 16),Z4384,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1532 93),Z5251,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),Z5992,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3644,(R Z7537 u99 99),(R (R Z188 u72 72) u84 84)⟩,⟨Z1108,Z4915,Z1108,Z1108⟩,⟨Z1818,(R (R Z5373 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u49 Z2587 49),(R Z6198 u99 99),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z376 8),Z3883,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R Z1251 u72 72),Z5015,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2006 103),Z5531,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2827 103),Z6464,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z551,(R (R Z4192 u20 20) u84 84),Z551,Z551⟩,⟨Z1404,Z5128,Z1404,Z1404⟩,⟨(R Z2238 u108 108),Z5693,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3018,Z6704,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,Z7113,(R u65 Z29 65)⟩,⟨(R u16 Z796 16),Z4517,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1583 93),Z5279,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),Z6034,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3732,Z7633,(R u8 Z261 8)⟩,⟨Z1137,(R (R Z4940 u20 20) u84 84),Z1137,Z1137⟩,⟨(R u44 Z1835 44),(R (R Z5411 u20 20) u84 84),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2651 u20 20),(R Z6260 u99 99),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z482,Z4075,Z482,Z482⟩,⟨Z1321,(R (R Z5057 u20 20) u84 84),Z1321,Z1321⟩,⟨(R u8 Z2046 8),Z5572,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2853,Z6516,Z2853,Z2853⟩⟩,⟨⟨(R u44 Z574 44),Z4232,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1440,Z5164,Z1440,Z1440⟩,⟨(R (R u44 Z2266 44) u60 60),Z5733,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6795,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3527,Z7318,(R u65 Z62 65)⟩,⟨Z927,Z4554,Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5317 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z6078,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,Z3800,Z7661,Z300⟩,⟨Z1172,Z4966,Z1172,Z1172⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5450,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2734,Z6370,Z2734,Z2734⟩⟩,⟨⟨Z503,Z4107,Z503,Z503⟩,⟨Z1348,(R (R Z5079 u20 20) u84 84),Z1348,Z1348⟩,⟨(R u109 Z2115 109),Z5610,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u128 Z2877 128),(R Z6569 u99 99),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4272 u20 20) u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1475 29),(R (R Z5201 u20 20) u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2318 109),Z5803,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6837,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,Z7395,(R u1 Z100 1)⟩,⟨Z988,Z4658,Z988,Z988⟩,⟨Z1751,(R (R Z5345 u20 20) u84 84),Z1751,Z1751⟩,⟨(R u113 Z2549 113),(R Z6136 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3854,Z7742,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1203,Z4990,Z1203,Z1203⟩,⟨Z1950,Z5494,Z1950,Z1950⟩,⟨(R Z2782 u126 126),Z6418,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z532,Z4148,Z532,Z532⟩,⟨Z1380,Z5102,Z1380,Z1380⟩,⟨Z2180,Z5653,Z2180,Z2180⟩,⟨Z2942,Z6616,Z2942,Z2942⟩⟩,⟨⟨Z715,(R (R Z4300 u20 20) u84 84),Z715,Z715⟩,⟨(R u93 Z1497 93),Z5224,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5956,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6876,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3385,Z7039,(R u1 Z12 1)⟩,⟨(R u16 Z783 16),Z4427,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1555 29),Z5257,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6000,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3651,Z7543,(R (R Z192 u72 72) u84 84)⟩,⟨Z1118,(R (R Z4921 u20 20) u84 84),Z1118,Z1118⟩,⟨Z1822,(R (R Z5378 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z6212,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4051,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1255 29),Z5023,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2019 103),Z5536,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2831,Z6476,Z2831,Z2831⟩⟩,⟨⟨Z557,Z4198,Z557,Z557⟩,⟨Z1409,Z5138,Z1409,Z1409⟩,⟨(R u44 Z2243 44),Z5708,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3029 124),Z6723,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,Z7207,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4527,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5293,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z6048,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z281,Z3739,Z7641,Z281⟩,⟨Z1144,(R (R Z4945 u20 20) u84 84),Z1144,Z1144⟩,⟨Z1856,Z5426,Z1856,Z1856⟩,⟨(R u124 Z2659 124),Z6276,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z488,Z4083,Z488,Z488⟩,⟨Z1329,Z5064,Z1329,Z1329⟩,⟨(R u103 Z2057 103),Z5580,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2864 u64 64),(R Z6534 u99 99),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4239,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u124 Z1446 124),Z5178,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2299 45),Z5739,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3093 124),Z6818,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,Z7332,(R u65 Z66 65)⟩,⟨(R Z933 u84 84),Z4575,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5323 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),Z6086,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z340,Z3818,Z7679,Z340⟩,⟨Z1182,Z4970,Z1182,Z1182⟩,⟨Z1924,Z5458,Z1924,Z1924⟩,⟨Z2747,Z6384,Z2747,Z2747⟩⟩,⟨⟨Z507,Z4120,Z507,Z507⟩,⟨Z1353,(R (R Z5084 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2133,Z5616,Z2133,Z2133⟩,⟨(R u128 Z2881 128),(R Z6580 u99 99),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4276 u20 20) u84 84),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),(R (R Z5207 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z5838,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3237 u61 61),Z6843,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,Z7502,(R u1 Z104 1)⟩,⟨(R u29 Z1051 29),Z4678,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1756,(R (R Z5353 u20 20) u84 84),Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z6152,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3866,(R Z7770 u99 99),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1210,Z4997,Z1210,Z1210⟩,⟨Z1961,Z5502,Z1961,Z1961⟩,⟨(R Z2786 u126 126),Z6432,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z536,Z4156,Z536,Z536⟩,⟨Z1385,Z5108,Z1385,Z1385⟩,⟨(R Z2185 u108 108),Z5658,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u62 Z2965 62),Z6656,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z721 u80 80),Z4327,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1502 29),Z5230,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z5964,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3319,Z6896,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,Z7084,(R u65 Z21 65)⟩,⟨(R u16 Z787 16),Z4467,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1565 29),Z5262,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6012,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3675,Z7568,(R u65 Z226 65)⟩,⟨Z1124,Z4926,Z1124,Z1124⟩,⟨(R u44 Z1826 44),(R (R Z5386 u20 20) u84 84),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2612 113),Z6224,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4056,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1292 93),Z5037,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2027 103),Z5544,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2840,Z6486,Z2840,Z2840⟩⟩,⟨⟨Z561,Z4211,Z561,Z561⟩,⟨Z1413,Z5143,Z1413,Z1413⟩,⟨(R u44 Z2249 44),Z5713,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 Z3034 124),Z6748,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,Z7233,(R u1 Z38 1)⟩,⟨Z883,Z4534,Z883,Z883⟩,⟨Z1606,Z5299,Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z6058,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z292,Z3767,Z7647,Z292⟩,⟨Z1148,(R (R Z4951 u20 20) u84 84),Z1148,Z1148⟩,⟨(R (R Z1865 u99 99) u108 108),Z5434,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u124 Z2668 124),Z6352,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z495,Z4088,Z495,Z495⟩,⟨Z1336,Z5069,Z1336,Z1336⟩,⟨(R u103 Z2062 103),Z5597,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u128 Z2868 128),Z6546,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u16 Z582 16),Z4252,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u124 Z1455 124),Z5186,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2306 45),Z5749,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6823,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,Z7347,(R u65 Z70 65)⟩,⟨(R Z959 u20 20),Z4595,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1729,(R (R Z5330 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u49 Z2525 49),Z6104,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3826,(R Z7699 u99 99),(R u103 Z344 103)⟩,⟨Z1193,Z4975,Z1193,Z1193⟩,⟨Z1937,Z5464,Z1937,Z1937⟩,⟨(R u62 Z2754 62),Z6396,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z511,(R (R Z4126 u20 20) u84 84),Z511,Z511⟩,⟨Z1357,Z5090,Z1357,Z1357⟩,⟨(R u44 Z2151 44),Z5624,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2885,(R Z6588 u99 99),Z2885,Z2885⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4286 u20 20) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),Z5211,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z5853,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z6852 u99 99),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,Z7507,(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),Z4719,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1761,(R (R Z5359 u20 20) u84 84),Z1761,Z1761⟩,⟨(R u113 Z2558 113),Z6180,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3875,(R Z7785 u99 99),(R u8 Z366 8)⟩,⟨(R u8 Z1217 8),Z5003,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1967,Z5516,Z1967,Z1967⟩,⟨Z2796,Z6444,Z2796,Z2796⟩⟩,⟨⟨Z542,Z4170,Z542,Z542⟩,⟨Z1391,Z5114,Z1391,Z1391⟩,⟨Z2189,Z5667,Z2189,Z2189⟩,⟨(R u124 Z2986 124),Z6676,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z750,Z4343,Z750,Z750⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5237,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2364 109),Z5976,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3326,Z6966,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,Z7089,(R u65 Z25 65)⟩,⟨(R u16 (R u8 Z792 8) 16),Z4479,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1569 29),Z5268,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6020,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨Z244,Z3725,Z7576,Z244⟩,⟨Z1133,Z4933,Z1133,Z1133⟩,⟨Z1830,(R (R Z5399 u20 20) u84 84),Z1830,Z1830⟩,⟨Z2628,Z6246,Z2628,Z2628⟩⟩,⟨⟨Z472,Z4066,Z472,Z472⟩,⟨Z1309,Z5046,Z1309,Z1309⟩,⟨Z2042,Z5566,Z2042,Z2042⟩,⟨Z2846,(R Z6500 u99 99),Z2846,Z2846⟩⟩,⟨⟨Z565,Z4220,Z565,Z565⟩,⟨Z1425,Z5158,Z1425,Z1425⟩,⟨(R u44 Z2257 44),Z5720,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6758,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,Z7308,(R u1 Z42 1)⟩,⟨(R Z906 u20 20),Z4540,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u128 Z1647 128),Z5309,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u113 Z2513 113),(R Z6066 u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3793,(R Z7654 u99 99),(R Z296 u72 72)⟩,⟨Z1160,Z4960,Z1160,Z1160⟩,⟨(R (R Z1869 u99 99) u108 108),Z5439,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u49 Z2682 49),Z6362,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z499,Z4099,Z499,Z499⟩,⟨Z1343,(R (R Z5075 u20 20) u84 84),Z1343,Z1343⟩,⟨(R Z2082 u72 72),Z5602,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2873,Z6554,Z2873,Z2873⟩⟩,⟨⟨Z593,(R (R Z4260 u20 20) u84 84),Z593,Z593⟩,⟨(R u29 Z1470 29),(R (R Z5196 u20 20) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),Z5797,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z6830 u99 99),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3581,(R Z7364 u99 99),(R u1 Z90 1)⟩,⟨Z980,Z4619,Z980,Z980⟩,⟨Z1736,(R (R Z5340 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u49 Z2529 49),Z6122,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3843,(R Z7733 u99 99),(R u8 Z354 8)⟩,⟨Z1198,Z4982,Z1198,Z1198⟩,⟨Z1946,Z5476,Z1946,Z1946⟩,⟨Z2772,Z6410,Z2772,Z2772⟩⟩,⟨⟨Z522,Z4143,Z522,Z522⟩,⟨Z1368,Z5095,Z1368,Z1368⟩,⟨Z2170,Z5638,Z2170,Z2170⟩,⟨(R u113 Z2921 113),(R Z6596 u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z671,(R (R Z4294 u20 20) u84 84),Z671,Z671⟩,⟨(R u93 Z1493 93),Z5218,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5906,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u128 Z3299 128),Z6858,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3637,Z7514,(R u8 Z159 8)⟩,⟨Z1095,Z4908,Z1095,Z1095⟩,⟨(R Z1787 u39 39),(R (R Z5367 u20 20) u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2577 49),Z6188,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3879,Z7810,(R u16 (R u8 Z370 8) 16)⟩,⟨Z1236,Z5008,Z1236,Z1236⟩,⟨Z1973,Z5525,Z1973,Z1973⟩,⟨Z2817,Z6456,Z2817,Z2817⟩⟩,⟨⟨Z546,Z4176,Z546,Z546⟩,⟨Z1395,Z5120,Z1395,Z1395⟩,⟨Z2209,Z5676,Z2209,Z2209⟩,⟨Z2999,Z6682,Z2999,Z2999⟩⟩,⟨⟨(R Z773 u80 80),Z4367,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1527 93),Z5243,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z5984,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3335,Z6984,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,Z7012,(R u1 Z5 1)⟩,⟨(R u16 Z780 16),Z4387,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1534 93),Z5252,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5994 u99 99),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3645,Z7540,(R Z189 u72 72)⟩,⟨Z1111,Z4916,Z1111,Z1111⟩,⟨Z1819,(R (R Z5375 u20 20) u84 84),Z1819,Z1819⟩,⟨(R u49 Z2588 49),(R Z6200 u99 99),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z406,Z3884,Z406,Z406⟩,⟨(R (R Z1252 u72 72) u84 84),Z5016,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u103 Z2007 103),Z5532,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2828,Z6470,Z2828,Z2828⟩⟩,⟨⟨Z554,Z4194,Z554,Z554⟩,⟨Z1406,Z5129,Z1406,Z1406⟩,⟨(R (R Z2239 u99 99) u108 108),Z5694,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R Z3020 u60 60),Z6717,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,Z7115,(R u65 Z30 65)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4518,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1590 93),Z5280,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2492 49),Z6036,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3733,(R Z7634 u99 99),(R u8 Z262 8)⟩,⟨Z1140,(R (R Z4941 u20 20) u84 84),Z1140,Z1140⟩,⟨(R u44 Z1836 44),(R (R Z5414 u20 20) u84 84),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6264,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z483,Z4078,Z483,Z483⟩,⟨Z1322,Z5058,Z1322,Z1322⟩,⟨(R u8 Z2048 8),Z5573,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2856,Z6520,Z2856,Z2856⟩⟩,⟨⟨(R u44 Z575 44),Z4233,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1442,Z5172,Z1442,Z1442⟩,⟨(R (R u44 Z2267 44) u60 60),Z5734,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u124 Z3087 124),(R Z6797 u99 99),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,Z7320,(R u65 Z63 65)⟩,⟨(R Z930 u84 84),Z4556,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5318 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z6080,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3810,Z7662,(R u8 Z305 8)⟩,⟨Z1177,Z4967,Z1177,Z1177⟩,⟨(R u109 Z1906 109),Z5454,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2736 62),Z6372,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z504,Z4108,Z504,Z504⟩,⟨Z1349,(R (R Z5081 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u109 Z2116 109),Z5611,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2878,(R Z6570 u99 99),Z2878,Z2878⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4273 u20 20) u84 84),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1477 29),(R (R Z5202 u20 20) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),Z5806,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6839 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3594,Z7489,(R u1 Z101 1)⟩,⟨Z1042,Z4659,Z1042,Z1042⟩,⟨Z1752,(R (R Z5347 u20 20) u84 84),Z1752,Z1752⟩,⟨(R u113 Z2551 113),Z6138,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3855,Z7743,(R u8 Z359 8)⟩,⟨(R u8 Z1204 8),Z4991,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1951,Z5495,Z1951,Z1951⟩,⟨Z2783,Z6420,Z2783,Z2783⟩⟩,⟨⟨Z533,Z4151,Z533,Z533⟩,⟨Z1382,Z5103,Z1382,Z1382⟩,⟨Z2182,Z5654,Z2182,Z2182⟩,⟨Z2946,Z6620,Z2946,Z2946⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4310 u20 20) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1499 93),Z5226,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),Z5958,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R Z3314 u126 126) 128),Z6887,(R u128 (R Z3314 u126 126) 128),(R u128 (R Z3314 u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,Z7054,(R u1 Z18 1)⟩,⟨(R u16 Z784 16),Z4435,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1556 29),Z5258,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2420 109),Z6006,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3668,Z7544,(R (R Z193 u72 72) u84 84)⟩,⟨Z1119,Z4922,Z1119,Z1119⟩,⟨(R u44 Z1823 44),(R (R Z5381 u20 20) u84 84),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2602 113),Z6214,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4052,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1281 93),Z5024,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5537,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u103 Z2832 103),Z6478,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z558,Z4200,Z558,Z558⟩,⟨Z1410,Z5139,Z1410,Z1410⟩,⟨(R u44 Z2244 44),Z5710,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z3031 124),Z6726,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z7228,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z4528,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),Z5294,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z6050,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z282,Z3756,(R Z7643 u99 99),Z282⟩,⟨Z1145,(R (R Z4946 u20 20) u84 84),Z1145,Z1145⟩,⟨Z1857,Z5427,Z1857,Z1857⟩,⟨Z2660,Z6284,Z2660,Z2660⟩⟩,⟨⟨Z489,Z4084,Z489,Z489⟩,⟨Z1330,Z5066,Z1330,Z1330⟩,⟨(R u103 Z2058 103),Z5587,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2865 u64 64),(R Z6536 u99 99),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z579,Z4240,Z579,Z579⟩,⟨(R u124 Z1449 124),Z5179,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2301 45),Z5742,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6819,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3538,Z7338,(R u65 Z67 65)⟩,⟨Z934,Z4576,Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5326 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,Z6088,Z2522,Z2522⟩⟩,⟨⟨(R u103 Z341 103),Z3823,Z7680,(R u103 Z341 103)⟩,⟨Z1184,Z4972,Z1184,Z1184⟩,⟨Z1931,Z5459,Z1931,Z1931⟩,⟨(R u62 Z2748 62),Z6386,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z508,Z4122,Z508,Z508⟩,⟨Z1354,(R (R Z5087 u20 20) u84 84),Z1354,Z1354⟩,⟨Z2136,Z5618,Z2136,Z2136⟩,⟨Z2882,(R Z6582 u99 99),Z2882,Z2882⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4277 u20 20) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),Z5208,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z5843,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3242 128),(R Z6848 u99 99),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R Z7503 u99 99),(R u65 Z115 65)⟩,⟨(R u29 Z1056 29),Z4679,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1757,(R (R Z5354 u20 20) u84 84),Z1757,Z1757⟩,⟨(R u113 Z2555 113),Z6154,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3868,(R Z7771 u99 99),(R u8 Z363 8)⟩,⟨(R u8 Z1211 8),Z4998,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1962,Z5509,Z1962,Z1962⟩,⟨Z2787,Z6434,Z2787,Z2787⟩⟩,⟨⟨Z537,Z4163,Z537,Z537⟩,⟨Z1388,Z5109,Z1388,Z1388⟩,⟨(R Z2186 u108 108),Z5659,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2970 u60 60),Z6660,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z722,Z4332,Z722,Z722⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5231,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2359 109),Z5966,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3320,Z6947,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,Z7085,(R u65 Z22 65)⟩,⟨(R u16 (R u8 Z788 8) 16),Z4471,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1566 29),Z5263,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),Z6014,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3677,(R Z7569 u99 99),(R u65 Z227 65)⟩,⟨Z1127,Z4928,Z1127,Z1127⟩,⟨(R u44 Z1827 44),(R (R Z5389 u20 20) u84 84),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2614 113),Z6228,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,(R (R Z4058 u20 20) u84 84),Z455,Z455⟩,⟨(R u93 Z1293 93),Z5038,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5545,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2841,Z6488,Z2841,Z2841⟩⟩,⟨⟨Z562,Z4212,Z562,Z562⟩,⟨Z1414,Z5144,Z1414,Z1414⟩,⟨(R u44 Z2251 44),Z5716,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u124 Z3035 124),Z6752,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,Z7243,(R u1 Z39 1)⟩,⟨Z900,Z4536,Z900,Z900⟩,⟨(R u16 Z1623 16),Z5302,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2510 113),Z6060,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z293,Z3771,Z7649,Z293⟩,⟨Z1154,Z4952,Z1154,Z1154⟩,⟨(R (R Z1866 u99 99) u108 108),Z5436,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u124 Z2671 124),Z6354,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z496,Z4094,Z496,Z496⟩,⟨Z1337,Z5072,Z1337,Z1337⟩,⟨(R u103 Z2064 103),Z5598,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2869,Z6548,Z2869,Z2869⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R Z4254 u20 20) u84 84),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u124 Z1458 124),(R (R Z5193 u20 20) u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2310 45),Z5768,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6824,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,Z7351,(R u65 Z71 65)⟩,⟨(R Z960 u20 20),Z4599,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1733,(R (R Z5334 u20 20) u84 84),Z1733,Z1733⟩,⟨(R u49 Z2526 49),Z6114,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3827,(R Z7703 u99 99),(R u103 Z345 103)⟩,⟨Z1195,Z4978,Z1195,Z1195⟩,⟨Z1940,Z5467,Z1940,Z1940⟩,⟨Z2757,Z6402,Z2757,Z2757⟩⟩,⟨⟨Z512,(R (R Z4128 u20 20) u84 84),Z512,Z512⟩,⟨Z1358,Z5091,Z1358,Z1358⟩,⟨(R u44 Z2152 44),Z5632,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u128 Z2886 128),(R Z6590 u99 99),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4288 u20 20) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1490 93),Z5213,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z5856,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z6853 u99 99),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,Z7508,(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),Z4904,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1762,(R (R Z5363 u20 20) u84 84),Z1762,Z1762⟩,⟨Z2574,Z6184,Z2574,Z2574⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3876,(R Z7789 u99 99),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u8 Z1221 8),Z5005,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1969,Z5517,Z1969,Z1969⟩,⟨Z2802,Z6450,Z2802,Z2802⟩⟩,⟨⟨Z543,Z4172,Z543,Z543⟩,⟨Z1392,Z5115,Z1392,Z1392⟩,⟨(R u44 Z2197 44),Z5668,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z2987 124),Z6678,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z767,Z4347,Z767,Z767⟩,⟨(R u29 Z1508 29),Z5238,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2381 u126 126),Z5978,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3327,(R Z6973 u99 99),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3430,Z7092,(R u65 Z26 65)⟩,⟨(R u16 Z793 16),Z4498,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1580 93),Z5271,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u128 Z2469 128),Z6022,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z247,Z3726,(R Z7579 u99 99),Z247⟩,⟨Z1134,Z4936,Z1134,Z1134⟩,⟨(R u44 Z1832 44),(R (R Z5403 u20 20) u84 84),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2634,Z6248,Z2634,Z2634⟩⟩,⟨⟨Z475,Z4068,Z475,Z475⟩,⟨Z1311,Z5047,Z1311,Z1311⟩,⟨(R u8 Z2043 8),Z5567,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2847,Z6504,Z2847,Z2847⟩⟩,⟨⟨Z568,Z4227,Z568,Z568⟩,⟨(R (R Z1437 u20 20) u60 60),Z5159,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2260 44),Z5721,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 Z3080 124),Z6759,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3503,Z7309,(R u1 Z43 1)⟩,⟨(R Z907 u20 20),Z4550,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u128 Z1650 128),(R (R Z5313 u20 20) u84 84),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2514 113),(R Z6068 u99 99),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3794,(R Z7655 u99 99),(R Z297 u72 72)⟩,⟨Z1167,Z4961,Z1167,Z1167⟩,⟨(R Z1870 u108 108),Z5442,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2708 113),Z6364,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z500,Z4102,Z500,Z500⟩,⟨Z1345,(R (R Z5076 u20 20) u84 84),Z1345,Z1345⟩,⟨Z2083,Z5603,Z2083,Z2083⟩,⟨(R u128 Z2874 128),Z6556,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z594,(R (R Z4262 u20 20) u84 84),Z594,Z594⟩,⟨(R u29 Z1471 29),(R (R Z5197 u20 20) u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),Z5798,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6831,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3582,(R Z7367 u99 99),(R u1 Z91 1)⟩,⟨(R Z983 u84 84),Z4620,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1737,(R (R Z5341 u20 20) u84 84),Z1737,Z1737⟩,⟨(R u49 Z2530 49),Z6130,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3847,(R Z7735 u99 99),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1199,Z4984,Z1199,Z1199⟩,⟨Z1947,Z5489,Z1947,Z1947⟩,⟨Z2773,Z6412,Z2773,Z2773⟩⟩,⟨⟨Z525,Z4144,Z525,Z525⟩,⟨Z1369,Z5097,Z1369,Z1369⟩,⟨Z2171,Z5639,Z2171,Z2171⟩,⟨(R u113 Z2927 113),Z6608,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4295 u20 20) u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1494 93),Z5221,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z5938,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3300 128),Z6869,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3639,Z7523,(R Z165 u20 20)⟩,⟨Z1101,Z4910,Z1101,Z1101⟩,⟨(R Z1788 u39 39),(R (R Z5368 u20 20) u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2578 49),Z6192,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3880,Z7835,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1242,Z5011,Z1242,Z1242⟩,⟨Z1974,Z5526,Z1974,Z1974⟩,⟨(R u103 Z2819 103),(R Z6458 u99 99),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z547,Z4187,Z547,Z547⟩,⟨Z1396,Z5123,Z1396,Z1396⟩,⟨Z2231,Z5688,Z2231,Z2231⟩,⟨Z3011,Z6684,Z3011,Z3011⟩⟩,⟨⟨(R Z774 u80 80),Z4368,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1528 93),Z5246,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),Z5986,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3337,Z6993,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3357,Z7027,(R u1 Z9 1)⟩,⟨(R u16 Z781 16),Z4402,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1553,Z5253,Z1553,Z1553⟩,⟨(R u109 Z2411 109),(R Z5996 u99 99),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3647,Z7541,(R (R Z190 u72 72) u84 84)⟩,⟨Z1114,Z4917,Z1114,Z1114⟩,⟨(R u44 Z1820 44),(R (R Z5376 u20 20) u84 84),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2589 49),Z6202,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3885,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5020,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u103 Z2012 103),Z5533,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2829 103),Z6472,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z555,Z4195,Z555,Z555⟩,⟨Z1407,Z5134,Z1407,Z1407⟩,⟨(R (R Z2240 u99 99) u108 108),Z5698,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R Z3023 u60 60),Z6719,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3462,Z7165,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4519,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5281,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2494 49),Z6038,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3735,Z7635,(R u8 Z263 8)⟩,⟨Z1142,(R (R Z4942 u20 20) u84 84),Z1142,Z1142⟩,⟨Z1837,Z5420,Z1837,Z1837⟩,⟨(R (R Z2653 u20 20) u60 60),Z6272,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z485,Z4079,Z485,Z485⟩,⟨Z1323,Z5059,Z1323,Z1323⟩,⟨(R u8 Z2049 8),Z5576,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2859,Z6524,Z2859,Z2859⟩⟩,⟨⟨(R u16 Z576 16),Z4234,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u124 Z1443 124),Z5173,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R u44 Z2268 44) u60 60),Z5737,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6798,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,Z7321,(R u65 Z64 65)⟩,⟨(R Z931 u84 84),Z4563,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5321 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z6082,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3813,Z7665,(R u8 Z308 8)⟩,⟨Z1180,Z4968,Z1180,Z1180⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5455,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u62 Z2742 62),Z6380,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z505,Z4118,Z505,Z505⟩,⟨Z1350,(R (R Z5082 u20 20) u84 84),Z1350,Z1350⟩,⟨(R u109 Z2121 109),Z5612,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2879,(R Z6572 u99 99),Z2879,Z2879⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4274 u20 20) u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5203 u20 20) u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2320 109),Z5807,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6840,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3596,Z7493,(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),Z4671,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1753,(R (R Z5348 u20 20) u84 84),Z1753,Z1753⟩,⟨(R u113 Z2552 113),Z6148,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3856,Z7754,(R u8 Z360 8)⟩,⟨Z1205,Z4992,Z1205,Z1205⟩,⟨Z1954,Z5498,Z1954,Z1954⟩,⟨(R Z2784 u126 126),Z6428,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z534,Z4152,Z534,Z534⟩,⟨Z1383,Z5104,Z1383,Z1383⟩,⟨(R Z2183 u108 108),Z5656,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u62 Z2953 62),Z6624,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z719 u80 80),Z4314,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1500,Z5228,Z1500,Z1500⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5960,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3317,Z6889,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3399,Z7082,(R u65 Z19 65)⟩,⟨(R u16 (R u8 Z785 8) 16),Z4447,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1557 29),Z5259,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),Z6008,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3671,Z7559,(R u1 Z195 1)⟩,⟨Z1121,Z4923,Z1121,Z1121⟩,⟨Z1824,(R (R Z5383 u20 20) u84 84),Z1824,Z1824⟩,⟨(R u113 Z2603 113),Z6216,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4054,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1286 93),Z5025,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5538,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u103 Z2833 103),Z6480,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z559,Z4203,Z559,Z559⟩,⟨Z1411,Z5141,Z1411,Z1411⟩,⟨(R u44 Z2246 44),Z5711,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z3032 124),Z6736,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R Z7229 u99 99),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4531,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),Z5297,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),Z6054,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z290,Z3763,Z7644,Z290⟩,⟨Z1146,(R (R Z4947 u20 20) u84 84),Z1146,Z1146⟩,⟨Z1860,Z5432,Z1860,Z1860⟩,⟨(R u124 Z2662 124),Z6288,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z491,Z4086,Z491,Z491⟩,⟨Z1332,Z5067,Z1332,Z1332⟩,⟨(R u103 Z2059 103),Z5592,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2866 u64 64),Z6538,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u44 Z580 44),Z4250,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1451,Z5182,Z1451,Z1451⟩,⟨(R u45 Z2303 45),Z5743,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6820 u99 99),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3540,Z7341,(R u65 Z68 65)⟩,⟨Z936,Z4587,Z936,Z936⟩,⟨Z1712,(R (R Z5328 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z6090,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3824,(R Z7688 u99 99),(R u103 Z342 103)⟩,⟨Z1186,Z4973,Z1186,Z1186⟩,⟨Z1934,Z5460,Z1934,Z1934⟩,⟨(R u62 Z2749 62),Z6388,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z509,Z4123,Z509,Z509⟩,⟨Z1355,Z5088,Z1355,Z1355⟩,⟨(R u44 Z2149 44),Z5620,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u128 Z2883 128),(R Z6584 u99 99),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4278 u20 20) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),Z5209,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z5846,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3246 128),(R Z6850 u99 99),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,Z7504,(R u65 Z116 65)⟩,⟨(R u29 Z1057 29),Z4691,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1759,(R (R Z5357 u20 20) u84 84),Z1759,Z1759⟩,⟨(R u113 Z2556 113),Z6156,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3873,(R Z7782 u99 99),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u8 Z1215 8),Z5001,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1963,Z5510,Z1963,Z1963⟩,⟨Z2789,Z6436,Z2789,Z2789⟩⟩,⟨⟨Z539,Z4167,Z539,Z539⟩,⟨Z1389,Z5110,Z1389,Z1389⟩,⟨Z2187,Z5662,Z2187,Z2187⟩,⟨(R u124 Z2975 124),Z6664,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z724,Z4334,Z724,Z724⟩,⟨(R u29 Z1505 29),Z5234,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),Z5968,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3324,Z6951,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R Z7086 u99 99),(R u65 Z23 65)⟩,⟨(R u16 Z790 16),Z4472,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1567 29),Z5264,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z6016,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z232 65),Z3679,Z7573,(R u65 Z232 65)⟩,⟨Z1128,Z4931,Z1128,Z1128⟩,⟨Z1828,(R (R Z5397 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z6240,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,(R (R Z4060 u20 20) u84 84),Z459,Z459⟩,⟨Z1304,Z5041,Z1304,Z1304⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5553,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2843,Z6496,Z2843,Z2843⟩⟩,⟨⟨Z563,Z4215,Z563,Z563⟩,⟨Z1416,Z5147,Z1416,Z1416⟩,⟨(R u44 Z2253 44),Z5718,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3044,Z6753,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R Z7259 u99 99),(R u1 Z40 1)⟩,⟨Z901,Z4538,Z901,Z901⟩,⟨(R Z1628 u64 64),Z5303,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2511 113),Z6062,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3773,Z7650,(R Z294 u72 72)⟩,⟨Z1155,Z4955,Z1155,Z1155⟩,⟨(R Z1867 u99 99),Z5437,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R Z2677 u84 84),Z6356,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z497,Z4095,Z497,Z497⟩,⟨Z1341,(R (R Z5073 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2067,Z5599,Z2067,Z2067⟩,⟨(R u128 Z2871 128),Z6550,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z4256 u20 20) u84 84),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R Z1460 u84 84),(R (R Z5194 u20 20) u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5770,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6826,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3574,(R Z7353 u99 99),Z88⟩,⟨Z962,Z4607,Z962,Z962⟩,⟨Z1734,(R (R Z5335 u20 20) u84 84),Z1734,Z1734⟩,⟨(R u49 Z2527 49),Z6116,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3829,Z7707,(R u103 Z346 103)⟩,⟨Z1196,Z4980,Z1196,Z1196⟩,⟨Z1943,Z5474,Z1943,Z1943⟩,⟨Z2763,Z6404,Z2763,Z2763⟩⟩,⟨⟨Z516,Z4132,Z516,Z516⟩,⟨Z1359,Z5092,Z1359,Z1359⟩,⟨Z2156,Z5633,Z2156,Z2156⟩,⟨Z2889,(R Z6592 u99 99),Z2889,Z2889⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4292 u20 20) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),Z5216,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,Z5865,Z2329,Z2329⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z6854 u99 99),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,Z7509,(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),(R (R Z4905 u20 20) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1763,(R (R Z5364 u20 20) u84 84),Z1763,Z1763⟩,⟨Z2575,Z6185,Z2575,Z2575⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3877,(R Z7794 u99 99),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1229,Z5006,Z1229,Z1229⟩,⟨Z1971,Z5520,Z1971,Z1971⟩,⟨(R Z2810 u39 39),Z6452,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z544,Z4174,Z544,Z544⟩,⟨Z1393,Z5116,Z1393,Z1393⟩,⟨(R u44 Z2198 44),Z5671,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z2988 124),Z6680,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4355,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5240,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2383 45),Z5980,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3328,Z6974,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3452,Z7093,(R u65 Z27 65)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4515,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1581 93),Z5272,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u128 Z2475 128),Z6024,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u8 Z250 8),Z3729,(R Z7597 u99 99),(R u8 Z250 8)⟩,⟨Z1135,(R (R Z4938 u20 20) u84 84),Z1135,Z1135⟩,⟨(R u44 Z1833 44),(R (R Z5404 u20 20) u84 84),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2649 u60 60),Z6252,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z478,Z4070,Z478,Z478⟩,⟨Z1315,Z5050,Z1315,Z1315⟩,⟨Z2044,Z5568,Z2044,Z2044⟩,⟨Z2850,Z6512,Z2850,Z2850⟩⟩,⟨⟨(R u44 Z569 44),Z4230,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5160,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u44 Z2264 44),Z5724,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u124 Z3082 124),Z6768,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R Z7311 u99 99),(R u1 Z44 1)⟩,⟨Z908,Z4551,Z908,Z908⟩,⟨(R Z1653 u80 80),(R (R Z5314 u20 20) u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2515 113),Z6070,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z298,Z3797,(R Z7657 u99 99),Z298⟩,⟨Z1169,Z4962,Z1169,Z1169⟩,⟨Z1871,Z5447,Z1871,Z1871⟩,⟨(R u113 Z2713 113),(R Z6366 u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z501,Z4104,Z501,Z501⟩,⟨Z1346,(R (R Z5077 u20 20) u84 84),Z1346,Z1346⟩,⟨(R u45 Z2084 45),Z5604,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 Z2875 128),Z6560,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z599,(R (R Z4266 u20 20) u84 84),Z599,Z599⟩,⟨(R u29 Z1473 29),(R (R Z5198 u20 20) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),Z5801,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6833,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3585,Z7386,(R u1 Z92 1)⟩,⟨(R Z985 u84 84),Z4651,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1749,(R (R Z5342 u20 20) u84 84),Z1749,Z1749⟩,⟨(R u49 Z2531 49),Z6132,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3849,(R Z7736 u99 99),(R u8 Z356 8)⟩,⟨Z1200,Z4986,Z1200,Z1200⟩,⟨Z1948,Z5490,Z1948,Z1948⟩,⟨Z2776,(R Z6414 u99 99),Z2776,Z2776⟩⟩,⟨⟨Z530,Z4146,Z530,Z530⟩,⟨Z1370,Z5098,Z1370,Z1370⟩,⟨Z2172,Z5643,Z2172,Z2172⟩,⟨(R u113 Z2934 113),Z6610,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z696,(R (R Z4296 u20 20) u84 84),Z696,Z696⟩,⟨(R u93 Z1495 93),Z5222,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5946,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u128 (R u124 Z3307 124) 128),Z6870,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨Z176,Z3641,(R Z7531 u99 99),Z176⟩,⟨Z1102,Z4911,Z1102,Z1102⟩,⟨Z1789,(R (R Z5369 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z6193,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3881,Z7844,(R u8 Z372 8)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5012,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1975,Z5527,Z1975,Z1975⟩,⟨Z2820,(R Z6460 u99 99),Z2820,Z2820⟩⟩,⟨⟨Z548,Z4188,Z548,Z548⟩,⟨Z1401,Z5126,Z1401,Z1401⟩,⟨(R (R Z2236 u99 99) u108 108),Z5689,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3012,Z6693,Z3012,Z3012⟩⟩,⟨⟨Z776,Z4378,Z776,Z776⟩,⟨(R u93 Z1529 93),Z5247,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),Z5988,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3339,Z6996,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3359,Z7029,(R u1 Z11 1)⟩,⟨(R u16 (R u8 Z782 8) 16),Z4407,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1554 29),Z5254,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),Z5998,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3649,Z7542,(R Z191 u84 84)⟩,⟨Z1117,Z4920,Z1117,Z1117⟩,⟨Z1821,(R (R Z5377 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z6204,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z429,Z3886,Z429,Z429⟩,⟨Z1254,Z5022,Z1254,Z1254⟩,⟨(R u103 Z2013 103),Z5535,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2830 103),Z6474,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z556,Z4196,Z556,Z556⟩,⟨Z1408,Z5137,Z1408,Z1408⟩,⟨(R Z2241 u99 99),Z5701,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u124 Z3028 124),Z6720,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3464,Z7203,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4520,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z5284,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2496 49),Z6046,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z267,Z3738,Z7638,Z267⟩,⟨Z1143,(R (R Z4943 u20 20) u84 84),Z1143,Z1143⟩,⟨(R u44 Z1838 44),Z5425,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6274,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z486,Z4080,Z486,Z486⟩,⟨Z1327,Z5062,Z1327,Z1327⟩,⟨(R u8 Z2050 8),Z5577,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2861 u64 64),Z6528,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 Z577 16),Z4238,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1445,Z5174,Z1445,Z1445⟩,⟨(R u45 Z2297 45),Z5738,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6807,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3533,Z7330,(R u65 Z65 65)⟩,⟨(R Z932 u84 84),Z4570,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5322 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2520 113),Z6084,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3816,Z7678,(R Z326 u39 39)⟩,⟨Z1181,Z4969,Z1181,Z1181⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5457,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2745 62),Z6382,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z506,Z4119,Z506,Z506⟩,⟨Z1352,(R (R Z5083 u20 20) u84 84),Z1352,Z1352⟩,⟨(R u109 Z2122 109),Z5613,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 Z2880 128),(R Z6578 u99 99),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4275 u20 20) u84 84),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),(R (R Z5204 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z5810,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6842,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,Z7501,(R u1 Z103 1)⟩,⟨(R u29 Z1050 29),Z4672,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1755,(R (R Z5352 u20 20) u84 84),Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z6150,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3861,Z7761,(R u16 (R u8 Z361 8) 16)⟩,⟨(R u8 Z1209 8),Z4996,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1957,Z5499,Z1957,Z1957⟩,⟨(R Z2785 u126 126),Z6430,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z535,Z4155,Z535,Z535⟩,⟨Z1384,Z5106,Z1384,Z1384⟩,⟨(R Z2184 u108 108),Z5657,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u62 Z2964 62),Z6654,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R Z720 u80 80),Z4316,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1501 29),Z5229,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),Z5962,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,Z6893,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3401,Z7083,(R u65 Z20 65)⟩,⟨(R u16 (R u8 Z786 8) 16),Z4455,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1564 29),Z5261,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6010,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,Z7567,(R u65 Z221 65)⟩,⟨Z1122,Z4925,Z1122,Z1122⟩,⟨Z1825,(R (R Z5385 u20 20) u84 84),Z1825,Z1825⟩,⟨(R u113 Z2605 113),Z6218,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4055,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1287 93),Z5028,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5541,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2835,Z6484,Z2835,Z2835⟩⟩,⟨⟨Z560,Z4210,Z560,Z560⟩,⟨Z1412,Z5142,Z1412,Z1412⟩,⟨(R u44 Z2247 44),Z5712,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z3033 124),Z6743,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,Z7230,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4532,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1604,Z5298,Z1604,Z1604⟩,⟨(R u113 Z2508 113),Z6056,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z291,Z3765,Z7646,Z291⟩,⟨Z1147,(R (R Z4948 u20 20) u84 84),Z1147,Z1147⟩,⟨Z1863,Z5433,Z1863,Z1863⟩,⟨(R u124 Z2665 124),Z6350,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z492,Z4087,Z492,Z492⟩,⟨Z1335,Z5068,Z1335,Z1335⟩,⟨(R u103 Z2061 103),Z5593,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2867,Z6540,Z2867,Z2867⟩⟩,⟨⟨(R u44 Z581 44),Z4251,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u124 Z1452 124),Z5183,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2305 45),Z5746,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6821,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R Z7344 u99 99),(R u65 Z69 65)⟩,⟨(R Z957 u20 20),Z4588,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1723,(R (R Z5329 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u49 Z2524 49),Z6092,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z343,Z3825,Z7691,Z343⟩,⟨Z1191,Z4974,Z1191,Z1191⟩,⟨Z1936,Z5463,Z1936,Z1936⟩,⟨Z2750,Z6392,Z2750,Z2750⟩⟩,⟨⟨Z510,Z4124,Z510,Z510⟩,⟨Z1356,Z5089,Z1356,Z1356⟩,⟨(R u44 Z2150 44),Z5621,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u128 Z2884 128),(R Z6586 u99 99),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4280 u20 20) u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1488 93),Z5210,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z5849,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3263,(R Z6851 u99 99),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,Z7506,(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),Z4694,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1760,(R (R Z5358 u20 20) u84 84),Z1760,Z1760⟩,⟨(R u113 Z2557 113),Z6172,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3874,(R Z7783 u99 99),(R u8 Z365 8)⟩,⟨Z1216,Z5002,Z1216,Z1216⟩,⟨Z1966,Z5512,Z1966,Z1966⟩,⟨Z2792,Z6440,Z2792,Z2792⟩⟩,⟨⟨Z541,Z4168,Z541,Z541⟩,⟨Z1390,Z5111,Z1390,Z1390⟩,⟨(R Z2188 u108 108),Z5666,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2976 124),Z6668,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4336,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1506 29),Z5236,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2362 109),Z5974,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3325,Z6963,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3418,Z7087,(R u65 Z24 65)⟩,⟨(R u16 (R u8 Z791 8) 16),Z4474,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1568 29),Z5267,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6018,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,Z7575,(R u65 Z233 65)⟩,⟨Z1132,Z4932,Z1132,Z1132⟩,⟨(R u44 Z1829 44),(R (R Z5398 u20 20) u84 84),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2626 u99 99),Z6244,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z469,Z4063,Z469,Z469⟩,⟨Z1307,Z5043,Z1307,Z1307⟩,⟨Z2030,Z5554,Z2030,Z2030⟩,⟨Z2844,(R Z6498 u99 99),Z2844,Z2844⟩⟩,⟨⟨Z564,Z4219,Z564,Z564⟩,⟨Z1419,Z5153,Z1419,Z1419⟩,⟨(R u44 Z2255 44),Z5719,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3051,(R Z6755 u99 99),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,Z7285,(R u1 Z41 1)⟩,⟨(R Z905 u20 20),Z4539,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u128 Z1641 128),Z5306,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u113 Z2512 113),Z6064,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3774,(R Z7652 u99 99),(R Z295 u72 72)⟩,⟨Z1158,Z4957,Z1158,Z1158⟩,⟨(R (R Z1868 u99 99) u108 108),Z5438,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2681,Z6360,Z2681,Z2681⟩⟩,⟨⟨Z498,Z4096,Z498,Z498⟩,⟨Z1342,(R (R Z5074 u20 20) u84 84),Z1342,Z1342⟩,⟨Z2068,Z5601,Z2068,Z2068⟩,⟨Z2872,Z6552,Z2872,Z2872⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4258 u20 20) u84 84),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1468 29),(R (R Z5195 u20 20) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z5774,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6829,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,Z7360,(R u1 Z89 1)⟩,⟨Z979,Z4608,Z979,Z979⟩,⟨Z1735,(R (R Z5336 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u49 Z2528 49),Z6118,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3830,Z7725,(R Z347 u72 72)⟩,⟨Z1197,Z4981,Z1197,Z1197⟩,⟨Z1945,Z5475,Z1945,Z1945⟩,⟨Z2764,Z6408,Z2764,Z2764⟩⟩,⟨⟨Z519,Z4134,Z519,Z519⟩,⟨Z1360,Z5093,Z1360,Z1360⟩,⟨Z2161,Z5634,Z2161,Z2161⟩,⟨(R u49 Z2895 49),(R Z6594 u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4293 u20 20) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),Z5217,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z5898,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3298 128),Z6857,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨Z141,Z3635,Z7510,Z141⟩,⟨(R u93 Z1083 93),Z4907,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1786 u39 39),(R (R Z5366 u20 20) u84 84),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2576 49),Z6186,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3878,Z7809,(R u8 Z369 8)⟩,⟨Z1231,Z5007,Z1231,Z1231⟩,⟨Z1972,Z5521,Z1972,Z1972⟩,⟨(R u103 Z2816 103),Z6454,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z545,Z4175,Z545,Z545⟩,⟨Z1394,Z5118,Z1394,Z1394⟩,⟨(R u44 Z2199 44),Z5675,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z2997 u126 126),Z6681,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z772 u80 80),Z4356,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5242,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2385 45),Z5982,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3331,Z6977,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3456,Z7110,(R u65 Z28 65)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4516,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1582 93),Z5278,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6030,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z257,Z3730,Z7625,Z257⟩,⟨Z1136,(R (R Z4939 u20 20) u84 84),Z1136,Z1136⟩,⟨Z1834,(R (R Z5408 u20 20) u84 84),Z1834,Z1834⟩,⟨(R (R Z2650 u20 20) u60 60),Z6256,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z481,Z4071,Z481,Z481⟩,⟨Z1316,Z5053,Z1316,Z1316⟩,⟨(R u8 Z2045 8),Z5571,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2852,Z6514,Z2852,Z2852⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4231,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5161,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R (R u44 Z2265 44) u60 60),Z5732,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6794,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,Z7312,(R u1 Z45 1)⟩,⟨Z926,Z4552,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5316 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z6072,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3799,(R Z7658 u99 99),(R Z299 u72 72)⟩,⟨Z1170,Z4965,Z1170,Z1170⟩,⟨(R Z1894 u39 39),Z5449,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2731,(R Z6368 u99 99),Z2731,Z2731⟩⟩,⟨⟨Z502,Z4106,Z502,Z502⟩,⟨Z1347,(R (R Z5078 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u109 Z2110 109),Z5607,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2876,Z6564,Z2876,Z2876⟩⟩,⟨⟨Z605,(R (R Z4270 u20 20) u84 84),Z605,Z605⟩,⟨(R u29 Z1474 29),(R (R Z5199 u20 20) u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),Z5802,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3211,Z6834,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3589,Z7390,(R u1 Z99 1)⟩,⟨(R Z986 u84 84),Z4652,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1750,(R (R Z5343 u20 20) u84 84),Z1750,Z1750⟩,⟨(R u49 Z2532 49),(R Z6134 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3850,(R Z7739 u99 99),(R u8 Z357 8)⟩,⟨Z1201,Z4987,Z1201,Z1201⟩,⟨Z1949,Z5493,Z1949,Z1949⟩,⟨(R Z2781 u126 126),(R Z6416 u99 99),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z531,Z4147,Z531,Z531⟩,⟨Z1375,Z5101,Z1375,Z1375⟩,⟨Z2179,Z5646,Z2179,Z2179⟩,⟨(R u113 Z2939 113),Z6612,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z714,(R (R Z4298 u20 20) u84 84),Z714,Z714⟩,⟨(R u93 Z1496 93),Z5223,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z5954,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 (R u124 Z3308 124) 128),Z6872,(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩,⟨⟨⟨Z182,Z3642,(R Z7533 u99 99),Z182⟩,⟨Z1107,Z4912,Z1107,Z1107⟩,⟨(R Z1791 u39 39),(R (R Z5372 u20 20) u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2586 49),Z6196,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3882,Z7846,(R u16 (R u8 Z373 8) 16)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5014,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1976,Z5528,Z1976,Z1976⟩,⟨(R u103 Z2823 103),Z6462,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z550,(R (R Z4190 u20 20) u84 84),Z550,Z550⟩,⟨Z1402,Z5127,Z1402,Z1402⟩,⟨(R (R Z2237 u99 99) u108 108),Z5692,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3015,Z6696,Z3015,Z3015⟩⟩,⟨⟨(R u16 Z778 16),Z4379,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1531 93),Z5249,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2398 45),Z5990,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3351,(R Z7003 u99 99),Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32438 ok32438)
