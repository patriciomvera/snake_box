import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s22443 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918844280247222339) (lf 155653) (lf 155653)) (node (lf 7449468967) (lf 7896026214343152943150) (lf 7449468967) (lf 7449468967)) (node (lf 794697) (lf 8707800028486463782924) (lf 794697) (lf 794697)) (lf 3457297)) (node (node (lf 13490004103) (lf 6346436652957855711262) (lf 13490004103) (lf 13490004103)) (node (lf 12953526453) (lf 8265096207105371308084) (lf 12953526453) (lf 12953526453)) (node (lf 1876163) (lf 8560027923010472411158) (lf 1876163) (lf 1876163)) (lf 3277145)) (node (node (lf 47832447049751) (lf 6420241649148895789096) (lf 47832447049751) (lf 47832447049751)) (node (lf 7047028807) (lf 954873077803106376) (lf 7047028807) (lf 7047028807)) (node (lf 15906726093) (lf 9076734934150581715000) (lf 15906726093) (lf 15906726093)) (lf 107212987547678)) (node (node (lf 8412490009117514285188) (lf 7084333445201925619756) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100949364644900102929465358) (lf 828737102924939272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140204310323415) (lf 954858784151855150))) (node (node (node (lf 1597575) (lf 1144024269602144328) (lf 1597575) (lf 1597575)) (node (lf 532521) (lf 9298059828740921819182) (lf 532521) (lf 532521)) (node (lf 8389402717) (lf 7674584203072756809742) (lf 8389402717) (lf 8389402717)) (lf 3473695)) (node (node (lf 112711552835717) (lf 7822194193255813709854) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362592287) (lf 900819986267308086) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 9076861016248450646038) (lf 7315693637) (lf 7315693637)) (lf 3211625)) (node (node (lf 1237141) (lf 7822203205952626606120) (lf 1237141) (lf 1237141)) (node (lf 128107132035209) (lf 9298113888429124780108) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114718439) (lf 1153035866970128452) (lf 17114718439) (lf 17114718439)) (lf 878297596123529256)) (node (node (lf 8486322021408760414342) (lf 7379517379178834346028) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15101206729) (lf 9002947931467330224136) (lf 15101206729) (lf 15101206729)) (lf 860217) (lf 954870335466537012))) (node (node (node (lf 4630814725) (lf 117658683621454) (lf 4630814725) (lf 4630814725)) (node (lf 1098979476296204436) (lf 9371909855430677545006) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510338135) (lf 1044913185855422478) (lf 6510338135) (lf 6510338135)) (lf 3359031)) (node (node (lf 95667109314694) (lf 8264952079822667284510) (lf 95667109314694) (lf 95667109314694)) (node (lf 680003) (lf 9298167919530025418806) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 9002947946860493013028) (lf 7449944167) (lf 7449944167)) (lf 3441021)) (node (node (lf 1288063580368977934) (lf 7822239234749645635624) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 44535388872717) (lf 9298167936022699835476) (lf 44535388872717) (lf 44535388872717)) (node (lf 140753462198504) (lf 8781713142954398154832) (lf 140753462198504) (lf 140753462198504)) (lf 1144021519011135528)) (node (node (lf 57728185999397) (lf 7822320301741961707564) (lf 57728185999397) (lf 57728185999397)) (node (lf 134705007206597) (lf 7674512144379207122956) (lf 134705007206597) (lf 134705007206597)) (lf 14093884496544365527102) (lf 954863187500105782))) (node (node (node (lf 2617368583) (lf 1144030864524427348) (lf 2617368583) (lf 2617368583)) (node (lf 135252279746710) (lf 9371810779537410097204) (lf 135252279746710) (lf 135252279746710)) (node (lf 1843297) (lf 6789149498030877360148) (lf 1843297) (lf 1843297)) (lf 3162439)) (node (node (lf 14161191059) (lf 8265042151815214858270) (lf 14161191059) (lf 14161191059)) (node (lf 7822338331541218279556) (lf 963875879145553984) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282128667113555558440) (lf 1153049059096592422) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 878297595452440606)) (node (node (lf 352291) (lf 9371846801737359360040) (lf 352291) (lf 352291)) (node (lf 130305886822541) (lf 6124958618387998687240) (lf 130305886822541) (lf 130305886822541)) (lf 139104664461525) (lf 1008900880973791267)) (node (node (lf 1044936279962468516) (lf 9298113870836938735660) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 135804116164759) (lf 7674674273965792755724) (lf 135804116164759) (lf 135804116164759)) (lf 3162371) (lf 107215269249088)))) (node (node (node (node (lf 548875) (lf 954873077803057219) (lf 548875) (lf 548875)) (node (lf 11745411214) (lf 7527136368864564609070) (lf 11745411214) (lf 11745411214)) (node (lf 778315) (lf 9076842996352382992396) (lf 778315) (lf 778315)) (lf 3162391)) (node (node (lf 900812293645844612) (lf 7084306415907579953182) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 516147) (lf 9298122882434240004148) (lf 516147) (lf 516147)) (node (lf 1892547) (lf 7674674279463350894614) (lf 1892547) (lf 1892547)) (lf 3490139)) (node (node (lf 10256777044239291965446) (lf 7379472340983537303592) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 57729796874309) (lf 8265096218100487585864) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676941) (lf 1153049060304551992) (lf 15906676941) (lf 15906676941)) (lf 963857187447791646)) (node (node (lf 88858040197222780681601030) (lf 7822203208151649861676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750412365) (lf 9076626821371245559816) (lf 53331750412365) (lf 53331750412365)) (lf 1144050111280365782) (lf 1135002774548742190))) (node (node (node (lf 1597587) (lf 954875284275494988) (lf 1597587) (lf 1597587)) (node (lf 31339638464533) (lf 7896125293534955274286) (lf 31339638464533) (lf 31339638464533)) (node (lf 761941) (lf 8781397854696597929998) (lf 761941) (lf 761941)) (lf 3195173)) (node (node (lf 112161729912970) (lf 7084333437505344225310) (lf 112161729912970) (lf 112161729912970)) (node (lf 8523341879) (lf 918834384776822838) (lf 8523341879) (lf 8523341879)) (node (lf 6778560549) (lf 9002758795676143108132) (lf 6778560549) (lf 6778560549)) (lf 3244399)) (node (node (lf 12416376969) (lf 6715425583125804515368) (lf 12416376969) (lf 12416376969)) (node (lf 127556839309448) (lf 9372081008709192351820) (lf 127556839309448) (lf 127556839309448)) (node (lf 140203773452463) (lf 1153055658179723332) (lf 140203773452463) (lf 140203773452463)) (lf 864783498371137576)) (node (node (lf 31338833174565) (lf 8264961094718503436332) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430150867) (lf 9076861008551869251592) (lf 14430150867) (lf 14430150867)) (lf 1007731) (lf 1008905279020490804))) (node (node (node (lf 13221568645) (lf 138546787237955) (lf 13221568645) (lf 13221568645)) (node (lf 65424767508519) (lf 7379517383576880857140) (lf 65424767508519) (lf 65424767508519)) (node (lf 6376054863) (lf 9002947934765865107470) (lf 6376054863) (lf 6376054863)) (lf 3391803)) (node (node (lf 1006739465) (lf 7527091324072197799966) (lf 1006739465) (lf 1006739465)) (node (lf 1613893) (lf 7822320312737077985344) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1153049058962374692) (lf 7449927751) (lf 7449927751)) (lf 3383707)) (node (node (lf 10551960982613777367054) (lf 7379562412976084877352) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 100344827939109294114947084) (lf 9371954913417183887446) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140753327947984) (lf 1153055658985029712) (lf 140753327947984) (lf 140753327947984)) (lf 819749701120606252)) (node (node (lf 7046766601) (lf 9371846803936382615596) (lf 7046766601) (lf 7046766601)) (node (lf 1098999269653364884) (lf 6125057699778824273932) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140754603131118) (lf 1008906378532118582))) (node (node (node (lf 4765048839) (lf 1135024764781297750) (lf 4765048839) (lf 4765048839)) (node (lf 35737953558581) (lf 9298059832039456702516) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305041) (lf 8560117993903508357140) (lf 15101305041) (lf 15101305041)) (lf 3342663)) (node (node (lf 5704425477) (lf 7896125284738862252062) (lf 5704425477) (lf 5704425477)) (node (lf 47834058006599) (lf 7896161332227578953792) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241449) (lf 8560172056890246201400) (lf 15638241449) (lf 15638241449)) (lf 819741998096760862)) (node (node (lf 1351717) (lf 963862685006020648) (lf 1351717) (lf 1351717)) (node (lf 8707800064226900869260) (lf 7674485120582419595272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1135041812513980596) (lf 1135001675037114412)) (node (node (lf 90068884478223274941366282) (lf 9371909854331165917228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135254360342678) (lf 882782497476739084) (lf 135254360342678) (lf 135254360342678)) (lf 3260675) (lf 963875884313002048)))) (node (node (node (node (lf 1106053) (lf 963880284506996808) (lf 1106053) (lf 1106053)) (node (lf 4362461229) (lf 8265006131814288850990) (lf 4362461229) (lf 4362461229)) (node (lf 1810635) (lf 1153056753933271052) (lf 1810635) (lf 1810635)) (lf 3391773)) (node (node (lf 13624270987) (lf 9297915704756752678942) (lf 13624270987) (lf 13624270987)) (node (lf 1581237) (lf 7379562420672666271798) (lf 1581237) (lf 1581237)) (node (lf 1990851) (lf 1153022669743390742) (lf 1990851) (lf 1990851)) (lf 3408225)) (node (node (lf 10671546503) (lf 7895981175048344272936) (lf 10671546503) (lf 10671546503)) (node (lf 57729259970569) (lf 9371909869724328706120) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906480301) (lf 1153056756886061112) (lf 15906480301) (lf 15906480301)) (lf 1135014319085289502)) (node (node (lf 100617059377319) (lf 7084360466799689891884) (lf 100617059377319) (lf 100617059377319)) (node (lf 6510223439) (lf 8560172030501967134728) (lf 6510223439) (lf 6510223439)) (lf 1144050110474928310) (lf 864790095440904244))) (node (node (node (lf 1409359877) (lf 1008918479804039244) (lf 1409359877) (lf 1409359877)) (node (lf 11363446580124630417428) (lf 963865983540903982) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 15101305045) (lf 8560117990604973473806) (lf 15101305045) (lf 15101305045)) (lf 3211559)) (node (node (lf 3154370575) (lf 7895990176750040891422) (lf 3154370575) (lf 3154370575)) (node (lf 1581121) (lf 954863182198456374) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 8560118002699601379364) (lf 15638241445) (lf 15638241445)) (lf 3252619)) (node (node (lf 1515657) (lf 7822230227550390878248) (lf 1515657) (lf 1515657)) (node (lf 5302231115) (lf 1008923970718318670) (lf 5302231115) (lf 5302231115)) (node (lf 16040960209) (lf 1107999865461932102) (lf 16040960209) (lf 16040960209)) (lf 92369916117032)) (node (node (lf 2751782921) (lf 864785691690139692) (lf 2751782921) (lf 2751782921)) (node (lf 14430134419) (lf 6051171644292049518604) (lf 14430134419) (lf 14430134419)) (lf 1711436586065690716) (lf 1144013272338382900))) (node (node (node (lf 11074183301) (lf 963886879429279828) (lf 11074183301) (lf 11074183301)) (node (lf 93696104730989123407855654) (lf 9297978767246163886132) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6375989279) (lf 9076842997451894620174) (lf 6375989279) (lf 6375989279)) (lf 3408193)) (node (node (lf 663567) (lf 7527136360068471586846) (lf 663567) (lf 663567)) (node (lf 97926681115941660810297348) (lf 9371846814931498893376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 7674674288259443916838) (lf 6912794663) (lf 6912794663)) (lf 3506559)) (node (node (lf 1581215) (lf 7896071247040891846696) (lf 1581215) (lf 1581215)) (node (lf 130305886871749) (lf 5239505895649074839560) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880275) (lf 9076897090125446414440) (lf 16577880275) (lf 16577880275)) (lf 900827139401121836)) (node (node (lf 101716168335497) (lf 9298077842039919706156) (lf 101716168335497) (lf 101716168335497)) (node (lf 1761367) (lf 1153011673955860492) (lf 1761367) (lf 1761367)) (lf 17249067261) (lf 1144021519950659638))) (node (node (node (lf 10134610055) (lf 1144031966183538774) (lf 10134610055) (lf 10134610055)) (node (lf 4362543157) (lf 7896125296833490157620) (lf 4362543157) (lf 4362543157)) (node (lf 843877) (lf 1044916484390305812) (lf 843877) (lf 843877)) (lf 3539277)) (node (node (lf 14295408787) (lf 7896161313535881281566) (lf 14295408787) (lf 14295408787)) (node (lf 1646665) (lf 8265105220901695832128) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 1044936275599605816) (lf 16040943819) (lf 16040943819)) (lf 900809546275553310)) (node (node (lf 99517413531813) (lf 9298113868637915480104) (lf 99517413531813) (lf 99517413531813)) (node (lf 61028331806791) (lf 9076437670186895654920) (lf 61028331806791) (lf 61028331806791)) (lf 2023543) (lf 810743601377476654)) (node (node (lf 7315234859) (lf 7379508373079091216430) (lf 7315234859) (lf 7315234859)) (node (lf 5839167561) (lf 9002893890470824935436) (lf 5839167561) (lf 5839167561)) (lf 3547567) (lf 1008911876090257472)))) (node (node (node (node (lf 1597573) (lf 1135017065582231619) (lf 1597573) (lf 1597573)) (node (lf 532527) (lf 900815588220796974) (lf 532527) (lf 532527)) (node (lf 122060556353738) (lf 675618014128947214) (lf 122060556353738) (lf 122060556353738)) (lf 3522845)) (node (node (lf 630797) (lf 7084324430306089467934) (lf 630797) (lf 630797)) (node (lf 2072757) (lf 7896071254737473241142) (lf 2072757) (lf 2072757)) (node (lf 7315726437) (lf 1098960780235685910) (lf 7315726437) (lf 7315726437)) (lf 3162467)) (node (node (lf 14429642887) (lf 6715398561528040243240) (lf 14429642887) (lf 14429642887)) (node (lf 7047028745) (lf 954875276826361932) (lf 7047028745) (lf 7047028745)) (node (lf 13503584176538450182190) (lf 140750642266180) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 774711497837576227)) (node (node (lf 127005338427527) (lf 7896017206044386557996) (lf 127005338427527) (lf 127005338427527)) (node (lf 12396644407632502292552) (lf 1098953083654291464) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 974905) (lf 918833290969448500))) (node (node (node (lf 2483134469) (lf 1144026463994478659) (lf 2483134469) (lf 2483134469)) (node (lf 101716973625493) (lf 9298113871936450363438) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980353237) (lf 882783596988366862) (lf 16980353237) (lf 16980353237)) (lf 3260715)) (node (node (lf 96217938911371) (lf 7379508364282998194206) (lf 96217938911371) (lf 96217938911371)) (node (lf 2105537) (lf 8265096208204882935862) (lf 2105537) (lf 2105537)) (node (lf 16443547845) (lf 1044925280483328036) (lf 16443547845) (lf 16443547845)) (lf 3219847)) (node (node (lf 19059671060) (lf 9371756729744811786280) (lf 19059671060) (lf 19059671060)) (node (lf 1053954476615417994) (lf 1144037459110920270) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17248919785) (lf 1108015258624950342) (lf 17248919785) (lf 17248919785)) (lf 1008898681950724136)) (node (node (lf 57727112241161) (lf 9298023798844391161900) (lf 57727112241161) (lf 57727112241161)) (node (lf 5704818709) (lf 7674485122781442850828) (lf 5704818709) (lf 5704818709)) (lf 2089087) (lf 878307492667850806))) (node (node (node (lf 1105927) (lf 1008922877850550356) (lf 1105927) (lf 1105927)) (node (lf 135802102669463) (lf 7822284277342989189172) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101321375) (lf 675621312663830548) (lf 15101321375) (lf 15101321375)) (lf 3547567)) (node (node (lf 663561) (lf 9298023791147809767454) (lf 663561) (lf 663561)) (node (lf 125908377247941) (lf 8265060184905422045248) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 8707800042780114944038) (lf 16577847527) (lf 16577847527)) (lf 878294296917508126)) (node (node (lf 15033958558) (lf 900812289685913640) (lf 15033958558) (lf 15033958558)) (node (lf 130306155323589) (lf 1152998479547695112) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389566517) (lf 9076897092324469669996) (lf 8389566517) (lf 8389566517)) (lf 94563235029036)) (node (node (lf 128105521160357) (lf 1135001672419491884) (lf 128105521160357) (lf 128105521160357)) (node (lf 5839052823) (lf 8707610877302113878028) (lf 5839052823) (lf 5839052823)) (lf 17249050849) (lf 918839888039215168))) (node (node (node (lf 2751537159) (lf 1144037459110920259) (lf 2751537159) (lf 2751537159)) (node (lf 12416639157) (lf 1008905279020580916) (lf 12416639157) (lf 12416639157)) (node (lf 106994141370981130044981282) (lf 9076861015148939018260) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539279)) (node (node (lf 14295670933) (lf 9298122870339612098590) (lf 14295670933) (lf 14295670933)) (node (lf 40136939708425) (lf 9371954901322555981888) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792429645) (lf 8560226100085774745656) (lf 68726792429645) (lf 68726792429645)) (lf 918821190502998046)) (node (node (lf 125905424130181) (lf 9298167911833444024360) (lf 125905424130181) (lf 125905424130181)) (node (lf 61029271330887) (lf 1153011673687425032) (lf 61029271330887) (lf 61029271330887)) (lf 69826975031351) (lf 918829992434565166)) (node (node (lf 129753983254668) (lf 7084369475098456277038) (lf 129753983254668) (lf 129753983254668)) (node (lf 712777) (lf 1062926485121712140) (lf 712777) (lf 712777)) (lf 3260681) (lf 1135014321366990912))))) (node (node (node (node (node (lf 548869) (lf 918844288233209928) (lf 548869) (lf 548869)) (node (lf 7449468943) (lf 8264961095818015064110) (lf 7449468943) (lf 7449468943)) (node (lf 1549291054145634376) (lf 9002947933666353479692) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3178773)) (node (node (lf 11342520453) (lf 6420223629252828135454) (lf 11342520453) (lf 11342520453)) (node (lf 12416622761) (lf 9298113875234985246772) (lf 12416622761) (lf 12416622761)) (node (lf 1876131) (lf 6789149499130388987926) (lf 1876131) (lf 1876131)) (lf 3359067)) (node (node (lf 10256632915856606773254) (lf 6641602578033813061672) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4899528713) (lf 1008916274136858696) (lf 4899528713) (lf 4899528713)) (node (lf 15906726061) (lf 1153035866164822072) (lf 15906726061) (lf 15906726061)) (lf 954852741804097566)) (node (node (lf 8412526037914533249156) (lf 7379481350381815316524) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100949364644900102929432590) (lf 7674674271766769500168) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140204310323383) (lf 963877534318641198))) (node (node (node (lf 1204363) (lf 112155421147203) (lf 1204363) (lf 1204363)) (node (lf 3691421747) (lf 9371846805035894243374) (lf 3691421747) (lf 3691421747)) (node (lf 794717) (lf 747675608167006222) (lf 794717) (lf 794717)) (lf 3490079)) (node (node (lf 94567463469188) (lf 7895981169550786134046) (lf 94567463469188) (lf 94567463469188)) (node (lf 8523358271) (lf 8265042165009354391606) (lf 8523358271) (lf 8523358271)) (node (lf 7315693605) (lf 6789149506826970382372) (lf 7315693605) (lf 7315693605)) (lf 3309929)) (node (node (lf 12416376981) (lf 7895990182247599030312) (lf 12416376981) (lf 12416376981)) (node (lf 127557309112516) (lf 9371909871923351961676) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040911023) (lf 1153049061109858372) (lf 16040911023) (lf 16040911023)) (lf 810740302842593320)) (node (node (lf 8486322024707295297670) (lf 819749695416352812) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123159329734856) (lf 9076734907762302648328) (lf 123159329734856) (lf 123159329734856)) (lf 1693418338862825528) (lf 963869287243235380))) (node (node (node (lf 9463472261) (lf 117653516173379) (lf 9463472261) (lf 9463472261)) (node (lf 1499191) (lf 9298167915131978907694) (lf 1499191) (lf 1499191)) (node (lf 6510338127) (lf 8560226076996030562318) (lf 6510338127) (lf 6510338127)) (lf 3408183)) (node (node (lf 95668115988618) (lf 9297969747952281223198) (lf 95668115988618) (lf 95668115988618)) (node (lf 1614019) (lf 9371954895824997842998) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 9076734923155465437220) (lf 7047274567) (lf 7047274567)) (lf 3506557)) (node (node (lf 1288081172555022350) (lf 7896026211044618059816) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 59928820162573) (lf 9371954912317672259668) (lf 59928820162573) (lf 59928820162573)) (node (lf 130857723298000) (lf 9076861048134287851600) (lf 130857723298000) (lf 130857723298000)) (lf 783720904101576748)) (node (node (lf 57727112224777) (lf 7896107278036934131756) (lf 57727112224777) (lf 57727112224777)) (node (lf 134704470204565) (lf 8707529812508821061644) (lf 134704470204565) (lf 134704470204565)) (lf 115457101795695841518534718) (lf 963870386754863158))) (node (node (node (lf 4764852231) (lf 1144030862041055299) (lf 4764852231) (lf 4764852231)) (node (lf 1107986675685179542) (lf 7527172400960118521908) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1585320401457348688) (lf 8560036929110215540756) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3211591)) (node (node (lf 115458788458643) (lf 9298059819944828796958) (lf 115458788458643) (lf 115458788458643)) (node (lf 8412634141899923931268) (lf 1008911876090347584) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 9076861025044543668262) (lf 15638257865) (lf 15638257865)) (lf 810737553727979550)) (node (node (lf 417827) (lf 918826688195428392) (lf 417827) (lf 417827)) (node (lf 130306960629901) (lf 6789041405042750504968) (lf 130306960629901) (lf 130306960629901)) (lf 139104664330421) (lf 1008900885470511148)) (node (node (lf 1044928033423917192) (lf 9371900847131911159852) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 135254830145746) (lf 8560117989505461846028) (lf 135254830145746) (lf 135254830145746)) (lf 3187075) (lf 954868685058244672)))) (node (node (node (node (lf 286739) (lf 954873085252239432) (lf 286739) (lf 286739)) (node (lf 15973343398) (lf 864786791201767470) (lf 15973343398) (lf 15973343398)) (node (lf 12765696389844770111562) (lf 1153049057351761932) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3211543)) (node (node (lf 1138699) (lf 756691604051656734) (lf 1138699) (lf 1138699)) (node (lf 1007679) (lf 9371909858729212428340) (lf 1007679) (lf 1007679)) (node (lf 1892515) (lf 8560117995003019984918) (lf 1892515) (lf 1892515)) (lf 3539291)) (node (node (lf 10671546515) (lf 7527046293573482151976) (lf 10671546515) (lf 10671546515)) (node (lf 44535120437257) (lf 9298113886230101524552) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 9076861034940148318264) (lf 15906676909) (lf 15906676909)) (lf 1008893184392585246)) (node (node (lf 88859811084653856798556166) (lf 7895990184446622285868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465229) (lf 1153022668803866632) (lf 5436465229) (lf 5436465229)) (lf 1144050111280365750) (lf 1135014320159031342))) (node (node (node (lf 7158066364012550996100) (lf 963882476215304259) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64325255864357) (lf 8265060175009817395246) (lf 64325255864357) (lf 64325255864357)) (node (lf 8389369933) (lf 7231952417295469838350) (lf 8389369933) (lf 8389369933)) (lf 3260709)) (node (node (lf 918828891447050372) (lf 7379481342685233922078) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228243487) (lf 7822338321638029361206) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 1153012775078117412) (lf 15906709733) (lf 15906709733)) (lf 3285391)) (node (node (lf 1220745) (lf 7084360464600666636328) (lf 1220745) (lf 1220745)) (node (lf 127557309112456) (lf 1008922871206674510) (lf 127557309112456) (lf 127557309112456)) (node (lf 1144045712696983726) (lf 1044949469739221062) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 878307491728326696)) (node (node (lf 22542605918217) (lf 9297978762848117375020) (lf 22542605918217) (lf 22542605918217)) (node (lf 16309199059) (lf 1153055654153191432) (lf 16309199059) (lf 16309199059)) (lf 1007723) (lf 1008913530995081268))) (node (node (node (lf 10000375941) (lf 138551552344142) (lf 10000375941) (lf 10000375941)) (node (lf 65424767508503) (lf 819754093462863924) (lf 65424767508503) (lf 65424767508503)) (node (lf 8523604055) (lf 9076734911060837531662) (lf 8523604055) (lf 8523604055)) (lf 3522875)) (node (node (lf 122893) (lf 8264961087021922041886) (lf 122893) (lf 122893)) (node (lf 46734412161093) (lf 7896107289032050409536) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 9076861023945032040484) (lf 7449927719) (lf 7449927719)) (lf 3408255)) (node (node (lf 10671546511) (lf 7527136365566029725736) (lf 10671546511) (lf 10671546511)) (node (lf 114912724082885) (lf 9372081014206750490710) (lf 114912724082885) (lf 114912724082885)) (node (lf 1990771) (lf 1153056758496673872) (lf 1990771) (lf 1990771)) (lf 864785697394393132)) (node (node (lf 101716168335525) (lf 918828887218683948) (lf 101716168335525) (lf 101716168335525)) (node (lf 1098995421161226388) (lf 7674584201973245181964) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140754603131102) (lf 1135007172595253302))) (node (node (node (lf 9597689991) (lf 1135024762163740739) (lf 9597689991) (lf 9597689991)) (node (lf 3825655861) (lf 9371846808334429126708) (lf 3825655861) (lf 3825655861)) (node (lf 17248821469) (lf 9002839851673342902292) (lf 17248821469) (lf 17248821469)) (lf 3391821)) (node (node (lf 5704687637) (lf 954849988058923038) (lf 5704687637) (lf 5704687637)) (node (lf 98530627489893313900199942) (lf 8265096213702441074752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638012073) (lf 8707746009480191049784) (lf 15638012073) (lf 15638012073)) (lf 864780749256523806)) (node (node (lf 88253503491431971867082756) (lf 1134999473396236328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707854109071898132620) (lf 8559928836122088685576) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1135041812513849524) (lf 1135014320024813612)) (node (node (lf 1417261) (lf 9298167914032467279916) (lf 1417261) (lf 1417261)) (node (lf 135254830145686) (lf 7674728317161321299980) (lf 135254830145686) (lf 135254830145686)) (lf 3449251) (lf 963875879145463872)))) (node (node (node (node (lf 1138821) (lf 1008916278633300040) (lf 1138821) (lf 1138821)) (node (lf 385069) (lf 9298023799943902789678) (lf 385069) (lf 385069)) (node (lf 1827027) (lf 6789068429939049660430) (lf 1827027) (lf 1827027)) (lf 3440925)) (node (node (lf 111060205011083) (lf 9371702681051725103134) (lf 111060205011083) (lf 111060205011083)) (node (lf 1581229) (lf 7527136373262611120182) (lf 1581229) (lf 1581229)) (node (lf 1990819) (lf 7674728322658879438870) (lf 1990819) (lf 1990819)) (lf 3490145)) (node (node (lf 12282224791) (lf 8264916056523206393896) (lf 12282224791) (lf 12282224791)) (node (lf 7047094345) (lf 9298167929425630068808) (lf 7047094345) (lf 7047094345)) (node (lf 9298226494919463764140) (lf 936856480001867844) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 1144003926154002462)) (node (node (lf 127005338443943) (lf 7379508371979579588652) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436448841) (lf 1153029265873731592) (lf 5436448841) (lf 5436448841)) (lf 974965) (lf 900818892459933748))) (node (node (node (lf 2483101701) (lf 1135019267223158860) (lf 2483101701) (lf 2483101701)) (node (lf 11363716797751741530148) (lf 1008901980485697582) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101305037) (lf 9002839848374808018958) (lf 15101305037) (lf 15101305037)) (lf 3260711)) (node (node (lf 5301854223) (lf 8264925058224903012382) (lf 5301854223) (lf 5301854223)) (node (lf 4362592313) (lf 963870381587415094) (lf 4362592313) (lf 4362592313)) (node (lf 16443613413) (lf 9002839860469435924516) (lf 16443613413) (lf 16443613413)) (lf 3424633)) (node (node (lf 101165137297544) (lf 7896017203845363302440) (lf 101165137297544) (lf 101165137297544)) (node (lf 15772262603) (lf 1135024762163740750) (lf 15772262603) (lf 15772262603)) (node (lf 17248936169) (lf 140751447654470) (lf 17248936169) (lf 17248936169)) (lf 107213658636328)) (node (node (lf 7046766631) (lf 7822284272944942678060) (lf 7046766631) (lf 7046766631)) (node (lf 16309182611) (lf 6124958620587021942796) (lf 16309182611) (lf 16309182611)) (lf 14020088513050675347548) (lf 1144013269854871604))) (node (node (node (lf 13221666949) (lf 963886881576763476) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730989123407855638) (lf 7379562419573154644020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523603999) (lf 1153049057485979662) (lf 8523603999) (lf 8523603999)) (lf 3440961)) (node (node (lf 106505) (lf 864777995108745246) (lf 106505) (lf 106505)) (node (lf 117111747322053) (lf 918839882334961728) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 8560118003799113007142) (lf 16040927463) (lf 16040927463)) (lf 3539327)) (node (node (lf 1843359) (lf 8265006128515753967656) (lf 1843359) (lf 1843359)) (node (lf 112713566560397) (lf 6789032397843495747592) (lf 112713566560397) (lf 112713566560397)) (node (lf 135256306770130) (lf 1153055660595642472) (lf 135256306770130) (lf 135256306770130)) (lf 918828887084392492)) (node (node (lf 128105521160359) (lf 954857684640317484) (lf 128105521160359) (lf 128105521160359)) (node (lf 5839151175) (lf 7231871351402665394188) (lf 5839151175) (lf 5839151175)) (lf 141304359002337) (lf 900825489529700416))) (node (node (node (lf 11208351879) (lf 1135030262339436640) (lf 11208351879) (lf 11208351879)) (node (lf 3825639465) (lf 8265060178308352278580) (lf 3825639465) (lf 3825639465)) (node (lf 827459) (lf 9002947938064399990804) (lf 827459) (lf 827459)) (lf 3359055)) (node (node (lf 117110136283283) (lf 8265096195010743402526) (lf 117110136283283) (lf 117110136283283)) (node (lf 44535120453701) (lf 9298122889031309770816) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857723322570) (lf 1098979471933358136) (lf 130857723322570) (lf 130857723322570)) (lf 900806791725080606)) (node (node (lf 95119098552453) (lf 8265105207707556298792) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535523106831) (lf 1152999579059339272) (lf 44535523106831) (lf 44535523106831)) (lf 8523800663) (lf 864786796906020910)) (node (node (lf 3020201997) (lf 810743595673223214) (lf 3020201997) (lf 3020201997)) (node (lf 712789) (lf 1153029266142167052) (lf 712789) (lf 712789)) (lf 3383707) (lf 1008913531800387648)))) (node (node (node (node (lf 1138823) (lf 1135017070347386952) (lf 1138823) (lf 1138823)) (node (lf 4362444841) (lf 7822320302841473335342) (lf 4362444841) (lf 4362444841)) (node (lf 1810525) (lf 7674521152677973508110) (lf 1810525) (lf 1810525)) (lf 3359007)) (node (node (lf 5167751181) (lf 7379472335485979164702) (lf 5167751181) (lf 5167751181)) (node (lf 2072749) (lf 8265006136212335362102) (lf 2072749) (lf 2072749)) (node (lf 7852597349) (lf 9076734915458884042774) (lf 7852597349) (lf 7852597349)) (lf 3195235)) (node (node (lf 14429905047) (lf 7084333443002902364200) (lf 14429905047) (lf 14429905047)) (node (lf 128107132035269) (lf 963882476215320652) (lf 128107132035269) (lf 128107132035269)) (node (lf 13503516619794991923246) (lf 8560226106682844512324) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 774711505823563816)) (node (node (lf 6715398561535624495238) (lf 8264952087519248678956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 123709085556937) (lf 140746615734280) (lf 123709085556937) (lf 123709085556937)) (lf 958569) (lf 918833285130903604))) (node (node (node (lf 4630618117) (lf 1144026468625399884) (lf 4630618117) (lf 4630618117)) (node (lf 134702591025317) (lf 9371900848231422787630) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980353229) (lf 7674728318260832927758) (lf 16980353229) (lf 16980353229)) (lf 3162419)) (node (node (lf 96217938911367) (lf 810734799580200990) (lf 96217938911367) (lf 96217938911367)) (node (lf 565315) (lf 9298113876334496874550) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 8560226089090658467876) (lf 16443547813) (lf 16443547813)) (lf 3375485)) (node (node (lf 19059671052) (lf 7084369471799921393704) (lf 19059671052) (lf 19059671052)) (node (lf 1679437) (lf 1144052852273938510) (lf 1679437) (lf 1679437)) (node (lf 15906709713) (lf 140753863868486) (lf 15906709713) (lf 15906709713)) (lf 1134999476013858856)) (node (node (lf 3825541157) (lf 9371810775139363586092) (lf 3825541157) (lf 3825541157)) (node (lf 7852433429) (lf 8559928838321111941132) (lf 7852433429) (lf 7852433429)) (lf 14093884496544902529118) (lf 900827140072210486))) (node (node (node (lf 2617319431) (lf 1135023665269669972) (lf 2617319431) (lf 2617319431)) (node (lf 135801968320663) (lf 7896071253637961613364) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587351) (lf 8559964871516177481748) (lf 17114587351) (lf 17114587351)) (lf 3178821)) (node (node (lf 1225023080049508360) (lf 9371810767442782191646) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 117111747289221) (lf 9298077853035035983936) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 8781587019075087368230) (lf 16040911015) (lf 16040911015)) (lf 774708756708950046)) (node (node (lf 1335331) (lf 7896107275837910876200) (lf 1335331) (lf 1335331)) (node (lf 114912724033677) (lf 5460875831733246869512) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852433461) (lf 1153056760375722092) (lf 7852433461) (lf 7852433461)) (lf 954857689941966892)) (node (node (lf 128104447385737) (lf 1144008871808450604) (lf 128104447385737) (lf 128104447385737)) (node (lf 7986667543) (lf 1153012773467504652) (lf 7986667543) (lf 7986667543)) (lf 17249050817) (lf 918839882200670272))) (node (node (node (lf 4899282953) (lf 1144052854756982908) (lf 4899282953) (lf 4899282953)) (node (lf 106115288719529) (lf 1135006070466002996) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892581) (lf 1153055654958497812) (lf 1892581) (lf 1892581)) (lf 3178833)) (node (node (lf 117110136283269) (lf 9371909846634584522782) (lf 117110136283269) (lf 117110136283269)) (node (lf 5436416071) (lf 9372081002112122585152) (lf 5436416071) (lf 5436416071)) (node (lf 68726792233005) (lf 8707800052675719594040) (lf 68726792233005) (lf 68726792233005)) (lf 918841536971112478)) (node (node (lf 125906229502117) (lf 9371954888128416448552) (lf 125906229502117) (lf 125906229502117)) (node (lf 61028197523471) (lf 7674593206973476683784) (lf 61028197523471) (lf 61028197523471)) (lf 140204310421719) (lf 918841538044854318)) (node (node (lf 1433647) (lf 7379517380278345973806) (lf 1433647) (lf 1433647)) (node (lf 6510256201) (lf 1098955282677547020) (lf 6510256201) (lf 6510256201)) (lf 3293449) (lf 1144019869408149568))))) (node (node (node (node (node (lf 155655) (lf 109956397858883) (lf 155655) (lf 155655)) (node (lf 61026049810471) (lf 9371765740242601426990) (lf 61026049810471) (lf 61026049810471)) (node (lf 778333) (lf 9076734909961325903884) (lf 778333) (lf 778333)) (lf 3195157)) (node (node (lf 13490004101) (lf 6641584558137745408030) (lf 13490004101) (lf 13490004101)) (node (lf 12953526441) (lf 9371900851529957670964) (lf 12953526441) (lf 12953526441)) (node (lf 1925351) (lf 8560036930209727168534) (lf 1925351) (lf 1925351)) (lf 3391835)) (node (node (lf 10256777031044682629126) (lf 6715389554328785485864) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 57729259986953) (lf 1135017065582280776) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307900154029) (lf 9003056044246666379320) (lf 130307900154029) (lf 130307900154029)) (lf 954849988058832926)) (node (node (lf 8412526040113556504708) (lf 7527055302971760164908) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1712209) (lf 8560117987306438590472) (lf 1712209) (lf 1712209)) (lf 140204310192311) (lf 1008901980485435427))) (node (node (node (lf 1335435) (lf 112163272900684) (lf 1335435) (lf 1335435)) (node (lf 92487031301390908245950482) (lf 918829986730311726) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241820749) (lf 7674593210272011567118) (lf 6241820749) (lf 6241820749)) (lf 3522847)) (node (node (lf 112159649513604) (lf 8264916051025648255006) (lf 112159649513604) (lf 112159649513604)) (node (lf 4228309039) (lf 9298059833138968330294) (lf 4228309039) (lf 4228309039)) (node (lf 7852564549) (lf 7674593222366639472676) (lf 7852564549) (lf 7852564549)) (lf 3342697)) (node (node (lf 1237129) (lf 8264925063722461151272) (lf 1237129) (lf 1237129)) (node (lf 114362699776136) (lf 9298167931624653324364) (lf 114362699776136) (lf 114362699776136)) (node (lf 17114718383) (lf 9076861041537218084932) (lf 17114718383) (lf 17114718383)) (lf 819747502097350696)) (node (node (lf 1384489) (lf 7822239236948668891180) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 1153035862943596552) (lf 1728595) (lf 1728595)) (lf 1024123) (lf 963877534721294388))) (node (node (node (lf 10000343173) (lf 117660831105102) (lf 10000343173) (lf 10000343173)) (node (lf 65424767508531) (lf 9371954891426951331886) (lf 65424767508531) (lf 65424767508531)) (node (lf 8523620447) (lf 8707800029585975410702) (lf 8523620447) (lf 8523620447)) (lf 3424567)) (node (node (lf 95668115988614) (lf 7084369466302363254814) (lf 95668115988614) (lf 95668115988614)) (node (lf 1663171) (lf 7527172407557188288576) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1153035864822644772) (lf 7047274535) (lf 7047274535)) (lf 3539325)) (node (node (lf 1288081174635470870) (lf 8264961092519480180776) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 59928551661581) (lf 9372081013107238862932) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753462198480) (lf 1153051260938453072) (lf 140753462198480) (lf 140753462198480)) (lf 878297596391964716)) (node (node (lf 3825541129) (lf 8265042159511796252716) (lf 3825541129) (lf 3825541129)) (node (lf 1098999269653364932) (lf 7674521151578461880332) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 141304358953199) (lf 963870381587324982))) (node (node (node (lf 2617434119) (lf 1008923970718318659) (lf 2617434119) (lf 2617434119)) (node (lf 135252212498582) (lf 900818886755680308) (lf 135252212498582) (lf 135252212498582)) (node (lf 15101321425) (lf 828743699994705940) (lf 15101321425) (lf 15101321425)) (lf 3260743)) (node (node (lf 1220629) (lf 9371846796239801221150) (lf 1220629) (lf 1220629)) (node (lf 8412670170696942895236) (lf 1135012667535769664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257833) (lf 882806686732550200) (lf 15638257833) (lf 15638257833)) (lf 810734798842003486)) (node (node (lf 1351843) (lf 7896125290236420390952) (lf 1351843) (lf 1351843)) (node (lf 8707854109071898132676) (lf 7231763262812585050120) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 134705544077493) (lf 1008900880973979692)) (node (node (lf 1044936279962468488) (lf 8265105209906579554348) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 122060220809366) (lf 8707691942095406694412) (lf 122060220809366) (lf 122060220809366)) (lf 3195139) (lf 954868679756505152)))) (node (node (node (node (lf 548883) (lf 963880282359513160) (lf 548883) (lf 548883)) (node (lf 15973343374) (lf 7822284274044454305838) (lf 15973343374) (lf 15973343374)) (node (lf 1827037) (lf 9076861010750892507148) (lf 1827037) (lf 1827037)) (lf 3277079)) (node (node (lf 1006739467) (lf 7895963155152276619294) (lf 1006739467) (lf 1006739467)) (node (lf 417835) (lf 9298167918430513791028) (lf 417835) (lf 417835)) (node (lf 1990891) (lf 9002839852772854530070) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 12282159251) (lf 774711500119310376) (lf 12282159251) (lf 12282159251)) (node (lf 7047028805) (lf 9371900862525073948744) (lf 7047028805) (lf 7047028805)) (node (lf 16980484301) (lf 9076897063737167347768) (lf 16980484301) (lf 16980484301)) (lf 1134996726899245086)) (node (node (lf 88859811120682653817520134) (lf 8264925065921484406828) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53331750412361) (lf 882780298453483528) (lf 53331750412361) (lf 53331750412361)) (lf 1144050111280234678) (lf 1144021519413788718))) (node (node (node (lf 1089541) (lf 963882483530252364) (lf 1089541) (lf 1089541)) (node (lf 64325255864341) (lf 9298077843139431333934) (lf 64325255864341) (lf 64325255864341)) (node (lf 761933) (lf 828740401459822606) (lf 761933) (lf 761933)) (lf 3309861)) (node (node (lf 112161729912964) (lf 7527055295275178770462) (lf 112161729912964) (lf 112161729912964)) (node (lf 8523341871) (lf 7896125297933001785398) (lf 8523341871) (lf 8523341871)) (node (lf 16443580645) (lf 828752496087728164) (lf 16443580645) (lf 16443580645)) (lf 3342703)) (node (node (lf 1515669) (lf 7379508369780556333096) (lf 1515669) (lf 1515669)) (node (lf 1044949476249731208) (lf 1135023662652096590) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040960233) (lf 1062963868517138502) (lf 16040960233) (lf 16040960233)) (lf 918826693899681832)) (node (node (lf 57727112241189) (lf 7379562415175108132908) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295916691) (lf 1153056753664835592) (lf 14295916691) (lf 14295916691)) (lf 2072701) (lf 1135006073083625524))) (node (node (node (lf 11074117765) (lf 139646433083459) (lf 11074117765) (lf 11074117765)) (node (lf 65424633258007) (lf 7822239241346715402292) (lf 65424633258007) (lf 65424633258007)) (node (lf 6376054815) (lf 1153035863346249742) (lf 6376054815) (lf 6376054815)) (lf 3350935)) (node (node (lf 5435940877) (lf 9371765731446508404766) (lf 5435940877) (lf 5435940877)) (node (lf 42336097181701) (lf 8265042170506912530496) (lf 42336097181701) (lf 42336097181701)) (node (lf 7986798663) (lf 1153055656032239652) (lf 7986798663) (lf 7986798663)) (lf 3441023)) (node (node (lf 14966579343) (lf 864783492666884136) (lf 14966579343) (lf 14966579343)) (node (lf 130306155323595) (lf 9372081019704308629600) (lf 130306155323595) (lf 130306155323595)) (node (lf 7852679251) (lf 9076861061328427384936) (lf 7852679251) (lf 7852679251)) (lf 900814488306286627)) (node (node (lf 92919941079177) (lf 7822338316140471222316) (lf 92919941079177) (lf 92919941079177)) (node (lf 9003002017000365523092) (lf 8707601870102859120652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140754603065566) (lf 1135014320695902262))) (node (node (node (lf 10134560903) (lf 1135024766928781398) (lf 10134560903) (lf 10134560903)) (node (lf 4362543159) (lf 918833285265195060) (lf 4362543159) (lf 4362543159)) (node (lf 17248821457) (lf 1153022669609173012) (lf 17248821457) (lf 17248821457)) (lf 3457357)) (node (node (lf 10182981059645083369476) (lf 963857187447881758) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 98531217785703672605851654) (lf 9298113881832055013440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1049465172316979368) (lf 1153029269094957112) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 864777994370547742)) (node (node (lf 88255274378863047984037892) (lf 1144006672785195048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707854107422429315212) (lf 8781289765007005958152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1103514964915290292) (lf 1144008874291871788)) (node (node (lf 3020251173) (lf 9371954890327439704108) (lf 3020251173) (lf 3020251173)) (node (lf 1108007568553951382) (lf 8560172032700990390284) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3482023) (lf 963877535526600768)))) (node (node (node (node (lf 1204357) (lf 1008916280780783688) (lf 1204357) (lf 1204357)) (node (lf 4362461225) (lf 9371810776238875213870) (lf 4362461225) (lf 4362461225)) (node (lf 1827019) (lf 666610814874189838) (lf 1827019) (lf 1827019)) (lf 3473693)) (node (node (lf 1155085) (lf 6420241643651337650206) (lf 1155085) (lf 1155085)) (node (lf 2072769) (lf 864791189248278582) (lf 2072769) (lf 2072769)) (node (lf 8929278100447367282850) (lf 936831191234428950) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3514795)) (node (node (lf 14429708439) (lf 9297933724652820332584) (lf 14429708439) (lf 14429708439)) (node (lf 5436416009) (lf 9371954905720602493000) (lf 5436416009) (lf 5436416009)) (node (lf 1957999) (lf 1044942872669372484) (lf 1957999) (lf 1957999)) (lf 1144001175226966046)) (node (node (lf 100617059360903) (lf 7527082324569524437036) (lf 100617059360903) (lf 100617059360903)) (node (lf 6510223437) (lf 936823494653034504) (lf 6510223437) (lf 6510223437)) (lf 7986913337) (lf 900818886352986164))) (node (node (node (lf 4630585349) (lf 1135019264605519939) (lf 4630585349) (lf 4630585349)) (node (lf 11363716797751741530132) (lf 1135002771931119662) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16980386013) (lf 9076626824669780443150) (lf 16980386013) (lf 16980386013)) (lf 3309863)) (node (node (lf 5301985295) (lf 9297942726354516951070) (lf 5301985295) (lf 5301985295)) (node (lf 175926223028280) (lf 1008906378532208694) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676933) (lf 7674728330355460833316) (lf 15906676933) (lf 15906676933)) (lf 3449251)) (node (node (lf 19059081228) (lf 8264952085320225423400) (lf 19059081228) (lf 19059081228)) (node (lf 13758980235) (lf 1144031961552699470) (lf 13758980235) (lf 13758980235)) (node (lf 16040927441) (lf 1099005860212703302) (lf 16040927441) (lf 16040927441)) (lf 1008898681950502947)) (node (node (lf 31338833174537) (lf 7896071249239915102252) (lf 31338833174537) (lf 31338833174537)) (node (lf 1744981) (lf 7231763265011608305676) (lf 1744981) (lf 1744981)) (lf 141304224719085) (lf 864791194952532022))) (node (node (node (lf 13221798021) (lf 1008922875703066708) (lf 13221798021) (lf 13221798021)) (node (lf 101717107859607) (lf 7527136372163099492404) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321431) (lf 9076861011850404134926) (lf 15101321431) (lf 15101321431)) (lf 3506497)) (node (node (lf 5435924489) (lf 7822284265248361283614) (lf 5435924489) (lf 5435924489)) (node (lf 125907840344261) (lf 7822338327135587500096) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 9002839861568947552294) (lf 16577798375) (lf 16577798375)) (lf 98966985793588)) (node (node (lf 15101075615) (lf 9298023796645367906344) (lf 15101075615) (lf 15101075615)) (node (lf 130305886871693) (lf 630578719320277000) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007157) (lf 1153056760107286632) (lf 2007157) (lf 2007157)) (lf 918841537910636588)) (node (node (lf 128104447402121) (lf 963864884029276204) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839151127) (lf 747674508655378444) (lf 5839151127) (lf 5839151127)) (lf 17249067233) (lf 900825483422752832))) (node (node (node (lf 11208417415) (lf 1135030259721961539) (lf 11208417415) (lf 11208417415)) (node (lf 4362543145) (lf 954862082686828596) (lf 4362543145) (lf 4362543145)) (node (lf 876611) (lf 9003056024455457079316) (lf 876611) (lf 876611)) (lf 3408207)) (node (node (lf 12147925125) (lf 9298113863140357341214) (lf 12147925125) (lf 12147925125)) (node (lf 4899528773) (lf 9371909865326282195008) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 1107986671322316856) (lf 1941613) (lf 1941613)) (lf 900827138461597726)) (node (node (lf 125905692598437) (lf 9298122875837170237480) (lf 125905692598437) (lf 125905692598437)) (node (lf 61028331806735) (lf 7674521149379438624776) (lf 61028331806735) (lf 61028331806735)) (lf 8523800631) (lf 878307492130979886)) (node (node (lf 7315234853) (lf 7896017207143898185774) (lf 7315234853) (lf 7315234853)) (node (lf 6510272585) (lf 936825693676290060) (lf 6510272585) (lf 6510272585)) (lf 3178761) (lf 1135012670153392192)))) (node (node (node (node (lf 1204359) (lf 1144024267454660680) (lf 1204359) (lf 1204359)) (node (lf 368681) (lf 7896107279136445759534) (lf 368681) (lf 368681)) (node (lf 6510321749) (lf 9076473702282449567758) (lf 6510321749) (lf 6510321749)) (lf 3408159)) (node (node (lf 5167751181) (lf 7527046288075924013086) (lf 5167751181) (lf 5167751181)) (node (lf 4362592311) (lf 9298023804341949300790) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 1153035863883120662) (lf 7047258181) (lf 7047258181)) (lf 3228003)) (node (node (lf 118209782210711) (lf 7527055300772736909352) (lf 118209782210711) (lf 118209782210711)) (node (lf 114912455598217) (lf 1008918473160114252) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718443) (lf 8707800059272789360708) (lf 17114718443) (lf 17114718443)) (lf 878296496611885096)) (node (node (lf 8486322024707362447522) (lf 9297969755648862617644) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14027432137) (lf 8560226073697495678984) (lf 14027432137) (lf 14027432137)) (lf 7852597305) (lf 98961281540148))) (node (node (node (lf 2483200005) (lf 116553870327875) (lf 2483200005) (lf 2483200005)) (node (lf 16443154597) (lf 8265105211006091182126) (lf 16443154597) (lf 16443154597)) (node (lf 1135030266232471756) (lf 8560172033800502018062) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3391797)) (node (node (lf 783713206178758790) (lf 7822230222052832739358) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 581699) (lf 8265105215404137693238) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 8707800041680603316260) (lf 15369543845) (lf 15369543845)) (lf 3391869)) (node (node (lf 156136825323532) (lf 7527091329569755938856) (lf 156136825323532) (lf 156136825323532)) (node (lf 59928820162635) (lf 9298122900026426048596) (lf 59928820162635) (lf 59928820162635)) (node (lf 17248919761) (lf 140753998102598) (lf 17248919761) (lf 17248919761)) (lf 1135014319756378152)) (node (node (lf 2751766537) (lf 7527172396562072010796) (lf 2751766537) (lf 2751766537)) (node (lf 64327135043605) (lf 8707502790911056789516) (lf 64327135043605) (lf 64327135043605)) (lf 14093884496544902529086) (lf 918841538581725238))) (node (node (node (lf 4764803079) (lf 1135023662652096579) (lf 4764803079) (lf 4764803079)) (node (lf 101167352037526) (lf 8265006135112823734324) (lf 101167352037526) (lf 101167352037526)) (node (lf 14967038111) (lf 7674584206371291693076) (lf 14967038111) (lf 14967038111)) (lf 3195205)) (node (node (lf 1204243) (lf 7527172388865490616350) (lf 1204243) (lf 1204243)) (node (lf 125907840311429) (lf 9371864829330008408128) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781927) (lf 8781695105466144456742) (lf 16577781927) (lf 16577781927)) (lf 774706001822973982)) (node (node (lf 303139) (lf 8265042157312772997160) (lf 303139) (lf 303139)) (node (lf 121510062301325) (lf 5534662808028219293704) (lf 121510062301325) (lf 121510062301325)) (node (lf 68727329169461) (lf 1153056760912593012) (lf 68727329169461) (lf 68727329169461)) (lf 954857684640227372)) (node (node (lf 128105521160329) (lf 7896161321232462676012) (lf 128105521160329) (lf 128105521160329)) (node (lf 65426781003847) (lf 7231952416195958210572) (lf 65426781003847) (lf 65426781003847)) (lf 17248821441) (lf 918841539252813888))) (node (node (node (lf 9740205152082650513412) (lf 1144052852273938499) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953526455) (lf 1144013269854961716) (lf 12953526455) (lf 12953526455)) (node (lf 1925349) (lf 738672806958759958) (lf 1925349) (lf 1925349)) (lf 3178841)) (node (node (lf 954862087049461892) (lf 9298167906335885885470) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 57729796874311) (lf 918844280381472840) (lf 57729796874311) (lf 57729796874311)) (node (lf 13429720636300764741676) (lf 8781587028970692018232) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 89620801503262)) (node (node (lf 125906229436549) (lf 9372080988917983051816) (lf 125906229436549) (lf 125906229436549)) (node (lf 100949364644900102929465414) (lf 1153012773199069192) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140204310421687) (lf 95668451000366)) (node (node (lf 3154468879) (lf 7527091332868290822190) (lf 3154468879) (lf 3154468879)) (node (lf 794709) (lf 140746884169740) (lf 794709) (lf 794709)) (lf 3326217) (lf 1144019866924638272))))) (node (node (node (node (node (lf 548871) (lf 109964249645128) (lf 548871) (lf 548871)) (node (lf 131403384938639) (lf 7379562416274619760686) (lf 131403384938639) (lf 131403384938639)) (node (lf 761931) (lf 1153035863212032012) (lf 761931) (lf 761931)) (lf 3277077)) (node (node (lf 13490266249) (lf 6715371534432717832222) (lf 13490266249) (lf 13490266249)) (node (lf 864792845495992488) (lf 8265105214304626065460) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1990887) (lf 828744799506333718) (lf 1990887) (lf 1990887)) (lf 3473755)) (node (node (lf 10256777044238822162438) (lf 7084324435803647606824) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5436416069) (lf 1144024264971239496) (lf 5436416069) (lf 5436416069)) (node (lf 16980484325) (lf 9076843020541638803512) (lf 16980484325) (lf 16980484325)) (lf 954870333990141982)) (node (node (lf 1368103) (lf 783720898397323308) (lf 1368103) (lf 1368103)) (node (lf 44535523156041) (lf 9002839845076273135624) (lf 44535523156041) (lf 44535523156041)) (lf 135805189939383) (lf 1008901980485607470))) (node (node (node (lf 1597579) (lf 954875276826345539) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 7822338317239982850094) (lf 1482805) (lf 1482805)) (node (lf 8389369941) (lf 8560036925811680657422) (lf 8389369941) (lf 8389369941)) (lf 3178789)) (node (node (lf 918828891447050372) (lf 9297933719155262193694) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228309023) (lf 9371846809433940754486) (lf 4228309023) (lf 4228309023)) (node (lf 7852564517) (lf 8560036937906308562980) (lf 7852564517) (lf 7852564517)) (lf 3309933)) (node (node (lf 1515671) (lf 9371729708147047514152) (lf 1515671) (lf 1515671)) (node (lf 1044949476249731208) (lf 9371954907919625748556) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 140203773485231) (lf 1153051260133146692) (lf 140203773485231) (lf 140203773485231)) (lf 864783491727163427)) (node (node (lf 2751782949) (lf 7896026213243641315372) (lf 2751782949) (lf 2751782949)) (node (lf 5839167571) (lf 1153049057083326472) (lf 5839167571) (lf 5839167571)) (lf 1040507) (lf 1008905283517022260))) (node (node (node (lf 11074084997) (lf 123151745400899) (lf 11074084997) (lf 11074084997)) (node (lf 31339772698647) (lf 7084369478396991160372) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338079) (lf 8781587005880947834894) (lf 6510338079) (lf 6510338079)) (lf 3359035)) (node (node (lf 783713206178758790) (lf 7379517371482252951582) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1728707) (lf 900825483825446976) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 9003056033251550101540) (lf 7986864231) (lf 7986864231)) (lf 3359103)) (node (node (lf 1288081174635470862) (lf 9371765736944066543656) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 100344237589254090412032012) (lf 9298167937122211463254) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140753462165712) (lf 9076897076931306881104) (lf 140753462165712) (lf 140753462165712)) (lf 810742501865848876)) (node (node (lf 7046897705) (lf 9298059827641410191404) (lf 7046897705) (lf 7046897705)) (node (lf 990909030104334484) (lf 8707538819708075819020) (lf 990909030104334484) (lf 990909030104334484)) (lf 1153061708850118878) (lf 963877534855512118))) (node (node (node (lf 4764917767) (lf 1008923977362178134) (lf 4764917767) (lf 4764917767)) (node (lf 1515577) (lf 8265042163909842763828) (lf 1515577) (lf 1515577)) (node (lf 17248821471) (lf 7674674278363839266836) (lf 17248821471) (lf 17248821471)) (lf 3293511)) (node (node (lf 3556941829) (lf 918821190637289502) (lf 3556941829) (lf 3556941829)) (node (lf 8412670172895966150788) (lf 1144019866924728384) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241481) (lf 7674728341350577111096) (lf 15638241481) (lf 15638241481)) (lf 819744752982736926)) (node (node (lf 1368227) (lf 9371864816135868874792) (lf 1368227) (lf 1368227)) (node (lf 8117504253868195217548) (lf 639585918575034376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1135041812513980628) (lf 1008913530458210348)) (node (node (lf 1044936279962452104) (lf 9298122878036193493036) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1108007568553951382) (lf 1153022669072302092) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3219847) (lf 954870336271843392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963880277192015939) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130853629116558) (lf 7896071250339426730030) (lf 130853629116558) (lf 130853629116558)) (node (lf 1810643) (lf 1153051256375050252) (lf 1810643) (lf 1810643)) (lf 3375389)) (node (node (lf 9597722763) (lf 8264898036627138740254) (lf 9597722763) (lf 9597722763)) (node (lf 1414197357364789290) (lf 9371954894725486215220) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1925315) (lf 9076626829067826954262) (lf 1925315) (lf 1925315)) (lf 3375457)) (node (node (lf 14429642899) (lf 7822194198753371848744) (lf 14429642899) (lf 14429642899)) (node (lf 4899512329) (lf 9298122893429356281928) (lf 4899512329) (lf 4899512329)) (node (lf 16980484269) (lf 1153055657374416952) (lf 16980484269) (lf 16980484269)) (lf 1134993975838007326)) (node (node (lf 88859811120685952352403462) (lf 9297942734051098345516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465225) (lf 7674728314962298044424) (lf 5436465225) (lf 5436465225)) (lf 1112522164304265398) (lf 819754099167117364))) (node (node (node (lf 872488965) (lf 1008918477656555596) (lf 872488965) (lf 872488965)) (node (lf 64324987297813) (lf 954858784151945262) (lf 64324987297813) (lf 64324987297813)) (node (lf 1024093) (lf 7674674275065304383502) (lf 1024093) (lf 1024093)) (lf 3162407)) (node (node (lf 1171471) (lf 7822203200455068467230) (lf 1171471) (lf 1171471)) (node (lf 8523341855) (lf 8265060179407863906358) (lf 8523341855) (lf 8523341855)) (node (lf 15638241477) (lf 7674674287159932289060) (lf 15638241477) (lf 15638241477)) (lf 3482023)) (node (node (lf 12416360585) (lf 810740297138339880) (lf 12416360585) (lf 12416360585)) (node (lf 1663051) (lf 1144030862041055310) (lf 1663051) (lf 1663051)) (node (lf 17248936173) (lf 1098992666072973382) (lf 17248936173) (lf 17248936173)) (lf 918841537642201128)) (node (node (lf 3825541159) (lf 7527136367765052981292) (lf 3825541159) (lf 3825541159)) (node (lf 16309215443) (lf 5534662810227242549260) (lf 16309215443) (lf 16309215443)) (lf 1711436586065756252) (lf 1135014320561684532))) (node (node (node (lf 13221601413) (lf 139651063988302) (lf 13221601413) (lf 13221601413)) (node (lf 65424633159703) (lf 8264961099116549947444) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523604047) (lf 9003056021156922195982) (lf 8523604047) (lf 8523604047)) (lf 3375425)) (node (node (lf 122889) (lf 7379562407478526738462) (lf 122889) (lf 122889)) (node (lf 97926681079912863791333380) (lf 9298059838636526469184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 828753595599355942) (lf 7986798631) (lf 7986798631)) (lf 3473791)) (node (node (lf 122056462221454) (lf 7822284270745919422504) (lf 122056462221454) (lf 122056462221454)) (node (lf 114912724082829) (lf 1108015258960576620) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577896691) (lf 1153051262549065832) (lf 16577896691) (lf 16577896691)) (lf 900814494413422636)) (node (node (lf 128104447402149) (lf 7896125292435443646508) (lf 128104447402149) (lf 128104447402149)) (node (lf 1098999269653250196) (lf 9002749775282748817420) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 140204243271902) (lf 1144014371850010678))) (node (node (node (lf 11208302727) (lf 1144031961552699459) (lf 11208302727) (lf 11208302727)) (node (lf 3825655849) (lf 7822338320538517733428) (lf 3825655849) (lf 3825655849)) (node (lf 1153045214564942032) (lf 7674728321559367811092) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490125)) (node (node (lf 12147925139) (lf 1134993975838097438) (lf 12147925139) (lf 12147925139)) (node (lf 98531217821732469624815622) (lf 9371900858127027437632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 936849882932101176) (lf 7449976939) (lf 7449976939)) (lf 878307491057238046)) (node (node (lf 88255274414891845003001860) (lf 8265096200508301541416) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8707854109071898083468) (lf 9002650693891923230728) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1135041811574325428) (lf 1144021519279570988)) (node (node (lf 3020251149) (lf 9372080991117006307372) (lf 3020251149) (lf 3020251149)) (node (lf 6510272597) (lf 8707745985290935238668) (lf 6510272597) (lf 6510272597)) (lf 3514795) (lf 1008911880586788928)))) (node (node (node (node (lf 1335429) (lf 1135017068199903304) (lf 1335429) (lf 1335429)) (node (lf 385065) (lf 7527172397661583638574) (lf 385065) (lf 385065)) (node (lf 1728715) (lf 8559955861018387841038) (lf 1728715) (lf 1728715)) (lf 3490077)) (node (node (lf 368653) (lf 6641602572536254922782) (lf 368653) (lf 368653)) (node (lf 1482925) (lf 7822284278442500816950) (lf 1482925) (lf 1482925)) (node (lf 1876069) (lf 1044917583901933590) (lf 1876069) (lf 1876069)) (lf 3539297)) (node (node (lf 12282159239) (lf 9371720700947792756776) (lf 12282159239) (lf 12282159239)) (node (lf 57729796874249) (lf 9372081006510169096264) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438094895) (lf 1098986069003124804) (lf 69826438094895) (lf 69826438094895)) (lf 1144021518340046878)) (node (node (lf 127005875364007) (lf 7822230229749414133804) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510223433) (lf 1044909887320539144) (lf 6510223433) (lf 6510223433)) (lf 974953) (lf 900827139937992756))) (node (node (node (lf 1409392645) (lf 1135019269370642508) (lf 1409392645) (lf 1409392645)) (node (lf 12416622757) (lf 8265096203806836424750) (lf 12416622757) (lf 12416622757)) (node (lf 14832804045) (lf 1153022669206519822) (lf 14832804045) (lf 14832804045)) (lf 3326247)) (node (node (lf 43433863667727) (lf 7084360459103108497438) (lf 43433863667727) (lf 43433863667727)) (node (lf 1581241) (lf 1135007169977630774) (lf 1581241) (lf 1581241)) (node (lf 15906676901) (lf 936838887815823396) (lf 15906676901) (lf 15906676901)) (lf 3187075)) (node (node (lf 156136825323532) (lf 9297969753449839362088) (lf 156136825323532) (lf 156136825323532)) (node (lf 15772246155) (lf 1135030259721961550) (lf 15772246155) (lf 15772246155)) (node (lf 17248936145) (lf 140753058463814) (lf 17248936145) (lf 17248936145)) (lf 1008898686447255592)) (node (node (lf 57728185999399) (lf 8265006130714777223212) (lf 57728185999399) (lf 57728185999399)) (node (lf 7852433477) (lf 639588117598289932) (lf 7852433477) (lf 7852433477)) (lf 1153060609204256988) (lf 864791188510081078))) (node (node (node (lf 7231862348606289805445) (lf 1008922871206674499) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 135802102669479) (lf 864790089736650804) (lf 135802102669479) (lf 135802102669479)) (node (lf 17114603743) (lf 1153055654555844622) (lf 17114603743) (lf 17114603743)) (lf 3522881)) (node (node (lf 663565) (lf 7896071241543333707806) (lf 663565) (lf 663565)) (node (lf 112713432342661) (lf 7896125303430559924288) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 8560226090190170095654) (lf 15638257831) (lf 15638257831)) (lf 756694358199435294)) (node (node (lf 1843393) (lf 9371810772940340330536) (lf 1843393) (lf 1843393)) (node (lf 121510062301381) (lf 7674476113383164837896) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389566549) (lf 9076870070726705397868) (lf 8389566549) (lf 8389566549)) (lf 94568939372588)) (node (node (lf 101716168319113) (lf 1008900880974069804) (lf 101716168319113) (lf 101716168319113)) (node (lf 7986667591) (lf 7674593209172499939340) (lf 7986667591) (lf 7986667591)) (lf 17249067201) (lf 900827140743299136))) (node (node (node (lf 1122313) (lf 1135030264486920288) (lf 1122313) (lf 1122313)) (node (lf 101717107974313) (lf 963869282075787316) (lf 101717107974313) (lf 101717107974313)) (node (lf 942147) (lf 1153049057888632852) (lf 942147) (lf 942147)) (lf 3457359)) (node (node (lf 14295408773) (lf 9371900839435329765406) (lf 14295408773) (lf 14295408773)) (node (lf 57729259987013) (lf 9298167925027583557696) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478797) (lf 140749836959800) (lf 68726792478797) (lf 68726792478797)) (lf 918823944785068062)) (node (node (lf 99517145063557) (lf 9371909852132142661672) (lf 99517145063557) (lf 99517145063557)) (node (lf 61028197556295) (lf 7674584199774221926408) (lf 61028197556295) (lf 61028197556295)) (lf 7986667575) (lf 900827139535339566)) (node (node (lf 7315234829) (lf 8264952088618760306734) (lf 7315234829) (lf 7315234829)) (node (lf 794711) (lf 1044912086343794700) (lf 794711) (lf 794711)) (lf 3211529) (lf 1135012667535679552)))) (node (node (node (node (lf 1335431) (lf 1144024264971190339) (lf 1335431) (lf 1335431)) (node (lf 532525) (lf 8265042160611307880494) (lf 532525) (lf 532525)) (node (lf 6510321741) (lf 6125057700878335901710) (lf 6510321741) (lf 6510321741)) (lf 3440927)) (node (node (lf 112711552835723) (lf 774706002561171486) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362592303) (lf 9371810780636921724982) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 9003056025554968707094) (lf 7047258149) (lf 7047258149)) (lf 3178857)) (node (node (lf 7896026205551422750854) (lf 783718699374067752) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 128106595131529) (lf 1135019264605536332) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943791) (lf 9002947964452679057476) (lf 16040943791) (lf 16040943791)) (lf 783718705078321192)) (node (node (lf 8486285992611741450374) (lf 7084369473998944649260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15101206733) (lf 8707800026287440527368) (lf 15101206733) (lf 15101206733)) (lf 958521) (lf 954862087988478004))) (node (node (node (lf 4630683653) (lf 116561319460942) (lf 4630683653) (lf 4630683653)) (node (lf 134702322458773) (lf 9298122879135705120814) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826911) (lf 936826793187917838) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 86871016292486) (lf 7896017198347805163550) (lf 86871016292486) (lf 86871016292486)) (node (lf 614467) (lf 9298122883533751631926) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 8781587017975575740452) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3416479)) (node (node (lf 1302559) (lf 819747496393097256) (lf 1302559) (lf 1302559)) (node (lf 59928820162629) (lf 9371909876321398472788) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248886993) (lf 9003056057440805912656) (lf 17248886993) (lf 17248886993)) (lf 1144006675268616232)) (node (node (lf 7046766629) (lf 900814488709169196) (lf 7046766629) (lf 7046766629)) (node (lf 134704470319301) (lf 1152999579327774732) (lf 134704470319301) (lf 134704470319301)) (lf 14093884496544902398014) (lf 100060793167926))) (node (node (node (lf 1543626759) (lf 1135023667417153620) (lf 1543626759) (lf 1543626759)) (node (lf 135252279746726) (lf 9298023803242437673012) (lf 135252279746726) (lf 135252279746726)) (node (lf 17114587295) (lf 8560027921910960783380) (lf 17114587295) (lf 17114587295)) (lf 3293509)) (node (node (lf 1543675923) (lf 7896107270340352737310) (lf 1543675923) (lf 1543675923)) (node (lf 8412670172896167502018) (lf 954868679756595264) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 9003056034351061729318) (lf 1908841) (lf 1908841)) (lf 783715955963707422)) (node (node (lf 319523) (lf 9298059825442386935848) (lf 319523) (lf 319523)) (node (lf 121509793800333) (lf 6051171642093026263048) (lf 121509793800333) (lf 121509793800333)) (lf 139104664576213) (lf 963864889196724268)) (node (node (lf 828755251310133384) (lf 8265096202707324796972) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 65426780905495) (lf 828739301948194828) (lf 65426780905495) (lf 65426780905495)) (lf 1157564759124213952) (lf 105558351306816))) (node (node (node (lf 11342520455) (lf 1144052856904466556) (lf 11342520455) (lf 11342520455)) (node (lf 12416639145) (lf 7896161325630509187124) (lf 12416639145) (lf 12416639145)) (node (lf 1990885) (lf 7674584207470803320854) (lf 1990885) (lf 1990885)) (lf 3211609)) (node (node (lf 1237015) (lf 9371954882630858309662) (lf 1237015) (lf 1237015)) (node (lf 44535120453641) (lf 8265060189303468556360) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980484331) (lf 9002947957855609290808) (lf 16980484331) (lf 16980484331)) (lf 86866653634590)) (node (node (lf 8412526040113757855906) (lf 6641611587432091074604) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 100948774286038799349235726) (lf 7231952413996934955016) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 135805995245751) (lf 107214061289518)) (node (node (lf 3154436111) (lf 819750794927980590) (lf 3154436111) (lf 3154436111)) (node (lf 696393) (lf 8560226075896518934540) (lf 696393) (lf 696393)) (lf 3408145) (lf 1144021520621748288))))))
set_option maxRecDepth 524288 in
private def p22443 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11cc0d084ed04b603761928c7f0586013c1ec83eb005604fc06e810488e7135c02e849709d638ec65a8035094a11cc03e424982be0922005c00b01a62f2a03cc4ef09f9002e0058079099d1ab606f810680f3135c0b3800b034a068403c81c5019e32bc610825504ae31fc6618cb70213135c0b381a50342090c35683df0cca1aac3068109027e376a005c00b196d0d7e0a580be81c3033c610400b80ba002c66180e1194a331463f8e1b06bd0b3e0af85fb0d1a18d4167435f801601741af807c998b0af41278e0b1c561ae670f866686bf330c2fe864d0cd238a2070c00b1986059c02e80cf01a630845e5808f0d5a198435b85f50d7200b401a8031196a31741618e3d00560d7c1a980e1083205341f546b980ba01f2356c2bd1c1631fc0a58dda8cbb197435c85f700f91a6e0698bcb006a00c465a8c5d06c238f2005ccc5001514661af83530831002e65b800b0a3232922a5c12d00fa00c462e4519819e034c6108bcb05d6152c65742eb81a62f2c0678c2105d6134402d851903f6380a175c00105d6386c63f42eb89a2016c12383d9020e041430686ab05d5152e2a580311c5d152e268805b02be14640fd8db88a33023c06042cf8316040e0fd80c0801732dc0b38cbd09aa0af402e82cf033e0684121825b18fe002c03e800107b2041c30686ab0cca0bbc26480cf197e081c610400b83f6017415e84d50bee17f42fa86b90c9a1adc34d86690d5a182406780d318422f2c1038cbf09de132428c82ef0b720f446ed8589027e152c081800b08f138f602580cf1bbe3082167c05d057a033c0698c211796023c27484eb1c7632d401a807d0bee1ae432e82cf05a20cec1dc8c5d0096029271dc08f02ce0b0c02782e305ca00ac1af8353075a106471cc14d017d38c62508cc5197938a602e84cc88e733042a7847308e217f42fd864d0d1a19a431a82ef1c520f441ec8e31194938de0b381a09c6b12bc27644cf83623292124c4cf049138ce12b81a08b6b153c2da8566998b14e46624e318b1e096c63f4e2f825a3172716c6110c3938ae0af84d1031938a615e815f09a20634177824307a2163a266c2bd099a0f5c1774e2780a604ca712c6610d6e388e2fa807c9c43364c3314e1f8d1a18d270ec41506c9386e018812118b93866100818a9c1f0aec25283b705a117e6275832a87d7033c1f542eb857a04fc33285f905d601f40598e0f07d7376c61043e987d2104c1f54e1787520f9a70ac54f09721252709c12b18b938461dc82d09c1b3834083462f858618ba707c033005e2f2a082c2bd05de0414706cdfb0cc9382e26683df05dd3826351807d1c0f1a342fd459180861642702c4ad09d9380e0af81b51b73062c6dc807c9c031314032818c9bff057c06f8247031a041c6fec6331bf71aac3064df982ee03ec120456f9ace05122b5c56f08fe15aa6fbc39b08660dba6fac5590ab62bb26f9c4bd030937c604780a29bdf153c2b44ded8a9e12e42b44deb8a56150a627c09b180130c66278c309a7f37ac69f8dec986330c42cd8c329bdb37ac67c4c4f8b42167c6274d3f8b3e34fa6f5c5a10b3633fa6f4c54f1bc1379e04780bc8b23023c053458d8b1a121c2c841a382ce13740d14de5858610c421982e68c970a3c32c864a9bc71b34322c6b50c89378626c85c50b15377e04780a49bbb0eac2a94ddb811e02fa124c24903190bb615e82ec9a1b166c2d08d0c9b7303142fa46b3818a1a7a33dcdd70cf5007600e8db88bd717ac3594dd985760b3a6ebc6b70cc105b60ae816c9bab045422e814e815b117c2e640a98152004c0564dd3886e0b4c1b34dd188b616142e54dcf855602dc0a34dcd8ac2157c24a4dcb8b4e15cc2dd4dc989f616c26e3c6930d2a19526e2c3bb0271370e0b28047097608ec0eb81829b83014c17045e787620f922f2c00f0bce17926dfc4630b821b1c34743c1895e0b7a12ac16704aa074c0d043bf877e0f0420c4dbd88c205626ddc4d7034136e601180be9b6f10dc1b54c5185320a6c0c24c359b6e31442d08c349b6f16642cb8c309b6b0b0c0b28055005536ce1d484188c0b1ae43024db1897a0154171465f8d1a197a314c6b90c5136be0a580c29b4b153c2c746818d561a02048c091017d186e6d2861a9b5b14541064dab86fe35be2f686208be717cc30d46779ade19da6d4c4dd0341369e0b381a29b4b1b243474da381e203dc0154da1886e0f1a339c44308460dfc2f986729b3f363c2314d9d88660e6c1b34d9b8ba2175c57b4d998baa175c56c4d978d9219ca303c6ab0c0d36562a785669b271ae432e4d918c221a422f6c5ed0ced17ce2f9868f08c5363e35e86908c5b197c346862c9b1b197435c867e8c2718fc35a86129b1718fc35a86c09b1311ec2c54d878bde1b0a6c2c0fb05b60f3a6c1c6c70d75360619a84188caf169432b4d7f80d6022400980be9afb16942178d7b8ab216ba6bcc699056935de32886118d7e184231ec6bf0c7935d616282c7083135ce0728555079135c621781388d331af43284657885e16ba317c4b905c9031635b862e8187030c00d80c48be317c432b45e38bc61a6423c4d6f8d5e1b3a6b6c3a907911af635f86bc9ad7193c6b4c6c90c35359e36886238d2a188a363c6c90d8d185e36386c90c9d17be2f786169acb110c2314d63884604e26b0c447054205126afc33306c9) (ReplayFast.packedGroup 6 0x18ac30380ed076a0eec17284b91ab137060f98dc09b7336ec01d8db91b8a07cc66581d783ae076c6dfcdbf1a1537160d281310256342c63c83b90c5a370666581db1b7f16846a6462d895205b4316824e9b7701ac04a80890092011c6928ccb03f207cc6dc8909037632ea6dcc2f51a710b460658c5500d6328404382d09b63071c0df8d0b1996370c5bbc59b1ab10b4617880d71a8635ec190812b1a7234946a68c7900ce0f6401d84c316ee0b426d4c4b11b37060c14b81809b0b12f40c14d7b80920c740444cc5897a0602661c12b18f13306303862a997f012418f808898ff05b46ec81eb18fd32f62d08d0a997704c4685436f898a06e40c5436986d210441b74cb789a201a40628103031532d610384db1b4d1a76103869c87670ecc07142cf80ce0b3a0cfc4dd033d01160d78044995f10d42db4ca58c76183a651c431078d31fe19d80a681e703cc07144a5894a093a62ec4d509d9314601f8e0e984319946fd86ac9797075403780888d4b1a9465881b319452dde71082ee8d930f1c20b83668d7f02342f246b9878618ba35bc5890d6b117c0a74093866a024a359c6af093a00fc3508d93049d1ac626182ec8d5f127427046ab896a0b8a354c669099e062a352c1c7035e329a34ec4db033d1a56303800e8d27108c6e2410580ce0412346c05b1c050636034818c8c130b0c304468b85863852022c06900891a262d28dc88d0f112c6e546858baa366a341c4371b0916ce2d285b282d705740b5416f82ba05ba0c4c15f03110bbe15e82ee8317057c0c545bd8b4e16f22e1c5a70b8516fe2d385be8b77169c2dd46598b4a35ea2d7c5a50b5d16c62d285b08b83169c2e044fd861a13f2312c6590c49186632c86188c731a5431c466f8d2a1a4a326c6950cdd17f632685fc8ccf1a34333466d8d5e19b2300c6af0c0118fe35a863e8bd31afc2f4428f8d7e0a3a335c6bf0cd518ee364863a8c831b2432042258d6e08922f0c6b70bc111e634e847888171a2c20546498d0e102a31dc683081518e6344840a8bd31a14205428f8c920a3a112c63b044907a631c81e8801f17a400745e18bc2003a0d0c06303411a6e0348e2a8cc305946f9464788a2373a31bc2c31b8118ce0b28c5087830b0c1e0419f82ce067a0cec16703390ce61628338830b05940c2418382ca060a0bfc16502fd06060b281808337059c0cd42e185860b82173c2c305cd0b8e16182e285bf0b0c16f425b80ea096a306c2c31b6118261ad82e28bf70ea41f145b5821600aa2a5c06502be1ab46fe8e0085a30c3416844fd807e0b4205ec14b0179133e3268636899b0cd41b544a18d661382005c4fd0262002a12dc16704b636a2239c167099d0b4615d849d1c210b3e15e82ce84b30ef4127c2bb05a1048e25985b480172ddc09183d1196e002c18c82bd0986017412782ee8247002c5bb83190392137c65b832b0986017427e84a1194a078c0af895b07b20f5c63f8cc304b2048c62e803100fa17f42fd864d0d1a1a9431a818b040232fc26c84728943017400584c3063207240918c5d006201f412785fd099a193466186a50941048e02e800b09860af418c8123049e0b3c63f44fd8016168465744ef82be3862267c4dd1c65128626e825708e73694270849b1981093e00583050986072433386610d1a1adc35185f500fa1a6c65e849909c109260328dfe831f10dc1e440dd888a36fa005ccb7001632ec124830305ea03745bb8cb5194a07740e9815f00d2134426984d5025204bc65f8cc318fe31741eb80df049e041c30686ab0c6608040c743eb8d621aa203cc1f709420d1403c43cf8046031a124ccb7001632bc06e8ca506062ddc1f581af09a201a41ec8dff1c2503760058cbb06060bd45bb8249196901663648647051d002e0058cbb01ba04c402c41c581be06d61dc803f01d9016665d8059001503862a7858880b3037409380e1194a037402c8c7f16ee32dc26882bd07b20bbc33086b70bea04b462e8031036201f206eccb701ba01bc0368059194a13446578c7f057a0f6417786670d1a18d40d78044831b0f640c641a189920dec17640dd996e068403a8119022e32946578b77036a037466184d50b1e153c2cf8cc0831b0af40c640e181c22dda0d0cc7f16ee32bc65b82bd00b20f640708ca5031b06d426884730089038603980e0808b091c715400b80162ddc65d8131024a32bc65b8045010e31fc0d083d900ce0c7c65a82bd031a384a0d0c243048e0f3a0c6ce31038901161f58caf031a02240228c5d009232d400b8067057a0f640d08ca509a206bc6ff41a189ae06842768243092e07120c6c06703190f3e65281671b750f2e1e5840f079d037603480dc85cb0b0c17244738d720bba175c417082a0f8a0c6c2bd034a0754652815f09a2091c175818c87d7049463f42eb8c6e193433482cf87b20bba12ac47f0b11092626b81d503a70c7c71a41c5807e0ee406f82d1020e196c084c6b70c11002e65d8cb70016069402e81c50362033c0698caf194a30845e5816709ae09540d08c7f04ae042466140dd899a1ae4124400b996e0174005849708e201dc06780d318422f2c04782eb195e0b3c652816709ae074c12a80dd09d90b3e0698bcb019e3084047805d08e20b3c2a542eb801632dc0678c2101a62f2c047805d092e11c403b8599198613541758ca502ce)) (q (ReplayFast.packedGroup 6 0x1a762df8de304a11a6e6b783808d1b0abc2df865d9ace051a32dc5170b8119366c582348c6b1b2c2cec6bd0cb115e62e08677070113062278376894b155c32b449b8c1a2fba1e7cd830b5d0f0e2bc85be86ef0aa41b7c5750b7d08f611e834685db03ac09e4259847a04f211fcd830b7d067626b819c847b19b430a42398c9a1b0a0ecc0530d55063607f857104c104160c88208820717b41bf404b896205fa01cc4b10067011c0c04031837600e2000c377000100be268818a805b15b414c85668003040c5d4800100ba34e2000cd390066332c6a68103175200040168035006200bc6928c79181a12f417682e506f20d6c195400182062ea46a683050986012c2fa8dd7059e0002028c073196900066a684c302062ea4182804b0bea375c17783d1018a314411c8ca10002338c34d836f048607ec0a58071079e047a000c033199600040e58dbe80973144081807d175100ce0008239020605a4019807303c500ce0818ba90066040c0b480010472012c04781e3040e0302019c0d31819000669c804b047201440818ba90002332c01985fd19c6016c6288e23009608e42fe8ce309a201440818ba900b6314466040bd88ae172a028c103175234e41828d4d0096040c5d482ff0981000602581031752000469c830505fe13046a640019a7202f411b81031752014463c8031020a35342588001009608e42fe8ce318a2060c00980551a4a06346ac865b03b1063602584d30206381429a8324817b040c5d4805118f200c402582390bfa338c26880011a16063434681fb047a008c05e423d809608e42fe8ce309a2040c5d4805b00a231e40188c5100fa17d46eb82ef07a2031434d8243031a00040a5811e83b30ef42524051820a3534028823f03b235642cf8d0a820b041463c823f16ed0416082804b047217f467184d102062ea402d8c51006201f42fb85f51c0e0314351818b03f608f411d8d590936138211ec103175200c46c98259000208e40c180130181041602582390bfa338c268800102062ea402d8c511a1606340828c79006201f434685f703f6364c12c859d1ab208f405e8238847b004c11e8182820b08fc1e14001809608e42fe8ce31a7213440818ba900b631440388ca106ee3534182865d0c6a062c0fd80c3027e1a7400083d902091a760818ba9060a134402d8c5100fa17d46eb82ce8cbb199c167418d809608e42fe8ce31942040c5d4818d1a1517f6039869c82d708a40b541a1897a0682260c5351a850dde1bb804a897712f402a8d9a84b3125c25e84bb04b2349211fc051097608fc0c14425809e0b821e1c59d1ab10de625e805505cd0dde2998d5a86bf194415a41d1891a11f42b6404b809632ec60641a180aa0b92025c04b1a9a040c5d48319034105be65e816e834334e40818ba900ba355c0258d4d098231440d0802d009e349424e8e0909c106860818ba900ba355c62881d118aa068433485fd00fa012c2a1804b1a9a040c5d48033006a00c46658d2518f212f41ad82e705db0f0c5bb41d1811e040c5d481d1006a3494052835b01b2350a0e8c08f03a234941768d4306b60292176c103175201746ab804b1a9a130462883711c4a0bb20e8c10317520174628865d0096353424e81031752017404a8d57098231445a7807d0bea375c17682ef06ee0de41b88424839f01c41af404b82062ea406c8d4301a630343048d25006a34e43548c51039e01340258ccb18f212a40e88103175200d4354805d0cb9073e0818ba901b2350c0698c0d0c12349401a8d390d520174628807d02062ea406c8d4301a630343048d25006a08e469c86a900ba023c6288d570bee17d46c98629018a132c67181cf199612a463f4609895e0c6c30446b980a61ae2304c04f0c1110961278dd9084a0e9c1a484ef8cda19220e7c1cf1b51132e26584ee8473040c5d480cf18a907660ec84b10472060a660c0c51bae062c16781fb1b5e328265bc33309e5196e65b865a997b330407646a982062ea435482f9009e349265dc10301a62ea212cc2591ab11aa60818ba905e20bfc17c86a898a3040c5d481c9197635346288d429977040c06c8ba898a314fc6ad4039807207cc0b64bcb8976060a357c0f91ad918ae08780e285a3134c27641d78c521a8427041d18772093a081c1251a7232840818c5503ae303402182d10c56338c0378bcb011235340e88cbc8c570f6402f804303fe13443158d4d0d5e19a4267804519751abe1ec82ef03120bd4354cd431a4a12bc304462b89a20c040d986a905dd0b461788ca107b2315402f82d11a9a130c17786631b2618ac6a1831d1a4a13f4661462b81a23152168cc55064203446a1410383ae30340218ca100d6040c04482f105a2338c0328d3907b2134417786630cd2364c26780451a1604bc63c80df020a04fc6f381fb0316069c6d88ccb1a9a370c18f8d5918a23492168cd3900d6040c34e8d5703ae3034021808905e2328403383d909920bbc33186671b261a8c1688d4d063e36a46928ccb095201046ec833b1bbd0b4603584df1b621abc2a18d7b1a49040e0eb8c0d197601ac0d2808f194216846a68d5b03aa338c0328247020618d433385331aae132c29f8d431a7206261ec82fb05dd040e081818883af32840658c5505a236ec0d28db91a4a0124098812b1a1631e406f80371b82075c665822902d6) (q (ReplayFast.packedGroup 6 0x3aea2d9c6c50b653bc635d86c707853bbe09281de9ddb13542e74b7d8aea18b25bccb7916f903260648be6997b35c430c8cbc9dcf082410580af0a2a3b9c710419f80de067a775c06f1c6d3ba615887669dcf359c1184ee5876e33b2745c5251da63a2a771c11d04c13b8621583430b612de65bc81ad174d3b760728edc9dbf16142e7476785321d9a76ec0950269081610285bc8a03140465b4e8181f20902064c0c917151d9e3b382971d0114a629485ce9db714440fc4ed99c5a16aa76bce2d1cd13b560bb82409da714a41058ed189ba3992767c1910bed3a0610f89ea8cb7113c32d47678ece0a0c7404ecd854239a2764ce5d0da539e608c83e88ecf0a5c73c8ec905461d9c10f8e7d032238ec12f85f701fe15c445284530adf15bc71e418d9c7a06340a2476782b20a5c764821f13520a8c3b386110ca209b415a47679cf20a5c7648e81043e16e42fa80cb01a61d9a765c1a11d0b103c20b836c8ecf26a43b187670b5a177c1368c371d0a2e2c763808304713b2673c8e811d9206442fb81589d930a5c764821f13d93b2673c8e81052e087c0ac89a9053a1d8c3b3852504da3a1415a86510d7a195c2aa8df99bf23b1c11c820c9d8f03e40854ec5824a1ad2761c1250d6a0562760c52500fa3a2c26e820a9d7f14940564ebd846234947104eb7885e3ada75dc5ef0be93ae61a28ce69d6f16c46c385f49d6b103465a4eb38d863ac62f785aa9d5f155432b4e79852e3a222dac4531cf1044608885b49d5b01ac044410b82162dda755c30519f10a3604a8db6840b0a3410282509d530aac0a34e9b885e3a9409c423981763a6a04dc6890472026a747ce8f136d3a9e05882ab1cb13a966c386569d470b4c6f34e8d9d1a1872750c4371cd539862758e609d3f0b4c1b4409b885613ec04d4e9d85aa0c8a74dc0b900553a6604381e69d2f1d8c3b384949d2b10dc1698e5307893a4e4db821314213a46748860e9c3710bc70d8e4e9d2335a40a34e8f843a254a746c6111c9d398e2c18e629d17082c73f820c9d13086410f898c9d0f395c1af4e859352277c14e8e839af21292740c2971cf939fe0398e369cfb088410f89129cf7284410b89529cf302c40a34e7788fe11ec2c7417b82f607e273ac331016a0e2c22483809ce7013c1734e71844208644924e6f8aa21252736c06b0d69066e037819a9cd70b4c1b24e69816611440a34e6785a60f2a732c45f0b9d398e2be84949cc3064404381e48137026c1a4c38b0691397e14e8d789cbb17c415a4e5b8cae03942aa83ca9cb311340a34e578c2216aa293c527196d392e2758e4a9cab040422681449ca30b4c7284e53882e0d92728c0f90795064e0c981e09c9f10bc6dc4e4d82260982725c08702e2079a724c51f0a461252723c22112f503762d380dc9c8b10ec722403585ee00d26e7c1cd097537161c48dce8d1b10ec6e2462d88a61a320b5c03d02d50626033818880830104316422582c608920f4c16103d138f62298e3c87870aa41e1402f80d200ba2aec4270ab934362cb8d0c998b0154662403983b600e2330c0550cc139161a584189c870abc6b486c708a638f40a2857101fe0f9a720c5290326082a703c42d1c0d38fe22986bb1ad21b1c0a38203046138f615785be9c77064412e43c388960f0a719c433073e11ba718c4291b71092e2298d690d8e051412585be8b5710b42d54e2f83261a56291820a811b175c2e64037811a00dc34a4b5f88be172a2fbc11304b917d6217813a8bc7026456245ab813204ea03ec5250b9100d601a849d098601f42fb85f51b26375c12783f31c1d16a62d485ab0bc512865b081a716bd062e250818a9c570a140ef4e2982620782712c041095205b26cfc0731bb50fb62c283ec894f367c2d8422f8b0a09920b7c4a7045e05ba711c0430111388622981469ad735ac15a4e1f885e16c270dc6190d8a16c234ac69501d90926268824891db22c405a88ec9c330dec3bf4359896a012418e83589c2b02644854e1381fa04ca708c48d0a25383e02e82ee9bb30b0c194435986b20b8a353c0991379197e353865f1bb1382e15082b49c1307cc04c87549c0f027409d4e038a02142424a4e01858e0f926ffc6450ca513c627884189bfb059c1044d5f873a143421d83a905a636ec1e28d5f1b9937ce22285a7084617a26f3c3a9078d378e16182c506c9373e20f83489b97141c27f84949b93121c23d856c9b8b14341b64dc3884636e21b7c2a906dd37061c884431b7f108c6dc8d919b22118a6ddc4e3064536e604b813a9b63346c5ce82f91a550c2e179830b170136be0c8820e9b5b14341b242638322098a6d4c5d51b1714942e64d398b0a34e26b7c1910415356e35e84a49ab314540c3820a9aaf0ec40714d4d881e0f9a6a1c073033534e608d826084630abc22985c083db07b41184d25815e36b20bfc4b702fd342e363837686df11141b7468988561a22671c28d03da08ca1a4c3310691332e0ca825c9987142c2818494969f112c5a74cc1854616fa65ec6c5094915762ae85ae847f11341578573047e129265dc2c9078932d620a836a994312d41724c7f8c721b0a63cc45306ed315620b836a98a3061c128464d8c9a16ba0a4c2a7089a04042bb814904a6187e322861e981b12e41714ba98a4a082c039820c96ef0eb40714b4f8ae616fa354c3a907c9) (ReplayFast.packedGroup 6 0x3e462228f9119813f3621883c49f97105c20883c49f9311543544fc7882611ba6a4c00b1a9208ac6814e1d886638742374d6d886235b27e2c5af0b2a0ad27bbc2af169d1a6e05b869a826f10b409b4e6184fe398201ac05d00693b5613f8f76966311145984e3f85063b52085c0f10215196e156865a967b10842534b0f855227e2585c29f1c7d2816151829f053a28121fdc3fb161e0fbc58543fb87ea0fec59e4fc39f8620441f7880a9f870fd41fd88529997332c09d462b81de18aa7e0c445088e110447d4d8789720b9a344cd870d113aa60588ea896af033c06580d116ad2d4606c80d716a13efe00d801101453ef6223860f0c2235a4348814701a2118a7ddc2af01b939ce1b08e729f7305442ef4fb796fe0bdc5c04fb599d20be46784fb3882e10441e44f919f221b427d8c44519813ebe15180dc81e70eb4079411f875a047a7d6c72b04321c827c2c5f31c4122067c28221110118ae1d8862a9f5708644c24fa9823609727d3c1f503e630027d2cf9b0a853e8e25782e49f43026456e48f187ee0ff44784b5396a6035c5c147298e36087c3944e1188fe38427cec1651f393e7e10f82190e8523a645188f909f623a225bc4b700653ae675c8cfa9f3b059c0ef4f9b896a0b7a739c4b51ce53e0e7c1827504da221a7ccc14b02653e5e25c85669f1f3e247c74f95822a0f92440c21f11013e361098a0e920324047c64f938842107c56d4f918cde118a7c7c899042622a27c6cf8d042e084c4834f8d9302087448d4487890e11ec2b34f8b9f16086411088829f1722a410b88889f13087c10c88949f0f111c15084630c36051a7c2c889043a2262017c1b3005d3e0e444826f11893e0620083fd1591240610f8219044224027bfc4910912163a7b2c94f094a25527afc6110d7a17d470f80951ebd3d862ad8f6495032a047b08a8c950315645404c57986e167c62b4c5398a6168461b4f7d896e0612064c0c9186d3dee0098011017d39be6ba8e6f083105de14181770106077a129c2a704a53dbe22780b51edd0bb621482ec9ef310e41e24f77821a38ea7bac1271c2d16d615685b49ee7117470b4a818aae2a027b8c3af08312b0e15382af15853dbe28b8f4c846b187431e82348adf064415784531c7615bc12f4dff84460a747958dff04a13db676c8e688787009400f83c28bef064413f85f69ed705d40fc4f6985d234ba7b3c4b900593d963098f2c9ec738b47534ded9bda0f227b0c55b16813d7e27a81f89ebb161470b4f5b8aea3c1a7accf5914ba09b45274f5984e209ac54d4df9854637e27a9cf5301ae03645ac4f57989a3d560678ba49ea7301c0698ba4804704c40f14015804600540524ebd9ad21b1c75e4b318896113c5984205844608122aecf2d1b0e15727a8c6cb0da6187c72e4f4f82ca059c0f04f4d86620e2c1c0461381d6184a7a5c173014207e2060c0c1029d3d2602180a4840b169c2ba82049e8f0a8c7a2c27105693d0e32786c7169d19162ba86449e830a741518ac28d1b0b0c1628f190d19314627585488d9b044c35a4645855209ac1118e3d0c5a1b34057864518a2082279fc54f0b150d2621683489e7b13ac169832c9e77153c6e4858a9e6b064479d86230da23cd41184f3b9c423ce605781049e6f117408e8e168b8709446ac85c29e6b14541054f338bae3afa6c1cd7d1b062d3a798c4b103f13a7e1ce8e9e9e5f18643628d7c9e5b10a407581389e570a7415a4ebd855e3af272ac2a71ca93ca62ac8ea48c6b10bc31a8c789b0b01546c2461f8c221af46b8822d0cad094e080844d04a6187c0a24f27895a15a2309c61304693c961118bcb885e19322d9c42f0b6617d2026c04d17953c8e012801701493c8616382c307893c7e2e88ebe9def3c7477b8ac29e3b15d42bb8b489e3738b47034f079e0e193a767c2831d9d34462c68d109e33009c00c80a284970aa4125860e9e2f114c15781449e2b38b47184e21855e38820f8c29903e13c4e16d80fb1b413c4621b836d082e0f32787c60f0d8e31e23b3c4b1095a09021bbc2a3089e0ad430b837683e33c3c0f882970ece0a0c7474f0f850207c2786c515015e083a780c48d090a163a774c3a91d930b4c6d0417d82fa09026fec575016618b26fccec90b81367e0b3820a8cbb08c415784530cb932461068d9f04150f0e05f8dfc849b0ea421b82d307890916780820e83e33ba414b829102b21d9c4db821d12a607c47678a9a83e30a5c3b389b715ee393c307821d12a616943f787f31dd23a9470d855503e22b8c12285df0aae14946fc8aea848b1b1c75f8af905520f0c227805915e216fc122824d022a3242785c2a71cd1342e2278d0a89b7083410484db1c6d36ce21b8db2906320bc418802a831b114c1578d690d8e0632744ce891d253c2636885c29e0f1b1c71e4ed581ea3b52774cee91e0d081615286c70c82081402c4f07852e0a447494f058d32195a1b2c43706c93c0e22e811d029d3c0626e858a9d4b3a9472745b38c3216ca280c51d0a013b5e1538ed69dff10341e34efd8c1e0ab46b485b49ddb117c6ba4e7b89a63bb2665cd77056915e62278578822f045c6654e719ce239ea2b7c57101fe15ba09bc099026d3abe77c86190d8a3aba77dc5730c593be60728d709def15cc55e4ef58d9616fa779c2f717293b9e1578ee69cdb01b47364ebb812a)))) (q (q (ReplayFast.packedGroup 6 0x1d3442c402982da06cc11e80c90052006401380a506ca072c4148099074211ac603436586ca0ef21e6c0b31c410ef600c802702da06cc052823d005220a404c83a1180e119c6ba43658396032211ec3cd0d66073e014842f039e08f212cc2c70e0e3e5442941cf84b2073c0b682c30d22184435e85f51c3e025427a839d06d1096606482590d22184435e85f5068a387a12cc029085e08f6231843f088e110422182c704b1073e014842f039e03241618691077a10f20ebc099047903260148797085e0b1416186b30192075c2fa86150c22186433686910d8a118c70f8409088613d41a381cf06ca129441f41d7812a0324014816d0b5a120416284910586026424c88251ba6159c0eb883e893300a43cb86b30192025404c82c3085e110c23186910d7a387c25284f506d210f624c88288193032401487970d6610bc16385f50c221a44231843f088e110422182598e023e5442241cf88c610fc12c40c9812a032429e809902da0e7401487970d66073c206842f0b5a0b0c21e825909321a4212cc2c708c60fdc223882d1f2a1bea0e7c2c505860db40e780e5197a35c441486190d8a195c2aa8f20839f0b0c16383fd078e20a2064c0290f2e1acc21782c5058603246ba843f08c61a4430886bd04b217d470f809509ea0db425285ab1051032616180290f2e1acc21785ad0032009c0648499086e1a44052846317e6110c04c882481930b0c1fe840d090212440138567087a19c4694835d1c02167c0928127039e03223cbc797039311a40e4479785861a8469046b3885e16b4240849105861acc0f8855d0cb215a442c86c3079617bc77c41d78aae347a0d9c39b03ad00a60b681b300511a7e15182b483670f340d984a50b531b0c2f780d70be906ce00c8027070a075c05282c31052026424d8bf308ce1a7a014c385058616a42d684810052008400c8491004e1d3442c81b31062126c35980a5013207c42ac856917e11d362ae86b283af10cc0eb46b383e21eaa34fc2c30d3e2fca350c4670d3f11ac6ba45a98b520e141fe867103660fdc1ca882c8ce30fdc42945a9870a0b0c192849f03ae10340928e00898b184435e8ee10be9127e1c883951049126630886bd1cb635c20c5c45d1f2905b624c881502da0e44403416d89322054217816d08c6062c21f84470882202c37a8811022a1aa20b6c2c30d22184435e816c89370d0419f8eb6877b184435e8d71077a195a1e6c2c3058e10c41e68eaf078d126624c849b100512760728e9a893710cc0e481d6893316ac30c86c50cae15541e684a510150f3616182c71f990b3e22b8d7484b30b0c16386110d7a35c432b80e50aaa0f320c5c3b50842062c7e1869108c610fc2238e01022a1bd20ebc2c50586378c1b384f5039b025475b41cb876e0ee474d41c988ca35d20d9c2c505860b1c21b83c506ca0d9c2aa84f5012a16ca0c5c6bd0c220b0c0b6c6571ae2155407283bb0796202a09bc2c3062a0c0c68940c59036202c2ae879680f30ea477f86a880c70f1c60683c880c306ec67c405d9af2387a02dc5750f7500d63e885730f8d00be1cf85370a6a02a46058035073e02a4017853716b100be1cf80a90a6a14c429b83a1026e016c035805d00c2018c5fc8bd917de130c0d9849d005d018e054806109322ff45ed84c3036600be270869f018a00bc0fd807880c301ac030805d8c1a38a46bd405b826e0e7c05485310a6e016c02e406186020c345f4405d873e02a41d0838500c606fc24f816d098a01842708bbd0d4207d4314805c82db127c0df8bd917aa07d426181d700b9018e1cf83a100c62f645de8bcd00c2183424e8bee80c712640318bd5176e0186030816c80c712642618063176606cc270869f1bae04941678bae80c712640318bdb02db06cc0ff818a826f0e841cf80a90a6214dc028805b17fa2f4426180a9070a06fc24f84e10d4218a402e81f5181d01764de89bf02da3894198842d007a09641a3405b86022ff2028c06f008e0734044403580a20e7c298853707420e1402d8303026e02a40e4805d006a072c4de89bf066210b41a386710c3216aa0e5c21303962f645e981f50c1a2f220e5c18b0932303a09bc39f0a6e14d40548c0a80b70e7c0548535026e016a0aac4b91ad904de18c8bf680b701441cf80a90a6a14c41d08bf9019e2f545fb8bb70366016c24c818b03f6084c10c80c302aa26b2028c39f015214dc5fe83a1073e14dc298853501523f5c60583050986017415e83850a2a033c02881cb0932138434f8dd70d62383c09b821f03ea084c24d8bb1006a18345da449b8742081c0618155140d072e03b8bbd0bfa00d424d81e680a3303c06783050986017415e85150932138434f8dd70d62383c09b821f00a2072c0ab8948826f1124270869f0e9a26f42d48331085a3d3433a86110cd617a409b8347074e1aca028c21f03ea084c5d88051040e17f413d8a069faf0724605418b898a062a784c453055a191c28b86231e112cf62238b3c9fa302cc1c88f86847709b4795404d847601327e7cfcf1fa22e6a699c2470f1d2eae5d583031a7531ee63d8303062a34ca63dcba505f62e6a32fc65f1a660c1c68c422b845208ac63d4fd584563f4e1dd89309fa30c3c68c4fcf85ea0c0c5c9465f85f63f3a03cc153018500ee1a2803b0cbe01e27e7cd2105ea34ca772cee51a1d) (q (ReplayFast.packedGroup 6 0x118a1b3c381013a0db428a836687030db424f4305872a0e5c401409d818202743ff83050bb6159a04ec0c1013a0e02193ccf919ce0bdc677409d813a0304182853305860c9c11080870e810e0609b8820860b03041b6883b060a0e244274305860a03041b6883b083e027428a84630d1e1a446cb866b109e0cc41c083dd0a9213d40658dc487bb1454060836d1076213c1988305083e118c3478d9707020274161852d1a8a1b4c7aa80271e910c1606083dc813b0304182809d07bb110c427409d81820db4182809d08460f743488611052e20ec703876e87bb0e14231430588460e1428a8fbb088a169c182836d08460e1428a8faf01ba118c3ee86ef05521a3c34887b90d8e365c2dd87e106620e041be85e9015e0f7478187ec860b0a4404ec36d0a6e14c4060809d0a2a0db41c2830506cf05441b3430588460e1406085150db21ffc22280dd08c60abc34786ef0d8e1a1c2dd87ed0ae2117418246d98a2a03041b683850a6e14c42118faf013b159c41d84810032009c14d80ab030a1dbc04e8c0f08d707d45e8443b830a079a1b6c43b018211ac28a85670846032406e836d055e0544388446b870a0dec064846a8d431c5c35042cf886a0b3a01ac0350aea15dc4384567819221fa1b6c7f91f5e21fa1b3c423088a037423182af0d22395c37d4305858e0f8a12cc0c90f15086e1828b8e81831cac36c82590ba210ec10d840d1b161dec412864701821bea10dc43b104a0a6c3aa8443047a35d4776845b0df620b415081470c8e3954057877b0f7a086c2928daf0e5d096636c80c908460b14161883704b21a44308813b012a0d9c1b6851107db370c3b54367819208f436c883704b21a5c2f8823b0f9a1a443088d6301ca120400c8491086e159c42f83671e5a0ad470587af053e1c4413c878b048217dc6cd4367819208f413887af0db220dc12c86910c2210dc14b885f1c621daa12cc23d0192108c16282c307ee21b41f6845b053a09b411d8ccb0ca202543088d6301ca09641c28367086e0ff442f425987ee0b0c1638463088e0ff46d082588db308f4064842307ee1b641f6823b0caa19bc390868c8e67395c348472b9ad2193c11e80c907ee08ec1f686d98ba21b62390c4430dc30e2423143ed858e21b43e6845b02360fb236cc23d056211840ac80c196be030408a81131efd1a36064884a80c306fc030459d8b3a1a4211ec021004e08f434680bf0e561c8436c87e7042e1b82390c027004202fc3f387210efe085c39947218042009c05f87e70e8a1c84323861d0c22370c149871c8e8b0a4c10e82170e891cae3468027004202fc11e872b042e1f9c3ba468d82a202dc776423d847a1a3409b87d68d1b13ac0438dd881830084013845f1e3e030211ec48100320a4c14881850d1a09ec06284eb1d3103161488295026e031411e881a8eef3bbc12e468d85260a4400c8481030a1224010808d0a4a369c14281e109d604dc346408d8bae02342e4845b1efd1c4606487108d1b1d44109877688770a6c346437b88760dea3ddc7bb0fe61f1c24784890902124410f829b1d2d0c461888fb51709193613885590cb2193436282891cb91f9e292820c8f770a543e346998d32382a3d5c2a30f550c467db8305062233923d5cf431e8d094e111826b0aee094a3d0c2c3058e1e3621c83c68f0735dc09c47178aae15643d046d39a420d146034499900602743a8446b8722212a22cc0c910bd073e04c8bb883933d346cb860e818f0e5423140b780521fcc09b81cf0ff210e41fe87e680530724014815705860e84192812b0f761f9c09287ab07e61fb2014c1c9074202dc2ea84570dea116427581370052362c40340b783920b0c1d0832508b213ac2408491016e031c24c8435086211ac2b380c90e7a217c13a81311dc912660e482a308b213ac16380c90932212c39e844f04ea0ad432786c719822d3c2b8881510d912660e483a108b2176423786d30a5a126410646d38bb2072416183a1064a120424885b702560a643dd856c86f70b141618dac818f1d04064887f0536086c3b740b783920b0c1d0832508b213ac0108027101610d42ec837b08de031c21f84550da6213c38b87410f1a02dc13a8131186d1b4e15182b10f061b4c2f882b504ea3eb23c1cb4f0b821e0c28b8844901711640e484eb0192201e39e82150f151c1e0ed818286f710d416282c70e0d0dc6403837b06e23092403ccdb06e630a237ac43508ae174c2374459901607260e48137102200a440d829b0bb211bc22c86f50ea2201c0108027017e3c640598097177d205622a83e2902310d4064881a90170b0c1d083228f570b1c21ec45507c904de21e8401026e0fe4433413787a204dc092812b0f551f4606487f88f5710041ff87aa8f8f032443b47bb85860b1c65147ab8586216403c88668f2f10d43a6c45508dd1c1e22c8418893300840138e38826f0b0c24c8701026e14fc7e7470186060c641878d14893304dc380853f09311c061618fce89330b0c24c86b385ea0c045c846a190be156c3d7468985860b1c7bc4499971a072e1868b96819303240e5843d858a0b0c16386a10cbe11a423284188397032420086b2826f04dc16181ca877b0c4477943658c22034c2fa41cb83962e3417d8b8e83970c1c17a8b94826f0c3c09b41b38d12381a0b6c2791f5103260e7823d0052) (ReplayFast.packedGroup 6 0x88c7b087e309be05643f78dc30c1e1b1c1b787fb08be1aa41fb87e889bf1ed43c881530dd6094c7e487e8891f059c0b282b908d604c40f1812d024e099c2b384df091e15e411d86510ca618442f5868d0d360ea410f876308aa35b41f385550ae2168a34dc21f0eb51a367968e310e8d123e00b8025014615e411d848f0c9e19446b486110d1a1d7c71888508d1b39541f988550b8f054c3814579843e1d22247c29d04763a1c32786531ad217ac247821f0ebd123e2bb8e550b4615541fc848f105e399c409448f82a61a6c24786f08acf11ac10f87490476108c32a866f014e1d5a235c27f05733e740928087057211ac71d8f9e88d7087c3a7874908021d8c0a986db053a08ec2e3864e85733e74043801f0e961f4c15c83c3003e054c20087ee8573084c3b942b78ab21b8a142c5590f3108ae1ce8e6a803f0a5415b801f05221da424184930ad2173c148874702ca0ae474d8d0f199a0394115401f8572007c142816503ee11aa142c017004a028a0f9c1f30f5a156c42d41f38ab2155c3cf401f803e0a140f981510af10a160b381651c5507ce38d82130e3e05441e1401f8522059c0b281f3056e007c01a85670e461cec2ac85b2803f005c00f8089004a028c190812b024a055c0a8868d0af2159c39d87250e6e1b5c35785f5054e111c0688e9083e70a14358829102ca1b6406b800b03e6055c0a886d28db3005c01280a303ba059c0b280870eee055c092812b0d5e1b6443986a50b651b661cb88170c2e16ca357c16702ca002c5eb8be1178a1abc5e046b1802e0094051829102ce05941c286b1056e0494095877702ae054436c8bcd17b22f945e386af17851b6604b86d38ed21d8c59e86da8d6314ec142c2851e9d1abe1148d328d4b1e9c2ac88728d43054c389469b82a61bda346c16704b91a262258cc11ebe1b2a343c6511c1519ee1cd846e8ce310d4719839f0a1a32d2335c21d0e9518c60a986e28c5313ac7a746178f26156440b45cf8e8e15643b445c9888e114c2288b388b8f35a473487568b23059c7a7852d041515e610e821707861d0a2b3c0970e3513fe27f85cd082a13ca2b1c23d0b9105ce041817303bd151e29285ce8a27158c35744cb8322097a251cb5716a22da40698bb8893f006c26d44998d662e3224ac20d1b3e08e200dc01b00220292248cd6b0289123e21882d31b3a105c1e3448981f235b2240c5a5084e17a20e4c1c90b550e0e224838f05d20e0a22cc6cb0da21844311813b01963882194c3310716180433680db068e01dc164832887db12b46ca4399879a186c05343818b0215ec097437b969e0db630b869e86cf111c75443058f061a7a167c45b0b8d0b1e133869e858b184435e8d711ae616ba161c69b0c8d09ee04280810055096617e83990cf61ac201bc6bb0d8635a42f781471ae200dc2fa411188aa17ea000c001022108e60008238847b000473141c38002330a0dfc0011c9106ee0008da2835700046e541a78002357a0c0c0011c0504de0008dcc825f000424a402b800200aa094c0470e0d032602482e0818f1aec363865a818b09a479540c1962e29ac2ae8b0c817f135c0ea8eea816f24a4136892a815711ec2c440a78722359204ec2a108463ef409d403187520f12014cb81170a0bf45c1402781ca358a010c65b1ace191a000c029004200040ac402186da00c42308021004e03241fb809d08721a243d08d750ac6039422e87a51ac617bc32a8f4710e10276163818b10d900c60a987bb00620b1c0c5408d8226016e13c8260804f000402d87ff013a009c01487bb08461114046846302b21a3c36380b71aea05343f0865b041a1dd2046c001070a0e541bd87dc80b7016c11e87ba80b70b3c013c0010fa1008606087ba8003008400081570f7603040a887110ace09642da86230da2196c3464021813a008401380bf0419000614d800080831114063403b96f206ac0e18ce0806b1a940dd81bf034e334a018c3fd0ce10006000838502ae1eec0a882950e22111c21180c91b220fb2000c1570f76000478c82c5018a374c14a83fd08b100060ab87bb006a0c1400040199e363882000c035091212042a384ed058600ec00c8d1d1a5a151c01a809d0912124401881dd04f62e7c046858b05f2208402d800080630b0c01d80191a3a34b42a380350062075402040318076006467d82c31a3a029c00584a9034a02746a08d2d19b201a40558201099618c4314803118021644622820f1c3102ae0ef80a78076006469682c31a3a151c01a803900832e7c17c80408033151c01a8539026e006401380ab0932301a020c8030ea2006401380a7189d00ee27a8035013a15142ed8137070100d62a380350bb6006424f848109d606040058019004e02ac7048c06806b006401380ab02ae1eec060849f05e215e42a384eb0072002c01a848f0902144c020803a806b12242408491058604a413e8281025e162c2b483cb07d21a8401a8d46807702741618cfb17c233f467384a30075010624784810a260b0c02081bb06cd010668e8c0107fa06ec0f980408af30b0c192449f82ae127c3dd4547813a123c24085470a86176c28943dd855a145c05a8578817f054405f438190061d4427d881a813b02741b6c0290f750d9e397873d09f61c7204ec515013a0e042118faf06da02741c0836708461f7422283898e66))) (q (ReplayFast.packedGroup 6 0x2620586251cd1001e244879c80070a842d28477001a0024003800308ea195c74d85eb0d761b0c362826d04e235a42f780ed0bea180c3038109044a041c325814103de07f40f44617866a06ea2f0c5a505820afc3f587df085e102c31283cd1e161ff412f87b68207040c32445cf82ae1f922e5c2a11f89171e22e86a88b2305d427481e6880f3c0c35b414f8472053a1eecb43169a157454740dd81ba101c1ee4517857e0b042f4441f886e3a6c32b80e50d863aec36443cf8546108415a85990b3e0f3c7d840dd855a0e4428b80dc8083107c020458987b60f5c643457983e2299a2b6cc8707ae323a011c0431bbd005e00b80228ac7005c2b1427b802e09ea1c0c0170701159e00b8e6e8003005c0004239802e08e211ec0170479070e00b81c2837f005c0df41bb802e06ea0d5c0170355069e00b81a68303005c0c0450f802e1a2a09bc017026d04be00b812e8057005c01545058456105c76444a1894206c40de8c1e82df0eec01e816e89ff13d475b41b9853215b201dc03b16f232ac0dc8cc889bf10c41d0846e89271084053448f9ad20d9a245c3cf1eed120e2d58dc313a107960f2804703c111ae06f805f0bc105be06f816e878710542098dd31dba3b221dec42b0662102a1dac4ad095616da1bdc457086213b41d0835f8baa11ba030c0610015097e22d825e845710dc11543098bb219c2163c3030d650ae618483bc84bf046c7ae422f88621d320b3c5d109fd00c6218803082cb12b46f74129896204a20adc505196d031e1348dfe8047116c1c085ca803f031c6be4017803e0a4c00b801f02ca008c0fc8297053602540ad816704be1fd20b3c15b012a086412f87888047005c00f802309ea143c288816704321de20b3c219006e1e22011c167003d005e00f80170046059411787f502ce07e414b80950f22097e21785f50c3207ce362865882cf13d428887d9045e1fd401bc42b1d6616c2011c293003d005e00f822102ce124c0b2829b04be005c0118511041607e414b8515006e0f0c10482b90bee07cc7a786290a6614d479385891a92343c35283970c2d0ae639d873f0e6e1cc421783911f5d07ce0f98037002e0ac42458483092617dc2c585df0ad2052c0a6812d0262385c73383cb06b631ec40e87ab1019008e0b2829b04be059c79181f909ea082c10485150a5a02bc15c826700461cec39f82a300b90ae612f82b91e9e0b1c396844f03910b1e2c887308573164439f42b78dae382a142c42d1995097e0b38566845f0a6c00f4215825a0f1a075c42901d609c4182401f88d6007c39482210cd507de298820e82b71e4401bc7ad006e16243c7829d03ed00de00b87a702ce00dc08982650ae2056c10a822f0c9e1ec43638fb082b70fdc3d1403783e60ed400b87a70f5a00dc2cf80170f4e07cc1da87ad006e0adc15081f6806f1b540ad8e9b0ca61aec3628d690be20fdc11d87a30f1e085437182a1088e051c6b0805f01be00da10ac167045e04743d882c704b907ce00b81f30f4e0ff43cf41f3802e07cc10a887283e707cc1fe827110b61a642f5870305460a7443087c107ee08bc42842158aba2152052c55509bd00966a6846e802f097c2458493002e099c01282790506085414284890aaa0ae42c585b90bd6029215cc4551ee90a1612f8017004a0a1414b869a850b097c00b8025052e0a1410f8768850b097c00b802504ce09e4741821582a615e2052c87b0e761b6410a8788804b099c24184930ad21abc0f9802510b617ac15085c6804b00943d68f2d1ec21844144835e804b17ac2ae82a10c61005e2418493057215a412f837b091e0a140fb80170cae3a6c0728d6d004a15743d8815307861dc458586e2804b09c43cf401784be0ae42478483092615a422a801702ca00940f98431075200c46b680e51ae218643628e1f09ea087c2e781f90a3202920fbc42f02ca0ad42f5805d199619440fb8f5f0b9d0a16247842f06f61a1c69c85890bd6332c04c82848b1309c4136878e891f120c24985690f5a09c41bd8455056a193c32886111e5a216c1d48d6d01ca04e421688330d0e21ec0a98e430e190dee15082a3091e054c36c87128573054c15c425f86f6097c2c481530db2123c0b286890d421bf43be8ea710811a8610c8e690dbd1a267af861c8b13097c36c8f9e891f0a8414f81530dbd0dee12f868706f61eb424781530e19123e138848f0b5620ca1bdc29706f5132e13b84ca86f7097c3b482110db21e2215cc29707863e7a12fc2b90926122c2c4816704be1a84151868906f621a2344c6a10546059421786e70bd60c142aa855901ca1a243d146e785460dea36dc5f10d3d1a86249848b0b1221ec350816704bf099c12f46a1885e087c3b686a10d7a196414b87b08d43194470586a08d1309e412042b9857221ec3e786db053a08ec2f586510ab218443d882971c9e1db215cc2a305721a7c32786c7169e1f0c26088408573099c0b2826d04ea1f2c3e187250ae61a2415c46db84da1f3a343c4570d0d1b6622b8da88daf193c6b486c70b451b4e13486b19cbe16ba357c12d1ad91a66210868d84e21a6432c46878baa38ca329c4210b5d17ae78282b48b4738847868230845f059c08e822e8af30a8414e86e68acf149410544df81ca35b2247c6110d0d11ae15c828308d60ae4133801f024e123c3a587910f6a) (q (ReplayFast.packedGroup 6 0x21e41cd8003070e1fc400488790546122413384910912099c00183870fe2002433888788913000c1c387f1001221e4244873904ea19ac338c6710c9e1a7a338c0030e160e1c3f8800910f20a8c2d382c1057e1b1c31d8cc1169e10a42b8857510ca215c79b87c88cd7000c1c387f109121ce413a800910f20a8c248c4910d3e03fc32786c719822d3c2b883e910c9122600184890f0e000c1c382190fe1122600184890f9219ac2fb870a8cd7000c004856f10f1122600183870fe2002443c836d84da15d41b68cc0814b0b0415f80a4870f000c1c3842f052a21d21c3c003057e0b0400488790b4e0e1c205862502a212243854387800600241cd88788013000c0048875070e0a543f843878006002443a829b070d0406080844d0921192e175841883fb088c1358f6082cf14740b34009800600243f881fd000607c43d4842f04e2156411082190d621ce43c38d6f0f9107f6001800903fa1fc2004c0030012219421785a505820afc0a8870b089a18ec35d81f10cb21ea215dc5930b5d0026001800910ae097c3e481510e160a9c0f887a91afa0aec35d400980061574004464987fa2172318c3f710d518861fb87088bd30ff438245e18dc21be2244c3cd108d0e6e227884685170a2c1cd44778b0a3b8a23ac5850a8d07f629281fc873721241c88488870f087c3b242bb9ad239a442341fd84321e1a0ebc5251add00260f887a88007055c0eb800300121f541fc87ea83af055c00182bb0ffa0e1c0a986ed03ae1f9421487df02070b0415e82bf03fa02cc228828b0205075e12f87b703ae1f7a1c3c15700060aec3fe83870d0e1f6a1c3c157000600243ea83870fbd0aee0ab800307361f6c2d3800300121f540a986ed0726114c21682ba8737000c0ab87df089e115471985d90fee00243ea83d107fe1f940a985e10dd90aee15d82c1057e026407641ef866604ba0ebc2a703f902966b8842f1949001e35e86111ae2029432b40038012000c0eb88010d0e207c2d382a302a61bcc2298007101210a406685e8800f000c00481d710021a1c40f8007101e11dc3d5881905321e52003c0030012075c4008687103e054c37984530546169c1cf822f0bd21764066842f1031000e0a9800303ae1be41cf83ff07f21a1c38287090e2a08bc2d382a303de1764387842f0736145c2cc8ef4800711d431083ff07f220f442180070bb2000c4244007908611547194003800615542ac80068c53115470b462183ae11d441143c7837600ac16d83c68c0f0f6c71e4475871e11d2301c5d91c6517a6379847510090e6e217839a86bf0b8c01841d78012075c1af880489df17c47a341ef88a607ba244c70f03fa212223ac2a103fb02cc23a41d78726075a004c3a1001100362ec846e8013003400482c1057e054c38784350dea1c542d381fd0df21764237829b082610fc36e84ef0c061c120fec00903f9107e08e85851ee50d7e1c581d683fb07f40eb400d89120024006815306be1c52006c00d083e122400481530e2a1c14252855d0d8a1b942f8823b0dd2173e13c8d38883f122400481530e121c542e7835f88ae10c41af41cd85a6107c2aa8e951f9613d40e68dd288ef10bc23b44898012054c21781ef0911173e1f987048913003415185a505820afc31d85e90c9e1aec36582b50b5e165466044778546169416082bf089617a43658b4e87370a8c18280a50bd507f61c586fe801b055c00641ef889e1bfa006c00902a61bb2004c3a1001207bc00686f503f90036004800d0dea0e141cd8489016611da244c2a108ea11de41181d785760afc2d5842d03ad11d615e82bf08a211da006c1ef109a0a84228800d03de00240598e690c3a188430885ed08ea20e42ec8e330a1a0c2420a82991d4202543d982ed10c500360f782bd057e0e14006884d016611de6d58e6883df00242ec847708a60af415f8489070a0e6c41180b303dd1226244800908a6169c16082bf0536173c3ac86038852329471845cf8912114c15785a71cd21874214851689130024244829b086a11bc209815709de1d7410f87e489df0b4c764812b064912260048477086a11bc22a882b02ae0a643ed87ab0f3511de22985a700120b0415f829b08ee02cc3ac842d194a36e223bc4530b4e388430e842d0a2d11d615e82bf07160dfa0f7c37f0cf2189471040ed89de0d1a004c0ed03de002415085a505820afc217863b0bd2183c30e813b0196051a0f7c45108a621342268451087e002415085d503de3a0c13688431ba21efa0f7c4df107900260f78008844b10cc33d41ef82ae109c2d282c1057e129435d863b08a21f7a004c5cf086200240f783a108de115c0fec1570ff907be0ab85d50ff9002615784530b4a0b0415f81570fbe10bc00441418b4a0b0415f863b0c9e1aec705859f0b5d03b642482c1057e1144076845710fa169c15784651cd218747b686110bd220d421483c310b903b6076886b08a2055c0a087f7083602cc21682a1106a051c1cd862308de1b442ea8f7710f907a62c283e881db03b442e84290283114416082bf02ae1fdc05982a1028e3db430e88350bd210cc1cd85a708de175443e40ed81da0b4c41a81570fee04261508f6c81db10c40188de701f2055c09581210fee385c15081651eda0cb41cd8834819b0b0415f840b0c4a18640a380cd0275003622884531099) (ReplayFast.packedGroup 6 0xe541cb8ea51c36145c2448b2316220734318451791d223c40e688de89ff14942eb843f070a035c27f854489df228c24489e8893b19ac4f442bd857a27941098a3c857b13bc0a882bc892b0a4c0ba4489888e10841578fbd0bea035c0658f8482eb056435281750912087c11089e51222275424986910d2e1af42f88d7d04762664767867a89132bc4145c9b51b822b820bac61b04420a2c0ba8973169207c41518b31150e3d442e08cc10a2a35bc78e8abc82eb0a5c24e85110a2e3d2c244856f09261a4435e8f5f0ca605d42aa86930bee042c2c684951bba06fa2b7c3cf1669145e499897712d2124c34886970c3e1b6a24ec4210a2e0e3434886970c2217c42d58b2314e2187c34f428b8a4a082c0c3829708be151c2b8828b150e25cc06385f715790a2e292820b030e1f9c05c829708be151c2b88ed3084215bc33c8511093a0a2c3598968893b17dc7a5858f092a000408583b30d26127233cca7112ca031c2fb8aac8adf10842d5856f0cf11ace6c780a68c37186c57846a5857e1a94357c98b043226d2352c6a50432088451e8923085e28c405386910d7a092c7af46a5941e085c4a88af115c2108405386910d7a3d7c0b88d7d14b515be2d586110add146e5a581510a3623e232ac6550cde029c59946a18036376a34dc4f51d091a667b68ae08043008446b46938ab2155c53f468b93d2370459a467b956637044d344898842194432a86bd0cde124c24444ef93163704518443f8842054421f84630d22184435e82910842393c27746798c321b14244443f887e3f0433bc5d71b15186e210829715c2296c2cec59d014d123e053861b1e150af62108677057a123a335c575134d0af61c882bd13aa19ac1b34677888e0af2247c4631b7e1a3c24788a28ce70e5c6df424b82e2092a338c6bd1ebe35f40b888be8bc31784476466b9c5a370a310cefd0b5517ce22385f306cd146e1e68b3288f3188445143eb8a360fac23c465b91f639a459a4649889e37e231cc2a3054223ea235c23d16bd000e001846a801f000c0074479800611e22f2c0030bc918c62ab8b3e8c4b0a8414f88b08c4327a41e689d48bd338845208647166900860108ae08bc302c40598a30871b029c1c645b19ede19dc32d456f8d22124a28bc391072a2c6a277c6591331122632c8a76871b118c2228b3485830e4459940dd8722037204ec09d0196035c7c342bf843e3e3215ec8b10426228a145c6591265092e32c89f4820f118c27786968207193c35d82b50b3e194a073c555031d03362ba80c6814b09dc2b740419e2e0104710405f885a0abc142824b02750106001855900be35f474d86c301be039c2f781070bea1afc305400985b63c42001c00907ee0a2c4218003015e040a001c28b00120fdc42180a50fd6010400184230d6a044c3e280cd014d0a2e02080030516107c1d48009080202946ea80af02061f7c3df823b04da0a743288e870c22208c6b180e51d922012081c009057a0afc081428b80120ff400182bd057e3754057883d02070e44339404189120104001810310de05061d4818a819b371c11d4003800600243108003014a1bb402087150012050406685e88283000c004842305820afc32a85f10cde1bfc22186e10816118c37c85a5071a1c3c37981a70bd1033611d825f0dd10296052800302a20a5438740a58b4a000c0048423019a05442f483a908021bcc37f8443014a145c07286911d921782066c1030cf2000e0668009088e108c16082bf0516000c2d2840b0c72145c31286190d861a4409d86570b62118c04a8ee10d2613d40a08385104e1f9475a85d7107a362c323878080070a2c001864900110a2e0018009027e18c42d2828a8c63000c004844708460b0415f86390d8619c433585550cae19ec1e886308cf7000c15f82c10012108c22386390d8619c433585550cae21ac1d485170d22100440c8ec90cf519c6004844708460afc160840b0c32039409c466b87960afc16080090846111c31c86c3000619ac27a8e1f0ce220d4169818f10320ea41fa886a8ce30afc16080090846111c31c86c309ea387c28b8691000619c2335c0090846111c15f82c10816186409d80951f66145c3488463070a18e436180031b6e19ac70f867b906a19c637088488cd700242118447057e0b0420586190276145c348846300060d0c41a81410fb60a4c7278752828300242118447028113c622d801709e21732248c4b905bd122602084890011000e09f8003070f0a540ac40cd80820334426410387ee0022066c00908460e44081404185820afc0048df300821114211869108c60abc2d380cc808319ac33884390922002421182c1057e0e1c30c8df30d2219ec0a8840102721bcc0728ea300821be233dc49100120fdc33cc1510e1119c6248867102a219ac004844508460b0415f8df30d22118c2d386390d860e1c30c870f080202942fa86571dc21bcc07285551cce1be2338c009088a108c16082bf1be61a4423185a70c721b0c30e86cb0462388471e83751092164c32b466b89220024222842305820afc6f9869108c6187436581510bd208c4710837507fa20f2248c00908460b0415f8df30d22124405387de8923002416082bf1be6194436582a31f62166415a448987fa218a1cdc439026e16da1c3c00908460b0415f85a7088a102a004c0030012))))) (q (q (q (ReplayFast.packedGroup 6 0x5e14b8016804f056c1c04017802e009c04e8143034e108c053868f0d2235a430885ab0272039477488d107323c2c56e825f1525069e4698447084607a4308869108c60adc31281a715c907a62d5813915a6039477441438282027604e8027057e108c05386910c221af47968d7d05362bb204ec02714ae0e44221842308c61a3c6b4809d028222dc0598f0b02860f3452380ff03d22982083c11d0b8d027601383fd14b1009e00b802707220e542118107013a239c45d85a911de069c28d4107804e041c0a08423072209c42d4838d0c2219447a282891ec20b021c6cf2d05830a6c5964107802e009c1c88395084629b428881070ca20ff43088a750276025474f4107804e0e4411d8a4b020e34e453e82a3079e0a6c1c6410784fe0884497402788c205640a08423004e029c34882c1087e0a6c3088f2d0d7a108c0838d7d168910fe21180a70d2e17c434886111e5a1af414d80c51afa3d141108abb053e25c40eb8a388583108c01380a70d2e17c4160829b07fa2a141e78a828583009c14d8423014e1a4434b85f10d7a04540f484fe804f0b0401381410846041c20fc3fd165d041e2228106804f0a6c1608423002e10fc20f82710caa2adc14e823b1d0e194458f8611004e3ba232acd7d0ab2189436186d31d622aa221fc45d0caa3b7c2928d3904fe086421f46558caa2cb40fe8ab68cab15742ac86d315610b06211865514fa11147d784630432088428a868f0d2e27cc49786c70be235bc1604655802e195414d8a7a8cab108c1fe8a750c4a107c5368a4b01320a741368cca8c7308645124625849a3abc774447588b611d230bc4230139005e230801702b117a60588a0a8b5316a432c40178282005c1c8839707fa2c022f0cb83019e30ba00bc29b002d172e08a83e889ff13fc2f040179f02118400b83a30c4a172a00bc11508c217a42e58dd5031602ec05c8417076200ac1f48617002e177a2f4c1150846172c0c5841707d215c400b8f910181005e00b81e90a4a3a2c27985e9070118c60d081f88c4b0454288845d0316179c31280a1029d189676581f88c372b247968a528c2f31ec024865e8bd313a42a145cb88020ff42e545e18476294227fc4ff0b5d172e10c8a1a8b2b085c4a7456f8432288a049c093013e00aa297c2831c9514ae1508f448a370ff4475451787fa283227fc6590aae08ec52644ef9bea297c2ab8a58802f140c2858381002e14bc732449d8a3a13ca049c0930055123629585408573088410b8a14843736c415c821b1a25122615182ad161d12166768b8b05f233da23cc39707220e5457e443f8442247a1b7c36f156d016e08d805a871b3d1453d42c185463d141b78a4a821f046408742bf87fa2b7a15ec339091a12142c542b787220e54569428b87fa2352087c10f005506560108295003105d61538f6c812325cc10e89e4803300840ba829b0bb20064286839f0532065404883090d0e387404a82d30516087c23c899913ba187430882ec851726d446b8ae115d22bd4134cf15079902460108175086a176400c850d0b6e0e7c14d83091c3a013c25c82e50abe02440df85448033008414d8269032a006410f8639139e228c7b689d48033235c57080b315ae26d446b801915e909a6010817505361b64048419582a605d60ba8af100420a6c10f89e482eb05640ca817504d216e4048821f04422754488839108460e347d7868f0a2a1b1c7d88d6f093908ae74f822b0a0a3efc30b4269832a00843458f1f0121065614d802082eb008414d828a82e3108c39980a6801f37ec0074021804205c40ca89e702ea084c51f821d12ea370c3078d690a363ccc2928b3311f2082c7858191157d0656149817082eb055c5a3417180422bcc10c8221147e25d40b886d9169605d40a981911dce23e20bac6d916962afc2ba815311f205ce783823a82e30084579821f13ce086451f822112ea05c45a58175157e3b5413f810503223cd40b9823911f105d60108af302e22d2c1518b47088a087c4f384230582118c34b85f1056a09a414b8a8882e300845798b47043228fc110897503ae2afc2118655047500860ba802102ae024436c819502e20af40a9827f03220afc10f89e91146029415b827113310afe4da8af511ae393c0c6860e857b024436c8153057a087c4f4849d0496228a15ec9b515ea2a6446b8f0f1c9d0656110821d136905c6488821f12a1024615f86ae804305d40ab817500420af411084890db218e42178171111a25dc22c824b046231e4277851512862594219839f0a223b9c1068c91032a02441b54171885e1b6431c843f02e211641258f3518f22acc734861d1ad21af432785ca82e318e432d861d0d121af40b88d7d151512561368e86887f23ec33886511e8e0a5c45f42bd804205d436c8af50912235c75e86bb1afa0a5c52d424b885e116471e4021887e12242178495057a008410c88b10bc217a430e86890d7a092a277c42f0b563a1c30c85950d8a16ba010c021141d12560ba85d508ae122421f8495017a09fc2e680c30bc2147411e84e918a512562448175092a08643128a0104da3a1c3438a28892b175422b8a0f11ae0aac719869915ad12260a98174887f10fc4a88219124510fe1108217141d0af657a8219148105d624a817513ca07c47948a8682eb05d424a82bd02a213fc21f84ef070a) (q (ReplayFast.packedGroup 6 0x18202bc397094e00e2016c019005a0144120855500ad00e64b58dc1122900b62118441010a09ec6f880e3007209042aa802d07da12cc25c8e850a860e1423180f50d2100e62118441007212dc6628e850a860e1423180e10d21045e0a08612820700ec081811705063a2a08bc03b0fce02e405d80ef1f31040e0898279022e1ad47cc80b901dd03d630886bd0b5e120a070c6110d7a038411085ab08ed03867b2821f0b56242a046ced30b1d01e622f8546807700ec14c815101ea17dc13c812b022609740cb808d08c2177c03c8241008e00cc291825480f304ac13c811304ba065c046854f01c2101c2918207009201e401683ed02fd03d601d827901e9015e1fa8236807700ec14c810302a206f409280870106148c02b423787de0fea02bc01908c20e8c2ef858d00ad06f601d828301eb054430981150712148a01dc151020603d40938131025a00ec309405788f212f201dc1410a4602a4230829902a2177c11b805700760e8c2a4403b8a4602a414c81511baa08dc02b80bb00760adc14c815108c2177c0de841e807711842ef83850636107c1f48473007503d60a885f30bfa03d412080470266045430945f385320544309845d022a062c1d48487059d0fee1fd8ea51381040e08181510be638fc2fec6130a4718ac1c6451782a2184a081c1510c26040c291428b843e26fa081c2990516108c0a8810302a2145a081c39102062532291c5f30a463b1c07c8683031e0f2c2098cc5029e049c740452382a2145c20fc4230a46107a2f9c1510be6184c145cec705160e322f9c1510c260a64243845d022a0b3a2e8c69f15b90ade15b83950722162e10f89ca8a471a4434b86110be2370c483823b1209145e10e822107fa26ca20fc463014e107a25ecc9d07b6352a0dec00b037a2e9224cceeb09ba0fa2163c573128d072e24c8701058e072a079c0f30471124e2078c548333148c0cc4445840e3b4473f441f888a25b2167c58b07c90a2e1d48f12802f0a4400b41a7914e37044774017802e0062081c3fd165a040c20f40178926069c00b828b00aa0b3c7c982b70be5005e00b805488ef0ff456a4017802e11da145c5fd002e3e3a0d3c01900aa08641458055053212f421184370752069c28b85d108022b1a2e8c647058a187228bc401159d12f63528476851717f400c84bd0532236414586250802233a25ec0171f11015602a865300aa17421c4c0f5026501562b085fd0a2e185c3308447084216b432d805507ee10040108983034e2614140c39507110156330865b088e16b41fb8021075203e41408dbf1d4a0e142aa8e810796063c25e8055198a1a4c171465b8cb60ff44c4465b87fa196a330c66107fa22bc75281b3080215544568e51115519862b088948c2f17f46de45178a2e0a541fb86a50abd145e2fe86610a2e185c50945178c260b3c28b842307fa0b3c7e88a2e8cc322d41fb83fd11620b3c45745fd8bfa124c0a886610ac22602330cdc11415196e6e08a2e83cb07840f28f7c8bfb054424985fd0c270fdc00c45fd82a2045400b85c708ef0ff434c42778bea387c04a869a81e7052c0794265873a073208ecf030cb611dc2c2811d04ca09dc2fe44938432124c30986538ac225fa309c219092617466e089f289270a6410c84930ac30fdc35244938abe087c4c3849307fa1a444c486110d7a16ac32989850aaa394420089828abf263c6e08a348a83010c6f843c78bbe344216cc437078d05960b28def02ff12cc2a0404b82fe012c2a0428d89ea0a320f7c3691b6e0b640f7421b84360c1c18983151721141e5ce83011729136602982e2842b04b46f6821488732a04687439b887216dc2a285610abe06fa15dc0f116ed059e2e8816716be02b426c839a83db18f40f6828e826f17440b382bb026d0586138816082c71984188413782ce17441cd81370a0e058c0d542ed85da156c30940ef81de03d4015410184da04020b1c23d1bb9058613a893480b305840b180588917156424543a7874e31fc2524481874e120236bce2d1d511b5621883c88da70e0c00c46c98a2a173235fc3a118a115267cd83c10a911ade262861c8d673d6c7a3456388da33e20b9c57502e509161f283e9075e378412244998e021262290c55904e217aa1e7c0ff0c510aee23d85210ac5040e15183cf0206194436386bd05763ec2357c29d05422322020cd7d0d7635a402041998332083a2b2c45b0ced080e0ad8f3e83ff175c6e8417b8a1605ea0bec1ff0406080461240fb8aca03ec0be41ff99b607fc6234101854e04021dec5a507790276150809c8d4b005c0ca469f9c0e26ea34cc21313650cde19b84f28d27021c2fc468b80920b9a116c22d077629322c5c58b07d11a26274812e8cf73d5c06c80d116e519e62ad88f4816b02d4445467187521e32335c4ab1e61197e26a83e88cb7116c76f465588fe36221cbc391072e25622c5c3af0b15024e09280928bd301b435445a98c5a2ca2221c3af0885146e1c8839514d9005e14980168a270fb41f444ff881e10341f240938256355c04944438afe154a1dbc443076e0ee40958c728887347c09583bb18dd10fe0248d86871b117408a814e859f10e428942c1858217a446942c1816602d445442bf88b6362a0f4c40f1ca5069e07c8ee882b71354195414387020b3a013c5c5004d0276151829d1199) (ReplayFast.packedGroup 6 0x69c00f81f1000205642fb848b843209c400b401f803e07c4148401f803e069e0f886de803f007c2fb8158803f07c421381a70ac2111414d841d003e17821efc42f09150d9e20f836707bd13f6323851a863f0c7c02482e482c30c3427e8d8d0805000600081608123000404843dd80020f722bcc0010af1096600082588dcb000454046e380022b0a370c0011e811b7e0008f588d0b000434246dd8002366236dc0010ec11a96000898c8d3f0004459469b8002290a34cc0010f091a5e0008b248d23000458e44038002100a347c00114051a0e0008a4e8cf30004557467380022a8a337c001153519860008ac08cb70004479465980022ae2329c00115d518d60008a368c4b00045a0461780022d0a309c00115e1181e0008b468bfb000447045f38002232a2f8c001118117860008af68b5f000456c459d80022b322c2c001133515a60008a728ac3000452e455f80022a322a7c001151d152600089a88a5300044f545238002229228dc00113ad145e00089b68a1700044ef450980021cd2263c001126912f60008924896f000448944a78002223a247c001128912260008952890700044bc4479800225ea23bc00112dd11ce000895c88c7000459b446180022caa223c001156911160008ae288830004515443b800228f221cc0011465109e0008a108847000453c4421800223f220fc001162510760008af8880f000447f440180022c9a1fec00116990fee0008a4487ef00044f643f580022c521f7c00116050fae0008afe87bf000453343cf8002287a1d6c001138905161578453000e1b2c30e8e3d028a15c41e741c1838206dc65443ab99be331c0d48d04874f142c7b543998036388a1cbc5d51ba10e562c08528872306fc1064389812e38521b7c3d900310d9e000855d16110cd63278e0a8137026c46c431b863622f42ab88c28637156433c42d985b2343468285991aa10b662aa85931a1a167c68342b7856e000473e42c3800215ac21c40cd8002087c4cd89a9019a27b215dc0011c8d0ade0008e8e854b2e1c06c8cfe852300040b08a5d04e6254a141c0011d110a062f080d101b22d8a13bc001159a09c4533426584ca25c42ac893084cb155c2ad893684c70004738425589e604ba04dc8d111a6026c44c40f5816603d2126c427074d08de0598efa846b3bc42d742118002086452e41f1800207c2102c26b040907ce10989ae837b000477b41a780023a4a0cbc001167105fe110895e82e3086446c4149898e0faa000c5610001002605c810b037608e40508008827302644d7411d9e163b3454f41139896306c1ef8c3e82070fcc51340fb89ce0e7474e40f789d610ea078c5730aee2a7a06ec489142a0a9454f40a784be2b2a02bc451058501562228d4280730a84089401780aa27da000c039002e108c000810301b9000601c814900ae108c00089d1132a1964361866f014e272a06ec171113d015e0a483f7004203dc200842300ae00e400080dd04be03c4312824d1dd226744ec89ab0aaa03940cb40f1937e123c4d040dd81ee0524200842300ae00e407882d3088e108c06e8463014e0e140e689d881bb10dc34786911ad2184435e817f01b903de0a4840100ae005c01c88a704ca226a078c9bf0732272206ec9d9079a27ba020c635008100e60a48039084603dc22380011b82370c6df851b072a18640f98b1e807303dc211800100ae047407d8295045614240d380e50272183c3638d6901e20e740e683f700420ea41268def1cf2037422d8dc106ce2cec2af821d06de3cd401c41a79cce3b241d58568832f09ac11182351e1505fe13b82c4823b000408e8dc11b861864362814902fe35f4532417f9b822c1208ec0f7088e19ca08bcfa7001503de07b8423023a045c32c411d8292005c0d340f7802e03da02bc11d07fa052402b89e10002265c2ce89d282930a5407d411d87fa03ec00082951b822cb47948a74822f1b0c2f78dc280e701cc0164113855e0aac50a410d821a0aea081c447050103ee00b8dbc81ef000444b8dc1117503d6111826b029103ce6b486c70c0e3c5a063c571030e031a077ce851b41038e21b83c907960eb416d814e81c3048407b80f1029d037621b8419066a0b6200bc151022e005a046cc9b07b234c200bc3fd01ea005c1fe808d04322622046cdc1042228ba00bc3fd002e02340a889b2811b0ff400b815101dd005e1fe808d0002145c08a8423043e265c4e980a70d2e17c40628221134a243c2c28016811b0ff40a8808d01c2037407940e181c22bba046c0e3022a05441fe808d01e6108c000821f132e274c1c880a71f221a5c2b882210be2243c06280171349038e07183fd01eb0544079c9b301df370456f40e38562184a06ec21f131203744e940e193c6084451d408d93c63704597401784fe098a000c22700020fdc00b4057884210744f0400185220002023c4a5136500ee110821f121900ce04c8097113900b671b84d70655000623081590076040c0a884611d863c7c01d81030002047429180831d15000601d81031cda02e40778079005a3b3c041800104720ecc046402d8076040c73680b901de01e4098802d1cee00cc120854f011900b60a88019088200ec0818e6d017203bc23080790262044c12e857d0b06081c0168ec701e609ec02380fb047a13b428084230746150c27a805708f2))) (q (ReplayFast.packedGroup 6 0xbb46a985971ab90bb62cd85931aa90b8e4d689930f56270a15ac297135906460c88231055b183c2d5423188a60abc6b486c71e2e16fc7bb80ff0ae218a400c419183220eb42bc82930b3a14ac10c864f1d7a0f3a0c8c2ad0d96187411884531d520f3c63c85a303fe064410e847284630ab430e8f1701fe1b2c22982af1eee16fc11885710aea145431481ff1d52287410e8d6f12b50ab63088e0683bf0f341f741779ad20fac0bb815311b905de7668afc82030fd40a98b11055a2b444728177020207fa0bbc2ad15a223941508b110442258410c8a2302ee38b415a4177855a2b4458888e50442258413f82e304e229ac0c884cb052e38ec0bb80ab1392049472781df0c662c5a171cad10542086451182b51ad20cd215acf391cb10ab60ab83f4851f103c7e3402588aa0092135c099012e2732128c0970d4d08d61f88460840b0a8410242238432285a102cf6d0432286202bc33100ad07fe0ff8a9102ae19ca0ffc223118e08140ff8aa68447054c33942058ce6086436c89fa83ff2a841518e690c3a35a4327821f13420a6c5528e0b0c3e0a5c524415585c6055417041fd99ee33b41798d028283051c21382710ab20504352842f1afa17ac36086c3051218fc2f78233027616ac0b480951db611020a3c1470d1e0a4c3528439085e054434f8ed71b71051e0a3855903fe10ec14986a5012e0fcc2d9863509ea13ec220822b07f20f3a0a3c1470d3e0fec34c8040828f054421382ad0a4105060f88f29002d039e073814102a207c4341866f0dc2148400f414183e20504000801f028e15642a7856106ee108a0a3c141003e16b42ef81f10002039c0a3820503fa006421786b1046a10720fec45d022a07f2102c5ad03e20f7430b836d080a1ac20fece170752195410a8def1a1d051e2d6841b0d6218c20a0c15101cf07c407385f1080e17cc00f8d7d0d7615d4154826b04461b1c32082050b7a09446ac869e81cf07c437180e70d06111c0a08e6881cf039c5be81f10a9e1b8c2e481470283187435e8d7d003d039e00f80b303e2039c05986bb0d8e31e40cb40e79afa108a020c3df008103162ec8796803f031400f80cd852a0a6c15b401f818a039c0fe81f1052a0a3c78f829b0692000406681bd0282141c37082b50ca21844718801f0cb1033614a828f1e3e0a6c1a4821f052a0a3c78f829b019a061c1a480010cde111420e85610446113c04b82a90b7e0bb436786530bda082410580c7028202bc28a86d30b39033600080cd0cde111420e85610446113c154869c86fb15c42e581bc8693000428b85490a360ddc1fb428f85360a5414141fd870e0312073c0c501ce0e1a0f6c52304261a7a0b3c16704261524135858482cf1a3c135801681cf03140a880e70cde16bc2228649013216ac30786150d8e19b41a484f502ce130420e40e78002039c37081ed1d0e1a441bb840083db1b84743867881cf3c7c14d8282818b039c06281f10abd03162f0866103da031421040c7873a021c79e4079818e01e2062c5e104460a7400082190d360314231864f041619040c382510ae215d403c83fc83db198412986b30c0e0ff422d82190d36151c063c525018e082a073c66102a21084153837d03e2157c0fe822304d6094c312860707520dfc14982bf0a520ff42bb857508a6039c36586430b85039e0f8855f0c2218f414781ed0b56338c07280e70d2d0dfe34d8293042614a21bec66102a2108415386130aea114c2df86d10c460df42da869a86fb07c4322855e85b7158410f8584837719bc10f8548821b05440f88475004202ec05c80790b8a160c2be837f091615841be810d037615640c082391d4a0b6c28b80a101dd0dfe03c85c503e211d4010837f03ae0884263437f8a4a02e40eb820b04ae1574217864d04420fe407284771f3211cc086827a86fb11142d7838b066211242f0842f0b4a35f435d8d970c760f4c1be8d2506fd19260f885068c6f0cc41c583468c63178430b843708fe16ba30bc1f1091511fe0f885ab1e5e1582055c47f0155184e2ee85d707f917162f0800108c608846b7848288c7145429283fd0c92118a1afc3c11f4900c6018835e8273025c09c40318062014c6b6458989ca1a2217ccce719de0be45c142ad8b12109c156841c8b130a8c14f83fa8423084400b45778b4e16941fe416187720582283c5610cde07f432943678bbe1b945d583668a03177c161448b8ac2194c2ae85e088d7012471344198c6e0b84024813287070e0c673831319d10e0e186830719f10d062d58678858f0b1c18a831305f62e5a163c50706320c0c69542bd85fe3aaa148c58919e909de66a81ad0755097e2bb82c6847b33ac67d834117c907265738b4f15c104de1f082bd083103ee7cd8630815b063c0d0401f8aea185a000c1f1003e069c056800103ae122a056c01f034e07c40ac829104be184c1f986530dd615f42c180ad0b8a03ec33a81370a3a18442f0846b0b56393c2fa85af0a2e02540c08f6a815b069c00f86eb03e215840ac8291015a1a142ac86571d4a1b0c28b85ef0b5617d42d780950a020e9c11e40fb803e069c0f881590d9a097c30986e9015e14542e2851d088a11ac1c181c904ee03ec2d746eb834e05641338e4c8dd3069c00f81f10dd2097c00c46e988921112373cf290a2d097e2b0825f1ba2194c2ae8684803f) (q (ReplayFast.packedGroup 6 0x1c056839d02fd02b622e8043024a053c1d8818a80ab00a4003839d0d2500a60a98029015a007c2d6805508be3ccc2a381f1050e02ec1ca857b022a062c0c086a9081e105c1d885270ad6159c11c858905ba05e425f40bb80aa117c0148f3303e20a1c2a38ebf003e16b40108e771e0237bc05d853f0b12154409a8437021504d610a810b8dca08d41c78f68817704c40ef81cb06960d5c717856680ab015400f85ad05e205442ef81f106fa02ec69e8303175902ee2c68655022a37bc2e3836680ab04c4014c02902a605440d340298052015405680bb05e2053409a8089070602ec05c802b030a081c2a1810b194106160f0810b034104d602480430269053601480ad01760bc40c28ead197e010c0a64185805202fc0a9801f0b5a02b405c80bb05e2020c274802b02160b940a68541052e0a4c10585250a01053602a83690a7207f209ac32701ae2f8c17e8bde8053054c056814d00aa0bc40c78029095e04d475f85471cf614e427685270b12154428c816396a603640698be0826b015409a858d037a340406c8b88826b02b402a814d031e0bc4014814b026a135c16740a18a2207e40508d57005504d6257813509ca0b3a09ac69509d901560c281350a7a14fc29b839f003e02b40a681f103263ccc29381630a8e082c02a84dd062216441a583570acd058e15b816303cd064e2d68fb8830b04d41cf801f0b5a3ee41cf82f1015a02ec095814d029604d429e853f0a6e3ccc2a38527044607fc0f882f1025605340a5818501060ada0c2c0bb029e02241d985e71cee163c0c2819284470d740218e23069e053c72085671aae39da0ffc20b00a207e209ac39f003e16b475f81ff026a11740f882c3044604ac6d9834d069603ba111c34f02a236cc0cb41ff9716034c5f3835b0909029e2d6801e805300a415e80a719dd077e09882c6815b054c0564197837a0f1a056cdd502a20064178801f034e065c22f8ebf0a4a1ad42a38ec3041e04840938e770502137412d83910a7e36942a88311015a079a0cbc5ad037a16342ef8d3d03e20ba40cb844708460aa46c14191897607e20c7c2f906162dfc17f8ce482ff0cac1638006826b06f46884101847a2f7419f8be081f3072c00340c18596001a053c31705fe33c2052c437085e184435e82c50276387c20b828c800f03040528101159604d456780f915a22b1c00381ff014e2b242ae85cf14a5029e05280c1158e001c0ff80f915a2040405340078182029409a8acf0b3a054c4678f0b0c3a1af400384a51591001e06080a502022b2c09a8acf000e1672080c0c1014a167407c8ad108ae17543648101018202942d5860f1b2e03e4568859d0db22b1c73a8a06820302940608101158904d605280c10b3a03e456885d3026a115c37a85e3053600bc2e64135814a0304080c59d01f21a1c56840f9814a03040808a5303be15542ce817f05322b3c09a8ac7050a38cc20980f9031d04d606080a50b3a11b405280c10202294c14c8acf026a0a145634135814a03042ce817f0202294c14c8acf026a02542fa860f0462094209ac0a50182040452981df0aaa05fc09a859d08620dac07c8fb2826b0304052810114a60a6456784f51c3600dc4d685111589040611180c1014a2b1c06080a505622b3c0ef855502fe233c0c88ac5053626b404b859d02021874308813501ca063c2098602856315640ef4285889e10bc0ef8555014a03042ce817f0862169c56285e30b560cc430a8619081619b41d28cbb0c6d077e11180a50182077c567859d0bb20294060817f03be2b3c4678191158a0abc2ce829b135a2b1c04b81010c3a188c30886d1026a03941428b4f15950a2e1cf850d07350a1622a83a9045e391433841df8182029432b86bb1ad2088c0ef417f818202942ce817f04a3054c4674223814a03040a9859c840b1154301417f8182029409f817f0c3a077e0808ac682ff03040528ac9085218446dc82b50c3505de288839f1c3903060ab80c1012e05dc30e86110bea0a5420f417782ae05dc23981510bfa05fc1fa83ef1e16191c0ff81d7079d05fe0ab815103be17f20bbc157043a0302025c04b179d040605283cd119d030614983ac814b0294060868705e5030606082230182081410c80c105e6054c45540a5818202942b740c1843e029417980c10db22722060c2f30db20cd405288e5052e0a6c052810105e62c5c06080070c3a3b3458340a5814a05dc0bf862d01660a2a0bfc33502ee0942052c3350ae202940bb82a305e610bc10f89bf113602cc1e68f6d0cba18744de85150c221af4219839f0276387c32b809509ea1554110836b0926154c2a1890906661622052c0a502ee087c4e34177814a05fc0bb829714d105fe0bf81ff085e0a8c17982b104da0db42f583051d060ddc225855501ca00646b68b0082ff0a5c0bf8177044224b20bfc29702ee0bcc10c89f102a63cd445c4177854614840528177066a238a0bbc0a50432288435981ff1e6a05fa052c29b066a05dc0528251843e226a052c1730432087c0ff8983014a0884484417785360b8c19a82a304a205dc1a48a6482ef0a8c1388f47050a05dc327434991723db453142e385e60a6c14c839f018a0ac410f82e2866b054c179c21f075a0bcc14d841e85e716b4179829d05460a7c15081ff07ea0f3c2fe810d0d990bce290857885db) (ReplayFast.packedGroup 6 0x7f461f40b981722da40f08b66817302e45b281cb16cd02e63048b6b03ce2d9a048cbb504622eea03ec1e704622fa202ecbeb04622ffa025c157002d007e6b6811f0da9005e02e804b01220384096805d0096005c05c801f012200040f885ad052604ac09080e7057e01f43f380c71cee3dec07b40b981ce175c76040178096007c04880e500ba0a4c0f885ad002e059c10985850a921564792404b8172084c02e81f100020a5414981070096035407180eb1e6a3ca42a740eb8172084c02e81f1052a005a06ac1d7002d012e05c8213020e087402e81f1052a09f404884bd0a12131c241804108f21594090804a817301740f88001052a024407282930a4614a42c28d710c1e35a427e86a5017212dc28d8e690ab209cc1448bca81730a4c79a81d707ed024602e829301de07c408380b9003e16b400b80d501d60874263848f04a602442b2864508f103ae00f85ad0526042a06ac05d03e203bc05c801f0b5a005c08382930216017405c80d501c3175c07340d580ba07c407780b9003e16b400b81a5020e000404b8e4f0c1e35a407385650cee149403e8021082610340b28e5501aa0f2407580e0817303bc08381f100ba0a4c14a8017021a3cd40eb80b907fa3a941fb410d80ba07c40778295002e041c149810b043a131c7948482821707c436d85850a5201041fb85650bae19dc292807d0042104c206816507e60f24285410783e2017414980010a4617c414a8f29084103be02e8293000207ec0f6821309fa1874109805d052607c42c286bd052a35f429440eb87e611dc09e8e6104a61962071c5290426087434d829508420ff479a8482818f0a4c063802103e2000407185850a460f7c129855907ee15242eb851b04c2042c05980eb0d4a030c7538b6706ca1872075c1d70a4a12dc0b2807b1731038e14980c7004207c40008213002e012c727860f0c3235a43628d7d01a9038601081f101ce15642eb807d0a4a111c648816502162fea06ac5f11caa1a0a025c21d0526031c01081f1000238ec25384c707be156404b84790b66175c03e852503ea32440b2804a818f00840f880010abe14a4210825304260874330869b1c76120a05cc54f0ab20ff203cc00100f102867bd84a280f3030c33d4027804e01e405080b90ab6253a05cc29b043e00a448780eb122d0286495821f0536240a03cc0270442087403c855b0536264203cc21d04420a6c4d9405d8002056202ac0a91ea500a636c8900804f099411084ee80130a1410c8221124100060a9800902a207c414182110002050414d869a800300240a8826305060864000801907e6194c14d85e108fe16bc06381fe800307c4000802701ce09fc014829b0bc100a62d681070a01009e013827f1a71009e08a81f10b8e141a00bc0e3002d00260a981f102a203bc2fb801f001206ec16d86e7053a1482004c1510bee007c073845f1d7e151c004847f0dba00a402a83a7004d00260f88151003e039c3f38ba90b5a000403c868301aa10bc3588e8700ba155437282c509ea002203cc1f102a2007c07387e70172052c5d4845f0002156403c82d70bd635f407082890d821b0c31f85ef04660d040b480a1005103be0a882b7021a0aec07782dd091103be0a882b7021a039c110829b03e215842e286171afa156423f86c31d3616bc2f780e50a2217d404a80ef03f10aee15d841c821b0a6c3f3810d1d150b760f884c70b720a8c07385210536171216bc6830aba1962077cd8501dd0b364a08221152d0b2e22a85e8858f0a3c21e42c58cf207c414e85210ad10a462b683d905210b0e1d080c4857b24741c5891e827b04f415e88d4827b196c10f8219114222bc09e86d911ed0af60ab865a827b0a6c47a8297117a0a8c29040ed88560cc41de80ed0c320b2409e80e519450ad604c88d0856301240aa42a9881e10f2152cb3b0db228d214fc09901660e2c06d8e570bfd0a3614681e10396347a146cd17031634ba031c43100c50a162ca8a0c84a30bc4270424f85e2100a11cc2f1049d08d617882ee800f0c3c0034231861a001a03dc07b000d088e1c9800684370e3c003421587fe001a105c2cd000d081e18a800683ff0fe400341fd8606001a0f3c301000d078617d800683bf0bdc00341cb85ea001a0dec319000d06e61898006823b0f3408e41a784da0dda07dc42501f5037650280dc832f12bc18f4193885e0b120c7c4af09b1062e1838006816b06e42db404f800e1094027835b05ca12bc16340b1816202d444140b1816202cc48f418581a22d720c0c21f1f5505e60a7890b043e252a0a7c21d044226ba0a6c3a90c95051e10d832d000d04d61a18eb882170ba400340e3828e1a6a06ac29d053e1a0c0868016819b155c2ac8a84815b14cc0bf40a78a7238ca014c15103e200a4003839d00aa029c22f85471cee000400f85ad004237bc05680cd08be0004761814b0256038c3728cf307b23232066c01f0b5a0e7419282d30dca0a92056c1310bf20a1a053c01f0b5a163405385df037a30446a580d502622eb202ac153015a054402a83610a2200a4003839d064a04c42a08ec5014d02b602a835506c600a4003845d0176138c05640bb9ee20602053c0a70215015602a80bb02a605440f886df019a0a1c7458196821700040cb40bb8052001c1ce80bb05ae07a40c540bb83160ec41c640ad8052)))) (q (q (ReplayFast.packedGroup 6 0x7c1d0801d002e000400f801b026200d448080b1053600b422b85d509be315c1f68c52805b00d400f801b120200040588f8b003a15c406e858d005a01cc03a807a806b01b400f402d810a0204049401d805a007400080710063376c018402d803e005c1d0801d024a006a00ec0170002007c1d0801d018602c400d8131186a138c27383e90032044c148804d006a00b41bd82210085013600b80011f161a1c04e804d00eb18b415c401d802e007c1d0801d00db006c04084da803b005c00f83a10062000404786a11ef6376c00e80a300d6024414b80751c25010e00c809d003e005c1d0803100021a84054806d1896307400d829b00860f640988c2c813b097c11080f081230a5c143407585a60c92026c0d1009900d60688385000200d403a80310046024400482cd027a1f9c153807315be0e2c56a40918256304c1dc83bb185610fc61940758002006c3508162806b005c00080d11f0600b41108217006a010c36c826f13f100d61108385003e0a6c4808179015200d2021c26f153e2a4c54e86b71c4100b600080171f0600b4021404d809a24ec5be8956809b087c138826d016e0a5c4824043800201ec1598072805b1b6403d82190579006e00f801b02fe138c00b800101a202440168281024e01d45ca83d90162006436c8455059d00b62cf8599174219ec5d185d51e7d006e00d809116d602742d082808037010c0488001002e013400f84e3002e0244251802d003601d204ec17f008602442518001002e007c09384e300ea006c026c09d0cf617542998b6d041e080448c8927123605cc7c5404381720a040bf8091024e01d4096801f002e128c271801b094201345b78593008619ea00dc19d1c6e2d9c7df801b07b20a6c08380208173005c00f8091094606bc0e38b6116d6067426b8e37005a2d9c00d8075020e0dba04ecb6101a22dea03ac18516e900b609280750059024600b80770946027424f804b019e036406380cf0002024204ec09d00ee128c06780d9018e10cc2ee846701720004048832506a605fc19282d50a66138c1078cb7005a159c03a8e79019502e61b080b8813b01dc33d409180ee03647c5867b00ee17540488c430b36165c6248203189502460ce8533184a05f40d8891916fa249a021c01708ce15540258b7116b60eec2ea80430b1a35b400440438db209142c640318002005c025801f0062024434383090086220404e894d12aa241c746811c813b087c4828173122d024610e82210062000400b804b003e1a1c0218881136226ec4cf810b0239010e28881911bed00c600080170096007c1d080431f1602441108217141200c450540918162030c03d8219057a073c48e40438002005c36c80430442027403988871116069c4494073844201cc4b1893d034e259a039c22101323db449f805f12d9010e00b800100961b64036804300f501b644088c511a6234446d829b013223642fa8d0b0c1d010e00b804b003e1b641d0803515ba2a4c6fe8ad2806b087436c809900622a5457389b105362b9478785f480630264059838b053e01dc0d88bb900e62f5a00fc01f01a200c401a80bf026200046bf812501dd007e0188035017e04c400f8043002e012c0008091000235fc092812b0002034c27684ad095612c433583cb076e0da408b888100da243a069c4d309aa083c1f480b10197044c00c4091809232fc0e98ead033202c407b40358062007c021804b002e0004251803501222e540e58b8f095e13b426a8ba307ae006422a85fb1ef63e8a048c0d303fa2fd201ac0d901ae07845aa4031803e05fc00f8043000200c46bf80ea806303440658bf503ce2ffa00fc0310002005c0258043003e024429f803501ab2e4c0e58b9a8123007c04880d3000e06f45f64091803e11b401dcba704622e4a01ac0d3000e07f45f44031800235fc09880170096010c00f839f0062220408f806d1dd602fc26e838908da01f46848599181100c600b839f000235fc098804b0086007c01885310a7600ec106819b016200d408a8090807714ec6bf805103ee02c40734031800235fc0fc8051041202c407381f9052e04a200fc01f1afe052a00fc39f003e00a401d401f82820e7c0fc80fb096a0764298853b0d56140c00980111ef60ce423283bf0062007c00c820d016203545ae83d916cd052e1ac8d7b00de047c0fc8141873e183208fc9011102083c1cf806d071200ba08ac07b0432026448e410d873e005a085c6230da2130203dc94d00f6222201dc88100da042c10f809d00763db4485410b929a01ee49d8175129501b6110821d029e01ec14f89b08087000403686a100da00047bd8042817314e40a34043802e0e7c00b806d1be2010c0bf80b90a2205dc2a284af05a102e60368001008605fc06185331921010e0218eac80db005c0258001017204c40218089003601b41cf80f701620384083c6d908aa091471940f781d601b403780ef183630fc0e583d918760064165819681df078410d8c19184630b40d78247127d03ae0758c4303c23102075c1b903ce30fa073c0e7187208c462040e78396079c61e40e3974e079c5cd40b98172034406780170096000405880e3003606641cf817f172a072c71a8b8e81c7136c05840e183fe0062058c0b104420b0205cc0b901b2031c070800703fa30e2070c60901ab07f40de8c40818f) (q (ReplayFast.packedGroup 6 0x5fa085ce7301420b9a036c13102fe04c406585390a5a035c067835f00d9042632f832a81470a5c0544017802e0784051401799ce072c677400d801a005a028c051002d010e0218016811b023400b4047808e005a040c081002d041e161801681db03b400b4101887a005a031c063002d03fe651801681f30a9400b40a7814e005a07bcfc9002d03c636a801681df089400b40eb851e005a073c155002d03160628016804b009400b40e38ac6005a06ec6bf002d036e26f801681b31a1c00b40d7845e005a06ac111002d034e37a801681a335b400b40cf9c66005a066cde5002d032e22a8016818f10c400b40c38baa005a05fc457002d02f62378016817311b400b40b788d2005a05ac433002d02be10a8ad48147062c6724007802e11b4003409d8a2a02bc1ba820f192a096c698400d886a0032049c13d1ec617d2028c3b10879010e08d83e90a6614e4013811b0cbe139c2bf809d025d00ee27385390a660cdc2b3402f812607041d54027802e00bc2368026805f00bc05b8016805f374401784430236005c0a984550086014409583e90ae2161c719803a80d734ec0f38d52807701dc158803b00a634ec0e58d2880a70c6c029824b0199014e0298a7b0ab62cb2029c0b3053e16a2021c11b008601ac03a846b1f45010e08d827f00d60fa403a84af18b900ee0d58cae800f00ec0de80071a45009e08d802700630b1c00b4027804e046c1f4803102fe14e42998587005e110c1d486a9081a10541e283c900a612bc0c7812f008607bc19b80a2804f046c018817f0a7214cc0178443004e162400b809d887a105c279402782360fa4018817f0b0e00bc27684af051a009c0ab85db03e21b92013c017004e0a5c0144089840e07840c58b8c80bb176400b4031823600bc22181310062020c03f80171f9210f41d8802b00ba34fc0dc81e1031600cc03ec59f1a6901762998539066e1622019ccf1032e3392018c0170262046c0178fc900a2055c12e806f011211ac013828c805f046c00b84550d5200bc00b85d9005e005c236845502a6046c2b5848704f2173c019843d07d20a5c20b83af1b2a048c1f6803108fa07a4054809d1afe03ac10a813d04d602cc03e805d17da2cb424d8b18813b38ec6f540338ad609e4017801708da046c09986b90a26051a017c01702361154354802f023600cc13c827f03a2372470283e90a1e03e2019c02f023604cc35c80f9006614ec163403388aa12b41f483e50afe0fb420780b4805f115408d82a908de0fa47e4857f006600bc1da853b016900be22a8e330066046c09883e90b0e15fc7e48455055211bc0a98dd108320a640d5829b03a202a42468e3b1afe00bc05c40338236115409883e5082e0fa42c3857f1f92055c154846f1ba236541f680310ad611f4259839f052e123471d809c805f00cc0178c52813b02a404e80b9071209d409c40b980fa302a028c27902560904028816c816f115408d86a881630104349408d892610f2023c04d02a600ca017c0a9008e02cc046802f009a012c04b80b11362276c0148daf00be268a058c04d0096025c2168047008204ec3078d690052087c1078daf15ce2a540ea8f171caa03fc00c808308aa1aa456f82e1018201f45f640978b162b4a046c099012e272a026c04d00af1b6400b404d8082012c070804b027e005c1cf8041070a0e5c026805714160b045698099085a16ac30786151ad218043368ea901b61024003834680af0a8431c8219092a27fa026c017072e0e7c0268ecd1ad2193c02b8219047627f202bc109009b005c1cb804b073e0134058804b002e0e7c02b8adb0536023202bc01708ae17541c286c900ad013600b839700960e7c217804d016328240ba89f8809b02cc2288017072e012c09f80c308ae0e7c2ea82ab0c8e01347b6861d135e184409d8095017a17342c0857b0a6a14740978c53074e05ec143409d9a1233b40ef8cf6812709dc659408d830207ca040c433099901ee6738007170501d606a81fd000e3462039c073171e07f46894073800e072c5ca4071847a04d4080406d80da34841038b9280db062c0038ba480d705fc23680e303fa2e6c0de8d36809b1b5c6dc404780820e8a021c1c304a901061d08016806b033c0688ba280630efc7cb402980020adc0148881003e00b401a8031137626c41e6861d0d7a05140234031856e00b400f8001110200a40184035805a007c0008881056e00a401a8031843a255c1578e4f0062183a01ac02d003e000444082b7005226ec020803502f20e7c4d883cd014a187201ac2af006901060008881056e00b400f80291376006411f89b2806b3db44d840319ad239a44a6402d803e087c15b80290442245c00088810542006c125842f0ae2116438c8041169e240c02d8018803f000444082b70052007c10f82210542245c48a890d01663db477d8179040a006200fc01f0002220415b8029120200c410e894f12ae255415785d9005a2532018c01f0002220415b8029120226ec4dc89b3055e17644d8802d9eda0a2c0bc401f8002220415b8029003e08744dd89b913620f3430e86111e5a0a644c8401f8002220415b8029120e255c134894c803b02341ed83d71929006e000801b0186005c36c802d0036007400b801f0b1a115401a8001006100d62c6806b00e2056c167402d802e0e8400f401b802e) (ReplayFast.packedGroup 6 0x1ab40ae803d001d00ee092800502020ebc07b813100763d9c2cd8cf2807704940018005005e0c74018801700a209ec0118101082e103c1f480f7026204ac1e884c300761264121803f087e166c67f8c8d18d606240338c20807f067c26e80cb05aa159c28f83368077130c18e83d11906318466880670312166c3328cd51bf610fc04686ad0676023c12182591bd20dc2017c023000a049400180f7032e04c40138499199e079c6694023824a001407b81970262008c01f802f03c2079c0718d08805f00fc01184d100d2057c0928003000a03dc0cb805107d204c409583d1063a09ec11a80170cc61994340824f005e0114645402f87a2134403482350cce1a8c18e8187032e166c01d843f0d160de4017849704a100ee034833b05aa0204047803b1a7e30c41b98258808b022c0cb8c6901be0eec2f28d05007a10fc0468047196100fe01184d100d2049400283d1009a08d433484cf0b3e168402280f7032e0fa401f8c9e809b008c0028125000603dc0cb8049026204ac00083d1004e079c75681a10c5e09040268c5b1902327c11481a91fa501361208187048e01340d4802f045a317a026c2470492221c49f80b3182d008e0028125000603dc0cb8049026204ac00083d1004601340138ead034218bc120805300aa31c465c8d35035205ba02ac247036e152c443893f01663052029cc59192e31f464c81b71fa901360118005024a000c07b819700a204ac18e827b002e01342d08c96809b022c18e815f01ee065c1e88065048e168463880df0d5a182c2cf85e51a6a00f421f808d1972011e04f8cc48047049400283e901ee012416481310256319464380330046166c679803f897200ee0838d94804706843178cad19e606b40b7401581be383411a40058006049409583d1002a02140118323017200ec023804d0772058401f824f0cfe364c3028239092e12a40028c971972014c0e24005807e0ee4127867f1b2608e4254849708e219f46eb860502c208d40028067036a3204029c227030501362d08c76808f005401183230172348c2d0803b802a008c19180b9026204ac1e88d0918da05846764023824a014400a827b0202105c20783e901961354190803b0179005609280030002012c0658027002a008c06783990202103c06583e9004602f426a82cf09da0134335888080470fa426a80cb00a9005600a80b9004606e40484023814e07840c58d14802b02bc0e582311a6d000e0018087004e020c09280cb01b20434036801505ca11ec1674015802e000c09280cb03d20f92005c13d016629d2001c0030172021c013807f01060494065800b09d2139429d853500a20b3c01583370285002e0058003016e02e409580870106039c05d8027024a04c400a829b0152008c023829b01960fa41678f3b09ba07942db40158256021c04180e70176002c2b58003017204c4000807705b215c4035831b009a014a005c003017204ac043808301ce02ec0928131001601c414c801500f633b42d08d2280f702e403d83450146008a057cd1903ce348a03dcd4f0462349a038c00b000602e4098853b052e02a404c802397ce1684605400b8106000c05c812b010e009c09281310002012c07380bb0532002c00ac1db0a260902005c299015e08543578aab164209b42f5859b1a11000e09580870106039c05d80270262000402580030046005403d80af042a2aac136800b19cd005605d80af0d5e031400a40238256021c04180e70176000c013800100960314057818b03721abc0118015842a0052011c0bb00f60a5c0548bed042a09aa00acb210a4229ba005c23119f1000e043833b0192020c0d28017044603340ed81dd00160574068820b00e207ac0fc8e25002a3d2401180a30c4e022c07e829b018230bc633812500063222060c59f0ad60a32038c087002e0694041833b0192088c06681db03ba034406080270152045c03889a5009609b44d940d18676339c068809917d5034668e800b03ea057400a8f490046028c0458c3b01fa31bc01e816b024a189c0018c92819b021c19d80c904460244043833b0192088c053cd1b039634aa048c1e70462344a03dc0cb019a034403d847b0ece049c02a803080f7005c065807b018602f4075841107c612741c0407b818a0344066862b00da032c06a80d709aa0fb41678127024a046404880a700f5035e066801701960f8c17580eb075e14cc279858900350356062862b002e032c27182cf024e049408c832501220f8c17580eb075e14cc12a409181960f841f6824106f202446da40d1819a032c090803107d2135402a40cd8236010c018406d81ae030c03680cd01a2035407b84d502363cfa066c12101ed01b61d4806c812302d46c0406d820204940bf401780da049400b85390061005e0488323002d02ee1d480fe802f01b409280cb002e13fc05e4017802e01b409280cb004e015606182ce802f02446dd806d024a031402a80f7002e121c053c59f0519024603681250096032c02484b5019a03dc1738ca106a2021c1f480bb0b0e006a036c06d096a0004065817f0a72029c06b810a80f701ec0c5820716fd01b606581470a72033c0008f530d4219ea012c11b0afe009202ac04b019604c409380c500da04240888539095613ac06d80ef004a365404881c300a9024606580ef0886024470841118262))) (q (ReplayFast.packedGroup 5 0x14025800b008200341e18adf046e2bba00ac001000a012c0208e4f1c62236446a83c30019004e00080050096002c020801311b6226414d88d9169e07343658d5b11a9004e05a80050096002c020844d00262b9c4dd8e690536144430e8afb0bea025474f836b15de0cbc240401380160014020804b0022002c002804b0536143411583f3136500462b9862d1c7a02cc3658ae5014a0082003c04b00220a6c003802c8023001c00582210002012c0168011112622441518d83052e2212008c04b044200b4008804b00160884016800f0f560a5c49b4011854225f429082971271003e2b9824a8017000c0ca40078162001602580e10007001400580b5021a000400b8007000601b402780d9099a124c050802701960b94087865507cd002e00380050016003c02b80fb0022012c4804011800e001400584910782003c06180c905c2015c008802705da068c30681e2801f001c002800b09220f0401382df0caa003c05c82ec8017002c05c806c80170ea40038005004e032c00580f102420f92005c0cb0752031c35c84b900c6004c278814d026e03da003c005002a000c003800a802b000c00580050a7e01d2005c0050006002a002c04b004613ac00d80230082000c27180170086009427380150822001403c4023800601040bf4021847e2b7a00cc0190042012c00088d280430064010800111cd008611185ab043e18440008221113e19444458f470a5e22ea00cc04b00420a6c04b80210096088c083801901e60ab2010c04b00420abc04c802315ca16ac743805f0c1e099c0c68ab6804710b415784530b4e16ac3108037098a183c30c84f7067a13e436580590d8a18ec2e085bf0cae15340a4402195a62c7c125842f02e61a342b88573155229b402d8020802b032c05e400f878203240bf400b811201ca002c12f037e13ca001c005024a03dc001802f02020ebc0cb8f670b4201f2001c02f00460014092800301ee065c0248131025600040078033002a3ab40d0862f0482079c6138ca719be08a41dd800a802b0f440958125000a000c07b8197004600bc0078033005604041d7805107d2012c18e827b0062022c2d08cd7190a00542648de119b9005606f8067002a062433186650d02093c136826f0e4e03a42f240338b42318a015c00f024a04c412e400f805e0494001800502020ebc07b819700a201240958dcf00de1264015824301163d9c2d083d1001e167c63a400f801e167c663400f801e167c64f400f80ce037c007401580ce0052017c12500060014028802f04f6022c01180f7032e0b24098812b07a200ec0198cd318d2322c6e7849901be019c6588243001f) (q (ReplayFast.packedGroup 4 0x3c46d857311a2234c1c580410d42004c6258035024a0072009c00d0002001402586a10026001c00788db11a2234c1c585b111520104001858d1cc2222410682090a6602b419182571b9e0182009c001001e001402580070016236c225800d11a2234c19882b50ae60e2c00888d90b4e093446a80c70b6222a4020800301d6301c6a5819301da1a842c686cb07aa0f4c6268105013a16ea008c00500820052007c00d000e0014025800b001e00442b9801315b60a6c56989af1e12282414c8a5501ea08745498e611295004e00880050096010404c801301660064572801580ba0a6c0548c0680273bec0054011800a012c7d08add15f610b414d8ae70ba202cc30a832909d6007a007c00f1f422b742fa86190d8a06cc6be89bb052e2982006c007000a012c005800d00220abc0098afb0536143411583f315dd004e002804b001a001c00882af00720a9c54f8e61051200a4002804b1cc2255c0058511052e29842ac83f304e62bbc5e580e50a09004600080050096002c020801111b207340094011800a012c00580010029003600380010096002c006860f0d8e00445a788da802b0a6c286822b00270fcc46a4011801a183c3638d69000e012c0018e69039100360038013000e005400580050082012c7278e31001a004457d400d800e) (ReplayFast.packedGroup 3 0x4002804b0082000c02b80d3000e00240b888b48013002415080070006001402080d300ae03642dc8219145a3db407c400980161134003800500060104069805701b2012c5098adb1db23aa2003c003000e002c00280bf0186036c02b80010096002404c83f301262832004c005017e030c06d80d90016012c1f98ad4800f002c0028003017e030c06d805701b208640818005017e030c06d80570016012c01b83f309ea03740044003801600140258001000e003c46d8573001a234415a80410006234c1c5801111b2026c0098c0501560a5c45b8def0ab2300a009c00d000a012c00580070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22443 : (runProg 6 (evenMask 217) (s22443,get4 s22443 0) p22443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h44 h60 h64 h76 h78 h80 h94 h99 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s22443 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4555,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1155 24),Z5526,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z7011,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3395⟩,⟨⟨(R u76 Z176 76),Z5193,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u76 Z1451 76),Z5633,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u113 Z2509 113),Z7314,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3729⟩,⟨⟨Z531,Z5313,Z531,Z531⟩,⟨(R u44 Z1826 44),(R Z5761 u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u120 Z2763 120),Z7710,(R u120 Z2763 120),(R u120 Z2763 120)⟩,(R Z4224 u103 103)⟩,⟨⟨Z932,Z5420,Z932,Z932⟩,⟨Z2001,(R Z6830 u99 99),Z2001,Z2001⟩,Z3042,Z4395⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4588,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5549,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u45 Z2332 45),Z7087,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3464⟩,⟨⟨Z292,Z5215,Z292,Z292⟩,⟨(R u29 Z1556 29),(R Z5664 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2528 49),Z7390,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3794⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5333,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1863,Z5800,Z1863,Z1863⟩,⟨(R u120 Z2818 120),(R Z7747 u64 64),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z4260⟩,⟨⟨Z986,Z5444,Z986,Z986⟩,⟨(R u120 Z2073 120),Z6860,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u60 (R u44 Z3072 44) 60),Z4444⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4626 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1357 u89 89),Z5576,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u45 Z2383 45),(R Z7139 u99 99),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3572⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5242,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5700,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),Z7543,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3876⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5356,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1937,Z5845,Z1937,Z1937⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7808,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,Z4312⟩,⟨⟨Z1004,Z5466,Z1004,Z1004⟩,⟨Z2179,Z6909,Z2179,Z2179⟩,(R Z3235 u64 64),Z4486⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4670,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1409 u89 89) u95 95),Z5607,(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,⟨Z2435,Z7216,Z2435,Z2435⟩,Z3642⟩,⟨⟨(R u65 Z441 65),Z5272,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1760,(R Z5726 u103 103),Z1760,Z1760⟩,⟨(R Z2651 u56 56),(R Z7622 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z4200⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5381,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1969,Z6735,Z1969,Z1969⟩,Z2989,Z4349⟩,⟨⟨(R Z1037 u88 88),Z5492,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2231,Z6984,Z2231,Z2231⟩,Z3317,(R Z4524 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4563,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z1195 u85 85) u88 88) u95 95),Z5533,(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,⟨(R u45 Z2303 45),Z7025,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3422⟩,⟨⟨(R Z190 u72 72),Z5197,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1473 29),Z5641,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2513 113),Z7345,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3739⟩,⟨⟨(R Z537 u12 12),Z5317,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1830,Z5769,Z1830,Z1830⟩,⟨(R u120 Z2772 120),(R Z7722 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z4231⟩,⟨⟨Z957,Z5424,Z957,Z957⟩,⟨Z2032,Z6837,Z2032,Z2032⟩,(R Z3046 u124 124),Z4414⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1321,Z5553,Z1321,Z1321⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7103,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3489⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5224,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u29 Z1566 29),(R Z5672 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2532 49),Z7498,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3821⟩,⟨⟨(R u76 Z599 76),Z5340,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5816,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2831,(R Z7767 u64 64),Z2831,Z2831⟩,Z4270⟩,⟨⟨Z991,Z5449,Z991,Z991⟩,⟨(R u109 Z2110 109),Z6876,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u45 (R u29 Z3124 29) 45),Z4451⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4643 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1369,Z5588,Z1369,Z1369⟩,⟨(R u45 Z2393 45),Z7149,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3591⟩,⟨⟨(R u8 Z354 8),Z5249,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1712,Z5710,Z1712,Z1712⟩,⟨(R u49 Z2587 49),(R Z7556 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3881⟩,⟨⟨(R Z750 u13 13),Z5363,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1948,Z5856,Z1948,Z1948⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7816 u64 64),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩,Z4322⟩,⟨⟨(R u24 Z1008 24),Z5472,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z2185 u108 108),Z6946,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R Z3259 u95 95) u125 125),Z4495⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4686,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1414,Z5615,Z1414,Z1414⟩,⟨(R u80 Z2476 80),Z7242,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3651⟩,⟨⟨(R u14 Z477 14),Z5279,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1770,Z5732,Z1770,Z1770⟩,⟨(R u120 Z2667 120),Z7691,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z4207⟩,⟨⟨Z883,(R Z5391 u103 103),Z883,Z883⟩,⟨Z1973,Z6740,Z1973,Z1973⟩,(R Z2994 u124 124),Z4362⟩,⟨⟨Z1065,Z5498,Z1065,Z1065⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6992 u99 99),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3323,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4568,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1203 24),Z5537,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2315 109),(R Z7036 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3452⟩,⟨⟨(R u65 Z233 65),Z5206,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 (R u93 Z1527 93) 94),Z5653,(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,⟨(R u113 Z2518 113),(R Z7352 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3759⟩,⟨⟨(R u76 Z543 76),Z5321,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1834,Z5778,Z1834,Z1834⟩,⟨(R u120 Z2776 120),(R Z7732 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z4248⟩,⟨⟨Z967,Z5432,Z967,Z967⟩,⟨(R u8 Z2039 8),Z6842,(R u8 Z2039 8),(R u8 Z2039 8)⟩,(R Z3050 u124 124),Z4426⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4604,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1328 u30 30),(R Z5560 u103 103),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 Z2356 109),Z7122,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3500⟩,⟨⟨(R u8 Z308 8),Z5229,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1606,(R Z5680 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2552 113),Z7516,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3854⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5345,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u45 Z1873 45),(R Z5823 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2869 120),(R Z7774 u99 99),(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R Z4282 u103 103)⟩,⟨⟨(R u24 Z995 24),(R Z5456 u103 103),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u109 Z2122 109),Z6887,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3182 u30 30) u64 64),Z4466⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4650,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1382,Z5596,Z1382,Z1382⟩,⟨(R u45 Z2397 45),Z7161,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3615⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z5259,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1736,Z5716,Z1736,Z1736⟩,⟨(R u49 Z2591 49),Z7580,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3885⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5367,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1956,Z6713,Z1956,Z1956⟩,⟨(R u113 Z2933 113),Z7840,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4332⟩,⟨⟨Z1023,Z5479,Z1023,Z1023⟩,⟨Z2189,(R Z6958 u64 64),Z2189,Z2189⟩,(R u120 Z3292 120),Z4512⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4692,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u60 Z1426 60),Z5619,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u49 Z2490 49),(R Z7259 u99 99),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3679⟩,⟨⟨(R u76 Z489 76),Z5292,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1818,Z5738,Z1818,Z1818⟩,⟨(R u113 Z2719 113),(R Z7699 u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4214⟩,⟨⟨Z920,Z5401,Z920,Z920⟩,⟨Z1983,Z6746,Z1983,Z1983⟩,Z2999,Z4370⟩,⟨⟨(R u24 Z1099 24),Z5511,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u44 Z2244 44),Z6998,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3339,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4583,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z5543 u103 103),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z7059 u99 99),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3458⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z5211,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨(R u94 (R u93 Z1533 93) 94),Z5657,(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,⟨(R u49 Z2523 49),(R Z7367 u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3765⟩,⟨⟨(R u76 Z547 76),Z5328,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u44 Z1838 44),(R Z5789 u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2809 u56 56),(R (R Z7740 u64 64) u99 99),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z4253⟩,⟨⟨Z981,Z5437,Z981,Z981⟩,⟨(R Z2051 u56 56),(R Z6853 u99 99),(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R u60 (R u44 Z3062 44) 60),Z4434⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4619,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1347,Z5570,Z1347,Z1347⟩,⟨(R u109 Z2361 109),(R Z7128 u99 99),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3522⟩,⟨⟨Z340,Z5237,Z340,Z340⟩,⟨(R u94 (R u80 Z1648 80) 94),Z5688,(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,⟨(R u113 Z2556 113),(R Z7533 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3868⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z5351,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R Z1920 u103 103),(R Z5831 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2877 120),(R Z7789 u99 99),(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z4295⟩,⟨⟨Z999,Z5462,Z999,Z999⟩,⟨(R u44 Z2151 44),Z6893,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3211,Z4472⟩⟩,⟨⟨⟨Z88,Z4656,Z88,Z88⟩,⟨Z1396,Z5601,Z1396,Z1396⟩,⟨(R u109 Z2412 109),(R Z7179 u99 99),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3620⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z5266,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1755,Z5720,Z1755,Z1755⟩,⟨(R u113 Z2612 113),Z7607,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4192⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z5374 u103 103),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1962,(R Z6730 u64 64),Z1962,Z1962⟩,⟨(R u60 Z2959 60),Z7846,(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R Z4339 u103 103)⟩,⟨⟨Z1030,(R Z5486 u103 103),Z1030,Z1030⟩,⟨(R u44 Z2198 44),Z6966,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u120 Z3304 120),Z4518⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4707,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u76 Z1442 76),(R Z5627 u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u49 Z2505 49),Z7285,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3688⟩,⟨⟨(R u76 Z501 76),Z5301,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1822,Z5746,Z1822,Z1822⟩,⟨Z2751,Z7706,Z2751,Z2751⟩,Z4219⟩,⟨⟨Z925,Z5410,Z925,Z925⟩,⟨Z1994,(R Z6805 u64 64),Z1994,Z1994⟩,Z3018,Z4386⟩,⟨⟨(R (R Z1144 u85 85) u88 88),Z5521,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z7004 u99 99),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3355,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4556,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1158 24),Z5527,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z7013,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3412⟩,⟨⟨(R u76 Z181 76),Z5194,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u76 Z1453 76),Z5636,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u113 Z2510 113),Z7321,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3733⟩,⟨⟨(R Z533 u12 12),Z5314,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u44 Z1827 44),(R Z5763 u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u120 Z2764 120),(R Z7711 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z4226⟩,⟨⟨Z933,Z5421,Z933,Z933⟩,⟨Z2002,Z6831,Z2002,Z2002⟩,Z3043,Z4400⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4591 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1255 29),Z5550,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7098 u99 99),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3465⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5216,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1557 29),Z5667,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2529 49),Z7490,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3799⟩,⟨⟨(R u76 Z594 76),Z5334,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5806,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u120 Z2820 120),(R Z7758 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4262⟩,⟨⟨Z988,(R Z5446 u103 103),Z988,Z988⟩,⟨(R (R Z2078 u72 72) u103 103),Z6861,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R (R u60 Z3074 60) u64 64),Z4446⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4627 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1360,Z5579,Z1360,Z1360⟩,⟨(R u45 Z2384 45),Z7146,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3574⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5245,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5701,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z7544,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3878⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5357,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1940,Z5846,Z1940,Z1940⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7810,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,Z4314⟩,⟨⟨Z1005,Z5467,Z1005,Z1005⟩,⟨Z2182,Z6912,Z2182,Z2182⟩,Z3237,Z4490⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4671,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1410 u89 89),Z5608,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7221,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3644⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5275,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1761,(R Z5727 u103 103),Z1761,Z1761⟩,⟨(R u120 Z2660 120),Z7625,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z4202⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5382 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1970,Z6737,Z1970,Z1970⟩,Z2991,Z4350⟩,⟨⟨(R Z1038 u88 88),Z5493,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6986,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3318,Z4526⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4564,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R Z5534 u103 103),(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7026 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3424⟩,⟨⟨Z194,(R Z5200 u103 103),Z194,Z194⟩,⟨(R u29 Z1476 29),Z5642,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2514 113),Z7347,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3741⟩,⟨⟨(R u76 Z539 76),Z5318,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1831,Z5772,Z1831,Z1831⟩,⟨(R u120 Z2773 120),Z7725,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z4235⟩,⟨⟨Z959,Z5425,Z959,Z959⟩,⟨(R u8 Z2034 8),(R Z6838 u64 64),(R u8 Z2034 8),(R u8 Z2034 8)⟩,(R Z3047 u124 124),Z4416⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4599,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1322,Z5554,Z1322,Z1322⟩,⟨(R u45 Z2337 45),Z7118,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3493⟩,⟨⟨(R Z298 u78 78),Z5225,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1567 29),Z5673,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),(R Z7500 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3823⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5341,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5818 u103 103),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R Z2839 u103 103),(R Z7770 u99 99),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4272⟩,⟨⟨Z992,Z5452,Z992,Z992⟩,⟨(R u109 Z2115 109),(R Z6882 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u45 (R u29 Z3125 29) 45),Z4452⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4644 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1370,(R Z5590 u103 103),Z1370,Z1370⟩,⟨(R u45 Z2394 45),Z7150,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3596⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z5253,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1723,Z5711,Z1723,Z1723⟩,⟨(R u49 Z2588 49),Z7559,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3882⟩,⟨⟨(R u80 Z755 80),Z5364,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1951,Z5862,Z1951,Z1951⟩,⟨Z2893,(R Z7817 u64 64),Z2893,Z2893⟩,Z4326⟩,⟨⟨Z1017,(R Z5473 u103 103),Z1017,Z1017⟩,⟨(R Z2186 u108 108),Z6951,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R Z3260 u95 95) u125 125),Z4506⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4687,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u60 Z1417 60),Z5616,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u80 Z2477 80),Z7245,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3672⟩,⟨⟨(R u14 Z478 14),(R Z5285 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1787,Z5733,Z1787,Z1787⟩,⟨(R u120 Z2673 120),Z7692,(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z4210⟩,⟨⟨Z904,(R Z5395 u103 103),Z904,Z904⟩,⟨Z1974,Z6742,Z1974,Z1974⟩,(R Z2995 u124 124),Z4364⟩,⟨⟨Z1095,Z5501,Z1095,Z1095⟩,⟨(R (R Z2240 u99 99) u108 108),Z6993,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3333,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4570,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5540,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u109 Z2318 109),Z7042,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3454⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z5207,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u94 (R u93 Z1528 93) 94),Z5654,(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,⟨(R u113 Z2519 113),Z7354,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3762⟩,⟨⟨(R u76 Z544 76),Z5322,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u44 Z1835 44),Z5781,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2785,(R Z7733 u99 99),Z2785,Z2785⟩,Z4250⟩,⟨⟨Z969,Z5433,Z969,Z969⟩,⟨(R u8 Z2043 8),(R Z6847 u64 64),(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R u60 (R u44 Z3055 44) 60),Z4430⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1329 u30 30),(R Z5561 u103 103),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u109 Z2357 109),Z7125,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3503⟩,⟨⟨(R u8 Z309 8),Z5230,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u24 Z1611 24),(R Z5681 u103 103),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2553 113),Z7519,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3860⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z5346,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u109 Z1905 109),(R Z5826 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2871 120),(R (R Z7775 u64 64) u99 99),(R u120 Z2871 120),(R u120 Z2871 120)⟩,(R Z4284 u103 103)⟩,⟨⟨(R u24 Z996 24),Z5457,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u109 Z2128 109),Z6888,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z3183 u30 30),Z4467⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4652,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1383,Z5598,Z1383,Z1383⟩,⟨(R u45 Z2398 45),(R Z7162 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3616⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z5260 u103 103),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1749,(R Z5717 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2602 113),Z7582,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3886⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5368,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1957,Z6720,Z1957,Z1957⟩,⟨(R (R Z2942 u89 89) u125 125),(R Z7841 u64 64),(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩,Z4335⟩,⟨⟨Z1024,(R Z5481 u103 103),Z1024,Z1024⟩,⟨(R u44 Z2191 44),Z6961,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3293,Z4514⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4702,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u60 Z1428 60),Z5620,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u49 Z2493 49),Z7269,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3680⟩,⟨⟨Z495,Z5293,Z495,Z495⟩,⟨Z1819,Z5741,Z1819,Z1819⟩,⟨(R (R Z2731 u85 85) u125 125),(R Z7702 u99 99),(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩,Z4215⟩,⟨⟨Z921,Z5403,Z921,Z921⟩,⟨Z1984,(R Z6747 u64 64),Z1984,Z1984⟩,(R u60 Z3005 60),Z4378⟩,⟨⟨(R u24 Z1107 24),(R Z5513 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z7000 u64 64),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3341,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4584,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1212 24),Z5544,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2329,Z7060,Z2329,Z2329⟩,Z3460⟩,⟨⟨(R u8 Z263 8),Z5212,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u94 (R u93 Z1535 93) 94),Z5658,(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,⟨(R u49 Z2524 49),Z7375,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3767⟩,⟨⟨(R u76 Z548 76),Z5329,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1856,(R Z5790 u103 103),Z1856,Z1856⟩,⟨(R Z2810 u56 56),Z7742,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z4254⟩,⟨⟨Z983,Z5438,Z983,Z983⟩,⟨Z2067,(R (R Z6855 u64 64) u99 99),Z2067,Z2067⟩,(R u60 (R u44 Z3066 44) 60),Z4435⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1348,Z5571,Z1348,Z1348⟩,⟨(R u109 Z2363 109),Z7129,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3553⟩,⟨⟨Z343,(R Z5239 u103 103),Z343,Z343⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5691,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z7540,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3873⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z5352,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨Z1924,(R Z5837 u103 103),Z1924,Z1924⟩,⟨(R u120 Z2878 120),(R (R Z7795 u64 64) u99 99),(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z4306⟩,⟨⟨(R u24 Z1000 24),Z5463,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u44 Z2152 44),Z6895,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R Z3232 u64 64),Z4476⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4666,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1406,Z5602,Z1406,Z1406⟩,⟨(R u109 Z2420 109),Z7182,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3632⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5267,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1756,Z5723,Z1756,Z1756⟩,⟨(R u113 Z2614 113),Z7608,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4194⟩,⟨⟨Z830,Z5376,Z830,Z830⟩,⟨Z1963,Z6731,Z1963,Z1963⟩,⟨(R u60 Z2962 60),(R Z7848 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩,Z4342⟩,⟨⟨Z1031,(R Z5487 u103 103),Z1031,Z1031⟩,⟨(R u44 Z2199 44),(R Z6970 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u120 Z3305 120),Z4519⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4730,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1444,(R Z5630 u103 103),Z1444,Z1444⟩,⟨(R u113 Z2506 113),(R Z7291 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3689⟩,⟨⟨Z505,Z5302,Z505,Z505⟩,⟨(R u44 Z1823 44),Z5752,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2754,Z7707,Z2754,Z2754⟩,Z4220⟩,⟨⟨Z927,Z5411,Z927,Z927⟩,⟨Z1996,Z6810,Z1996,Z1996⟩,Z3037,Z4388⟩,⟨⟨Z1148,Z5522,Z1148,Z1148⟩,⟨(R u44 Z2253 44),(R Z7006 u99 99),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3357,Z4550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4559 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1161,Z5531,Z1161,Z1161⟩,⟨(R u45 Z2297 45),Z7014,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3413⟩,⟨⟨(R u76 Z182 76),Z5195,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u76 Z1456 76),Z5637,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u113 Z2511 113),Z7326,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3735⟩,⟨⟨(R Z534 u12 12),Z5315,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1828,(R Z5766 u103 103),Z1828,Z1828⟩,⟨Z2770,Z7720,Z2770,Z2770⟩,Z4227⟩,⟨⟨Z934,Z5422,Z934,Z934⟩,⟨Z2030,Z6833,Z2030,Z2030⟩,Z3044,Z4401⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4592 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1278,(R Z5551 u103 103),Z1278,Z1278⟩,⟨(R u45 Z2334 45),Z7099,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3467⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z5217,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 Z1564 29),Z5670,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2530 49),Z7493,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3800⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5335,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5809,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u120 Z2822 120),Z7761,(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z4266⟩,⟨⟨Z989,Z5447,Z989,Z989⟩,⟨Z2083,(R Z6862 u64 64),Z2083,Z2083⟩,(R u45 (R u29 Z3115 29) 45),Z4448⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4628 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1364,Z5580,Z1364,Z1364⟩,⟨(R u45 Z2385 45),Z7147,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3575⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5247,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5708,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7545 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3879⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5358,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1943,Z5852,Z1943,Z1943⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7811 u64 64),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩,Z4316⟩,⟨⟨(R u24 Z1006 24),Z5468,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z2183 u108 108),Z6924,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3242,Z4491⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4675,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1412 u89 89) u95 95),(R Z5609 u103 103),(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,⟨(R u80 Z2470 80),(R Z7239 u99 99),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3647⟩,⟨⟨Z459,Z5276,Z459,Z459⟩,⟨Z1762,(R Z5730 u103 103),Z1762,Z1762⟩,⟨(R u120 Z2661 120),(R Z7688 u99 99),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z4203⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5384,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1971,Z6738,Z1971,Z1971⟩,Z2992,Z4351⟩,⟨⟨(R Z1040 u88 88),Z5494,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6987,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3319,Z4527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4566,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u95 95),Z5535,(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,⟨(R u109 Z2313 109),Z7029,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3427⟩,⟨⟨(R u1 Z195 1),Z5202,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1477 29),Z5645,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2515 113),Z7350,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3756⟩,⟨⟨(R u76 Z541 76),(R Z5319 u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u44 Z1832 44),Z5773,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u120 Z2774 120),Z7730,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z4246⟩,⟨⟨Z960,Z5426,Z960,Z960⟩,⟨Z2035,(R Z6839 u99 99),Z2035,Z2035⟩,(R Z3048 u124 124),Z4420⟩⟩,⟨⟨⟨Z35,Z4600,Z35,Z35⟩,⟨Z1323,Z5557,Z1323,Z1323⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7119 u99 99),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3495⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5226,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 Z1568 29),Z5674,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2550 113),(R Z7513 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3825⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5342,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R Z1870 u108 108),(R Z5821 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2867 120),(R Z7771 u99 99),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z4278⟩,⟨⟨Z993,Z5454,Z993,Z993⟩,⟨(R u109 Z2116 109),(R Z6883 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3158,Z4462⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4647 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1376,Z5591,Z1376,Z1376⟩,⟨(R u45 Z2395 45),(R Z7151 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3613⟩,⟨⟨(R u8 Z357 8),Z5257,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1725,Z5712,Z1725,Z1725⟩,⟨(R u49 Z2589 49),(R Z7565 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3883⟩,⟨⟨(R u80 Z759 80),(R Z5365 u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1953,Z5868,Z1953,Z1953⟩,⟨(R u49 Z2901 49),Z7835,(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z4329⟩,⟨⟨Z1018,Z5474,Z1018,Z1018⟩,⟨Z2187,Z6954,Z2187,Z2187⟩,(R (R Z3261 u95 95) u125 125),Z4508⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4688,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u60 Z1420 60),(R Z5617 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u80 Z2481 80),(R Z7247 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3675⟩,⟨⟨(R Z483 u12 12),(R Z5286 u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1788,Z5736,Z1788,Z1788⟩,⟨(R Z2678 u124 124),(R Z7696 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z4211⟩,⟨⟨Z906,(R Z5396 u103 103),Z906,Z906⟩,⟨Z1975,Z6744,Z1975,Z1975⟩,(R Z2996 u124 124),Z4366⟩,⟨⟨(R u24 Z1096 24),Z5502,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z2241 u99 99),Z6995,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3335,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1206 24),Z5541,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2319 109),(R Z7044 u99 99),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3455⟩,⟨⟨Z247,Z5208,Z247,Z247⟩,⟨(R u94 (R u93 Z1530 93) 94),(R Z5655 u103 103),(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,⟨(R u113 Z2521 113),(R Z7362 u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3763⟩,⟨⟨(R u76 Z545 76),Z5325,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u44 Z1836 44),Z5782,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2787,(R Z7735 u99 99),Z2787,Z2787⟩,Z4251⟩,⟨⟨Z979,Z5434,Z979,Z979⟩,⟨(R u8 Z2045 8),(R Z6848 u99 99),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u60 Z3056 60),Z4431⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4615,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1330 u30 30),(R Z5564 u103 103),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2358 109),Z7126,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3505⟩,⟨⟨(R u8 Z310 8),Z5233,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R Z5682 u103 103),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2554 113),Z7523,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3861⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z5347,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u109 Z1906 109),(R Z5827 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2872 120),(R Z7784 u99 99),(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z4293⟩,⟨⟨Z997,Z5458,Z997,Z997⟩,⟨Z2136,Z6891,Z2136,Z2136⟩,Z3195,Z4470⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4654,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1394,Z5599,Z1394,Z1394⟩,⟨(R u109 Z2409 109),Z7165,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3618⟩,⟨⟨(R u8 Z366 8),Z5261,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1750,Z5718,Z1750,Z1750⟩,⟨(R u113 Z2603 113),Z7585,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3923⟩,⟨⟨(R u80 Z813 80),Z5371,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1960,(R Z6722 u99 99),Z1960,Z1960⟩,⟨Z2946,(R Z7842 u64 64),Z2946,Z2946⟩,Z4336⟩,⟨⟨Z1025,(R Z5482 u103 103),Z1025,Z1025⟩,⟨(R u44 Z2193 44),(R Z6962 u99 99),(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u120 Z3298 120),Z4515⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4703,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u60 Z1431 60),(R Z5625 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u49 Z2500 49),Z7280,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3682⟩,⟨⟨(R u76 Z499 76),Z5296,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u44 Z1820 44),Z5742,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2734,(R Z7703 u99 99),Z2734,Z2734⟩,Z4216⟩,⟨⟨Z922,Z5406,Z922,Z922⟩,⟨Z1987,Z6771,Z1987,Z1987⟩,(R u60 Z3006 60),Z4380⟩,⟨⟨(R u24 Z1108 24),Z5515,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u44 Z2247 44),(R Z7001 u99 99),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3351,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4586,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5545,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u45 Z2330 45),Z7066,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3462⟩,⟨⟨(R u14 Z267 14),Z5213,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1554 29),Z5661,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),(R Z7376 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3769⟩,⟨⟨Z557,Z5331,Z557,Z557⟩,⟨Z1857,(R Z5791 u103 103),Z1857,Z1857⟩,⟨(R u120 Z2815 120),Z7743,(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z4256⟩,⟨⟨Z984,Z5441,Z984,Z984⟩,⟨(R u120 Z2068 120),Z6857,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u60 Z3067 60),(R Z4439 u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4623 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 Z1351 94),Z5572,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R Z2381 u78 78),Z7131,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3564⟩,⟨⟨(R Z347 u72 72),Z5240,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5693,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z7541,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3874⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),Z5354,(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨Z1927,Z5841,Z1927,Z1927⟩,⟨(R u120 Z2880 120),(R (R Z7796 u64 64) u99 99),(R u120 Z2880 120),(R u120 Z2880 120)⟩,Z4308⟩,⟨⟨(R u24 Z1001 24),Z5464,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2156,Z6896,Z2156,Z2156⟩,(R Z3233 u64 64),Z4480⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4667,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1407 u89 89) u95 95),Z5603,(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,⟨(R u109 Z2421 109),Z7207,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3633⟩,⟨⟨Z406,Z5268,Z406,Z406⟩,⟨Z1757,Z5724,Z1757,Z1757⟩,⟨(R u113 Z2616 113),Z7619,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4195⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5377,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1965,Z6732,Z1965,Z1965⟩,⟨Z2965,(R Z7852 u64 64),Z2965,Z2965⟩,Z4343⟩,⟨⟨Z1035,Z5488,Z1035,Z1035⟩,⟨Z2203,Z6982,Z2203,Z2203⟩,(R u120 Z3310 120),Z4520⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4731,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u76 Z1445 76),(R Z5631 u103 103),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u113 Z2507 113),(R Z7311 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3725⟩,⟨⟨(R Z510 u78 78),Z5305,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1824,(R Z5753 u103 103),Z1824,Z1824⟩,⟨(R Z2757 u56 56),Z7708,(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R Z4222 u103 103)⟩,⟨⟨Z929,Z5417,Z929,Z929⟩,⟨Z1998,(R Z6817 u64 64),Z1998,Z1998⟩,Z3038,(R Z4390 u103 103)⟩,⟨⟨(R u24 Z1151 24),Z5523,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u60 (R u44 Z2254 44) 60),(R (R Z7008 u64 64) u99 99),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3359,Z4551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4560 u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1193,Z5532,Z1193,Z1193⟩,⟨(R u45 Z2299 45),(R Z7015 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3417⟩,⟨⟨(R u76 Z187 76),Z5196,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1461 u124 124),Z5638,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u113 Z2512 113),(R Z7344 u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3738⟩,⟨⟨(R Z536 u12 12),Z5316,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u44 Z1829 44),(R Z5767 u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u120 Z2771 120),Z7721,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z4228⟩,⟨⟨Z936,(R Z5423 u103 103),Z936,Z936⟩,⟨Z2031,Z6836,Z2031,Z2031⟩,Z3045,Z4403⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4595,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1307,Z5552,Z1307,Z1307⟩,⟨(R u45 Z2335 45),Z7101,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3488⟩,⟨⟨(R Z296 u72 72),Z5220,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1565 29),Z5671,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2531 49),Z7495,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3816⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5339,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R Z1867 u99 99),Z5810,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2828,(R Z7762 u64 64),Z2828,Z2828⟩,Z4269⟩,⟨⟨(R u24 Z990 24),Z5448,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u45 Z2084 45),(R Z6873 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u45 (R u29 Z3121 29) 45),Z4450⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4631 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1368,Z5587,Z1368,Z1368⟩,⟨(R u45 Z2386 45),Z7148,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3589⟩,⟨⟨(R Z352 u103 103),Z5248,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5709 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),Z7554,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3880⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5362,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1946,Z5855,Z1946,Z1946⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7815,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩,Z4318⟩,⟨⟨(R u24 Z1007 24),Z5471,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z2184 u108 108),Z6927,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3258 u125 125),Z4492⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4676,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1413,Z5612,Z1413,Z1413⟩,⟨(R u80 Z2471 80),Z7240,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3649⟩,⟨⟨(R u14 Z476 14),(R Z5277 u103 103),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1763,(R Z5731 u103 103),Z1763,Z1763⟩,⟨(R u120 Z2666 120),Z7689,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z4206⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5389,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1972,(R Z6739 u99 99),Z1972,Z1972⟩,(R Z2993 u124 124),Z4352⟩,⟨⟨(R Z1041 u88 88),Z5497,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z2238 u108 108),(R Z6991 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3320,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4567,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1199 u88 88) u95 95),Z5536,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u109 Z2314 109),(R Z7030 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3451⟩,⟨⟨(R u65 Z221 65),Z5203,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u30 30),Z5646,(R (R u29 (R Z1483 u13 13) 29) u30 30),(R (R u29 (R Z1483 u13 13) 29) u30 30)⟩,⟨(R u113 Z2516 113),Z7351,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3758⟩,⟨⟨(R u76 Z542 76),Z5320,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u44 Z1833 44),Z5777,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 Z2775 120),(R Z7731 u64 64),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z4247⟩,⟨⟨Z962,Z5429,Z962,Z962⟩,⟨(R u8 Z2037 8),Z6840,(R u8 Z2037 8),(R u8 Z2037 8)⟩,(R Z3049 u124 124),Z4422⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4602,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1327,(R Z5559 u103 103),Z1327,Z1327⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7120,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3498⟩,⟨⟨Z300,Z5228,Z300,Z300⟩,⟨(R u29 Z1569 29),Z5675,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2551 113),Z7514,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3830⟩,⟨⟨(R u76 Z605 76),(R Z5344 u103 103),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1871,(R Z5822 u103 103),Z1871,Z1871⟩,⟨(R u120 Z2868 120),(R Z7773 u99 99),(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z4280⟩,⟨⟨(R u24 Z994 24),Z5455,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u109 Z2121 109),Z6885,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z3181 u30 30) u64 64),Z4464⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4648 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1380,Z5593,Z1380,Z1380⟩,⟨(R u45 Z2396 45),Z7160,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3614⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z5258,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1735,Z5715,Z1735,Z1735⟩,⟨(R u49 Z2590 49),(R Z7579 u99 99),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3884⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z5366,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨Z1954,Z6683,Z1954,Z1954⟩,⟨(R u113 Z2921 113),(R Z7836 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4330⟩,⟨⟨Z1019,Z5475,Z1019,Z1019⟩,⟨(R Z2188 u108 108),Z6956,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R Z3263 u95 95) u125 125),Z4510⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4691,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u60 Z1422 60),Z5618,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2482 u108 108),Z7249,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3677⟩,⟨⟨(R u76 Z488 76),(R Z5290 u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1789,Z5737,Z1789,Z1789⟩,⟨(R u49 Z2682 49),(R Z7697 u99 99),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4212⟩,⟨⟨Z907,Z5398,Z907,Z907⟩,⟨Z1976,Z6745,Z1976,Z1976⟩,(R Z2998 u124 124),Z4368⟩,⟨⟨(R u24 Z1098 24),Z5508,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u44 Z2243 44),Z6996,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3337,Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4582,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5542,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u109 Z2322 109),Z7047,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3456⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z5209,(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u94 (R u93 Z1531 93) 94),Z5656,(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,⟨Z2522,(R Z7364 u99 99),Z2522,Z2522⟩,Z3764⟩,⟨⟨(R u76 Z546 76),Z5326,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1837,Z5788,Z1837,Z1837⟩,⟨Z2807,(R Z7738 u99 99),Z2807,Z2807⟩,Z4252⟩,⟨⟨Z980,Z5436,Z980,Z980⟩,⟨(R u8 Z2048 8),(R Z6850 u99 99),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u60 (R u44 Z3060 44) 60),Z4432⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4616,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1344 94),Z5567,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u109 Z2360 109),(R Z7127 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3506⟩,⟨⟨Z320,Z5236,Z320,Z320⟩,⟨(R u94 (R u80 Z1644 80) 94),(R Z5685 u103 103),(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,⟨(R u113 Z2555 113),(R Z7531 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3866⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5350,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u109 Z1917 109),(R Z5830 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2874 120),(R (R Z7786 u64 64) u99 99),(R u120 Z2874 120),(R u120 Z2874 120)⟩,Z4294⟩,⟨⟨Z998,Z5459,Z998,Z998⟩,⟨(R u44 Z2150 44),(R Z6892 u99 99),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R Z3205 u125 125),Z4471⟩⟩,⟨⟨⟨Z87,Z4655,Z87,Z87⟩,⟨Z1395,(R Z5600 u103 103),Z1395,Z1395⟩,⟨(R u109 Z2411 109),(R Z7171 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3619⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z5262,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1751,Z5719,Z1751,Z1751⟩,⟨(R u113 Z2605 113),Z7606,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4190⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5372,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1961,Z6723,Z1961,Z1961⟩,⟨(R u60 Z2958 60),Z7844,(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R Z4338 u103 103)⟩,⟨⟨Z1029,(R Z5483 u103 103),Z1029,Z1029⟩,⟨(R u44 Z2197 44),Z6963,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u120 Z3299 120),Z4516⟩⟩,⟨⟨⟨Z141,Z4704,Z141,Z141⟩,⟨Z1441,(R Z5626 u103 103),Z1441,Z1441⟩,⟨(R u49 Z2502 49),(R Z7282 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3684⟩,⟨⟨(R u76 Z500 76),Z5297,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1821,Z5745,Z1821,Z1821⟩,⟨Z2742,(R (R Z7704 u64 64) u99 99),Z2742,Z2742⟩,Z4218⟩,⟨⟨Z923,Z5407,Z923,Z923⟩,⟨Z1989,Z6798,Z1989,Z1989⟩,(R u60 Z3009 60),Z4384⟩,⟨⟨(R u24 Z1111 24),Z5516,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z7003 u99 99),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3352,Z4547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4587,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5546,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u45 Z2331 45),Z7082,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3463⟩,⟨⟨Z283,(R Z5214 u103 103),Z283,Z283⟩,⟨(R u29 Z1555 29),Z5662,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),Z7385,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3793⟩,⟨⟨Z564,(R Z5332 u103 103),Z564,Z564⟩,⟨Z1860,(R Z5794 u103 103),Z1860,Z1860⟩,⟨(R u120 Z2817 120),Z7745,(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z4258⟩,⟨⟨Z985,Z5443,Z985,Z985⟩,⟨(R u120 Z2070 120),Z6858,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u60 (R u44 Z3068 44) 60),Z4442⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4624 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1353,Z5575,Z1353,Z1353⟩,⟨Z2382,(R Z7137 u99 99),Z2382,Z2382⟩,Z3566⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5241,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5696,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,Z7542,Z2574,Z2574⟩,Z3875⟩,⟨⟨Z724,(R Z5355 u103 103),Z724,Z724⟩,⟨Z1936,Z5842,Z1936,Z1936⟩,⟨(R u120 Z2883 120),Z7805,(R u120 Z2883 120),(R u120 Z2883 120)⟩,Z4310⟩,⟨⟨(R u24 Z1002 24),(R Z5465 u103 103),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2170,(R Z6900 u64 64),Z2170,Z2170⟩,(R Z3234 u64 64),(R Z4483 u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4668,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1408 u89 89) u95 95),Z5606,(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,⟨(R u109 Z2424 109),Z7209,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3639⟩,⟨⟨(R u1 Z408 1),Z5271,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1759,(R Z5725 u103 103),Z1759,Z1759⟩,⟨Z2628,Z7620,Z2628,Z2628⟩,Z4198⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5380,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1968,Z6734,Z1968,Z1968⟩,Z2978,Z4346⟩,⟨⟨(R Z1036 u88 88),Z5489,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2209,(R Z6983 u99 99),Z2209,Z2209⟩,(R Z3313 u124 124),(R Z4523 u103 103)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4732,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u76 Z1447 76),Z5632,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u113 Z2508 113),Z7312,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3726⟩,⟨⟨Z512,Z5306,Z512,Z512⟩,⟨Z1825,Z5756,Z1825,Z1825⟩,⟨(R u120 Z2762 120),Z7709,(R u120 Z2762 120),(R u120 Z2762 120)⟩,(R Z4223 u103 103)⟩,⟨⟨Z931,Z5418,Z931,Z931⟩,⟨Z1999,Z6829,Z1999,Z1999⟩,Z3041,(R Z4392 u103 103)⟩,⟨⟨(R u24 Z1154 24),(R Z5524 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z7010,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3393,Z4552⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22443 ok22443)
