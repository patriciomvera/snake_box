import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s19522 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 786499) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 900818886352961588) (lf 99517145063557) (lf 99517145063557)) (lf 532543) (lf 15906676941)) (node (node (lf 110510650499207) (lf 7895909108658213191704) (lf 110510650499207) (lf 110510650499207)) (node (lf 8560118009301034123428) (lf 963886874932985940) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1679437) (lf 3326217)) (node (node (lf 26939175854093) (lf 7527055294175667142684) (lf 26939175854093) (lf 26939175854093)) (node (lf 1450033) (lf 1343524) (lf 1450033) (lf 1450033)) (lf 1098995421161226388) (lf 3457357)) (node (node (lf 1677910023) (lf 7527055302971760164908) (lf 1677910023) (lf 1677910023)) (lf 135801968418967) (lf 1892515) (lf 878300893853155356))) (node (node (node (lf 872488965) (lf 7526974222785304559632) (lf 872488965) (lf 872488965)) (node (lf 127005338443943) (lf 918834384642506806) (lf 127005338443943) (lf 127005338443943)) (lf 1614019) (lf 2007157)) (node (node (lf 13624254603) (lf 783709902341521432) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 134149546344456) (lf 24741897609229) (lf 24741897609229)) (lf 8117504253868195217548) (lf 3473693)) (node (node (lf 114910844559497) (lf 954848888547180572) (lf 114910844559497) (lf 114910844559497)) (node (lf 97318457409704) (lf 114361557975096) (lf 97318457409704) (lf 97318457409704)) (lf 761931) (lf 3473761)) (node (node (lf 963870386017198226) (lf 954857684640202796) (lf 963870386017198226) (lf 963870386017198226)) (lf 31339772715033) (lf 16443580645) (lf 810742501865848876))) (node (node (node (lf 13221601413) (lf 783705504295010320) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 109956397858880) (lf 57727112241189) (lf 57727112241189)) (lf 8412634141899923931268) (lf 16577781943)) (node (node (lf 112711552835723) (lf 819738701508034584) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812884133) (lf 114358605185036) (lf 130304812884133) (lf 130304812884133)) (lf 53331750412365) (lf 3309863)) (node (node (lf 29139004465171) (lf 963856088607408156) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638464533) (lf 6789194542823244169252) (lf 31339638464533) (lf 31339638464533)) (lf 6241820749) (lf 3219847)) (node (node (lf 828746454143238280) (lf 810743594733699118) (lf 828746454143238280) (lf 828746454143238280)) (lf 101717040857256) (lf 15638257863) (lf 100066497396790))) (node (node (node (lf 11208302727) (lf 954842291477413904) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335525) (lf 954873077803106376) (lf 101716168335525) (lf 101716168335525)) (lf 57729259986953) (lf 1958079)) (node (node (lf 1171471) (lf 117657945423896) (lf 1171471) (lf 1171471)) (node (lf 97318524510351) (lf 101165002326036) (lf 97318524510351) (lf 97318524510351)) (lf 14430150867) (lf 3375425)) (node (node (lf 86321931657349) (lf 819747497601056808) (lf 86321931657349) (lf 86321931657349)) (lf 9002857885867424759972) (lf 1585320401457348688) (lf 810737553325326360)) (node (node (lf 157236471513110) (lf 112161863598126) (lf 157236471513110) (lf 157236471513110)) (lf 1548349) (lf 1925227) (lf 109964249645128)))) (node (node (node (node (lf 1335429) (lf 6420151563962208682000) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 98962489475124) (lf 125905692565637) (lf 125905692565637)) (lf 1564855) (lf 1957999)) (node (node (lf 110510650499205) (lf 6641584554839210524696) (lf 110510650499205) (lf 110510650499205)) (node (lf 1400875) (lf 76974940848136) (lf 1400875) (lf 1400875)) (lf 100344827939109294114947140) (lf 3457297)) (node (node (lf 44533509398543) (lf 7527082315773431414812) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416622121) (lf 101166210285606) (lf 35737416622121) (lf 35737416622121)) (lf 47834326425623) (lf 3424597)) (node (node (lf 5838659591) (lf 7379508371979579588652) (lf 5838659591) (lf 5838659591)) (lf 9076653869361651925158) (lf 1990851) (lf 89620667285532))) (node (node (node (lf 1409392645) (lf 6715371526736136437776) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360903) (lf 12214337590) (lf 100617059360903) (lf 100617059360903)) (lf 1613893) (lf 16443662517)) (node (node (lf 24740957888523) (lf 95667712540696) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403915789) (lf 6789149491433807593480) (lf 59926403915789) (lf 59926403915789)) (lf 8707854109071898083468) (lf 3408159)) (node (node (lf 936845489248256136) (lf 900805692616146972) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1466419) (lf 130854232637496) (lf 1466419) (lf 1466419)) (lf 1558297154291384394) (lf 3178857)) (node (node (lf 13745439023113) (lf 918828887218683948) (lf 13745439023113) (lf 13745439023113)) (lf 35737953542169) (lf 16443547845) (lf 819750800632234030))) (node (node (node (lf 7231862348606289805445) (lf 6715425569931664982032) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833174537) (lf 963882476215304256) (lf 31338833174537) (lf 31338833174537)) (lf 47834058006599) (lf 206716105818168)) (node (node (lf 95118293082253) (lf 83568118726680) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 90169483231246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 53331750412305) (lf 3359023)) (node (node (lf 29138736029701) (lf 774711499179786280) (lf 29138736029701) (lf 29138736029701)) (node (lf 93091568025198314593222676) (lf 8560118003799113007142) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1810645) (lf 878287698908119056)) (node (node (lf 33537050976269) (lf 7527091332868290822190) (lf 33537050976269) (lf 33537050976269)) (lf 516157) (lf 16577781959) (lf 12214362166))) (node (node (node (lf 13355835527) (lf 954842291477528592) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335497) (lf 954875276826361932) (lf 101716168335497) (lf 101716168335497)) (lf 12101532530700077023300) (lf 3195139)) (node (node (lf 5301723143) (lf 756690503600504860) (lf 5301723143) (lf 5301723143)) (node (lf 131403519221927) (lf 96767089967126) (lf 131403519221927) (lf 131403519221927)) (lf 14430134419) (lf 3506497)) (node (node (lf 117108257235077) (lf 92365419708456) (lf 117108257235077) (lf 117108257235077)) (lf 9002857885867424645268) (lf 193520556818512) (lf 107212584779800)) (node (node (lf 1351843) (lf 11677581358) (lf 1351843) (lf 1351843)) (lf 4094074925) (lf 15906726059) (lf 13691543628)))) (node (node (node (node (lf 1335431) (lf 684626313432203280) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 112162266251316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441187619047702584) (lf 16040911023)) (node (node (lf 110512261177481) (lf 756688306724732952) (lf 110512261177481) (lf 110512261177481)) (node (lf 15772000427) (lf 7305586267904576503816) (lf 15772000427) (lf 15772000427)) (lf 130306155323595) (lf 3277079)) (node (node (lf 10035389090457605750796) (lf 98966515908636) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 26941055115281) (lf 114361021104176) (lf 26941055115281) (lf 26941055115281)) (lf 1108007568553951430) (lf 3424599)) (node (node (lf 118207768879251) (lf 7896017206044386557996) (lf 118207768879251) (lf 118207768879251)) (lf 9076653868811560468630) (lf 7047258181) (lf 10469531676))) (node (node (node (lf 4630683653) (lf 6641602564839673528336) (lf 4630683653) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 954863182198456374) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 97926681115941660810297348) (lf 16443416757)) (node (node (lf 24740957888517) (lf 810731501045317656) (lf 24740957888517) (lf 24740957888517)) (node (lf 90673421238059478307602444) (lf 8560117987306438590472) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 43435743043599) (lf 3178789)) (node (node (lf 3422740499) (lf 918820092333621276) (lf 3422740499) (lf 3422740499)) (node (lf 16308936883) (lf 1704016) (lf 16308936883) (lf 16308936883)) (lf 1827027) (lf 3244399)) (node (node (lf 1261021641035644936) (lf 112161729380396) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35737953443865) (lf 7047274535) (lf 95663954444323))) (node (node (node (lf 1543626759) (lf 98965710602256) (lf 1543626759) (lf 1543626759)) (node (lf 31338833158153) (lf 117653516173376) (lf 31338833158153) (lf 31338833158153)) (lf 118210990497927) (lf 1941725)) (node (node (lf 112710479093893) (lf 918817893310365720) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 114358739402766) (lf 1433647) (lf 1433647)) (lf 114912724066449) (lf 3424565)) (node (node (lf 46732801187861) (lf 783718700582027304) (lf 46732801187861) (lf 46732801187861)) (lf 99517816152213) (lf 1810589) (lf 79169334018064)) (node (node (lf 1279072875734867980) (lf 95662746632238) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 1414164371881738282) (lf 7047028777) (lf 5235040320))) (node (node (node (lf 7305658333200028598407) (lf 9664462864) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121808009) (lf 954875277631717452) (lf 97318121808009) (lf 97318121808009)) (lf 936859236700815496) (lf 3326211)) (node (node (lf 96216999387271) (lf 6715389547731715719196) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384971407) (lf 7305658333195195957270) (lf 131403384971407) (lf 131403384971407)) (lf 12544200348022960848916) (lf 3227973)) (node (node (lf 117110136348821) (lf 112161460944936) (lf 117110136348821) (lf 117110136348821)) (lf 65424767508503) (lf 1892581) (lf 107212585041944)) (node (node (lf 1351717) (lf 117659421818926) (lf 1351717) (lf 1351717)) (lf 12685058205) (lf 1941613) (lf 13087014990)))) (node (node (node (node (lf 1597579) (lf 6346382602065745772560) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 116560312827956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 565315) (lf 16443662515)) (node (node (lf 7379454313395251101828) (lf 774702703086764056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8633859947400709554314) (lf 101164197019656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 130306155323533) (lf 3490073)) (node (node (lf 114908697059465) (lf 819740900531290140) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318524526761) (lf 130853695766576) (lf 97318524526761) (lf 97318524526761)) (lf 1108007568553853078) (lf 3318163)) (node (node (lf 118209782145171) (lf 819749696624312364) (lf 118209782145171) (lf 118209782145171)) (lf 3825655861) (lf 7852564549) (lf 918826693899681832))) (node (node (node (lf 11074084997) (lf 774698305979777040) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 954863183003811894) (lf 1384489) (lf 1384489)) (lf 125908377247941) (lf 7986667575)) (node (node (lf 95117487743115) (lf 7379517368183718068248) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125901) (lf 90169349013516) (lf 130303739125901) (lf 130303739125901)) (lf 100949364644900102929465358) (lf 3309861)) (node (node (lf 12013723795) (lf 85768350056476) (lf 12013723795) (lf 12013723795)) (node (lf 8929043885775664726162) (lf 1998964) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1810525) (lf 3252619)) (node (node (lf 84122774184073) (lf 954857685445673004) (lf 84122774184073) (lf 84122774184073)) (lf 101717107974313) (lf 7986798631) (lf 98966985769012))) (node (node (node (lf 4764917767) (lf 100065222246416) (lf 4764917767) (lf 4764917767)) (node (lf 57728186064937) (lf 14227767360) (lf 57728186064937) (lf 57728186064937)) (lf 1035945575395639430) (lf 2023663)) (node (node (lf 7526974222789667537028) (lf 10201186328) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 61026049777679) (lf 134149948997646) (lf 61026049777679) (lf 61026049777679)) (lf 114912656949392) (lf 3359035)) (node (node (lf 117108257235091) (lf 7822230227550390878248) (lf 117108257235091) (lf 117108257235091)) (lf 134702591025317) (lf 794719) (lf 13087408144)) (node (node (lf 120958896808076) (lf 11677466670) (lf 120958896808076) (lf 120958896808076)) (lf 1564851) (lf 128108541542600) (lf 524323))) (node (node (node (lf 79791760605864921497911300) (lf 702645109048705048) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521225897) (lf 14227767374) (lf 128105521225897) (lf 128105521225897)) (lf 5302231115) (lf 3547567)) (node (node (lf 95667176464518) (lf 7822194192156302082076) (lf 95667176464518) (lf 95667176464518)) (node (lf 8781442908838841073806) (lf 130851950936086) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 134704470204565) (lf 3227975)) (node (node (lf 7822230220957885309074) (lf 116559507521576) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 93696104730989123407855638) (lf 1876131) (lf 756694358065217564)) (node (node (lf 88255274414894044026257412) (lf 7527091336166825705524) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1548445) (lf 1639370194458083372) (lf 14227767363))))) (node (node (node (node (node (lf 1106053) (lf 1597536) (lf 1106053) (lf 1106053)) (node (lf 125906229469349) (lf 918833285130879028) (lf 125906229469349) (lf 125906229469349)) (lf 516151) (lf 15906676909)) (node (node (lf 92919001325703) (lf 702645111196188696) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560081976655523119240) (lf 117661971955796) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 42336231399437) (lf 3178765)) (node (node (lf 44531361898509) (lf 7895990175650529263644) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941189365801) (lf 127554355527716) (lf 26941189365801) (lf 26941189365801)) (lf 9003002017000365523092) (lf 3359055)) (node (node (lf 3691192343) (lf 783720899605282860) (lf 3691192343) (lf 3691192343)) (lf 135802505322663) (lf 1990891) (lf 878301993364799516))) (node (node (node (lf 1409359877) (lf 702640711941718032) (lf 1409359877) (lf 1409359877)) (node (lf 100616656707719) (lf 100060793143350) (lf 100616656707719) (lf 100616656707719)) (lf 1630403) (lf 7852433461)) (node (node (lf 11476787339) (lf 7527055291976643887128) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 6125057697579801018376) (lf 26941055082509) (lf 26941055082509)) (lf 8707800064226900869260) (lf 3490077)) (node (node (lf 792713258540826760) (lf 963856087936139292) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318457409680) (lf 1507384) (lf 97318457409680) (lf 97318457409680)) (lf 778323) (lf 3490145)) (node (node (lf 963870386017198214) (lf 963864884029161516) (lf 963870386017198214) (lf 963870386017198214)) (lf 3825655849) (lf 15638241445) (lf 94568939257900))) (node (node (node (lf 11074183301) (lf 7527055287578597376016) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061863) (lf 13422362688) (lf 31339370061863) (lf 31339370061863)) (lf 8412670170696942895236) (lf 16577650871)) (node (node (lf 86321394720901) (lf 100065759117336) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739076749) (lf 1146892) (lf 130303739076749) (lf 130303739076749)) (lf 44535523155985) (lf 3457321)) (node (node (lf 46731190509587) (lf 117658213859356) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864357) (lf 8560118002699601379364) (lf 64325255864357) (lf 64325255864357)) (lf 6241820701) (lf 3416479)) (node (node (lf 101165338640520) (lf 7527082325669036064814) (lf 101165338640520) (lf 101165338640520)) (lf 101717040857240) (lf 15638257831) (lf 963877534855512118))) (node (node (node (lf 13355786375) (lf 9664200720) (lf 13355786375) (lf 13355786375)) (node (lf 101716705222823) (lf 963880277192065096) (lf 101716705222823) (lf 101716705222823)) (lf 57729796874309) (lf 1827007)) (node (node (lf 3154255887) (lf 10201333784) (lf 3154255887) (lf 3154255887)) (node (lf 131403519221931) (lf 1212436) (lf 131403519221931) (lf 131403519221931)) (lf 16309199059) (lf 3408193)) (node (node (lf 99516339658901) (lf 100066832859176) (lf 99516339658901) (lf 99516339658901)) (lf 9002857885867424759956) (lf 1585320401457348688) (lf 878300893584719896)) (node (node (lf 157236471513102) (lf 954858784151945262) (lf 157236471513102) (lf 157236471513102)) (lf 4362575925) (lf 7449976939) (lf 13423108168)))) (node (node (node (node (lf 1597573) (lf 6641512492847125954576) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 12080119860) (lf 125906229436549) (lf 125906229436549)) (lf 1564847) (lf 1648378493627121710)) (node (node (lf 110511187370117) (lf 6715371531134182948888) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154485291) (lf 78074452492296) (lf 3154485291) (lf 3154485291)) (lf 100344237589254090412032012) (lf 3522833)) (node (node (lf 26939175837705) (lf 810733700068573212) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941189333009) (lf 1359910) (lf 26941189333009) (lf 26941189333009)) (lf 65426780905495) (lf 3539285)) (node (node (lf 5838921751) (lf 7527082324569524437036) (lf 5838921751) (lf 5838921751)) (lf 9076653869361651925142) (lf 1990819) (lf 954870333855924252))) (node (node (node (lf 2483134469) (lf 756683906530738192) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 7896125297933001785398) (lf 127005875364007) (lf 127005875364007)) (lf 46734412161093) (lf 134706483601589)) (node (node (lf 24740957921293) (lf 6715425574329711493144) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421238059478307651620) (lf 7305658325498614562824) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 61028331806791) (lf 3440927)) (node (node (lf 936845489248239752) (lf 109961632350236) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3691421747) (lf 134152767569976) (lf 3691421747) (lf 3691421747)) (lf 1827037) (lf 3342697)) (node (node (lf 31337759301653) (lf 7822338316140471222316) (lf 31337759301653) (lf 31337759301653)) (lf 4362543157) (lf 16443547813) (lf 95668450885678))) (node (node (node (lf 1543577607) (lf 810727102059282448) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999399) (lf 112156629106752) (lf 57728185999399) (lf 57728185999399)) (lf 98531217785703672605851654) (lf 206715971502136)) (node (node (lf 112710479126669) (lf 954846689523925016) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 91268994875406) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 53331750395977) (lf 3178801)) (node (node (lf 46732801155093) (lf 7822194198753371848744) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740197) (lf 130853024677926) (lf 101716973740197) (lf 101716973740197)) (lf 14832803997) (lf 774698303698001936)) (node (node (lf 1279055281468375052) (lf 819750796135940142) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 499763) (lf 16577781927) (lf 13087719478))) (node (node (node (lf 11208417415) (lf 9664315408) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160359) (lf 963882476215320652) (lf 128105521160359) (lf 128105521160359)) (lf 110514274869385) (lf 3219847)) (node (node (lf 5301985295) (lf 7822176177757792567324) (lf 5301985295) (lf 5301985295)) (node (lf 131403519221903) (lf 101165136543766) (lf 131403519221903) (lf 131403519221903)) (lf 16309182611) (lf 3522881)) (node (node (lf 117110136316053) (lf 11274813480) (lf 117110136316053) (lf 117110136316053)) (lf 1499191) (lf 193520556802128) (lf 918841536568459288)) (node (node (lf 1368227) (lf 954858784957300782) (lf 1368227) (lf 1368227)) (lf 4094074909) (lf 16040943819) (lf 13690830915)))) (node (node (node (node (lf 1597575) (lf 7895891089861657165840) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 963869282075787316) (lf 1368103) (lf 1368103)) (lf 1441187619047702576) (lf 131407344877742)) (node (node (lf 110512261243017) (lf 92369177608216) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745452171) (lf 90169080578056) (lf 11745452171) (lf 11745452171)) (lf 130305886871749) (lf 3375385)) (node (node (lf 79724190736521) (lf 819740898383806492) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416605713) (lf 1441840) (lf 35737416605713) (lf 35737416605713)) (lf 999917328870719638) (lf 3539287)) (node (node (lf 100615582834823) (lf 98967589650476) (lf 100615582834823) (lf 100615582834823)) (lf 1515577) (lf 7047258149) (lf 13087506460))) (node (node (node (lf 4630814725) (lf 6715389541134645952528) (lf 4630814725) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 963870381587415094) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 97926681115943859833552900) (lf 134705544077493)) (node (node (lf 42334217805837) (lf 810731502253277208) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 78074720927756) (lf 97318390292645) (lf 97318390292645)) (lf 61028197523471) (lf 3195173)) (node (node (lf 10134659219) (lf 112160655638556) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 1900648) (lf 12282388627) (lf 12282388627)) (lf 1827019) (lf 3285391)) (node (node (lf 1261038683667218452) (lf 954857684640317484) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 4362543145) (lf 7449927751) (lf 95668451147822))) (node (node (node (lf 2617368583) (lf 819734301314039824) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999397) (lf 6443089984) (lf 57728185999397) (lf 57728185999397)) (lf 127008023044231) (lf 1941693)) (node (node (lf 112711552835717) (lf 112160387203096) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941189316623) (lf 1163278) (lf 26941189316623) (lf 26941189316623)) (lf 14027423944) (lf 3473717)) (node (node (lf 83418980840614172431630340) (lf 95668786282536) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 134702322573477) (lf 1826911) (lf 107212047908880)) (node (node (lf 103364630315148) (lf 954858784151830574) (lf 103364630315148) (lf 103364630315148)) (lf 1564861) (lf 13282128667113555558440) (lf 116561319460928))) (node (node (node (lf 1122313) (lf 6346382606463792283672) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 116561923440716) (lf 101716168319113) (lf 101716168319113)) (lf 1044945627757707400) (lf 3449251)) (node (node (lf 783705509597364358) (lf 774704902110019612) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403384938639) (lf 91269531746326) (lf 131403384938639) (lf 131403384938639)) (lf 12544308438262509879316) (lf 3293509)) (node (node (lf 117110136283269) (lf 963862685006020648) (lf 117110136283269) (lf 117110136283269)) (lf 30239992635415) (lf 1925349) (lf 10939990040)) (node (node (lf 29140078370853) (lf 11677728814) (lf 29140078370853) (lf 29140078370853)) (lf 1548469) (lf 1639370194860933196) (lf 1335374)))) (node (node (node (node (lf 1335443) (lf 6641530507245635469328) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 117659824472116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 581699) (lf 16577880243)) (node (node (lf 7379454317793297612932) (lf 774702704026288152) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1417261) (lf 1114120) (lf 1417261) (lf 1417261)) (lf 130306960629957) (lf 3375389)) (node (node (lf 97316510998665) (lf 100066027552796) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318524526737) (lf 135251742343216) (lf 97318524526737) (lf 97318524526737)) (lf 9076798001593970114710) (lf 3375457)) (node (node (lf 118209782145159) (lf 100067101294636) (lf 118209782145159) (lf 118209782145159)) (lf 35737953558569) (lf 7852564517) (lf 107213658783784))) (node (node (node (lf 13221568645) (lf 7822194185559232315408) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 116560447045686) (lf 26940786663461) (lf 26940786663461)) (lf 117111747289221) (lf 16577880279)) (node (node (lf 112709673787531) (lf 7527091320773662916632) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390243469) (lf 91268860657676) (lf 97318390243469) (lf 97318390243469)) (lf 100949364644900102929432590) (lf 3162407)) (node (node (lf 14161436819) (lf 10469621788) (lf 14161436819) (lf 14161436819)) (node (lf 1482805) (lf 2015350) (lf 1482805) (lf 1482805)) (lf 6510321749) (lf 3424633)) (node (node (lf 101715094462601) (lf 116559775957036) (lf 101715094462601) (lf 101715094462601)) (lf 101717107974297) (lf 6912794663) (lf 107214463828020))) (node (node (node (lf 4765048839) (lf 900799095143661584) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999369) (lf 14362001472) (lf 57728185999369) (lf 57728185999369)) (lf 1646665) (lf 2023647)) (node (node (lf 7527046280383705464964) (lf 954846690329395224) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91276186993368266130636814) (lf 96766553096206) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1728595) (lf 3391803)) (node (node (lf 99516339626131) (lf 98967321215016) (lf 99516339626131) (lf 99516339626131)) (lf 134702591025301) (lf 778327) (lf 734172511369134104)) (node (node (lf 990895282651824268) (lf 109962840309806) (lf 990895282651824268) (lf 990895282651824268)) (lf 1564843) (lf 128108541542568) (lf 1335360))) (node (node (node (lf 79791760605869319544422404) (lf 7526974227183351070744) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104984289417) (lf 117654187327566) (lf 128104984289417) (lf 128104984289417)) (lf 15772262603) (lf 3178761)) (node (node (lf 95667109314694) (lf 774704904257503260) (lf 95667109314694) (lf 95667109314694)) (node (lf 8781505959783715651726) (lf 91270471270436) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1098999269653364932) (lf 3457353)) (node (node (lf 7822230218758660702340) (lf 963862685677174824) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 135802102669463) (lf 1925351) (lf 774708756574732316)) (node (node (lf 99517413531813) (lf 7822239241346715402292) (lf 99517413531813) (lf 99517413531813)) (lf 1564735) (lf 15906726093) (lf 14228676692))))) (node (node (node (node (node (lf 1138821) (lf 5756068777307456864272) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 98961281515572) (lf 99517413499013) (lf 99517413499013)) (lf 516143) (lf 15906480301)) (node (node (lf 110511187370119) (lf 85772107743256) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118009301034123400) (lf 14227865684) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 59928820162629) (lf 3244301)) (node (node (lf 26939175854089) (lf 783712103512260636) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416622125) (lf 129753378816036) (lf 35737416622125) (lf 35737416622125)) (lf 1098999269653250196) (lf 3457359)) (node (node (lf 5838675991) (lf 95669054717996) (lf 5838675991) (lf 5838675991)) (lf 135801968320663) (lf 1925315) (lf 89620667170844))) (node (node (node (lf 2483101701) (lf 85771570872336) (lf 2483101701) (lf 2483101701)) (node (lf 127005875314855) (lf 954863182198341686) (lf 127005875314855) (lf 127005875314855)) (lf 1663171) (lf 13724904574675183108148)) (node (node (lf 909820592747806859) (lf 7895990173451506008088) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 59926672416805) (lf 6789140484234552836104) (lf 59926672416805) (lf 59926672416805)) (lf 8707854109071898132620) (lf 3522845)) (node (node (lf 936828446616682632) (lf 85768349941788) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 97318457376912) (lf 127555697705016) (lf 97318457376912) (lf 97318457376912)) (lf 778315) (lf 3514795)) (node (node (lf 963870385950048390) (lf 94564442964012) (lf 963870385950048390) (lf 963870385950048390)) (lf 3825655833) (lf 15906676933) (lf 107213926957100))) (node (node (node (lf 13221666949) (lf 783705505234534416) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 112155421147200) (lf 26940786663433) (lf 26940786663433)) (lf 8412670172895966150788) (lf 1112522164304265398)) (node (node (lf 95117487743109) (lf 900803493190172696) (lf 95117487743109) (lf 95117487743109)) (node (lf 6936768500368374268044) (lf 127552744914956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 53331750412361) (lf 3391789)) (node (node (lf 29139004497941) (lf 10469769244) (lf 29139004497941) (lf 29139004497941)) (node (lf 93089501971846011145191444) (lf 114360215797796) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6241755165) (lf 3383707)) (node (node (lf 101165338624136) (lf 7896017207143898185774) (lf 101165338624136) (lf 101165338624136)) (lf 101717040758936) (lf 16040911047) (lf 107214598307894))) (node (node (node (lf 10134610055) (lf 109960827043856) (lf 10134610055) (lf 10134610055)) (node (lf 97318121824393) (lf 13422411848) (lf 97318121824393) (lf 97318121824393)) (lf 44535120437257) (lf 135255903944894)) (node (node (lf 5301739535) (lf 6346436651858344083484) (lf 5301739535) (lf 5301739535)) (node (lf 105015240155303) (lf 129752305074196) (lf 105015240155303) (lf 105015240155303)) (lf 14295916691) (lf 3440961)) (node (node (lf 117108525703317) (lf 918826688061112360) (lf 117108525703317) (lf 117108525703317)) (lf 9002839869819446395028) (lf 193520556818524) (lf 878301993096364056)) (node (node (lf 303139) (lf 963865983540903982) (lf 303139) (lf 303139)) (lf 4362575917) (lf 16040960235) (lf 13423370312)))) (node (node (node (node (lf 1138823) (lf 6715299469142098378768) (lf 1138823) (lf 1138823)) (node (lf 8412490009117514285188) (lf 109963242962996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11806208975238779568176) (lf 1648378493358686254)) (node (node (lf 92919001391241) (lf 756688304577249304) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745468587) (lf 82472499068936) (lf 11745468587) (lf 11745468587)) (lf 100344827939109294114947084) (lf 3277077)) (node (node (lf 44531361882121) (lf 7822230220953321111580) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416622097) (lf 127554489745446) (lf 35737416622097) (lf 35737416622097)) (lf 12617996332616565440534) (lf 3359063)) (node (node (lf 84023517546404981246148614) (lf 810742496161595436) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 9076626847213796245654) (lf 1597603) (lf 963859940924637212))) (node (node (node (lf 4630618117) (lf 7822176171160722800656) (lf 4630618117) (lf 4630618117)) (node (lf 127005338427527) (lf 918834385984782390) (lf 127005338427527) (lf 127005338427527)) (lf 55531042086981) (lf 16443547861)) (node (node (lf 42333143965709) (lf 810731500105793560) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421184014633310388236) (lf 8560036922513145774088) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 44535523106831) (lf 3473695)) (node (node (lf 1543675923) (lf 918820091125661724) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 1605700) (lf 12282405043) (lf 12282405043)) (lf 1810643) (lf 3195245)) (node (node (lf 31337759301641) (lf 7896125292435443646508) (lf 31337759301641) (lf 31337759301641)) (lf 3825639465) (lf 15369543845) (lf 918829992434565166))) (node (node (node (lf 2617319431) (lf 7527082309176361648144) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241161) (lf 13690830912) (lf 57727112241161) (lf 57727112241161)) (lf 98531217821732469624815622) (lf 2007277)) (node (node (lf 112711552868493) (lf 83569326686232) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 96766553096206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 53331750395921) (lf 3375413)) (node (node (lf 29139004465157) (lf 774711501327269928) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973740181) (lf 114361557975096) (lf 101716973740181) (lf 101716973740181)) (lf 1810637) (lf 819734300642795536)) (node (node (lf 1279072873654419468) (lf 100067235512366) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 499755) (lf 15503777959) (lf 112155286855744))) (node (node (node (lf 13355901063) (lf 116557896908816) (lf 13355901063) (lf 13355901063)) (node (lf 128104447402121) (lf 13690847308) (lf 128104447402121) (lf 128104447402121)) (lf 128107132035209) (lf 3227907)) (node (node (lf 81605370723237347941498886) (lf 756690505747988508) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 96218744414351) (lf 1228822) (lf 96218744414351) (lf 96218744414351)) (lf 1744981) (lf 3547567)) (node (node (lf 99516339626117) (lf 7896107275837910876200) (lf 99516339626117) (lf 99516339626117)) (lf 31339772698647) (lf 876645) (lf 107212584894488)) (node (node (lf 1400995) (lf 116559910174766) (lf 1400995) (lf 1400995)) (lf 4094009373) (lf 16040943787) (lf 117660831105102)))) (node (node (node (node (lf 1204363) (lf 83572547584016) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 12080234548) (lf 30239724216359) (lf 30239724216359)) (lf 1441187619047669808) (lf 7986913395)) (node (node (lf 6198790635083801870468) (lf 6641602569237720039448) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15772016811) (lf 91268592222216) (lf 15772016811) (lf 15772016811)) (lf 112713566560397) (lf 3408153)) (node (node (lf 114908697059469) (lf 7527091322972686172188) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737416572945) (lf 127555160834096) (lf 35737416572945) (lf 35737416572945)) (lf 1108007568553951382) (lf 3359067)) (node (node (lf 118207768879239) (lf 819749694476828716) (lf 118207768879239) (lf 118207768879239)) (lf 35737953558581) (lf 7315693637) (lf 774711505823563816))) (node (node (node (lf 9463472261) (lf 774698305040252944) (lf 9463472261) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 100062001217590) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 117111747322053) (lf 1103514964915290292)) (node (node (lf 81000834017446539126980612) (lf 98966247473176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 78074720927756) (lf 130304007577771) (lf 130304007577771)) (lf 100949364644900102929465414) (lf 3227941)) (node (node (lf 12013707411) (lf 954848888547295260) (lf 12013707411) (lf 12013707411)) (node (lf 16308953267) (lf 1933420) (lf 16308953267) (lf 16308953267)) (lf 1728715) (lf 3482023)) (node (node (lf 1261038683667218440) (lf 94564443078700) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 4362543129) (lf 7449927719) (lf 11678277678))) (node (node (node (lf 4764852231) (lf 7527091316375616405520) (lf 4764852231) (lf 4764852231)) (node (lf 57727112224777) (lf 639040) (lf 57727112224777) (lf 57727112224777)) (lf 963880284776317062) (lf 16443613373)) (node (node (lf 112711552966797) (lf 963853888912998424) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026184060967) (lf 129751902421006) (lf 61026184060967) (lf 61026184060967)) (lf 14027423888) (lf 3359031)) (node (node (lf 86321931657363) (lf 810740296198815784) (lf 86321931657363) (lf 86321931657363)) (lf 134702322573461) (lf 6510338135) (lf 963877532305375248)) (node (node (lf 120956816359564) (lf 963865983540789294) (lf 120956816359564) (lf 120956816359564)) (lf 1548467) (lf 128108608430249) (lf 10939531328))) (node (node (node (lf 22541666230281) (lf 6641530511643681980440) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521160357) (lf 117661435084876) (lf 128105521160357) (lf 128105521160357)) (lf 1044949476249731208) (lf 3482023)) (node (node (lf 79174434898054) (lf 7527046286976412385308) (lf 79174434898054) (lf 79174434898054)) (node (lf 7010555477762724118670) (lf 96767089967126) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12544308434414017740820) (lf 3342661)) (node (node (lf 6641530511650192507012) (lf 11274928168) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 65424633159703) (lf 1990885) (lf 10201096216)) (node (node (lf 88255274414894044227608610) (lf 819754092523339828) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 12684992669) (lf 1639370194860736556) (lf 1597518)))) (node (node (node (node (lf 1597587) (lf 6715317483540607893520) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 12080382004) (lf 100617059377319) (lf 100617059377319)) (lf 614467) (lf 16309182643)) (node (node (lf 1006739467) (lf 7895981166252251250712) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131685) (lf 127552476479496) (lf 26941055131685) (lf 26941055131685)) (lf 130305886822541) (lf 3391773)) (node (node (lf 114908697043081) (lf 918820090991345692) (lf 114908697043081) (lf 114908697043081)) (node (lf 97318524493969) (lf 107764488110136) (lf 97318524493969) (lf 97318524493969)) (lf 778333) (lf 3408225)) (node (node (lf 819738705199775878) (lf 918828887084367916) (lf 819738705199775878) (lf 819738705199775878)) (lf 35737953558553) (lf 6778560549) (lf 11275624488))) (node (node (node (lf 10000375941) (lf 94567664025616) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174565) (lf 963870382258569270) (lf 31338833174565) (lf 31338833174565)) (lf 8412670172896167502018) (lf 16577880247)) (node (node (lf 95118293049483) (lf 819738700300075032) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304007577765) (lf 96766418878476) (lf 130304007577765) (lf 130304007577765)) (lf 1712209) (lf 3211559)) (node (node (lf 945853788350218387) (lf 954848889352650780) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 31339638579237) (lf 6789149506826970382372) (lf 31339638579237) (lf 31339638579237)) (lf 6510321741) (lf 3449251)) (node (node (lf 828746454143238280) (lf 117659287601196) (lf 828746454143238280) (lf 828746454143238280)) (lf 101717107875993) (lf 16040927463) (lf 98966986031156))) (node (node (node (lf 9597689991) (lf 918813493921579024) (lf 9597689991) (lf 9597689991)) (node (lf 89464347826477860678582308) (lf 786496) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 57729259987013) (lf 2023615)) (node (node (lf 7527046286980976582794) (lf 116558433779736) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91277957943850287122169894) (lf 90169885884436) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5839167571) (lf 3506491)) (node (node (lf 117108525670547) (lf 819747495453573160) (lf 117108525670547) (lf 117108525670547)) (lf 134702322458773) (lf 778319) (lf 878287699444989976)) (node (node (lf 157234323701774) (lf 7822338317239982850094) (lf 157234323701774) (lf 157234323701774)) (lf 1466539) (lf 128108541313192) (lf 1597504))) (node (node (node (lf 84122371432583) (lf 702645109988229144) (lf 84122371432583) (lf 84122371432583)) (node (lf 128105521160329) (lf 14362001486) (lf 128105521160329) (lf 128105521160329)) (lf 13758980235) (lf 3211529)) (node (node (lf 1187857) (lf 94568469331996) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715618958) (lf 96768029491236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 990909030104334484) (lf 3391821)) (node (node (lf 7822230220957885309060) (lf 117659019165736) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 100617327796375) (lf 1990887) (lf 783715955829489692)) (node (node (lf 95119098552453) (lf 819754094670823476) (lf 95119098552453) (lf 95119098552453)) (lf 4362592311) (lf 15906726061) (lf 14362001475))))) (node (node (node (node (node (lf 1204357) (lf 6346364587667236257808) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 963869282075672628) (lf 125906229502117) (lf 125906229502117)) (lf 12819292335) (lf 1067481769849749676)) (node (node (lf 92918464454789) (lf 6346436649659320827928) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560118009301034107016) (lf 14362083414) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 59928551661581) (lf 3244303)) (node (node (lf 44531361898505) (lf 95667980976156) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941189365777) (lf 96768163708966) (lf 26941189365777) (lf 26941189365777)) (lf 1761367) (lf 3391829)) (node (node (lf 47832447000599) (lf 810742495222071340) (lf 47832447000599) (lf 47832447000599)) (lf 7010591510958326464662) (lf 1925283) (lf 85766403784732))) (node (node (node (lf 4630585349) (lf 6641584550441164013584) (lf 4630585349) (lf 4630585349)) (node (lf 127004935774343) (lf 100062001102902) (lf 127004935774343) (lf 127004935774343)) (lf 1728707) (lf 16443662549)) (node (node (lf 1155085) (lf 783709904489005080) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 8560027915313891016712) (lf 59926672416781) (lf 59926672416781)) (lf 8707854107422429315212) (lf 3359007)) (node (node (lf 7674638247921714299016) (lf 10469507100) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 97318323159184) (lf 129754720993336) (lf 97318323159184) (lf 97318323159184)) (lf 680011) (lf 3539297)) (node (node (lf 1253401) (lf 11543248940) (lf 1253401) (lf 1253401)) (lf 35737953542185) (lf 15906676901) (lf 11544059948))) (node (node (node (lf 13221798021) (lf 95667175669776) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128487) (lf 954875276826345536) (lf 57727649128487) (lf 57727649128487)) (lf 1630279) (lf 7852597305)) (node (node (lf 112709673787525) (lf 918817891968090136) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488486564) (lf 96766418878476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535523123217) (lf 3457325)) (node (node (lf 46731190542357) (lf 6715389554328785485864) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 96768163708966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14832804045) (lf 878285499884830736)) (node (node (lf 1286173) (lf 98967723868206) (lf 1286173) (lf 1286173)) (lf 101716906541208) (lf 16040911015) (lf 12214255651))) (node (node (node (lf 11208351879) (lf 112159850332176) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289447) (lf 13422559304) (lf 128104984289447) (lf 128104984289447)) (lf 57729259970569) (lf 3162371)) (node (node (lf 5301723147) (lf 6715371533333206204444) (lf 5301723147) (lf 5301723147)) (node (lf 97318524477583) (lf 91269531746326) (lf 97318524477583) (lf 97318524477583)) (lf 16309215443) (lf 3473729)) (node (node (lf 99516071190661) (lf 954855485616947240) (lf 99516071190661) (lf 99516071190661)) (lf 9002857884217955877012) (lf 1585320401457348688) (lf 89620398735384)) (node (node (lf 319523) (lf 95663954706478) (lf 319523) (lf 319523)) (lf 4362575901) (lf 15906726091) (lf 954875284275494988)))) (node (node (node (node (lf 1204359) (lf 684626312492679184) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 7896125296833490157620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11806208975238779568176) (lf 16040943791)) (node (node (lf 110511187435657) (lf 7379454317788934766616) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611234443) (lf 6124994647185017716744) (lf 11611234443) (lf 11611234443)) (lf 114912724082885) (lf 3211543)) (node (node (lf 44533509398541) (lf 810733701276532764) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416605737) (lf 101166881374256) (lf 35737416605737) (lf 35737416605737)) (lf 12618104422856248672278) (lf 3408215)) (node (node (lf 100615582834835) (lf 7822230229749414133804) (lf 100615582834835) (lf 100615582834835)) (lf 9076653869361651826838) (lf 8929278100447367282850) (lf 10940022812))) (node (node (node (lf 2483200005) (lf 92368640737296) (lf 2483200005) (lf 2483200005)) (node (lf 127005875298439) (lf 112162400469046) (lf 127005875298439) (lf 127005875298439)) (lf 97926681079912863791333380) (lf 16443547829)) (node (node (lf 42334217707533) (lf 7527082313574408159256) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238059478307651596) (lf 96766150443016) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 61028331806735) (lf 3522847)) (node (node (lf 3422724115) (lf 7822338307344378200092) (lf 3422724115) (lf 3422724115)) (node (lf 12148170899) (lf 1622086) (lf 12148170899) (lf 12148170899)) (lf 1810635) (lf 3244397)) (node (node (lf 31337759285257) (lf 918828888426643500) (lf 31337759285257) (lf 31337759285257)) (lf 3825639449) (lf 7986815079) (lf 95668451000366))) (node (node (node (lf 4764803079) (lf 810727102998806544) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128485) (lf 116553870327872) (lf 57727649128485) (lf 57727649128485)) (lf 127008023060679) (lf 2007261)) (node (node (lf 95118293049477) (lf 10201071640) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 101164599672846) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 53331750363153) (lf 3391797)) (node (node (lf 46731190509573) (lf 94569274638376) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025331) (lf 130855172161606) (lf 134702591025331) (lf 134702591025331)) (lf 14832738461) (lf 89619861864464)) (node (node (lf 1279072875734867988) (lf 918829986595995694) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 516147) (lf 1908841) (lf 112163272884288))) (node (node (node (lf 13356032135) (lf 117657408552976) (lf 13356032135) (lf 13356032135)) (node (lf 101716705222821) (lf 7896161338824648720460) (lf 101716705222821) (lf 101716705222821)) (lf 1044949476249747652) (lf 3260675)) (node (node (lf 96216999387275) (lf 92369446043676) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971431) (lf 130851950936086) (lf 131403384971431) (lf 131403384971431)) (lf 64327135043605) (lf 3195205)) (node (node (lf 117108525670533) (lf 918826688195428392) (lf 117108525670533) (lf 117108525670533)) (lf 65424767508519) (lf 876647) (lf 89620398997528)) (node (node (lf 1466531) (lf 963865984212058158) (lf 1466531) (lf 1466531)) (lf 12685058221) (lf 1071986469458493610) (lf 10939531342)))) (node (node (node (node (lf 1335435) (lf 6198808649475800924176) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 954862083492184116) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1441187618913452080) (lf 16577896691)) (node (node (lf 7379382255801213173892) (lf 6715389545532692463640) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15771984011) (lf 96766150443016) (lf 15771984011) (lf 15771984011)) (lf 130305886871693) (lf 3424537)) (node (node (lf 97316511015049) (lf 7822239228152575868956) (lf 97316511015049) (lf 97316511015049)) (node (lf 11215841098488869093392) (lf 129754184122416) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1108003719927611542) (lf 3391835)) (node (node (lf 118209782161559) (lf 7527091331768779194412) (lf 118209782161559) (lf 118209782161559)) (lf 31339772813337) (lf 7315693605) (lf 783718705078321192))) (node (node (node (lf 10000343173) (lf 7527046280379342618640) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 12214452278) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 112713432342661) (lf 2023543)) (node (node (lf 86321394720907) (lf 819738699360550936) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739125925) (lf 82472767504396) (lf 130303739125925) (lf 130303739125925)) (lf 100948774286038799349235726) (lf 3260709)) (node (node (lf 14161191059) (lf 963856087936253980) (lf 14161191059) (lf 14161191059)) (node (lf 16308920467) (lf 1949806) (lf 16308920467) (lf 16308920467)) (lf 122060556353738) (lf 3277173)) (node (node (lf 1261038683667202056) (lf 11543363628) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 3825541145) (lf 7986798663) (lf 13087653934))) (node (node (node (lf 2617434119) (lf 7822239221555506102288) (lf 2617434119) (lf 2617434119)) (node (lf 31339370061833) (lf 116554675683392) (lf 31339370061833) (lf 31339370061833)) (lf 1035937878814244998) (lf 134156258083004)) (node (node (lf 6346382602072256233604) (lf 83569326800920) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026184060943) (lf 130851414065166) (lf 61026184060943) (lf 61026184060943)) (lf 14027391120) (lf 3424567)) (node (node (lf 99516071190675) (lf 7379508369780556333096) (lf 99516071190675) (lf 99516071190675)) (lf 101716973625493) (lf 6510338127) (lf 10939924496)) (node (node (lf 120958896808084) (lf 95663954591790) (lf 120958896808084) (lf 120958896808084)) (lf 1548459) (lf 128108474212521) (lf 13087014976))) (node (node (node (lf 79790579942186610048679940) (lf 6715317487938654404632) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716705222793) (lf 13690994764) (lf 101716705222793) (lf 101716705222793)) (lf 1663051) (lf 3514795)) (node (node (lf 95667176464522) (lf 774704903049543708) (lf 95667176464522) (lf 95667176464522)) (node (lf 8781505959783715651750) (lf 101165136543766) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12544308438262509764628) (lf 3162439)) (node (node (lf 7822122132367603810436) (lf 954855486422417448) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 93694038668630720082395158) (lf 1876163) (lf 13087473688)) (node (node (lf 88255274414891845003001860) (lf 7379517383576880857140) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1548461) (lf 13429720636300764741676) (lf 14228414548)))) (node (node (node (node (lf 7158066364012550996100) (lf 702640711002193936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 900819985864589366) (lf 96218610196615) (lf 96218610196615)) (lf 680003) (lf 1108019665060905138)) (node (node (lf 9597722763) (lf 94568200896536) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416811) (lf 129751499767816) (lf 59926672416811) (lf 59926672416811)) (lf 8707854109071898132676) (lf 3440925)) (node (node (lf 114910844559501) (lf 85767141982236) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318390276241) (lf 108863999754296) (lf 97318390276241) (lf 97318390276241)) (lf 761939) (lf 3440993)) (node (node (lf 963853893275631750) (lf 94563235004460) (lf 963853893275631750) (lf 963853893275631750)) (lf 4362543159) (lf 15906709733) (lf 13087604776))) (node (node (node (lf 11074117765) (lf 6641611572038928285712) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 12214599734) (lf 22542605918217) (lf 22542605918217)) (lf 7822338331541218279556) (lf 16577781975)) (node (node (lf 112710479093899) (lf 7822239225953552613400) (lf 112710479093899) (lf 112710479093899)) (node (lf 130304007577741) (lf 101164465455116) (lf 130304007577741) (lf 130304007577741)) (lf 44535523156041) (lf 3227943)) (node (node (lf 1220629) (lf 116558702215196) (lf 1220629) (lf 1220629)) (node (lf 64324987412517) (lf 8560036937906308562980) (lf 64324987412517) (lf 64324987412517)) (lf 6510321693) (lf 3187075)) (node (node (lf 101165338640532) (lf 11543511084) (lf 101165338640532) (lf 101165338640532)) (lf 101716973658265) (lf 16577798375) (lf 12080930868))) (node (node (node (lf 10134560903) (lf 79170072215568) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824421) (lf 112163608428616) (lf 97318121824421) (lf 97318121824421)) (lf 44535120453641) (lf 1958111)) (node (node (lf 7527046286980976582788) (lf 963853889584152600) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 97318524510375) (lf 96766955749396) (lf 97318524510375) (lf 97318524510375)) (lf 5839151123) (lf 3350935)) (node (node (lf 117110136283283) (lf 819747496393097256) (lf 117110136283283) (lf 117110136283283)) (lf 6936804533563976614036) (lf 1827031) (lf 774708756306296856)) (node (node (lf 157236471185422) (lf 918829987938271278) (lf 157236471185422) (lf 157236471185422)) (lf 104466222563498) (lf 128108407095464) (lf 918844288233209928))) (node (node (node (lf 92918464454791) (lf 7822122132363240767512) (lf 92918464454791) (lf 92918464454791)) (node (lf 6789194545579406164104) (lf 786510) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1053954476615417994) (lf 3293449)) (node (node (lf 9346855575561) (lf 783712101364776988) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959233624260750) (lf 101166076067876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1098999269653364884) (lf 3440973)) (node (node (lf 1237015) (lf 11275075624) (lf 1237015) (lf 1237015)) (lf 135801968418983) (lf 1892547) (lf 810737553593761820)) (node (node (lf 125905692598437) (lf 100067638165556) (lf 125905692598437) (lf 125905692598437)) (lf 4362592303) (lf 130307900154029) (lf 1335392))))))
set_option maxRecDepth 524288 in
private def p19522 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a3435b452f8b62174a254c5b1049a0862251c4a30a5e12a2365c2f30b8e2e9a225c5650ce21c7202ac05508960b5c365473d865a0d7a39ac33517c51bc614a858e8b2b13e4222402d8b2a027401682a7016a1bc4217472988120f7a392c74107891bf634e8b528ba7174c37e472382be04f2336c88f030a25b2076c66d01d91a1e42783ab10bd19b6343866c8e2f11f40524715880e2e42380c3dd0721174e39485d2892b028424a84248dfb014c16985b104311bb605b801e8c4b14fc2b241e583ca189211bc1eb046d177e2ef8b388b6f10842db444d8836113206fc4c101bd10ce2a38b9283eb07940fa41f983ca07e20fbc1e503ed106620c8432842f0e545c241e783ce085a10cc1e704311abe37686ae8d4b1bb4352468b8dda1a2a36fc7250e451a6639286988bd71b7c2f546fb8e6a1c0236ec7350df51b0e39a86c28d131cd434446d18e7a1b42338c7430ce119be3a1866e8db71d0c37e45298e8a14a236ac7450da9199e39f86668a531c5429446718e2e14a21e8c6dd07a119be36d83d0800319bc000466d8cda0002333c667000117ae3388000889701542254425884a17aa5d4c55d178d2e260338bb8853307b414c423383d608ca23fc42508fd08460f48210841f07a4107420d83d20832118c1eb046110fe210843e888b1084222433983de0ce2220c421088110f6210843c870b01ac1c24b758a9a2e22235c3dd07b60e22167c2f317750b2616483d7059d06fe09f81be88af11ac22b4b6d8b8a115a3a0c40716e90e160f5838517511ce62a78b6c8e631c74383c7430e0d1cb65c0840c8863106421845d38b22174a28cc1e70a3101be037838c80d301a422c47118e821cb235dc7390e610c5e35d83168db31d1436c83d0889716cc259844a8df3160c309450583d61c42280c5010a5a1412221c42108851b2e07686870df107562a581d48d771b2c35d43838b86176a1bfc37f07060f7a5fdc5bf0bb508d60f582348e57102c1ef47198832009c21846ef8bca184a340c69d0d5119f614a83de8b7319f4377421b83ce16e41ba821a8b9b1a0436f872b0ba5146616a82188a2f145c298851880df01bc2e6467f89c214522dbc6170b52163a226c5b70a1611321c7c7190cfd0e361c683d9071d1a1e39c868697f3001c001819c8e67000c0cf46918e661a421b4c20102e60d961b483d506c91c460378710835f05942a584fe83472c8c0d78ae28343068c00781a096072fe45fd8b0304a22c925fdc25504b62bfa5fcca9d1532094c5494bf7880215645e04bf595c62c8c0d58aec97e704cc0ba4b6d802a02fc5b646c78e6a1b1a5f8c09f01ad2fbe203838697db04cc0cf4beb826605ea5f4c17106c52f9e04f80da8daf1cf436b4be5813e03625f1c4e30c3d2f8604f80f497bf07b4147801e8def013c37b473785a2184a225c41b089518962cd81f90c4a1adc399873697bb0cb41ef4bdb83d6171c2c74bd996ca19ea5ebc0790d671acc33ec7410cf91ca65b287288d971cfc36546f78836112c03c86f70e7e19ea5eac28d0c251c2639e870897a716f42ed4bd1899229f25e7c3a5076a287a560c3ff081d1cee1f384108ce719cc39d442f883210ba409c73f0ded093e409824f161a08ec581424f849e091c57d481395fa2c541208b06901b204c0c5880c8d0b1a1435a4ab39566043c0808ad095672acc0848ac0979b04cc0bb40df88f214f424540dd81ba001406f4bcb899a04425e0cbc10ac912862a3843509412f26201818303c12f1e20280eb03c52f1631686270b1d2f0e2b38bc188262efe39187250dd12ef6287817d8de61aaa0bcc179000e05f2335c67d0cd3000433586688bd717ac23f46978e7a1a5a5ddc40b0cc92ee605182ed01e52ede19a83de976b0cb41c44bb3808a05ea5d8c4e10a6d2ebe3a086b285cb0b9416f83de88ab108c22a44578846115a2e6c4230b9919e635785670cf21c9a5d0c5590aba26d2353cba10d4d2eb625b86750d592eae2d38606846f08dc2e385cb0cc917362e684569753172c11a4ba783d608da5d2c13903392e8e146831905f52e863a2871a973f05bc0ae801e882f152c20b4b9d8a8e13f222cc42308b11bc637886858e721a12381c7450e051a36399868c8e5f1ce43974b9b8c0a26fa388c5cd04691c363a2870c8e0b1a7438e46758cea1c12362c7430d891bce33987108d731bcc38c86b896b3153c5ac4b998da21cf434f4b978aa20fe40ec4647851a0bda2efcb330c8e2c8a2eec5dd0ae2177a5cac075152d2e4e0b9843b0a092e461c88b8f87ba0bfa5c6c1ed03de0f7a5c5c28d05952e261fb86050cad2e1e03280f4970b0ff45b54b838cea1a240884b818dc61a763a1869c96ff07ec1f782c48d9f1d0c3674b7d884a109c29b4b7b89ba13ca5bcc4dd0a1d2dde069820505992dd61968b73851a0fbc1ef4b7187e2058c0eb4b6f87de0b3416581fb06492db60ec81d507e205ea5b5c32b06f12da62ae81e296cf05ac0e246b18d622d9639f86ba81f32cdc32c8b3a81ef03dc00680f88dd719e437546c98e8a1b225b1c133003d2d8627084fe96bf1b845aec7450d4d2d6e1f782c696b303545abc3f503b11a8e1ff83e7060a104c05586e903a219de33b86a296ab155c2b3441782ca075a20ac417079210525a9c53f07ce073a5a8c559080207822b5c47b093d15a62b5851d0ad1) (ReplayFast.packedGroup 6 0xf7c148861291bf062c46f4cf587ba0f5c1b04a3d9182061451e4cf38662187a3ffc36106c6010c10646998d321ba23f8ca3f073a238a3e2c8030ffe163a161c3ef02e2152c0ed82c306c91e6e197801e85d7102c307861119e60c64175874119621fc43e2879b073603945674cf38816313c3078611051a0fbc16381fb161e1d0465887c507361e6a658c3ef16e62e34198858e86e7151c21a8cb109f50b6e16d837303b933c62a781da98fb31f41b34cc38c82330a677c2f719d60bea676c40b0c8218f4378cb8d0de20f7a51ac0e51469339e1ff8ce6996b100465a4ceb80ce08d2674cb8108292ace5598abd1622040c5664ce787fa272a672c33107bd338e49e8bad14e13386655836699bf0f7c5c682910b1d337607b8cdc86970fbc1a54cdd959a336e07180e513cd33663638bc899af2d7c2064cd580821112669c315061a2542358c6b103ed3346030823096d303945b44ccf862626fa666c2050591332e21a850086970b1c1a583de989f0fbc180830d198a27cc0fd8c4e999305c40ed4cc78c22163a662c31512fd330e31e858e898702bc246c4c30919330614885ee997f156c0f14cbd8802078a65dc3f501aa0b2a65cc0e30306077265bc60f0bdd32d607281e297ff0fc45ff4cb38316156c0f04cb18a6a127a16ec60905b932be1d88414995b0cb46084cab87ba0b32654c2c9059a0a341924ca783e20ab2652c3f103ad313e14682c695231014548452f8aae313a231c4630a5d1ce6002873896f315545bc4685861a1a12618c40918610bf604182fc98cb138461e4c5b8982316a0d4c55b18c9008e01181a8805b04040164c0787d6301a608c3ef1821318e18c8ca4974f0fb4631405b80b62e9a408c05f10212f1e1fa8bc697ff152c5ff444d80b2113224dc5a7093518661aa86188b2b16a42ca468d808e1a32652c40b0c2208843234c638a8a318a651c5450e5a318a650c54508222e046314c9f8a7e0fac2b2870518c132760ec8c5f01b5326e0b781da99330fcc0b5863106c52fbe10e8bee992f0f94189840c992b150c6244bad8a8a2eb2649c32f1815074e06481d2992315640c5850f16a2147c15841d581960752647c18316a118962aa8624977b2ef40f04c8d87b60f4c18f82c699170e6c20a441787e2105a644c55b030a0782643c0e103c52bc62038af0990b2efc2b34c8387ba0f540fd82c698170bdc17d809f1815300e1f78c0306c132062a781d8975b02b40e8449b807e0b0c10844938926126c29b4b658aba2eb40ef4619826a1862254c04d095116560228594813700ec04d4a3380ca03ea39bc50b146516ee2dd805b16ca1cda63fc6430a3531f601f8c7c97f72fec3324c7d8b4e0b0c1064c7b807a035a63cc23f00f131de03380fa8d8f2d7c208445f8d8e1b9a010c45f00410c5e16a83170a31120e24185288d7311b42ee442f8d7210ba63ac5bf0cc931ce42388630d0b0c1441e40b58d0a02d21aec04306b931c607d812280ab027408084b300a92fce0228bf297b717945ed4c6f8842108c2394c6d8af6181a635c205058906a602581a900ed00b6243802c98d315641e64c6788021042632c18503bd116610f822108b1318e05981d098c314fc6034c5f972e00f461b435d86ba311262ec29305f5316e29e848c98b318a4317858e8afb15f42b8863498af11d423885c108b1315629f8c4898a714fc62487050ac9314626485570a7e31243828566989f039426481e3189b1a9c2b4468b8ad204443458726989703440ed43cd83c60ac63538564855b0ac41e682ac98930fb405581d0986f154461b4c4782c60d92622c5ab0421310e2a88b709883087c13f42fd877a088c13f42f985fa0f6c17c41d582ca07520e9c3f103a50c0e181828b055d30fe10e838c9863190c61849f787560e7c4fb4c3d82ca13f261dc195038530e60658b96986f0fe40eb4c3589d204f2619c067046130c60cb838a985f0fa40f983ad0691074e0b181d2985b169c1064c2b8c362e4a614c5ab0b4e195a613c3f9082d123623c848c984b08a45f740b9818a02e2611c28d0636102c17d4c2183f60d7a05cc0b9003d307e18f81fb04fd307629984a4891311e42444c1b8dae1aaa60cc5a90881305e20582f48e17139409e46a58d4a1c2a60ac1fb1822304e32682c6982307ec1b04c0f81922e5a25cc479097130360b583629817019c00f4c09819a0b2a603c145039d30161b38c0387ba0b1a600c4e109f52ffe0b881d697fb061c1bc4bcb88fe14da5e3c0c903b12bc610e82f4955703ac4db4a91815e038c18381e317961a243564a8f95e22a4402d8059151d2a465788aab00ae2a42578c04b009a013c578481183722fb2404c81101d620225dcc03904192d8e0328b62974f16ec10c4b93826a0ce2365c0670d951cde39b82188df315f437c46f7807e0832359c6b303ed186630c83388c1b010c2d5835d041d182e46c84c111c516b62d6804708891096050842485330a641ef45cd8bda0a622d9c5830ae618d22b7c5cd00f114662da8518821b182c2b7860c804316cc010810d09561bda2f7c47b0bdd16c6196838a82a716c40a946838d0602d25c8c5ab041d2e16295851496c315c4106496d87de2e2a447c0cd09451d160b58b608e87064409e41bb80be06ec04d473f8b46083235bc5ad041d1a362d6820c8ba7017c0dd80948b63)) (q (ReplayFast.packedGroup 6 0xed41f3872d12f5334e31c8bbd89ba2e6e2ad8bbc94a70a3418c82c68e4b0f9c0e78bad0a3a2f24468430b87de30dc1ad8cc480eb01d41858cff0e490d4e466835312490c962018a5286170c941854b958a862e524bdc3e719a6150c671430b861633fc39280748ba7154461b835b0cad0c2e1858b1286a7051c52b42eb8ba62c34030839080eb2e6c67f83b705360cec52e807509022dd4302862f164e102c5b9835306aa2bfc5708597005e07e435a872f0bee178c1758b2880eb01d45cd8cff076e29743a0830108162dcc4bd83ef186e0d546624cd387ce338c0e78bad028e2342662c551172e0afc32b4b9b864a01d21cdc39b173625a2655c54307ce2e560a381ce845b08b417f407599561d0407e8cab19a633fc5ca807507363314587407592d2233403a8a26972b0a345ca805d00c20bd267fc12f14b9334e2058caa984b064c6124cc987ba0d4c1634cab86162c3c65583b799fe25a41db88cc99570c2c07e812f13ae038c690430b99a625a418589d6982b0bd400c8bda97f72d7465c489187de08144484bd3801600740bb4b9b87460edc46040ad815a0732529c69b16ba2da45294b9587de2c34635809496330cb41c342d985b22c62586c03501292bee02f819c87432f4c5fd407580ea0e8454c4a95952a09441248afa952b2a5411e8a92953b2c34125824915392c36586825b15290c9607e832497070e944664adb85f60bd42e38ac780c208d2557cac7155e03fc56d4a81844a0e22476c40b11d926e6194836692c3238c5ca897e9123033c16243b18a9633221cdc39b07620e744b0439b91820e6c44849af882a104c1f38883073a246247dc6430cc917e637084148beb0f9c1f288fa891b123453f456d8bf215b42fa498392320f9c68b497b935e25124a6c16b06c925061f78cab06bd23b6308860f196104be621812e8d471054209839f07ca26620a9c0e5170504be09783bb065a1a8c07e8c310e82333c0a988fb12820f94200855b08261b845ae81e102fe2fbc193897b11d9054e09786a30e820cb41dd8ccf1932101c4a6821d0712196c32083e7065a0eec1f98407171a0f7c14a8d2b07ce0fcc4dc898302a60d8a4a6c3e7199e03f41938b0f076625344bb8d2b192925461d9897e8d4704bc4a2895107760cb464c89f3137e1a8c542495187760cb46188c9907e625142008cf907ce104c37086e316ba1a744a881fb06be04fc0e7854313d632fc540495199f203f4192895112f70ecc587495192f6254258ac64f02a72df462c412f825e054c4a280fd077e2e6c1938393198a1054371869d07ce26e41df8cc507260c0c4d7897f1a76299c2ee85d116292e6e4a2828d07260efc66284150dc61a741f3829b07e60e4c4d78b9b16ea18c41ac8d3c82a7054c6a08c14994f08041af4c15999e105460a86e2937304fc0b581cf0396150c05589b8982b1b1434e83f3199e26fc4a283030156260c318816b194d26be1f38a3f14ee0ff43968bac82a704bc14683ef02a60c046628c4f18c630542fe860306621f120a9c945051a0fbc07e8153161e34346318b7f182a320c0f783310c0a17f432686030b1e346c00c80d882a70f9c205828d0632343420a86e30d3a2eb45b983ef053629dc5cd8b750c620d4c69e412f825e054a181c9bf192a2a120a9c153128a27cc67c8ce7072634dc371869d07ce1b141df8302930715342a489ae86072eb41f989bf12fe29dc0558c950606153454285f11a69054e07e832319f2349c67c8ce707ce104c371869d0d8a054c4ef854d1305054e6738cf907ce104c371869d0dc2350c1cf8999192a0a2c0a98a389a8703f41918b0e93070fcc4c180ab192a072c4f5813f0c62329e32b83650be2329a0a9c1530db134ee3188cca82a70ca464c412f81fa34ec1df832519f225141c984150dc61a743708ce7034e0f9c5d68a7707de0a6c19d8b750c0a0d641ad82c705922c5c57e8adf0512029c2cb802f0db207440fc812f0a86054a6a0c39f147d34ee69d89449a7f339c67c83e708261b8c34e86e107de2dd430286311a7a0a241ee835f027e073c2a189eb05b628e269dcce719f20f9c20986e30d3a34ec0fd8d3f07ce33e420986e30d3a2eb453b4d3f87de2dd430286311a7e34f616680a71a7a074269fc3dd06be04fc0e78d3d8a862a1269dccf901fa34341928b0e8d47150c3514d3982ce0d7a16dc0e305b534de2068c9707ce23ea4d7c3e719c62eb464a89ae9a3303f468c45ad8b5a2c7269ac6310cad34ce2008b689a630a4c1ef4d2f832a114428b4c9387b20f7464949b5974226d2696c52d0a6a129a695c4011a1134a60f7879a9a4f24641cf8b0e983b14ac60e4d2585220f7a16dcb5d0d920b6c36c409980ba0262678c0d519e1348e371841297072e0c3564d2181ee2b324bdccbf12f506be27081ae9a3f10140f14d1d865e2dca68dc20502ce0d92143c28100c20a1a65fc0e3080a32fa68cc0f719b62b3a68bc919175a28b24efc905175a277a68ac905042a23b2689c06b046534460ad816d003d343e2ae8bc89a1b0ecc1cf89609a170f7417b4d099702104a683cb5f0825341620083b50d8e3222681c40101ca15746808412996b1a342804be987e22fa24daccb5136934065af81e299ff0ecc1da88908bcb17941634cfd87de0f741a882c499f71b845ae8ba914fd33e618689f299ef) (ReplayFast.packedGroup 6 0x5060a0814d0bd50abe14e83d0855b0ccc1ef4289954614d4250426387d6150c0a881ce84330ff42084193880632ca097c0470d6d01d60c5855b06f2306c0f0401997320d1a006c0fd00ea17341f9800d065a101c00c8551186e310c5cb8c5f07be0a4c64e812f07720d6c4608657064e180410c82eb12c104be1f980190aa217340068407065a04bc10e838903260d8410182188327101c196821d04c60e22097c0fd00ea0064621812e8033003403a80fd00320ee42c18327162500662e6800d080e0cb41f9801903262fbc10e838904c60d8c1b0820304022f342a4821884c70cb41f9862f0c9e086632d8b7d19d9064e00c80fd00ea04be4608b6e803317341f9800d065a101c00c8bef150204bc0c9818f0fae1f54698801e803303f403a85cd07e600341968407043201d446080fd064e04bc00c8abc84332e0c2de400d80ea00345cb833b0b9a0b4467f86450b06086400c84011a6e1b845ae8b6904c601d44da4263815624e210ccabf157a0f14137826304f209dc11c8ab915762b145868a8880a7009435884a8803326940558924801b0fcc2e68075014e00642a88c370b06102c006835b069a195c1ef85f10512297420086a30dc21b8c5ae86c517a626d2006c00d0902173400c8cff0c8a102c03a8583186e15445568239014e0fcc19d8b0f00a6195c59585f1093212742638a5d163a116c20086a30b321b843718b5d0d8a26d41568033085d014e24083f305a20d541ae864d05ca0f7c57f8b2716120b841718597159e2ca402985e30b6a086435e87110be500362e6801919fe19142058c5f186e0fcc03a80fd01b62f9c14983df069a2b3c51a807519fe191400c8c3702b603f4006819d0b9a102c1f98c5f01b60a4c1ef834d15d62f9c56780e50306235a00ccaad014e33fc1f985cd00ea03f406e854d0b060c9432b85f10c0217ec24e840b003229742fa8401135e1b843718b5d0d3a1b144da8303055e0a241ef834d0a010066205801911a2236c6728b8d17e22f942c7822105fd0c9603a858319fe18c41928401110626ba192c925064a289a556ccff00ea230407e83c515590c9603a89a50c62295c1928c948b7b34c42de4be987ca0aaa5f2c60f198d2f4e1f282ae9763000c0bb430b87e60c2c32b45bd98f616f25a6c03704fd019e17d82f700ce2f82006c00d0006036a263c4c71699006600c800b01ad2e0e46883de9503080469c47f187e618c42a48656898f131c53f46458fe2191201cca8100720d7a5b7c327076e2c3a586c4a90b2600943584aad87360c9c58747f18fe22e0a322c7f1144d160e6678a5c8af7160c2bd864495531384551c4351739131e2638a668b97172c32249df8cb2277a54ec1ed03d60bda540c35f0ada0832529c22105f1277e1778388930713842a3843509f525ee2018b6891b700f401f836491a30f7414980d7007a329a460c97f062226fa453c2fb05ea171c11a489186462c4a441c6e30d3a0c0e1818944885f10bc0fb47ff8a8e2ec22e6c0fd19b603dc56940a38146173201acb0d006a003406b47718c722ff2392c4e90a6d1bde1f284128d4318c45f442dd84260b72335c6ab0d2e06ca2dec56d0dee0d7a2b6c35f0b560d8a1a9c13f186d0c2e1b085a70ffd025602e809485b719ac03d425395522a8c1298aac850f2a7454c8b09049a2c9203ac2db061601d42058b73069a30da03ac3ef061601d416d855106a6195c2fe86031822200c19783d903de0a3418c889107de07ec1628287192616f4658430b85b6297467c856d01fa0c2c66e456d87de0b6c1a9807503f6311c608832d14ba33e43f88cc5161d0a1e05e82bf050e007a1a9c3ef00ea07ec1a9864d14a50d4e16d835314ba1a8467f807507de10245c6856d0ee20ed468c46a194ba33fc3f88d188adb0cb41f78d1a891b16f463a435386b630da16dc94506a617f430182db16ea01d407e856d091a1524350840b18c62dcc658834d084e108428146a187de0a340fd8319058a30441b483d906622f9406c8c15174512362b683530be201d418c83ef051a07ec16280a714ba0b6c5ba8cff12f61a8437d8a770a8a12322b6ca5d07ce0b6c5ba8cff00ea33e42b683930772105467386e10dc628fc5ae869d175a277c65c88d08adb297467c83e705b62dd467f807503f630441b2832d027e339c20986e10dc62d7434e872513050d4e4a2807505b62dd41f786570a9207ec5298cff14ba313c1f3897b0d3a1b8c20a8413072632b467342db8c9a33fc03a81fb07de294c1a9856d07260ee46738c4f082a1b845ae82db1106241465c891885b70fbc03a81fb0c62294c2b683b906a6339c1c98c4f082a1b845ae86e30d3a0f9c16d8b95150227aa16dc3ef00ea07ec67f863114a615b41dc835319ce0e4c62784150dc21b8c34e83e701fa230445388db0a8607440538b6f05120b6a540ccb9147115b61a983ef00ea07ec5298cff189e2a0467389af0ada1b84441890517f62462540c63103f60fbc196840906be34945e98a81003600240bb456d87de01d40fd8a5319c634fc1a9c3ef00ea07ec5298ce3090218c467f823905360cec1a98d2106b62b9456e859703ea1ad4397856c9a4333fc46687d50fae0fbc03a8b23074a289c1968d1b88123494540c409065a18bc62c8cc31501345e5c0841099c729743188cff189e27cc471894507fe))) (q (q (ReplayFast.packedGroup 6 0x109c0ce819f06f6157c28847df880a14ba33dc3ed172916ee5ac84d4889b04fc05381cc80f3176c637404f88461084027402d805a197c2a68b7c805b200c5e7802d0fbe12f4401857f0aee108c210847108de176c0488cc4809f31b4238402d9662108459684230b0a15fc30984d501fa134c5e784270cb2197c59d851116fa013c08c8121023a2b4c5898ac3005a194459a404f88422cb42118b2f179e16142bf8577003a004c54d8c6f009e009c2ed823900f219ec40985bb089a2c2c576821d034931b62bf857708461084636846e8ac714fc2b14cf995162d7c63347c3830606143e14cf7942e1da2678c51f173533be29f83e719611e2e29f853b0f1533b618786f699c71004670cbbf08211c162af8423084e1c1263fc4c10acd1c160cb8c7e8ac7158c38284ea9683153c5be46a583e60c3c5a044f384c61a942794cdf81960ec266ec54f0196076a66dc3f903b533562af851a999f02340de4cc987e60d8a663c421084e18c42a4850280eb0cac1cc863900e92a662a88b7c89df13bc3fd434386862c0254aca95153133163ac84c90fe932e60bf8b5098db024c2ed4bcf98da2f3c5994c6d98da11742108b2c85e310241784cb78abe14da24ec55908061272636c423165d30360a38ae2979f116c2bf85770bb11fb618f81fb05911f862b285570aaa1fb23efc7df09821f8220cc4ef08312e4e2b88c6c943f2c4c54d810515a523163188c0c84b32ccc589825916451c6626584c514d916464bf85d114cd10c60198430889f113c2884317809a091418b44678b22119c38c48b9979e22e41cf88c4940327dc50f839914010d461a88b92996720f4417830f10c532c620085591785096e203825a995b03942648a1684330e7c10c439783062f241cb866a994f0fbc5b98cf69947032c2514c79804a31e254ccaff161208fc54c4ca19a122d4a468c8d11439326e64d88650996219a64dc4cf099a297a64ac54709f52ec60078bb09927060c2018a80981b0cb41dd8c0c9923104463dcbbf0ad131d629f88248bdf17ec2f74c658c0218b432b414d87c60532630c3eb039d313e1fb8cc4815b15140564c3d82d634ea605c54b18792d1e14a8cb689d70fac6304337866e13aa54eca9d181501960328bec956b18e46484aa587da328a16cc3e715490b4e16982d9168d2abe1f681d08bf317e45a84aad974e2652552cd1703a11d0e0ab8742935f038c4d74a8b88023222544c06b17d91cee200873a8c67038c68f449d954a159a084c5590d361a745ae871d03c604242b3444189fe13f431980410881042e5578a891516042c55a443f893a2ab2023c047087d306e1f681ce982b0fcc32b4c059292314c4744bfd8ad22efc20a4bfb802a001c06d4bf186622f8a09bc13702ed2e060f48b8097a7154432b4bb987ba0cb467743b187e20ec2391c4e50e4518ae198862a974b0fb46504b999a22075a5c1c3e703a12e060f682c696df14f429d8a4693bb14f429d89dc8e8713a43a1434f87e615441ef834f0cad1e6e3cd885c8ba70fcc2e94a3d96be1bda497c53f0a7a14ec4974047808e28f25a5c3ef19911f9e29e853b0fcd2d261f98c590cad127e2a6849e957b07a455e4b438ab219e40ef404984020122063c0c7003d2cfe196838788120e1a391c32f0e452cf62d38bb88e870cbc3a14b0d834204f2158c5590562077a315c62b17c52b3e1f78cde88c72c4c5988b0b16662b4c2318b2c958b02440944abd83d609fa55dc405139d2ae61f78c049563169421e4aad8b4a3352553c16700912a26082810115112a9635381e09503156415881e08e531004680425b9986199212ac32d0e51094e4ca885318a6244a128c5550ac90936128825b049a090412a825284b7094412d824b04a50936552824d167909465408aa7047a09441294aa7969208fc5584a8196862cfc1248aa6947b0fbc020804519c1210e1ee83d706cd17e65ae85f88f37210c182883685af2e343cd83de85a70b5c1698b4a80bb019402e81c0946b032c6404a178ab210044efc5670d4e078a02dc24700b526d636381e2935f101463443cd8ab210041e649a5974e2e0437b45898b1215dc31a40198c4600624b0c1850cd6322246fc16503b50e061c08a3c8e23152c63243818306237a09cc38102710de61bc871114110016002800301e924f60a38a169273005c07a4281850209fc04985d8827304e430d833880eb100c03a48fb87ea33c20eec18303b9236e2a583f5019e326a46bc06b1749160e0a2858291a325fc0f989be919b029c5cb48c187562872459c3e3068d220e0a58b7a8d8b0a2c1f4866e867f30dc62f817a85571b14337833f05551f5e1d58a7f08021b1c5b4471186f20ed445946b783162ba2351c3f707bd17ce2a384a70be6129200cc3eb0032098a30fcb750c0a196431f8cc1178903ce00b801101e517d62fe8603198517ce21a84d68b9b188c5bd45bd8c8619fa2dac61d09d20ce2181c5b5060628222dac3ab0732289a275c4eb0c3d160e0a5893c898f0ea468b8c06895307a40f582808033054400c442f83fa034c16443d1830a06ca1bcc3ab075e23321bbc22b05fd0c9620488fa86070e7c4fe42f1843a2bc417c83dd13bd0b861708af085d7077c0bf8c3f17de196468541dd88061b545ae837703ba084c07082f485c30f745f7414d87561042051c2f10145) (ReplayFast.packedGroup 6 0x7bc1ef83f307f21dfc3ad83a90f090cf60728788812f02bc3ca80a701fa07ac004801103d20f4c20380f3067a0c8c13f84a9156611b404b433d814e1de4640879883730c8c56640ff872607ac46680ff167e02ac0bf81970f1a156c055878508020c4c51e81e081ff233405581e90efe03fc19e81b916020d04571433d872607ac0f7838681ff0e4c0f581ef070e2334055877f06860fa40bf81970f1a156c3cf82a905420cf407f8aa10c9a2a7a07fc0fd01fe077c35487a515b22b5433783fb0caa2e323d2c01112711e7e07e801103d2005c3cf434383d20d0a3cfca9301fe03d456447958f4e0c44589823901fa0c9a3bcc79501561de23adc75b01561d7a3c9c6430abe2f8c3998bba8e8b18c43a240698b8201a23c5c8650f07133c262886a8dfb08745da46c7902a132446c460b8c16234a34cc2fb0dfa0bd22f7c4c110d5149e0c583990c72100c5b544d38d8e078222dc32d07760d8a213c60519750d76245852709e10b6e200830d1a0e18ca14ac2950bdd009e0138b9682a72da42648152858718c416187f0853f14f42668cb08263061454040278aa20fe43c5878310b2032c5178a2913360f940eb8a3f0ab2100405387c90f8e1a6438d871d0e4e2d7436d86eb03c6078437b8c6700a20c3c51b84270982039c06f8c5b0cae0a9414f835d168a19bc08e84d3076a04c4549845b004e0b6a34cca3f0a7a156434c4783933628a418983e508021e0c209478b947e2d64517853d178e21645148cad146d1e0e3708b5d16d228da3c0cb5f17511dde1828ac0849b176c126476d8aaa1d923b5c63f0c7601da3b4cbbf0ac905be1fc855102de312a213c5f1147e14f451b85570982159c38e86db119a316a03cc28d00f20c6c17a8b8b084e0b1234cc567098228da27dc4ff17e613ea335c1b70d3210422dcc3c31645167620085198cd60782279cb5d17510b062a1815109e50ade15b82c107bd04360458085003d027e1228518807b12ac086400b813e00f400544318d1a2cf4251407b8b3a01ec2dc84308ecb14ec2b2476389ba1554286475d822a2f9a21fc041087e11142d486568bcf179c050847e8017002c5b1425b8016096a3acc00b17311d560058ace8ea7002c5a44749801634a216bc00b05ad1d1e0058d108beb002c2fa461f8016187a399c00b17c91c2600588ec8de3002c37847058016330a37fc00b15391bf60058bda8ddb002c62c45c380162e7a05cc00b0171163e0058bde88af002c5e240778016163a00fc00b003d012e02581ad00ed018e031845680f70094025807a84db170c1368ac68daf13245aa410988020f9c29f81d10d3a0424691458d875233e20e6c147039916261ee83d706bd031e00580bb018d161600580c30dd915de277888d07562222277c3af076a2552213c00b0b4e2f6a211c0070e65108638c8a5e842f132c2608a64809f0e9c18784148027058c610400b8fba1004401800b0eb214bc3fa400b900615643ee84010842002c29f83e7079a085c5e08219082203840bf830107260ecc00987b70f960b843cf4013900614fc02787e10e362d745d487f480171e4c00585850aee004c61c8a990a562f1c5b886070b120fe432b4421900615640058421084e1ba436f85650a7e13bc6058792809f157c21184270a2605fc027858d042f200c10b87dc8b1b200c3f38b410f15013e21384230abe144c0bf88030fba108402784fd0a72085e2008a80809f002c0b588030fba109c211855f0a2605fc5a886ab0dae144431b800b0e0a013c54c8216809f200c3ee84270846157c289817f16a22d7438d86e100161c142ac8401179e14fc1f38567082212f402789f6842f1f743c082170f0515fe1d98553862a1052277c8030fce30e43c5446f86261bda1bdc3ab19c109d61f38218820b1c2437f4013984e002e40187dd00161e4c13a80131532154c277871b0e3e1c9c5ae86970dd630dc09f81050eda10042974105876a10540db810506f509d600580130e8e1d242a88b7d198a157c2b480550ea902b631b8b788017004c277846f001614fc38e869d189209d43d2876909d61eec66387f1027e181405687ce84eb14fc38e869d0e4e1bac00583e7039e04fc6338cc704e913be662856888df004c3a9874707ce0ed466281a399c615a2005c7770016051c3fd400b801614fc5a9869d0e3a00762ac85648017071c00e800b02ee1da460687d2833b1bf438e4079851a0c6c17d40558d4e2a2a016c3e307521042009cbcf0fca004c22d802d084601e408c811d02422cdc5978b1315a601545614079812215fc2bb85db08461084237401380f2004c00e800b0842196c54c819d163a2df42a4864f02ee2cac2778ae0833b196c54c819d0ed2068c2a48b7c834700740058177033f068c54d419d900609d41f9865b153216342c2857f076a1d741cf853f0eca190c19687e10e3a1a745a9813f162a0d8a009c079033a00b400e8013081219942af819f0b622c8c13ac275076a0ebc3dd42758ed20eac3b1419d803a004c0ce880300f209d426884bd0ed6204c3e18aec9027108c2138cd48ed700b421187690ed61db43b2853d073e33dc58f84b3165109d6210842308e101e613a857f0aee01e21bdccbd0fb909d611c845b01fa00b42118c6f04f209ac13a837b151e2cdc5898a9b16162c0428c8bd918f10dee211801d0026)) (q (ReplayFast.packedGroup 6 0x5f454543cb87ce0ea43968c06867b0f2c19e4585865a0eec618445388a61c3c286429d86360a722c0c7cd0ea230e43c344f7883e106c0c2850c89eb13d428f84f68af3038c07289e880c7172403143d588160f541eb83910cb20bfa263c7f10c6231f2254c32d1991115e0728c4d03bd114e20e841f0ce10fee27185fb003d09ee13d8a9a874b0e7c1d2839911590dc6591837115d90d060aa821a855b2d3c2858af8854f0f645c742a388160c6c32340098012114a14ec00905590a06004866e80170024005425b80121e4a086c0090219093e004876a843700242c240c78012031a0f6c00904b507ae004872883d300243a941e580121d1a0bac0090be903ee004861e81e7002439940d980121c1206bc0090dd902e600485c28157002405c4097801216da03bc00908ad007e00480768037002400f401780ae086a004c00904721d6c00481e903d60fec12740118c2a0792004c00907f6004406b40098f1e1f6c04b80d907f600241408654801303cc1fd80170012006c0f4829d02ea2b7c05580fb054e0b640f6834081f70fec32980fa853b0fec14040f387f603cc140c3f301f700445c640f38caa002400d81750f7e03ec0f481ed054603cc56e41ed87ce1044371869d05b2072c29f81450edd03ce0a2877281b31e7407980d9077a0efc3e087b903da0fec58941ed83d20fec00b87850faa14fc04b8b010f460cac3c283eb05460a740e886d90d3503661fd84c701b21d3a079c0970f3a0fec2c0857903d607a4140878f072603cc1f383fb03d607b420886e116ba1e943f787b30aba078c0708c1681e70e4c3ab83e707f602343bf40978f3a162c04b84010ee1025e20080f307f6025c3a787850f46002400d81e909520ef41dc87670f7205d40a2875f0ca62b923b8c4030f81162e1fd80168b0f0fc451a43fb8af2162c2c085870f8a1fcc3ed87570602155c1fd878f07ce14fc3c687b507fe2f0c3be84c10ee21fa23c6c3fb0fe61f6c3ab8301063610043bec78f0a7e0f9c2ab8ca10efa104c5e1813f0fd21b8c37484bd098a1a7436f87e303a2029c14487650fed0fee06b87ab0eae1fcc06b83fb0aa21f6c1808ba916ba1b8437b8bc70f4d1dc606687708efb1e3c4d287a68ccf0fbc12a41ad835a2a6a32bc969093a257224bc54d0cad04b609680510ccd03b6028809d01d9114e2a584e10a6e30dc5cb85c3092e198422b84530a2119861fc8bd28b1b0d645c845778aae15544b942f5880200b2156c407051a0bd411483f70aee0ab405c457787ee101c1468079976e01e21e9c3e7178107561d582d4832f157c0cb406f80de14f44b8406f87a614ec29f806f11d630e4416406f8cc22d6433083d300de15dc0ea882e8aef18c42bb83c716451086201878c88330f8c2c64217842e10820e6c543039900c60188418832f065c2de47798ab22a423b8c3f70f31027e026809e8d730fcc462427b84f61ae23acc54d18c9179e013891a892f125c2f345ff8bfe3302155c3e90555011e55880468e530fc43ac44ef87b22ee219ec3a50ee101be29c866107f2195c2fd8c6507a614744a7879d105e0f940ea80cb19ba224c1d8813f1a0a13bc4ad83c70b3a25f41cb817f067a1dac013806f0a2d19be2af8bbb052a1daa330c53f11dd0f4e29d853f07a625e447781a717fe0f1c2778b228bf30fe45ba860501aa23ec3068ca887a714f41e98965080214bc4b743d387a614ec4bc43d3912614fc1e988ef09e7059447d43d387a611be264897487a731ec4b5894f06eb100423742d599c21592169c4f30e3507be1fb8605181103ee3d38301002f00440f681ef0d4500463ed872907f60f4c3ab81eb03da00440f480170816198407d82d505a60dd43cb85f90ef10b5639483fb07a61d5c0f581ed03d22b3456b8acb0ef21e7416a85f98cde303c16287a10efa1eb4053879486eb07ac583840b081219743d48b1b0f660dbc1ba85f88f430e4c25447958a8a0b62254c5810af212a43ca8abc8eaf1d5c06cc0d90fb5054e1ca832b116503663d080d901ae054c18687ab88161ed20a9c0d9172e029c06b83fb02a61fca06cc0d90f1d1e660f681e90f3103663ed87a102121f6c3d080fd01b2040e1f384010ab233bc20981031a011e965d487ee8f4316042c585790b0e1f123cfc3e719411d861f58bac8cab0ed41d5876081b3002400b83010f3e195433780d88f3f07b40f483010caa0fdc16247998c0a0b3237ec3b90df91e5604885d88f1b062c669478987ce345c655477f8ab214fc20882d90dc21ba40538b5d0dbe078c2b380e1097a049a3bdc55119b519563ed86550ead1de63da87a7060a1f6a3b4c5590c651d7e56f82a515b91d6e2c085790bb51ca611c85810af207ac0f485db049d19be30283f71701195618987a6898f023455e446d8ab606142ce43879676142c576434387d6131a1a0c53f0f790cf621a8c0081af07b40f783f907bd025e07e8009002e025c56180d707f203ca0dcc769082903ce2048b8c81571e843af81450ef5025e05587a7012e03cc3d58401192e1b845ae8b690f5d03ce05587a701fa0c1c07980e301fa06e2055c7a70156029c1a08b9706790d0620387a701fa0d043298b8c868300440f4801701ea2b241548ad481ff1ca420a40978f4e0e4c07f809706810a9e1538b0505462c5a153c2a9054e2bf21a0c0ab03da) (q (ReplayFast.packedGroup 6 0x13cc52a85170a7e1b5c38d871d16ba1a743b08c6109d604fc55488c712f6065c51045178aae1324072853509c2148429e891d0abe03ec33f851102fe111c5b244f38a26068c02f85170aae132429b853f0dae1c6c38e8b5d0e061a7413180e512f62d0c2798a248a6f155c26489210a76039429ac6d70a5a2d0c38d840302fe157c38181611225145e527891f058314ec131869d0e3a15943118523058113ce0bf84f28a27068c50544f38abe05820d1c05f0346132424a893a899f132450a41a380be125426783e30756068a274c62709af03cc14044cf9216100465680e516d2148429e853b0d5a2424486867509c2077c223855f01f614420b0c643064a058428b444f889e007a25dc05f12750586304844709750216267808510b6217c26284d6810b133c3c5805f099e31d42ac84010ace1c9c375814d18ea15642b387270dd6285c07084011036213c04283e719de03ac16a8161060220fc1d9828d15e2209a267c05f09ae13242678a41092a24a226cc55f0b79127e5af814c892b14fc323448b8a7e11de29d893e86f714fc29d8920835f038c4e840cf8a2a14440ca8b6c818314d424f40bd89921e0c5324085829a09d440d40638e2e030400d405f87ea157c3be805f010a13842a588db09e61c440b281970a6e06bc21481db08ee029c05e87470cfe144c0318451092a07041bd80cf17c20e4c1e08c3507b22e8c245853d10cd122e2f785590ace122c38d8b5d01a9122e2b3871d0e4e1b6c375848b18ce0f8c42644d789ae2cc206ac8411752217a042c05f18860212049c2910595021602f855f09b21dc4274863b0c7e093c30d817d0cc2025c2d585bb0aa20fd406a8475002a024c0428109195113a63c2855f1a5e1454274872c8947135c3c58b30884b0a3439540d581aa1814251416190a62124099c4010299033e1fa801b021205840ed405f80be157c270854b0a6e2d645ff8b57084a0c942dc405f80be157c1fa80cf0c8618ec31f865d0b72186c2a88c370cc207a430c8d24819f033c26c405f87ea2d6426a8551172e10fc61b81330212017c036847109b32d6426c8c9b166114b62ac89de819f145429680ce8f0b06540c8872c8efb2e5c06a84d50eb62cc23bac6650d46171c5ea45b9874a16e23b9c3a507862c823b8c5fd0b6619821aacc3702b6317c5cb828d08162dcc1aa8661189e180c37fc7090dfd1dbe2bc8ad0874b1dc41d2876e8ee30e941da83ab11551dbe45b83af13e91dae1d9830908291cb60848b968a5b145c29684510e5a2d5a0d7c1af0e210dee1fa81630e860dea296c52d17091d9e1dc85b0835f30640d7475f865a0e4238bc71700351d6e26484cd14d91d5e21c8c948e2f163c38b4015802a13a45e54753862a322a041c3bf063207ec0418c408ea31c9c375814c8e8f06543a3437b83b6042605e810883af0f8c1bd856682f70ccc35140cf87ea14b42748b5703ae033c0bd474f8992133452247478322006a2f7c5ef10cd043600d810d18751cce260885e8e5b02f40f5401387ea004a394c58918260d92389c1fb16fe0b243268cf48e0b003c001817a8923124426a4299802a04d414c449b988a126c3304691876a33a46554019879e0062337c22b0de117d61f28bc0873310541da889c858714ec29e8a6e8213033c00d4103950e0b0c4378a5b128614fc0848102858721bc5e88a5b10de0b0c1cc89bd14fa0f9468142c38586109c52d886f14fa29d429e8cac8587296c43787050cde27c42ac8a1705b603fc29d83e307262a0c1618a1a80030634348800089cb13942fa470f98c6186e30185fd003d172e1c08aea87331c3c4de410f86560e6400c41099286043c084437f86fe186c2e5470f8626296a382c9f1061a296a376c3eb03a1040e08181088d0310ac24546798dae1a9c4bd45758c661a0462a4351952a0d4414343a18ab219e43b443518b460e82107c40b051a32ec18c88fb01aa0fd41a882cd0aea3394021820e86a30fd406a88fb07be0d44166412d8aba0e72004c009025903b600480ec828300240a04001801200022f5c0090bd519a600486688d5f2ea4528466f81c603944f24655814e10a424546538aae23521cec39d19b1191e0848103021f04040878a1685d7087417880e105d5002e61b800b172d18f61da8bfc871b0f1c1c6461f876a0b5230ac20706c117e62008305147a2ea2213c28d0bf20c6421345f582ba2a8a20ec43718ad002600488010a7e10722e4c3910b870cd407945bf811e10d426884748b6f0f9c0c5855b09a51656204863d0cc9162e2738cf28b030fd406481da8a731344144416989c210d4551847102d20564228801b018e11f425044f987c60862229c5bf02fa176a068c19501a1111604280d1972e02fc068801a82fb16842cf86608013200420e853b0ff2107429e87eb02fa13843c8841d0a720fe43ac855f0a6e11f423d824f0011107e2a884e10c6205c427f417d82fa1ff220ec41f083a156422541df8aae12da0bec791100205f40ef87f882fb309c0be41df8aaa14ec0ef417d8eea06140be441b8c0a2dd427c888e83bf107c20e844a82fb200420d841f0aaa143438986af02fa114c29e81df0b0203943e8404587f2154421f877b008a165422285a50cc113d60a584f4820b122c08284f088a7107c20d845289eb188c27a44f78c622dd20bec55b09ee) (ReplayFast.packedGroup 6 0x10042f246ef81de0bd6078801a836f14f42ac856505ea06dc2ac871b16ba19265e480268c3303c410f82f8836f06dc2db45f5861e256a0dbc16d05ea06dc38d8b5d16a205fc20383f90bea0cb41ef86430b560bbc3af45f582da0bd438d81b70ab210045ae81e301c201e439386eb005a14f42f28992896b08743808af080f3101c1fa828d019201e20dbc559036e16d20a5c71f0ce61a5c38e87070d9e29644d3814b141506de1f4871b0ab214f452a855f0c8616ac30484b483030f8c1ce414b875e052c0db818103650bd617a85f50ab216d42ac85c68beb05b420382f50ab2190c2d585b50e3618645ae832d07e617d44938b5102fe1d7c17783de8beb15642da87270dd61c7434e871b16ba2e9c2fa89a68c331c9c3758619124e100401689108c331c9c375871d0d3a1c6c5ae853d0d0a17d61928b5085eb05b42fa853d0ab2018c17a856480c7102c68e840b06360a34031896d16b60314103c2070dfd0bd62ac871b16ba2f2439386eb14520bd44ff45f582da17be203831b051a16ac30883f7053a03c42128bb7066608222e3c71b0e3a2d7434e8bc9059516de2ac85b58a7a15922ccc4c11275151e2308b3289d7271c2758906896b1c0c23c84b5088e144426d852883fb171c689413d859207f409e42cb8bce2e9c4cd42098156186c16582c90522163c104801e89fb035c679449b8aae126a0d5c4cd102906760d5819c89a7100c2db44c787e6131a24dc53d18fd0c1e18380fd09f909ee260827a817b02f43c541918eb617ba01fc03f0935004e1df801281a30644068437d86fa235a231c019020510b620386fc806316640184247848e118a125c40109a505b60b68a6d02da10b42da84010aae278430c8ba901d631a45ae83e10dc2107c0168a1082db14f412584c1099a10b40b680190ab2151c41c84010be917961f2861e82db092c26089e90b6a092c21683ff0bca0fe429e84c1076a156464982d5146e0f941f189b7142a03240b6877a8bcb14f4260893b076a15642f2461993c224cc1da83ff0bdb14fc2f2c3e705a916d6305824a8b5f324c013456f81d631a227acba7133d10b612583e9949a130452a43e18a7a0d3e29d8a72864b0f9c5a981ab18cd06de1f483af0c46052c27a86490c960d240db8c2f006610b421585af0add092e1a7824b11461c5c20086470ad20f841f283e307ce1c6c4c089c312022d7400c80c9191e1dec0b689c884970d3c38b824b13620c142da424b8e2e0d3c46985e50802157c00c83f7145e16d4192864308120c24323897107c6092c50845e58ab231345e4434f8bca1c5c2ac853d0ace1cac38d8b5d191e157c4e683250c86102420085590a7a159c39386eb005a1c6c5ae81e102fe271c3af85b10c8e171c1f386130dde241c2f6834e8bcb1c5c39585590a7a159c39386eb0c3217fc200802d0e362d7464781e102fe17944cd86430812264c3b3894e8bcb1c5c29e8a1701d610042ac85670e4e1bac395802d0e362d74647801907ee1794064877b146e05b450a472b91521c5c29e8a170e5303ac46c447f851e0a4423f471793b21c5c5228c4d17511c5e29e871682db1024321855f064a0cb412a816d02b6329c2c785c703361d7a38bc5590ace1c6c5ae870884970c7c125470997522952125c3b903f62ed4112824a8daf101402f46ad990a1042343c305113d1a165d38c07130d19d655689128c8f0ed46484619861232ba2ffc3ff060a1bda2f2c3ff076a0b541f3893a8b7b0f9410c45bb87ca1dda2dcc0ab16fd0c1e4ec8307134d16d631e88d28a8f151c3cd84c1108a0c1441c45478e66217227ec68506262612108c1e50ef5010e1088043007e1dea122cb131616091454d424b8496184a25cc24f0a2910e62a3843909f909ee2ab84b884970a442f2424396162c4c1218b2284932c8c585824b049209ea049c6ef012516ae2af83248ad716245bf40938126184a273c1fb0e5101c62288070827b0b2416581fb03fe0f742c784e70279091e5998b0b048e2c4a29bcb2315360924585424b9666092c58542c58596169c16245138b6a0f7a273c4e70b6a349400f430d88020c3466b876889471da44ec405f81d614b200cc05f10c6128c02f80190a2610f2251c05f0946218a25dc5490e89128e02f80f701a7034c569443d8e9e10de26a8b30835f132452a40d381ca06ba045c3ef16ed017e02f80190a2610f2031c55f0bfa180c384824f1775017e02f843d097600643a18b750c5e021407b84a31a5e018c10280d3086e022c553405f887a017c25d80190c0a2dd43f880f715a620241da8b2306b62094606886c8a6b2fe45e6443d897613542f78b30808f10f42d48046810b1964042406d89c21444036867e897712ec00c84f70976006429a86310fe217f4301855f049e2eec2c580f28a6b03dc3ad84d50edd12ee24a805f097624fc29d8cac8a272dd4317862909ad13ce180868a889f14ec49a41a38a9a07a2042c5ff049d00660d1886309e60f8c00c87270dd60eac6334019810a068c02f8c750032144c2ab84e118fe159c25e83f70a92219c4c184350eb21814313856b0abe03ec22744b78aae11e426084b68a27068c435401980be068c00c85570a2613ca28bc76510d9144e1f18c750756100416a44f38346214200cc82310d2213c131869d0dc61a1c00c814c8347021402f81a30a26))))) (q (q (q (ReplayFast.packedGroup 6 0x130618d8b8a89630f1c37e83c482f70a34203817a87eb11d42e0847084f722f41cf88c883b70fd421241878342076a098c27b0982071c09880550142061c515810314920ff42ac8c93073a0b0c1f283b1019226b2225c51f0905061e2f38187035504c613d84c100aa02840a48a7509861d04098853b16de26ac1f28d04826306142ac856502620ac438d84010e1a291c26e8763089612c452244c389862d7438d83e104a1131e0508a7485bb102433282dd072109ee0508055098229d42638c37027e09ec2b484db08da1d3c42e44db875e0ed450144c7814201542608a75030a155413d8c0f0ad20fa4263820b0495131e1da83e889872a2c55d8c8884f7028402a84c114ea1c6c5ae8a8b14061c7c34b827a88af132422b44c180aa24cc02a80a10986130431244c3833a2922260c71b16ba2a2c52641b9876a06e2254c7f10c6217a41b082b7175512262a486310615120e20186391735119e149801a886f0ea41f1840c88532d7c2dd43538af2211a183c4f5123d076e1d283c315d501e61838c7280ab01e429e80a103b601541a943d787722c621a9c53d0ab20d4c1da85650e4e1bac4de83e518cd0d4e607810285670fdc15940df8a9217c432680df09110cf61fe833d0431076e050807903b614f402ac55500aa1592159c32d1a4a04f20edc19d128506d64d384c314a901e60da8078839b028408141b581fa133421b4171898229f206fc4290a0501e629e807901be16ba0a5c1931329037e06f807907ae14f42aa85650e3605242aa853d14b21374294847914a90526196817107621a841dc84c680f3037c03c853d014205242aa85650e361c745ae869d0e0e04c40c983c90cea052c5d3892682970cb41f988f3039a073c4d0813f0c6212a41b383b91969052649189a30ab20d4a06fc07905660f5c1f48a0b0a7a15542b2871b16ba06a40c283f90e3e19cc34b871d0db61f640a58a5509da11e407480e7075e112c1e881b509b6137c09f814903b61dec2f58621014e1bd4325846701bd0f5e0508a5a856701e429e80a114b615542b2871d0d3a1a14493425b856616220d5c1a115d9060626086d680f301e429e8c93145101e603c87410142060452d413d865a10241dc813c830314f408a89d8827b304406b8641044a2ed203cc53d030204f40d585550aca1c6c5ae886307ae01e20d5c0a1181e21ba09ec1810a7a028409e85550aca1c7434e825b0a7a15542b2871b16ba06ac1ebc0e1035106ae14d81aa827b14f41eb869d027a29420c0c53d0142060424183af09e1120e1d78a06830302840c084eb0906218a278c1151381120e064853d0aaa159438f869709061dea275c9d50ab216d438d8b5d0d5d120e09f83d0830302840c0425b903e301c42541cd89ba07340a3825a8303060429e85550aca045438e869d09d506062db871b0e3a2d7434e853d0302130424141818ab214f40c08ba9090724dc6038a1287af248c6038a0686c70a4c37e41db8a96076c32a850286a72e9c34e871d0b690c961ee83d706c50b2e41a8ba7103d09ee1d7835307a1096e24184f0836f061c31c850e83570a744d34181938a158c481416d98be2fac61b4115880a04c2050c0a1022a234a050c1ab022a06dc00c80a1032218f42b487270dd605b410c83e5136105b642a8313132d02860db8019030205b42a883f9172e32745fd829301421bf419f821189c232da105c3e507c6262a0dbc1ab030204540db83b5181e082c1f283e3132e262c649841f0a7626aa105c40108221b845ae85590c9106de0d58181022a303c4d883e50abe190c1da85590802092c30f817f0a7619fc53941ab822a29320c0c1ab030204540db8821003223d4189863d099224b20dbc19d0357060400c811510ba267448e8c51148906761f3853f0ab210042b282d5033a2a020c0c16d022a06ac0c081150ab206dc00e853f123a245447a840107ca0e720dbc71b16ba2f24517418182da045420581ab051a0c6c1fb8063074a0f7c1948559036e14fc48e8915121210040c041b7803a1c6c38e81dd0d3a245460389f8835717bc0d5853f126506ae00e871b0e3a1c9c5ae869d0dd606ac5a88325126506ae321899d123a0fb433d8c07039e291c501813f0c621fc4216832d07e60d9c12d820b185904f638e849a8273028465b4115836e04540d5801902da156429e85670e3a1c9c34e86eb04f6317c5cb83f90aa2036c5fd8293014232dc270833f0dfa084208ac1b70c1605b408a8139027a005429e85590ace1c9c375871d0d3a0846467889f0b7a0b2a00ac55107f2102c2af86430b560954307829305de00543af819b0436084209ec60b0a7a15642b387270dd6233c200814d116904e629e85590ace179438e41158a7a06dc30585590ace1c9c375816d0816157c146806307ee17bc2898c0f0ee61a8c08a860f0c22196409c813d10f221dc27c8874827b0e9439d88b7115a043c46541398a9201dc27d867e822b0fdc031831b0816157c5dd8c23054618ec31f8c2b027203c408a8ceb0c3604f22f2c69d0b8f227c5d38884853f0c4c1f2829e84f71c9c375871d0d3a09ec5d3880506ea21e213dc80710e6125444c41b7836e00642f2853d0ab213342b387270dd61c6c38185c70b56182413d89b706ea295213dc0e504f5179629e81b70032156441e85e510c51bf62038bdc8bcb) (ReplayFast.packedGroup 6 0xdc63842af8cce0052150c009002a0c04174802d128a0a8415a87f1150a1a4452e41c9950e07a42078185028e2b0c52b81c904950a8600a866700590a765258401053907a6543834312c210144eb41dd8aa219840f4835b0c8208bc235402d854200b452582e9124a151400481a706f228241788a2706560ba4492801506360a34004840b180e077434d402d85420ba417882af143a0cac1fe82a1081600240d38379002a0c6c146802d03ba1b82157c00913fa24645168401055d0bc60a980148547180c31686608543297453b89f3143a0ffc00482af05e10a763c48a7082f3069c0bc82a115c224f4487400b92321e54516400994ba0e04005838d07ce00541fb80cd0c0a13042408401053603f414e89e70f62272c275855d073e09d4151824b0dc21b8c0bf8b5d0d3a078c073833313d6150c5c181cf029e002434143338abe03ea14ec3e7002a033430283330fda343414e8a7e81f703ec33f438d987225121c0c2f10702002a1c5c435111d0e0600a815313e6005430280cd07ce0ccc3f68a7f12a20a72199c3e714fe230414e428989a2106c14442f1928a0ba66078014855303bc62e41598666056438542a182f2160c57041878702061a00ac01514b90a062688ac484bb19645f880f2819f1384150855f0502135c31d8627019d08762688372828b02442688126821f153421683b906920a5460a40158a8226fc1f2801514ee051451f839f07fa30e44a2873b0dc21b8c5ae869d03262a1c1a282a9143a043c542421387fa0e720a2c01514ee150453f89bf07ca15740a2830f12fe084c21b821d143a05fc1d5824a842726fc0a2830f12fe0c042a08a7f0aba0f9447183b519f20ed42008a870c86319c12586e102fe2d7464382e8828b005453b854114fe157420089bf07ca051461c8437128a28741d5840d0dc21b8c3738b5d0d3a1b0c0f181e104c603840bf8a85043a25fc468838d04ba084c1ea865f0cb61c520a2c401002a29dc2a089bf07ca238c1da840d0dc22d746448a87068a16ac3218a1d028a0bc216cc6311305072e2a68c15034618bc30881ec828b100420686e116ba1b8c20381a7028a0f2c0e5851d0652078c0f080e102fe0b641c582e9078d10e62c986b2886f15341dd832d052a3054185834908590a56205862f05290f561ea840b0eb20ea42e48bba88531be42ca40cf9306033a1a2c3450bf6180426b824f0c52162a1a2c54d182a2d1c0d1862f0c220a02154c55f09c20aac09f81cf0a3a07840bf82a8855713842a684ff087213a2154c67f0c76135c150c62d0ead00060a1800083971b3c34e81cb068a0d1c15482a105550a5631483a901e62ed414a822b01ad104639a80f2843b0ef410e42858bba2c9213fc7590a9a183c30880f300ee138c32f84970926140a10ec08d043a0c7461f828504fe168c1d4440f8ab6157453d43a98cb20a5406c438d8b9e16fc2c843498bf6180406c4343876a11b2181c4d116da146a162c3df05de0e42096c601034502ce14585ff08be2fa200ac4810016005420089bf147e0f940968a7e802b02cc2008481001626fc53f8a1d07ca0ed42088d05174a1b84543894516ba00545d489f2854727bc14e8a7a8167120400582a307c610041818545028a301c34d8b5d058a02cc51f430385460f8c240800b0752100420886e116ba179c6878a7e858b2e845e4899885471004240800b055e0a8c240800b0752069c16285ab0c860bc620083e308221b845ae833b137e251453f80430aba092c0f1817f01c20b6417483c70d4a25fa174c40709690b66174831d0719010e1fc85511852010a162c4810016106454342af8a8a0d0a151c481001627cc1518305137d0a8e2008cfb086d0a763c08c6684130f641ee83310d31081e2148ba88017002c53b41fd863a13ea059c54501662abc34f86d10cee0e541958345055e2a92005c00b14b905ee1fb828d058e2e2c2058d1d040d020e19683f70c82036406b86148017238c0058c0f128a05ec53f855d02a628fc2058083058905ee60783031289054e205831b051a0fdc14e80f102f62edc104822b0c220a8a061cd250c82035a01fc409176a16c40fe86648017238c53f85410aba100420589bf07ca002c4a2854501662e9c34d869d16ba1b8c4d282d9043212fc180839309e9002e20089bf07ca15445cb8c37018602dc5b88c27014e04fc1a08a1d150a01f407883ab0c46002c51f81530d9a1b4c36786d50df61b8c29382f1097e2a1c533897f0e8e14a2005cb970aa22dc401f8c37068226fc0058301061e0bf44bf400b8aa22dc450e8c37027e10044df83e5081e1b8c367834911a20ef4005454193e629fc2fc89be8a53087c038451582ae059c00d444d82fe038428a865918450b1618d828d08020fdc1f384110f2a092c26986e3014e05fc543869d17160b142af80630bfa287412782630cfe2a12181ca7f0a8a27cc5d486a916ba1a7437089f308020fdc1f3841318ce1dac1808393075625fc2268a1c81070c6c14683031a1a347404185b889f70ef417044f592fe0bac51f44f1863e07ec1df856a89d7134c4e544df87ee0c7c1df844c89bb0d94326894089a70e7c26944db831621da261c2c9040b081400d44bf861e0ecc20742f18a8211e425f868084371a1c467400b986e2e5c18e82f101e2002c10d813517dd1136389844d09cd)) (q (ReplayFast.packedGroup 6 0x14ec3b28bc10e4e0f943758398824731a4076c0eb14a90046621841f0246004418289b7137603ac29d83cc8023107c202855901da2d745d48a7900222362076c6e10e361bdc07641258dee10541da889a8247107c2ac8a5505a6039a08fc1d30b0e0282046c081011a040c00c80790206006425d811f10c621b4202853b079a03ac2ac801917820f9441c411f8ab218cc5ae86e10e36039c1ba80ed8eca26ea073c76514b10236081801900f20c8c0e6855f011a039c076893f10da125452c40ed880a1564081801900f203b4016886281db14ec4d740e78fe21ffc16c8491017a2c42046c103003201e45ff8559011a14ec4368a59137602ae1f282da811b15644d7886303722052040c013138d00061f3853f080215643b28081079a0b54540871d01d2039c1cf869d00020742040c53f0802156438d871d16ba1a745a881e316a62e0c0a7814301d900a614b80d68003073c0148000802702ac2ac80810026310c4ec89f1120e100429f86250bda2a0438e8393076605fc34e895316a6023409f81c080271564040810313b2211c2008495120e047c2b28a810e4e062c37580270afe0dd419689530026261208fc51f0a7602d44f68149004d02d60c584828157020425d80ab13ba16142ac85650e4e1bac62189d9139a09d448340ab8b0a12ec2ac89d913da2734200853b073e17b416a890707ca2d644c24081938e02ac0408587016a276208ec3e50a762fda05ac0b5115103660fd8239053612043028b351602165c0fa86b50e5e17dc2f085e3034604f459b85c5034219641c38b2e816b067448340ab81ee0d4c569409d8c3a0ce2049c1b7103902262e388d2810b2214629889e81071cfc54a4081826222a2032c0a111c1018e1f3853f07fe187c2f6839f1185011e18288fc807f1554329403780f22242016cc7500162f041f288188057132449d401587ca21ca008c53b0371003e36f876c801714fc1e940098112020400d4003802a0fdc0018009019a18142608b75034e00443f68037076e002c00782c90b1a2c3a005c009034e005400180cd0c0a00443f683b707ee130401b87f10a9a00b41e2803f0b02002c0158b0909a230cc6688124807f00240d380150006033430280110fda00b41e283b707ee130401b87f1146a002c5d88231161100b600481a7002a000c066860500222dd4317833b07ee1304240829b01fa1024016835b06b20b34148828f01b2011c3af8c77007d011e00a8003019a18141fb82cd051e1304240829b01fa28cc01fcb01166a2b0c5718ad3005e165c04e80b503f100b63f683f7098200b412d8666805b10241fb860d059a0a44041803f0b6211ac2af8a88802300240d3837900220f1c00a80030c0a00241fb8a3502f200ac268838a8057164414240118012069c00a800307ee18142a680cd16ea0c7c21781ef05920f6c14881ff0056004403b8187010a13842af86650b8a1442008c0cd098215f431a80930c2e0044332402b802a000c0668605063e0b240ff81ef051e0a441ed83dd085e0fdc5ba84c10a9a03640158077044a11ac1c882731466048a015c635085200462998c1d094e1344221400f818a3332005c1a7076e003c00582151a2a25a43488976801f275c48289eb19ce1e22005ca2719ce011a001c02d0006002c00481a7002a0c6c14683f70816018c3228065078a0d2c672870e801700240d3800300160e6c1e28065005a0cec00a829b006e2c3c00784ed0c621fc459585fd0c060af415f824f15fe2afc59d802b002101960d085ca801f00240d382e90006002c1cd83c5006e2c3c016801507ee003c59380ab00ca047415d811f06ca2c843278485087e2c7208ecabf09ba121c2d640ab834e14d452e8aeb0802060c023c9190f1228e2007c003005a00240d380150c9a0af409b814706c9002e00a831f005a07ec1fb800b0a9218c43f8800f06ce0f641ee8331065e2dfc30d80ab044e01fc141848d0baa14c4220400f802a00b400587f10012069c0018645027e057c007834d008e0ae405586a30cc6197403681a70c8a07a2023c02d027e005418f854900122dfc23f821103d1003e3f88631063e1c4c60880ab066201fc30d8227183d002e00481a705d2000c3228015063e00b40fd83f7001e19345a586290c5e1fb464682c7014e03140058755030605d41ad811d008e12342af81aa823b089c11b858f0a62157c586400f8012069c17480030c8a005418f802d03f60a6c07e8199180630543f68c83191a2ae429580a7018a14d40bb800f046e011c13e848d0016060c5748ae7151a0c5c6538aee8017289c200800a808f005418f802d03f60a0c089811d0122011c1234199802a0c7c01681fb000600240d383f70bfa180c09b8aed034214d42af824f0b160d9c30d83d9065e0df42468afb050505d61fb84e7028f14d45754137800600240c18a3e800700b400a8741000500de01b8a5c80cb0a74498403793e60c244bf40038012069c204802d065a00541fb82a1055e0a3c00186310fe205d415c82b70e6a0d9c30d817302be006c117875f033620440328122800700240d3802d0812005417482a1055e0acc1db828f052225141968003006e157c32187750ebe066c0cc80ab098500de0d383b703d2051c5424003802a11fc1478009034e251401683f705720adc328864d03920d9c65b81370006) (ReplayFast.packedGroup 6 0xa4c077847d01760292004c4d1001204a409580f1018d009626884a080470aa430c80c7003610ec0b980870091005e002833b004200d400b8037075200940878022804b0cb420383f30cfa1bf411582ef0de207b429884fc804705e41f9803707520cb4203867d0a9a0dac2c382d106761d7c5858423041a2f345808ae306ce00bc326862903962cd407985330b2e008c54d81bb09a2129408d811305f1008e026823f0d62079a00bc005006a03f419d802103422bb4205806104720fcc01b801708b22cbc02c8023164609a4130826b15362c0459980250b2611845eb81f68047116459780230122021c136844316662cb422e88b8804711645978221043e0c7454d802309a2107414080ef0291008e2ec85471171005e19d8021063a2c4c11c81a115da03f41688b0b007a005c54d807f04fa0244043827308aa2ccc2218b01165e016c596859300661ac200bc023002e027c07c402386761af43608baf071e008c571835706b62c0459c859b004a07da01ec33b00420fcc205831d02be0f7c149867d03422bb4585805704720b44591817506da079c35f86bb012601fc048845500362cbc04a811901462cc401e8b36812b0be406b86590355024e1b681ad1185018600280350676008420581a115da0fcc01b83c500c2025459b809305ce0b7c28282e515a62cbc1bf84b316760dc439b409396462c2c1b6809b1662024c08d811708622b4c58084af047a257a049cb2316160db429b809281372c8c585836d02420924049c1ad111501860d08aed020214141c18b2f04b22ccc03084d11662024c59b84ab12e90186336846108ba2a6c596806101350406591824316160db44b14095881603cc1718ce481270bcc1778adb025100de2b885730259001601a833b0042024c193810f034200140818bff15da014c01b4093800a1fc42fd83f30eb218c419d80210816024c1a482550c560974149801f04561d7c5c382f88127001401a81a117fe025457640538aaa1aac5ae86f30e3618942b485650056136c28f8092806b0cec1a28020800b001419d802105a200d42a68345021e06845768101194a06dc10f8b0b00a6060c591405384720cec137827904ee0d6c5808b3315362ce42cd805283070db401341018206061c38d8b5d006f06e40c2804b092a136a01ac327000b0cec0108005068a043c08181a115da00dc0818187006a060a04ac103037200d60c285550109001600281b707e2153c0ec8ca5067600841a28b13006a05e411483570ba62c2c58084990476068c59840358206068457681850316222c0cf88b6800b0cec010840b03820fcc1a283c502062c4c196818707be1c6c5ae8cb3006a03840028095171206a41228892806b2b4c50f8101006a2b0a0e0c33b00420d140bc8103034215545768185010a20320dcc185101906de2a7873903d506c629f853d10f50196098806483570cdc07941a388de20ba0cfc3151965066e23388a683330fb429f81ce831b17542eb801e81131c7434e8088830f1db4312893e83071c9c375871b0daa218c40a833d10b1035e317862901ae03cc52941798a9a0cb414a830a82eb08045a6858882bf0f7419880f305ed052617682d6827b0c6c14683ef18d502d628f853d016a22ea08ac19303162d7438d844b04a1018e36385688097064c45b40218102008402588cf110a125409e881480972ffc20288dd0a761ca4634402180420044040804b026213dc245811480972d6409840299486131452a402180420fcc0088081080a018c196840902920c8c19080fd077200a41dc8409065a141c0af804b02fe108c5e6873d04be0e2431b8bbd11b9012e1dc8b2304722bb41eb825f04ca099c5808a9b1666009421c804a82bf0ee4283818515da108c5e6819f04e21cf20a4c4051626086c6448b5d0e361894023892680c7141c0d08149080a155403181e115022d7429f86e110e617fc43c40638aaa018a0a4c18515d9018e0c584db00c622da014c7f10c620d8412f8389069212a412a40218022020420283f300420c840a48255077200a459f846b02fe18dc6788a8080530ee419683f304be088c112836106be00a40f24149880a009c08e851f0169049609888dc823b2a0401bc18b004d008600880370102008408e813104362c4a08ec3f30292102466e811d0436049429d88dc824b10142aa856518d21c9c07586eb024a232208ec13f080a15542838115030a147c28c8b9b072618dc2d88a89176900860088507006e0fcc04081a1004204c410d86b7004d008628381a1038e2ffc66e80cb027e008410d8af5031622dc45f811d112d00862028555022a0614644851f156e2bd428c86ab16ba2e6c34b86f30e3606c4286856900e6095c2238021097a0ab409386cb15e60dbc2f3408d880a0234634414f899a0e8209bc5991265047e1f3879f19de104c09f82170dc2023c5ae8cb9038102362bc80eb10d5017e1f4805f14a90046040808d002204dc08f4147834e063434786690b0a1f1a09bc13d127604dc07589330a7a0f3209ec4050ab214fc0ce800b079a1594184830501d61c744ba89b711b21a7426f413792762ea40758b5d079a1b8429d85ff127e13dc47e411f8102023400889270a7e101409140118022047c2c381d3027900460088c4314b604dc09ec13111c104de62184050ab2337c4de8a83060a))) (q (q (ReplayFast.packedGroup 6 0x1400386b90001003e37b830f11dd00060078015000a001c000816b0a920fcc31887f10816140427f868d0b4a14c4271884306ce03cc332857b06fe181c153802f086603c43a44023922604544914015800a001c000831d077e05ac31887f119320da44a6832507b20cc4197820301e61a6415482f4801f001425d8006800300140038001077e3264318816b064a003c00a83b1129a0f6412e806704be0a9c02e8be0801f001c3188559000a05ac00083bf1932253419283d90406008c38d800f16ba10045a881e302fe097407081bd05f6099417f400f801e001c00284bb02061ae438d8b5d03260124429400f800e003c38d80238ad2001400f8c3d0179007e0c88568801f001400384bb0d722d74007401d96be0dd200ac3bf0406311a003c0051886001c47e85590a7e159439386eb0e3a1a741f98005002a10041f383cd16a6319c5e080e1027e0e4c180801d065a116c2b686290069007639386eb000e09d44cd4015934e001e0038015127e14ec20083e50ab215945fb83cd05aa2a043938301061e03841c9817f0dd623bc17082190bcd00564938007802a001c20083ed0a7e15642b28bf7079a0b54540872706020c3c070839302fe1bac4bc827505c228ea003c015092a10041f6853f0ab200142b28bf7079a0b54540871b0e3a1c9c180830f01c201441c9817f0e1a1a743758aaf18362e9c05880a9027e050c00e821902fe007c0118a75145e001c4b84023886e333c4b1401f8a0e051a00ec00105c209d442c401594b215643b280150e3a1a745d38005149a296c21b84211451005638e869d174e0d14526400f8296268a003c32d085a00545f74001800a001c1f9801f000205ac3f88631167a210c1b3832707b2140456d803b0b4a026461e825d172613ba000c0051886007463a8005000e0fcc00f82d1034e15642b287270dd6003c283802d0002207c01188168003141c2ac85650e4e1bac38e869d05a200140d38ba7000209d41a2885c8003214c42b874d000100b641a881910761d2c000400f98ea15642b287270dd61c6c5ae886f001e064c429882900471004676401d800a310c2ac801d18a60014019800707e6007c011802d04a6100c297891e803b15640028033000e0fcc00f8345009a24bc39386eb003a15fc01f4033800a001c1f9801f0ab200e4629804d0066040a026c48b0ac900ce38d8b5d0065008e01183b30746094a01cc005000e0fcc00f8103009a1c6c5ae81931335003e081800f00720136312876d11f100e62ac871b0e4e2d743758193003a0ecc129401f865a0eec00f40338326179a00fc0370071001e00280330976310c026837b0ab2159438e869d000e0d1400f4007800a001c01984bb188601341bd83bb0ab2094c2018c6901c2014c1a280dc80a70c9c085404d800a00cc621800707760e4c016c4010ab217b40268819005a0c3c40b404d8ab210042f68005097614bc22785ed0aca0b5439383e50dd600743a988f08093244c6288a22807f265433c899e8067001c0028c43020615541dd8393064e00cc01f811504a500fe2aa84010bda00fc024881d01fe2a5c0838bfc807f064c35586f3156900ce2aa8033180a20aa007c555007e003c1bd8052801f1554200804d009210542f686e9001e245a029c5650e362d740c98252809b10042aa819303162d74540824b0dc214ec1f285531075012618a830f106500fe019895d0842259a019c55500de100454082d5031600ca01ec18b049500ce1f28946800f001420581c3038a2d9c0ab816702c60fcc19380370066001c2af819506a2066c1c282ce80670c9c0bf840b000a068c0198345032a24bc0cd865701c2285a019c17f006500de1968c2506c61452003c1a5000e01ac041403581e6102c33782f8806715a438d8b5d0aee00cc29d8b510cad00ce41688eb18a6252a003cb03050e01ac0d28235000e2d82011c8e7073e23a200fc2cb10b900764a4894704ea2392002c005067600843a080050676008400e831b051a07bc05080170c1600fc00f80c903b633f43bd401f80ca005c0d8801f0acd007619d8021000a1d0400b800508c6007419d802106aa06c4128801f8e362d740c988c2803b001419d80210e82001419d801708c600640d08b5901b22bb41e284db101a2c8c29f827b00a632b40254017800a0cec0108741000a0cec010840b1a3a04c41f7828d09ee18141a2808b041e06840bd8177063212c45fa401582fe02b2002c3f3000a0cec0108131002e101c196801517fe317c61b86fd0cfa056c149801b04520774585864d0c0e05f42d38b3319ea2c041dc8241110e007400f4015800a005200ec131003a0c3c449401f8262227c00e83e517ee14ec092401d8262233a00bc005002a001400b40158262005200bc13100ca02d408e8401080622da00ac1b101120072004c3f508ea176c2d0859f06e50016002833b0042005c66f8009080e0cb41f987f10c621d641a2810f091215642fd8349072618ac00f822b0ebe05fc211820d06ce04fc011853f0066249c2368015049500ce491859d1101008e2b28a810e3a1c7c1e484010d3a1a5c0e7892307a221e2004c01706760084002802f08160fcc3f886310eb20d142fd825d03421c8c004831d078a12241ee8331003e10cc00d80f1045900260d08723067600840178009004617741e285de805f) (ReplayFast.packedGroup 6 0x1c1c375899116f6188433085f118b6015a022c0010416262c4d580398a7600d2016c001131e00fc4c4401d807214f401680150002011420085590039011614f8850805b001c01c802d07ca00540008043184e30dc62f8b97027e029c05b83410e8e0104022853d0069011620085590a7a0f9402283cd17ee0b540708301061e0c141c9839f12b2020417089fa808b10042ac853d07ca00fc5fb82d506020c3c50082fd12ad010661b8b97068201f462f80b70e8e055461380451a5e0434228847108e61d74229826b00e100fe29e84cb085600fc38e85610a4a148c082403f8db61c1c1ae4039805a00540038551008200fc00a83e1000200e450840418002001c021802d002a309c61b8c5f172e02dc1a0874700fa0114200855907ca069c50881c30726092c63386e90dbe0b5429d8b0115362cb42b481f308ca01ea01fc16509c21c443bd80410272036a019c55503a900b60038c27080215641f28001005a14f401981d5143500ce016853d07ca00cc01a83e501020c145fb4033805a14f4019853d00730f9401ac40100b500ce200855907ca00041e68bf715020b54070831302fe062c1c989ff007207f4027402d880215641f28015000200b416181d5141d00b60038015080215641f2802d0066104c5e086e10a7627745ae8ba914d100ce00a830513c100b60e3834f08020f941e68bf715020384189830f02fe062c4b885e703fa219a00ac0150066269a00ac033002a00b401a8862802b00fc00a8033000e03442af871b0e062d740d7855914aa03944bd81611451005601681030e362d740c9803f000e0fe43908689006606bc02381650eb21dec05384a3145229541d480e500fe0054088831112d5011e0168033007e06bc081871b16ba064c000800700861c84344871d0e0e282c2518a2914aa2964072807f0a76173409f877b014e02fc0888301062225ac17e83bd01ea0b8201fc02d0066218a01ac1af0ad100ce0038047006a00cc034802d007d00d6023803500ca01a6000871b0e4e2d7437584011a66015a032c55900ca1b845ae8d330eca26ca032c55902660166000806a80af05344c64047805a001c01983750dd21b7c01f855900660dd437486df0dc22d74699876514f100ce01a802d000e00cc01fc569097a05941fc8759017a139421a8ccb088a00fc23a862707ea17ec0c685da806b00b401985590a2d00ce20080010e4e1bac0a68850805b30e4003400f940e04544fa400780ca14fc019800701c200042ac800f07d214b42b38b4308061c6c38e87030d3a011c02c8035133a265423c84b7032e19c428489a2801f0194019805700661564032800701c200044d38a0b14aa00b425e84c51486023c160800f14b100b61f6853f0a5a159c202871d13b21a740e88263015200b452c400f886a11c423a800f00d1020e29e814e80ff15640bf845680cb249c019c03300ca001a035c765131d0196070853f079901760c781588067156400380e10802078c5ae86e100020534488401d8322075a003c007003a00cc02bc9a714aa31444314033924e0076003801d00021254200855900ae214200ec8fd1276209400e8d32806314f40c040078062156400380330a7e159438d8b5d00a71c244ec4031806614fc2ac80070aca1c7434e8031134e00d65d38a4c806300cc29f85590aca1c7434e800700a6000450589a70dda02a4016ca550a7e15642b2871d0d3a318409f86ed014e14e452184c50fb2120438f86730e421b7438d86d516ba033c52d8527089200d451481410dea00b44b583ad0ba2192c0188468806b03a40c482b08067001c493402d88160c7402e400f811e13440b44007800e003c29f853d1265003e20085590aca1c74393869d0dd6003c0a680010065003e0078034800f014c0008401005a14fc47e8911000e15a425e80651256023c21a83f508ea173c1d5814d0dca19cc3258621043a325430083fa80cb14fc262893a805b10042ac85650e4e1bac0a68001122200b44c94061880a03ac262852c80bb0ef4175405380a62964029837b000215642b2871d0d3a01741318a0a80bb014c493405b8ab2075201ec3950079014e02983e70a7e10042ac85ed150215941c9817f0e3a1a740df81ce809f17d44c9400788021c6c3938b5d0dd62d4427c804f0dee05fc003405380a600d202cc0591342098c4c34059974e06645238151140500ce019899280a710042ac805300af0eac2f640538916003a028c409072100b62ac853f08022a040bf800b0bda00b4187808112b607f4024c39f13fd003e200855907c62fdc2b28a8105aa1c9c0bf8395074e1bac003c401000e003c0fe85e6801f003c4724047860e291201fc0c1173900ee6968b9c80730c041708cb2806b0004488402d87fe00b2019cba7142100b6182800a802b0ef461f4007808e241a000c0150676001400384170fe217c435c863107e60004009840502d60044283853f004600b414585ff060a0f9405986e10db207c44dc402d822a23c2003c0070676000400980051886005429d837b11f217fc3708b5d175224d200ac33b0002004400380051886004c202855518d2159407587270dd600542ff891e802b0cec0008007000a310c009840518d203ac47b40078676001c29f80010022189400984050e4e1bac2ff8122800f0cec0008013080a14fc5558c688003)) (q (ReplayFast.packedGroup 6 0x14f402d8034803b011c081874f0ad21c7438d8703022a2d742ac8633003a0a8c1fc80230086288429e805a804701140538425051a102c02e8bb7021203cc11482a700ce0384279401d939e14f402d89d08033003c431804702062dbc128871b0e061c74526805b14a9003e0058b5900b1002e011800b008e040c00c83e3092a003c49940198016011c081804b0045002e01183e3003a017c0058019000e125401c887e8017008c00e83e30206122c005401d80460f8c02f801d0032001c24a804f01ca21f200ec02300be0f8c0818555003a102c24a806107ee0a343028b750eb22d1c31380f3009e00f403b80e106ee179a030c55500c100761d583e3003a0c344834061800e021202fc3ab0096118c00388050ab210042f6404b98ea017a011c023087a218a023c0a10032001a011c02300320162011c0230077249c1608a588047018408188630076148429f8879123e008c00384c901ca00541fb85690eb20ea438d8b3b0e06011a01dc0610206218c128871b0e3a2d7434e803b10f2012c1f58c4918c2074444c813f014e0fdc302827f0be61d645a3853303d900ee0038605035e249c1f58c6103a204fc05385f30076123c598406180c200640038899101e21e445085590ae90186030853f18ea23fc3ef891e80c303dc08182510e362d7406980d480bf0f8c005405b8aaa039400a8479096e14243384059800e233a02bc001000e225445787791015015649988250106241a024c007000222d2023c50b03bd01162a588de8087288c03a8a04806b232401a8a4480831814447403f819a18141fb84c0806715543b2853b0c461cc444140319872004200ec40100ad0046004802d119e0024002802d116a002401688d3001200b4305853d0012001400883e308021564016852d0ace32c4070871b0e4e0c045ae86eb16a2319c0bf8393074e0e94170889280230024050802d00222294263803111a9004e19482dc80230024002802d00220204457803111610046016800911a60f8c007c53d001710040194009808a001c004828d063614fc1fb81ef0816010c0a9800b07d200444fa800f080612742af8513089a14b2008c0450a7e1564004800706360a340f7800b07d2159c38e86db0d3a054c02183f705821bb463080a7027e1304212803f0025002e003800902a6004418d8043008a023c200805500920072004c009010210142ac80450a7e01041808c69001603b2020c009010201640208047142200442688007019a0024040805b0c0a2dd40f78c1d111e16cc2be83db012e184c332405b800e011c0348a1080b30114202853f18d203ac50a82510e4e1bac38e869d022a0162004c0610022011416083eb000e0194180831f0012296402780eb14f1002620280450022023c29f800900be00440478009080a01141f5833b0a7e013c02d8cef023e03ac1e0819702e229aa032c0450582023c02a8a59000e0194034c0cd05110196022808f00aa101429f805e80c30044022808f00c20c0402283eb0a7e2fdc4ec406193b20156200805480b70ffc019405787d614fc019405587560072008c01100aa1564003828d0636011429f8153008607bc10b85670e4e1bac500873b1485013e2ac8401009d015600880551486020402b80411419015e022853f09a6094438e87270d3a1bac02b8a0c80ab00444ed8a43080a011416083eb000e1564008853f02660eac01986e9049626d436f817f01d6159c531855f14c203ec10b40118022011429f85590aca1c9c375800702a6010c02a8a0b04ea27fa02ac00707ee0a3418d81ef0e32010c0a980450a7e15642b287270dd61c7436d869d08160b043768c61014e04fc26086a3007e04cc009ca4d14aa037c52c401180aa0cec0088013008a189439386eb0e3a1a7429f811500c2016652a8057808a14fc2028a8102fe001c1f783e718ce2e0c5a9876b0726029c09f84f112c61024196845b018616c202ac055008a14fc4ec806114a90156022853f0ab2159439386eb07ce319c1d5808100c22852027c3ab136901160038c0f0089011e0188a14808b249c022800707ee011c29e8933019a1814260804e808f001c023804f920e100449d849f1751011e200855907c60c6c14681ef075604dc35640458802244400380471266011404080311275011e1f780cd0c0a13dc2608013091615bc49d4045800e010e18d840b008634740bd86ef0c0608245b94037877600da021c0c50279005e0d3801680430cec01040418676004201fc13b0139004e19d8012806b120402a402d834e04c200ec3e70efd00562aa84568013134421a8008800f00744d38007184e00040038043006a007400a8b6f005a218c00a801d005a15642b2871d0db613340578a5509aa06d40728b45054a1a2a016c007184e00d400e8015000e30dc5cb813f014e00b40208a59007e290a016c02d006b007400a8a4c805b00740038c2714b2000400e8007186e04fc00a855914160fa429e85610e3a1c1c2e68a5a803b011c0168559003a14f401a804508021d4201ac53d005a007401a4047805a100400e8015000220dc4c5814d0dc22d745b489a8808b126c2b384cd107100d60008831195a2632016c007003a005461380450a7a00b41f18034805b005400e8007184e011429e8c37172e029c09f84010ab2000402c898f005a1c7439380410db6) (q (ReplayFast.packedGroup 5 0x26bc431400f801e249c0058b590091004e5ac8000801f0fa42b4871b16ba128c06a400b8016004c007801507c60ebc2ac8419033a092c109817f0bce13644a1401580160064007c01507c6004c1fc800b005a003c66e815d027e1d640b783af0ab21064027824b072e03840bf8023005e006c00e802680470fe40168cdd02ba1d640b7802314fa03ac4f84015801e002c016801307f2156466e813f0eb2032c00a815d07f21d640b78a5b0047157c3ff847b08fa093c036801a802b0e5c1d7802d07a206144b086930d2a1a5c1e483cf080a2d7438686cf0e3e0d1c0d482510ad2188428f80290a1a143c01284ad0c6e14cc51189d108222eea009c00b002600541f185590802067423b861e802b00ec009c01507c60cec00581a7005a003c06583f919ba1c1409f83af0ab210640998401009e092c1cb86e10dc6191c30f866b01c205fc5ae86c9097a14ec0398127150600ac180853b097a100419d80231376004c5d489ec8027157c4f18a3105161b14321801280472dd4020831f0afa16a409783c700de08cc126401580160ebc1fc802d001e337409f833b034e1564073871f0d2e06cc0bf8397002a296c011802b804e007e2d586430abe0fe466e87050196007c09a83351766135c3008ca31a5a0c0a011ca5900a61a9c3b240158016069c19d83f9005a003c66e8705027e032c1d7850700660f440c2896117da1a4c34b8af7080a2d7438f83c713a606a42b4831d01c20514014400f8016005400783e30ab210040ce86470c3e00ac63a400f805a0fe4011875907c60ebc01685590832092c081817f0abe003a011cc37027e0f8c1d785590802013c323861f0cd614ec083886c802b002c00a80198ab2327c4934015801630dc09f802d172e02fc1fc854d075e005405c87590032040c2af84e1196e11ec127806c803315641e881850d261a5c5ae870d0e3e06a412885690a3e06bc28684ad10bd005600581a7186e04fc2ac8397005a2d641fc854d075e0cec19f816d026a0054081855f0e4a11ec00c8027003f102c32182c50b55006603c832305322c3c20483c2802b00cc0c28861002a293a005c00b0032008c00f83ab07c6004400485590266100402786e30dd21a7436f8765006200d407588a911c2221429f8c61027e0aaa01ac0090bda21f2018c00911b900761d482290039008e00580090032007c2aa83ab080217b4442401f8062002a00cc0190015007638a85c300a1006600488ce801f13843ff847b0971002e0058019001e2d6400381330dd21b7c0314019801e04cc37486df003d003e02c80190016003c431833b008e040c3a785690e361c0c38e801d118e) (ReplayFast.packedGroup 4 0x2400080050006002c00340098012000c003400180022872001c0010005002e00083e30fad0026000800c800f0004438400594ba000600780070002102c68e80050012118c00581150bce216424a8a2880170fbc1dd8363006e0cb439e8c250409001e009800b000e002445a8011033a2442008c0070022003c0058a150aae004c01f899307ca002445a83b5038e34141258213143605fc2f3855f0c8619fc00f4007800e004c0058851092a2442003c00f002a004c0058427000e214445a89930626133c31e40158026002c50888510a7a32b450a40138016282a007c017001e005400980090042002c0408993076a081c50a4017801e00540ce8013002215340048021001602044888a150b0203ac5d483cd16ba14ec38d8a190ad212f420d401580260024010800b1169004e2ac8015005a003c0058081002601e400b80e3076a03fa00bc0150016005c42840158016020400780150026006200ac5590002001c44a80ab1015004e0058081003614fc0098b591221004e2ac801309ee31d400a804c8037002c04680808033002c040805708c6006429f853d14220f8446980550d72045401340198016020402b846304a21c6c5ae8cbf175221aa007c00b001e00240108a0a801f002c0078017141500563538768801f003c29f800b0102))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19522 : (runProg 6 (evenMask 217) (s19522,get4 s19522 0) p19522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h15 h16 h44 h56 h60 h64 h79 h80 h103 h108 h120 h124 h126 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u61 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u128 := (R (R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80) u108 108)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s19522 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4695 u56 56) u112 112) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z923,(R Z5598 u96 96),Z923,Z923⟩,(R u29 (R u15 Z1556 15) 29),(R u126 Z2777 126)⟩,⟨⟨Z174,Z4915,Z174,Z174⟩,⟨Z1037,(R Z5838 u112 112),Z1037,Z1037⟩,Z1924,Z3359⟩,⟨⟨Z356,Z5106,Z356,Z356⟩,⟨Z1201,(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),Z1201,Z1201⟩,(R Z2186 u108 108),Z3675⟩,⟨⟨(R u15 Z517 15),Z5422,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1402,(R u113 Z2514 113),Z4140⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R Z5654 u96 96),Z969,Z969⟩,(R u113 (R u65 Z1695 65) 113),Z2946⟩,⟨⟨(R u65 Z227 65),(R Z4968 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1101,(R (R Z6790 u16 16) u80 80),Z1101,Z1101⟩,Z1972,Z3455⟩,⟨⟨Z398,(R Z5141 u96 96),Z398,Z398⟩,⟨(R (R Z1249 u96 96) u120 120),(R (R Z7436 u16 16) u80 80),(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,(R u45 Z2299 45),Z3761⟩,⟨⟨(R Z561 u79 79),(R Z5457 u96 96),(R Z561 u79 79),(R Z561 u79 79)⟩,Z1421,(R u113 Z2550 113),Z4318⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4815 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z993,(R (R Z5709 u96 96) u103 103),Z993,Z993⟩,Z1761,(R u127 Z3043 127)⟩,⟨⟨Z283,(R Z4997 u112 112),Z283,Z283⟩,⟨Z1139,(R (R Z6938 u16 16) u80 80),Z1139,Z1139⟩,Z2032,Z3505⟩,⟨⟨Z465,(R Z5178 u112 112),Z465,Z465⟩,⟨Z1321,Z7501,Z1321,Z1321⟩,(R u45 Z2334 45),Z3868⟩,⟨⟨(R Z615 u108 108),(R Z5510 u96 96),(R Z615 u108 108),(R Z615 u108 108)⟩,(R (R Z1461 u96 96) u124 124),(R u113 Z2604 113),(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4852 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1017,(R Z5761 u103 103),Z1017,Z1017⟩,Z1828,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z300,(R (R Z5043 u56 56) u120 120),Z300,Z300⟩,⟨Z1177,(R (R Z7191 u16 16) u80 80),Z1177,Z1177⟩,(R u109 Z2110 109),Z3614⟩,⟨⟨Z496,(R Z5358 u112 112),Z496,Z496⟩,Z1355,(R (R Z2456 u44 44) u64 64),Z4070⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z5555 u56 56) u120 120),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,Z1500,Z2681,(R Z4560 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,(R (R Z5603 u96 96) u112 112),Z928,Z928⟩,(R u127 (R u93 Z1592 93) 127),Z2787⟩,⟨⟨Z180,Z4939,Z180,Z180⟩,⟨Z1042,(R (R Z6716 u16 16) u80 80),Z1042,Z1042⟩,Z1945,Z3395⟩,⟨⟨Z363,Z5118,Z363,Z363⟩,⟨Z1206,(R (R Z7412 u16 16) u80 80),Z1206,Z1206⟩,Z2204,Z3710⟩,⟨⟨(R u15 Z530 15),Z5433,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1408,(R u113 Z2518 113),(R Z4158 u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4787,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z979,(R (R (R Z5659 u56 56) u96 96) u120 120),Z979,Z979⟩,Z1712,(R u126 Z2979 126)⟩,⟨⟨Z255,(R (R Z4975 u56 56) u120 120),Z255,Z255⟩,⟨Z1114,Z6807,Z1114,Z1114⟩,Z1976,Z3462⟩,⟨⟨(R Z404 u80 80),(R Z5149 u103 103),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1254,(R (R Z7440 u16 16) u80 80),Z1254,Z1254⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3793⟩,⟨⟨Z567,(R Z5473 u103 103),Z567,Z567⟩,Z1425,(R u113 Z2556 113),Z4374⟩⟩,⟨⟨⟨Z87,Z4826,Z87,Z87⟩,⟨Z997,(R Z5719 u96 96),Z997,Z997⟩,Z1770,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z287,(R (R Z5004 u96 96) u103 103),Z287,Z287⟩,⟨Z1144,(R (R Z7068 u16 16) u80 80),Z1144,Z1144⟩,Z2039,Z3536⟩,⟨⟨Z473,(R Z5316 u96 96),Z473,Z473⟩,⟨Z1333,Z7582,Z1333,Z1333⟩,(R u126 (R u109 Z2361 109) 126),Z3980⟩,⟨⟨Z688,Z5523,Z688,Z688⟩,(R u29 Z1468 29),(R u113 Z2615 113),(R (R Z4499 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4876 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1023,(R Z5789 u103 103),Z1023,Z1023⟩,(R Z1839 u44 44),Z3319⟩,⟨⟨(R u15 Z318 15),(R Z5077 u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1181,(R (R Z7295 u16 16) u80 80),Z1181,Z1181⟩,(R u109 Z2122 109),Z3618⟩,⟨⟨Z500,(R (R Z5368 u96 96) u112 112),Z500,Z500⟩,Z1359,(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z4080 u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u29 Z1505 29),(R u113 Z2714 113),(R (R Z4606 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4743 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,(R (R Z5621 u56 56) u120 120),Z934,Z934⟩,(R (R Z1629 u16 16) u64 64),(R u127 Z2831 127)⟩,⟨⟨Z186,(R Z4947 u112 112),Z186,Z186⟩,⟨(R u93 Z1077 93),Z6770,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1953,Z3427⟩,⟨⟨(R Z377 u16 16),(R (R Z5123 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1213,(R (R Z7426 u16 16) u80 80),Z1213,Z1213⟩,(R Z2236 u108 108),Z3719⟩,⟨⟨Z542,Z5437,Z542,Z542⟩,Z1412,(R u49 Z2525 49),(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z983,(R Z5680 u103 103),Z983,Z983⟩,Z1736,(R u126 Z2991 126)⟩,⟨⟨Z264,(R Z4983 u103 103),Z264,Z264⟩,⟨Z1121,Z6833,Z1121,Z1121⟩,Z1990,Z3488⟩,⟨⟨(R u1 Z420 1),(R Z5160 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1287 93),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2318 109),Z3821⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5477 u56 56) u120 120),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1430,(R u49 Z2579 49),(R Z4401 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4834 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1003,(R (R Z5726 u96 96) u103 103),Z1003,Z1003⟩,Z1800,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z291,(R Z5024 u112 112),Z291,Z291⟩,⟨Z1148,(R (R Z7074 u16 16) u80 80),Z1148,Z1148⟩,Z2069,Z3566⟩,⟨⟨Z478,(R Z5335 u112 112),Z478,Z478⟩,Z1341,(R u126 (R u109 Z2365 109) 126),(R Z4007 u96 96)⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z5534 u96 96) u103 103),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u60 Z2648 60),(R (R Z4523 u96 96) u103 103)⟩⟩,⟨⟨⟨Z139,(R (R (R Z4894 u56 56) u112 112) u120 120),Z139,Z139⟩,⟨Z1027,(R Z5797 u112 112),Z1027,Z1027⟩,(R Z1866 u108 108),Z3327⟩,⟨⟨Z332,Z5090,Z332,Z332⟩,⟨Z1190,Z7323,Z1190,Z1190⟩,(R Z2158 u44 44),Z3635⟩,⟨⟨Z504,(R (R Z5386 u56 56) u120 120),Z504,Z504⟩,Z1370,(R u113 Z2506 113),(R Z4104 u112 112)⟩,⟨⟨Z883,(R (R Z5573 u56 56) u120 120),Z883,Z883⟩,(R u93 Z1532 93),Z2734,(R (R Z4632 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4753,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z959,(R (R Z5634 u56 56) u120 120),Z959,Z959⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2928 113)⟩,⟨⟨Z190,(R Z4955 u96 96),Z190,Z190⟩,⟨Z1091,(R (R Z6782 u16 16) u80 80),Z1091,Z1091⟩,Z1966,Z3437⟩,⟨⟨Z386,(R Z5133 u112 112),Z386,Z386⟩,⟨Z1228,(R (R Z7430 u16 16) u80 80),Z1228,Z1228⟩,(R Z2240 u108 108),Z3756⟩,⟨⟨Z554,(R Z5449 u112 112),Z554,Z554⟩,(R u60 Z1417 60),(R u49 Z2530 49),Z4278⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4805 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,(R Z5688 u112 112),Z989,Z989⟩,Z1755,(R u60 Z3009 60)⟩,⟨⟨Z276,Z4992,Z276,Z276⟩,⟨Z1131,(R (R Z6932 u16 16) u80 80),Z1131,Z1131⟩,Z2001,Z3495⟩,⟨⟨(R u65 Z446 65),(R (R Z5167 u103 103) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1304,(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),Z1304,Z1304⟩,Z2329,Z3854⟩,⟨⟨Z593,(R Z5489 u112 112),Z593,Z593⟩,Z1441,(R u49 Z2590 49),(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4845 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1007,(R (R (R Z5734 u56 56) u96 96) u120 120),Z1007,Z1007⟩,(R Z1817 u103 103),(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨Z295,(R (R (R Z5032 u56 56) u103 103) u120 120),Z295,Z295⟩,⟨Z1167,(R (R Z7079 u16 16) u80 80),Z1167,Z1167⟩,(R (R Z2082 u112 112) u120 120),Z3589⟩,⟨⟨Z489,Z5345,Z489,Z489⟩,Z1348,(R u45 (R u15 Z2386 15) 45),(R (R Z4036 u56 56) u120 120)⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R (R Z5538 u56 56) u96 96) u120 120),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R u93 Z1489 93),(R (R Z2675 u120 120) u124 124),(R (R (R Z4537 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨Z164,(R Z4910 u96 96),Z164,Z164⟩,⟨Z1033,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1033,Z1033⟩,(R u45 Z1873 45),Z3339⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z5095,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1197,(R (R Z7379 u44 44) u108 108),Z1197,Z1197⟩,Z2182,Z3645⟩,⟨⟨Z508,(R (R Z5399 u56 56) u120 120),Z508,Z508⟩,Z1383,(R u113 Z2510 113),Z4126⟩,⟨⟨Z908,Z5589,Z908,Z908⟩,(R u126 (R u93 Z1536 93) 126),(R (R Z2760 u56 56) u62 62),(R (R Z4659 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4696 u56 56) u112 112) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,(R Z5599 u96 96),Z924,Z924⟩,(R u29 (R u15 Z1565 15) 29),(R u126 Z2778 126)⟩,⟨⟨Z175,(R Z4916 u112 112),Z175,Z175⟩,⟨Z1038,(R (R Z5839 u56 56) u120 120),Z1038,Z1038⟩,Z1931,Z3372⟩,⟨⟨Z357,Z5109,Z357,Z357⟩,⟨Z1202,(R (R Z7405 u16 16) u80 80),Z1202,Z1202⟩,Z2187,Z3680⟩,⟨⟨(R u15 Z518 15),(R Z5426 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,Z1404,(R u113 Z2515 113),Z4144⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4760 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,(R (R Z5655 u96 96) u103 103),Z970,Z970⟩,(R u113 (R u65 Z1701 65) 113),(R u60 Z2962 60)⟩,⟨⟨(R u65 Z232 65),Z4970,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,Z6793,Z1107,Z1107⟩,Z1973,Z3456⟩,⟨⟨(R Z400 u80 80),(R Z5142 u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1251 u96 96) u120 120),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,(R u45 Z2302 45),Z3762⟩,⟨⟨(R Z563 u79 79),(R Z5458 u96 96),(R Z563 u79 79),(R Z563 u79 79)⟩,(R u60 Z1422 60),(R u113 Z2552 113),(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4817,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z994,(R (R (R Z5713 u56 56) u96 96) u120 120),Z994,Z994⟩,Z1762,(R u127 Z3044 127)⟩,⟨⟨Z284,(R (R Z4998 u56 56) u120 120),Z284,Z284⟩,⟨Z1140,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z1140,Z1140⟩,Z2034,Z3512⟩,⟨⟨Z466,(R (R Z5179 u56 56) u120 120),Z466,Z466⟩,⟨Z1322,Z7516,Z1322,Z1322⟩,(R u45 Z2336 45),Z3875⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5512,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R (R Z1462 u96 96) u124 124),(R u113 Z2605 113),Z4492⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4855 u56 56) u96 96) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1020,(R Z5762 u103 103),Z1020,Z1020⟩,Z1830,(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5047 u56 56) u112 112) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1178,(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),Z1178,Z1178⟩,(R u109 Z2115 109),Z3615⟩,⟨⟨Z497,(R (R Z5359 u56 56) u120 120),Z497,Z497⟩,Z1356,(R (R Z2457 u16 16) u44 44),Z4072⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R Z5559 u103 103),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,(R u29 Z1501 29),(R u49 Z2682 49),(R (R Z4574 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4738,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,(R (R (R Z5604 u56 56) u96 96) u120 120),Z929,Z929⟩,(R u127 (R u93 Z1594 93) 127),(R (R Z2811 u56 56) u63 63)⟩,⟨⟨Z182,Z4940,Z182,Z182⟩,⟨(R u29 Z1044 29),(R (R Z6741 u44 44) u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1946,Z3399⟩,⟨⟨Z365,(R Z5119 u103 103),Z365,Z365⟩,⟨Z1207,(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),Z1207,Z1207⟩,Z2209,Z3715⟩,⟨⟨(R u15 Z531 15),Z5434,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1409,(R u113 Z2519 113),Z4164⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4788 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z980,Z5674,Z980,Z980⟩,Z1723,Z2982⟩,⟨⟨Z261,Z4979,Z261,Z261⟩,⟨Z1117,Z6809,Z1117,Z1117⟩,Z1983,Z3463⟩,⟨⟨(R Z405 u80 80),(R (R Z5153 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1255 29),(R (R Z7441 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2313 109),Z3800⟩,⟨⟨Z568,Z5474,Z568,Z568⟩,(R u60 Z1426 60),(R u113 Z2557 113),(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4827 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z998,(R (R Z5720 u96 96) u112 112),Z998,Z998⟩,Z1788,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z288,(R Z5005 u96 96),Z288,Z288⟩,⟨Z1145,(R (R Z7069 u16 16) u80 80),Z1145,Z1145⟩,Z2041,Z3545⟩,⟨⟨Z475,Z5320,Z475,Z475⟩,⟨Z1335,(R (R Z7614 u44 44) u108 108),Z1335,Z1335⟩,(R u109 Z2362 109),Z3989⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z5527 u112 112),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,(R u29 Z1469 29),(R u113 Z2616 113),(R (R Z4500 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4879 u56 56) u103 103) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1024,(R Z5790 u103 103),Z1024,Z1024⟩,Z1848,Z3320⟩,⟨⟨(R u15 Z320 15),Z5081,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1184,(R (R Z7296 u16 16) u80 80),Z1184,Z1184⟩,(R u109 Z2128 109),Z3619⟩,⟨⟨Z501,(R (R (R Z5369 u56 56) u96 96) u120 120),Z501,Z501⟩,Z1360,(R (R (R Z2461 u16 16) u44 44) u64 64),Z4088⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5567 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u29 Z1506 29),(R u113 Z2719 113),(R (R Z4607 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4745,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,(R Z5626 u103 103),Z936,Z936⟩,(R (R Z1630 u16 16) u64 64),(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z187,(R (R Z4948 u56 56) u120 120),Z187,Z187⟩,⟨(R u93 Z1082 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1956,Z3432⟩,⟨⟨Z380,(R Z5127 u96 96),Z380,Z380⟩,⟨Z1215,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),Z1215,Z1215⟩,(R Z2237 u108 108),Z3724⟩,⟨⟨Z546,(R (R Z5439 u56 56) u120 120),Z546,Z546⟩,Z1413,(R u49 Z2526 49),(R (R Z4176 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4801,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z985,(R Z5681 u103 103),Z985,Z985⟩,Z1737,Z2992⟩,⟨⟨Z267,(R Z4986 u112 112),Z267,Z267⟩,⟨Z1122,(R (R Z6886 u16 16) u80 80),Z1122,Z1122⟩,Z1996,Z3489⟩,⟨⟨(R u65 Z434 65),(R (R Z5161 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1292 93),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2319 109),Z3823⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z5481 u103 103),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u60 Z1431 60),(R u49 Z2587 49),(R Z4402 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4838 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1004,(R (R (R Z5727 u96 96) u103 103) u112 112),Z1004,Z1004⟩,Z1811,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨Z292,(R (R Z5025 u56 56) u120 120),Z292,Z292⟩,⟨Z1154,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z1154,Z1154⟩,(R (R (R Z2077 u103 103) u112 112) u120 120),Z3568⟩,⟨⟨Z483,(R (R Z5336 u56 56) u120 120),Z483,Z483⟩,Z1342,Z2382,(R Z4008 u96 96)⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z5535 u96 96),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,(R u93 Z1484 93),(R Z2651 u56 56),(R Z4528 u96 96)⟩⟩,⟨⟨⟨Z141,Z4906,Z141,Z141⟩,⟨Z1029,(R (R Z5798 u56 56) u120 120),Z1029,Z1029⟩,(R Z1868 u108 108),Z3333⟩,⟨⟨(R Z347 u79 79),(R Z5091 u96 96),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1193,(R (R Z7325 u44 44) u108 108),Z1193,Z1193⟩,(R Z2159 u44 44),Z3639⟩,⟨⟨Z505,(R Z5391 u103 103),Z505,Z505⟩,Z1374,(R u113 Z2507 113),(R (R Z4106 u56 56) u120 120)⟩,⟨⟨Z894,(R (R (R Z5577 u56 56) u112 112) u120 120),Z894,Z894⟩,(R u126 (R u93 Z1533 93) 126),(R (R Z2755 u56 56) u62 62),(R (R (R Z4634 u56 56) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4755,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,(R (R Z5639 u56 56) u120 120),Z960,Z960⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2934 113)⟩,⟨⟨Z191,(R Z4958 u103 103),Z191,Z191⟩,⟨Z1095,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z1095,Z1095⟩,Z1967,Z3451⟩,⟨⟨Z391,(R (R Z5134 u56 56) u120 120),Z391,Z391⟩,⟨Z1230,(R (R Z7432 u16 16) u80 80),Z1230,Z1230⟩,Z2241,Z3758⟩,⟨⟨Z558,(R (R Z5450 u56 56) u120 120),Z558,Z558⟩,Z1418,(R u49 Z2531 49),(R Z4296 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4806,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z990,(R (R Z5689 u56 56) u120 120),Z990,Z990⟩,Z1756,(R u127 Z3037 127)⟩,⟨⟨Z277,Z4993,Z277,Z277⟩,⟨Z1133,(R (R Z6933 u16 16) u80 80),Z1133,Z1133⟩,Z2002,Z3498⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1307,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z1307,Z1307⟩,(R u45 Z2330 45),Z3860⟩,⟨⟨Z599,(R (R Z5490 u56 56) u120 120),Z599,Z599⟩,Z1442,(R u49 Z2591 49),(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4849 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1009,(R (R (R Z5739 u56 56) u96 96) u120 120),Z1009,Z1009⟩,Z1818,(R u128 (R u127 Z3243 127) 128)⟩,⟨⟨Z296,(R Z5037 u112 112),Z296,Z296⟩,⟨Z1169,(R (R Z7111 u44 44) u108 108),Z1169,Z1169⟩,Z2083,Z3591⟩,⟨⟨Z491,(R (R Z5348 u56 56) u120 120),Z491,Z491⟩,Z1349,(R u45 (R u15 Z2395 15) 45),Z4050⟩,⟨⟨(R Z722 u77 77),(R (R Z5547 u56 56) u120 120),(R Z722 u77 77),(R Z722 u77 77)⟩,(R u93 Z1490 93),(R (R Z2676 u120 120) u124 124),(R (R (R Z4538 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨Z165,Z4912,Z165,Z165⟩,⟨Z1034,(R (R Z5823 u103 103) u112 112),Z1034,Z1034⟩,(R u109 Z1905 109),Z3351⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z5097 u112 112),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1198,(R (R Z7398 u16 16) u80 80),Z1198,Z1198⟩,(R Z2183 u108 108),Z3656⟩,⟨⟨Z509,(R Z5403 u112 112),Z509,Z509⟩,Z1396,(R u113 Z2511 113),Z4130⟩,⟨⟨Z920,Z5591,Z920,Z920⟩,Z1553,(R u126 Z2768 126),(R (R Z4660 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z5600 u96 96) u103 103),Z926,Z926⟩,(R u29 (R u15 Z1567 15) 29),(R u126 Z2780 126)⟩,⟨⟨Z176,(R (R Z4917 u56 56) u120 120),Z176,Z176⟩,⟨Z1040,(R (R (R Z5843 u56 56) u112 112) u120 120),Z1040,Z1040⟩,Z1936,Z3375⟩,⟨⟨Z359,(R Z5110 u112 112),Z359,Z359⟩,⟨Z1203,(R (R Z7406 u16 16) u80 80),Z1203,Z1203⟩,(R Z2188 u108 108),Z3684⟩,⟨⟨(R u15 Z519 15),(R (R Z5427 u56 56) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1406,(R u113 Z2516 113),(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4764 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,(R Z5656 u96 96),Z971,Z971⟩,(R u113 (R u65 Z1704 65) 113),(R Z2971 u62 62)⟩,⟨⟨(R Z244 u77 77),Z4973,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1108,Z6795,Z1108,Z1108⟩,Z1974,Z3458⟩,⟨⟨(R Z401 u80 80),(R (R Z5143 u96 96) u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1252 u96 96) u120 120),(R (R Z7438 u16 16) u80 80),(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,(R u45 Z2303 45),Z3763⟩,⟨⟨(R Z564 u79 79),(R (R Z5459 u96 96) u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,(R u60 Z1423 60),(R u113 Z2554 113),(R Z4328 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4818 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z995,(R (R Z5717 u96 96) u103 103),Z995,Z995⟩,Z1763,(R Z3049 u124 124)⟩,⟨⟨Z285,(R Z5002 u96 96),Z285,Z285⟩,⟨Z1142,(R (R Z6940 u16 16) u80 80),Z1142,Z1142⟩,Z2035,Z3528⟩,⟨⟨Z471,(R (R (R Z5183 u56 56) u112 112) u120 120),Z471,Z471⟩,⟨Z1328,(R (R Z7539 u44 44) u108 108),Z1328,Z1328⟩,(R u45 Z2338 45),Z3881⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5515,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R (R Z1464 u96 96) u124 124),(R u113 Z2613 113),(R Z4496 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4864 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1021,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1021,Z1021⟩,Z1831,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u15 Z309 15),Z5073,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1179,(R (R Z7197 u16 16) u80 80),Z1179,Z1179⟩,(R u109 Z2116 109),Z3616⟩,⟨⟨Z498,(R Z5364 u96 96),Z498,Z498⟩,Z1357,(R (R (R Z2458 u16 16) u44 44) u64 64),Z4076⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5560 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u29 Z1502 29),(R u113 Z2708 113),(R (R Z4576 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z932,(R (R Z5613 u56 56) u120 120),Z932,Z932⟩,(R Z1627 u16 16),(R (R Z2812 u56 56) u63 63)⟩,⟨⟨Z184,(R Z4941 u96 96),Z184,Z184⟩,⟨(R u93 Z1070 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1948,Z3417⟩,⟨⟨Z366,Z5120,Z366,Z366⟩,⟨Z1209,(R (R Z7417 u16 16) u80 80),Z1209,Z1209⟩,(R Z2211 u44 44),Z3716⟩,⟨⟨Z536,(R Z5435 u103 103),Z536,Z536⟩,Z1410,(R u113 Z2520 113),Z4166⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4792,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z981,(R Z5675 u112 112),Z981,Z981⟩,Z1729,(R u126 Z2989 126)⟩,⟨⟨Z262,(R Z4980 u96 96),Z262,Z262⟩,⟨Z1118,Z6812,Z1118,Z1118⟩,Z1984,Z3464⟩,⟨⟨(R u1 Z408 1),(R Z5157 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2314 109),Z3811⟩,⟨⟨Z573,Z5475,Z573,Z573⟩,(R u60 Z1428 60),(R u113 Z2558 113),Z4386⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4829,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z999,(R (R (R Z5721 u56 56) u96 96) u120 120),Z999,Z999⟩,Z1789,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨Z289,(R (R Z5007 u96 96) u112 112),Z289,Z289⟩,⟨Z1146,(R (R Z7070 u16 16) u80 80),Z1146,Z1146⟩,Z2045,Z3563⟩,⟨⟨Z476,(R Z5322 u112 112),Z476,Z476⟩,⟨Z1336,(R (R Z7705 u44 44) u108 108),Z1336,Z1336⟩,(R u126 (R u109 Z2363 109) 126),Z4001⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z5528 u56 56) u120 120),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,(R u29 Z1470 29),(R u113 Z2617 113),(R Z4519 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4885 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1025,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1025,Z1025⟩,Z1863,Z3321⟩,⟨⟨Z323,(R Z5083 u112 112),Z323,Z323⟩,⟨Z1186,(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),Z1186,Z1186⟩,Z2136,Z3620⟩,⟨⟨Z502,Z5376,Z502,Z502⟩,Z1368,(R u49 Z2491 49),(R Z4092 u103 103)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5568 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u29 Z1508 29),(R u113 Z2720 113),(R Z4628 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4747 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,(R (R (R Z5628 u56 56) u103 103) u120 120),Z941,Z941⟩,(R (R Z1631 u16 16) u64 64),(R u49 Z2895 49)⟩,⟨⟨Z188,Z4953,Z188,Z188⟩,⟨(R u93 Z1083 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1957,Z3433⟩,⟨⟨Z383,Z5129,Z383,Z383⟩,⟨Z1218,(R (R Z7428 u16 16) u80 80),Z1218,Z1218⟩,(R Z2238 u108 108),Z3733⟩,⟨⟨Z547,(R Z5443 u96 96),Z547,Z547⟩,Z1414,(R u49 Z2528 49),Z4254⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4802 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z986,(R (R Z5682 u103 103) u112 112),Z986,Z986⟩,Z1749,(R Z2996 u124 124)⟩,⟨⟨Z270,(R (R Z4987 u56 56) u120 120),Z270,Z270⟩,⟨Z1125,(R (R Z6894 u44 44) u108 108),Z1125,Z1125⟩,Z1998,Z3491⟩,⟨⟨(R u65 Z440 65),(R Z5165 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1293 93),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2322 109),Z3830⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5483 u103 103) u112 112),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R u60 Z1432 60),(R u49 Z2588 49),(R (R Z4406 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4840,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1005,(R (R (R (R Z5728 u56 56) u96 96) u103 103) u120 120),Z1005,Z1005⟩,(R Z1813 u103 103),(R u126 Z3202 126)⟩,⟨⟨Z293,(R Z5030 u103 103),Z293,Z293⟩,⟨Z1155,(R (R Z7077 u16 16) u80 80),Z1155,Z1155⟩,(R (R (R Z2080 u103 103) u112 112) u120 120),Z3572⟩,⟨⟨Z486,(R Z5341 u96 96),Z486,Z486⟩,Z1343,(R u45 Z2383 45),Z4028⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z5536 u96 96),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R u93 Z1485 93),Z2664,(R (R Z4534 u96 96) u112 112)⟩⟩,⟨⟨⟨Z158,Z4908,Z158,Z158⟩,⟨Z1030,(R (R Z5803 u56 56) u120 120),Z1030,Z1030⟩,(R Z1870 u108 108),Z3335⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z5093,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1195,(R (R Z7336 u44 44) u108 108),Z1195,Z1195⟩,(R Z2160 u44 44),Z3641⟩,⟨⟨Z506,(R (R (R Z5393 u56 56) u103 103) u120 120),Z506,Z506⟩,Z1380,(R u113 Z2508 113),(R (R Z4107 u56 56) u120 120)⟩,⟨⟨Z905,(R Z5587 u96 96),Z905,Z905⟩,(R u93 Z1534 93),(R (R Z2758 u56 56) u62 62),(R (R (R Z4636 u56 56) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z967,(R (R (R Z5643 u56 56) u112 112) u120 120),Z967,Z967⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2939 113)⟩,⟨⟨(R u1 Z195 1),Z4960,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1096,(R (R Z6787 u16 16) u80 80),Z1096,Z1096⟩,Z1969,Z3452⟩,⟨⟨Z392,(R Z5139 u96 96),Z392,Z392⟩,⟨Z1233,(R (R Z7434 u16 16) u80 80),Z1233,Z1233⟩,(R u45 Z2297 45),Z3759⟩,⟨⟨(R Z559 u79 79),(R Z5455 u96 96),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1419,(R u49 Z2532 49),(R (R Z4298 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4809 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z991,(R Z5693 u112 112),Z991,Z991⟩,Z1759,(R u127 Z3038 127)⟩,⟨⟨Z281,(R Z4994 u103 103),Z281,Z281⟩,⟨Z1134,(R (R Z6934 u16 16) u80 80),Z1134,Z1134⟩,Z2030,Z3500⟩,⟨⟨(R Z455 u77 77),(R Z5173 u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1309,Z7490,Z1309,Z1309⟩,(R u45 Z2331 45),Z3861⟩,⟨⟨(R Z612 u80 80),(R (R Z5495 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1447,(R u113 Z2602 113),(R Z4450 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4850 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1011,(R (R (R (R Z5743 u56 56) u96 96) u112 112) u120 120),Z1011,Z1011⟩,Z1821,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z297,(R (R Z5038 u56 56) u120 120),Z297,Z297⟩,⟨Z1170,(R (R Z7188 u16 16) u80 80),Z1170,Z1170⟩,(R u45 Z2084 45),Z3595⟩,⟨⟨Z492,(R Z5352 u96 96),Z492,Z492⟩,Z1353,(R u45 (R u15 Z2397 15) 45),Z4052⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z5552,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,(R u93 Z1493 93),(R (R Z2679 u120 120) u124 124),(R (R (R Z4540 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨Z172,(R Z4913 u103 103),Z172,Z172⟩,⟨Z1035,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1035,Z1035⟩,(R u109 Z1906 109),Z3352⟩,⟨⟨Z353,(R (R Z5098 u56 56) u120 120),Z353,Z353⟩,⟨Z1199,(R (R Z7399 u16 16) u80 80),Z1199,Z1199⟩,(R Z2184 u108 108),Z3672⟩,⟨⟨Z511,(R (R Z5404 u56 56) u120 120),Z511,Z511⟩,Z1400,(R u113 Z2512 113),Z4134⟩,⟨⟨Z921,(R Z5593 u112 112),Z921,Z921⟩,(R u29 Z1554 29),(R u126 Z2769 126),(R (R Z4679 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4736,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R Z5602 u96 96),Z927,Z927⟩,(R u93 Z1590 93),(R Z2783 u120 120)⟩,⟨⟨Z179,Z4937,Z179,Z179⟩,⟨Z1041,(R (R (R Z5853 u56 56) u112 112) u120 120),Z1041,Z1041⟩,Z1943,Z3385⟩,⟨⟨Z360,(R (R Z5111 u56 56) u120 120),Z360,Z360⟩,⟨Z1204,(R (R Z7411 u16 16) u80 80),Z1204,Z1204⟩,Z2189,Z3708⟩,⟨⟨Z522,(R Z5432 u96 96),Z522,Z522⟩,Z1407,(R u113 Z2517 113),(R Z4147 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4786,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z972,(R (R Z5658 u96 96) u112 112),Z972,Z972⟩,(R u113 (R u65 Z1705 65) 113),(R u126 Z2978 126)⟩,⟨⟨Z247,(R Z4974 u112 112),Z247,Z247⟩,⟨Z1111,Z6800,Z1111,Z1111⟩,Z1975,Z3460⟩,⟨⟨Z402,(R (R (R Z5144 u56 56) u96 96) u120 120),Z402,Z402⟩,⟨(R (R Z1253 u96 96) u120 120),(R (R Z7439 u16 16) u80 80),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,(R u45 Z2306 45),Z3764⟩,⟨⟨Z565,(R (R (R Z5460 u56 56) u96 96) u120 120),Z565,Z565⟩,Z1424,(R u113 Z2555 113),(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4822 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z996,(R Z5718 u96 96),Z996,Z996⟩,Z1765,(R u60 Z3067 60)⟩,⟨⟨Z286,(R Z5003 u96 96),Z286,Z286⟩,⟨Z1143,(R (R Z6975 u44 44) u108 108),Z1143,Z1143⟩,Z2037,Z3531⟩,⟨⟨Z472,Z5315,Z472,Z472⟩,⟨Z1330,(R (R Z7571 u44 44) u108 108),Z1330,Z1330⟩,(R u109 Z2360 109),Z3976⟩,⟨⟨Z671,(R (R Z5517 u56 56) u120 120),Z671,Z671⟩,(R (R Z1465 u96 96) u124 124),(R u113 Z2614 113),(R (R Z4497 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4872 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1022,(R (R (R Z5779 u56 56) u112 112) u120 120),Z1022,Z1022⟩,Z1834,Z3317⟩,⟨⟨(R u15 Z315 15),Z5076,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1180,(R (R Z7294 u16 16) u80 80),Z1180,Z1180⟩,(R u109 Z2121 109),Z3617⟩,⟨⟨Z499,(R Z5366 u96 96),Z499,Z499⟩,Z1358,(R (R Z2459 u16 16) u64 64),(R Z4078 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5561 u103 103) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u29 Z1503 29),(R u113 Z2713 113),Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4740 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,Z5619,Z933,Z933⟩,(R Z1628 u64 64),(R u127 Z2828 127)⟩,⟨⟨Z185,Z4942,Z185,Z185⟩,⟨(R u93 Z1076 93),Z6766,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1951,Z3424⟩,⟨⟨Z369,(R Z5122 u112 112),Z369,Z369⟩,⟨Z1212,(R (R Z7423 u16 16) u80 80),Z1212,Z1212⟩,(R Z2212 u44 44),Z3718⟩,⟨⟨Z541,Z5436,Z541,Z541⟩,Z1411,(R u113 Z2521 113),(R (R Z4174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4795 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z982,(R (R Z5676 u56 56) u120 120),Z982,Z982⟩,Z1735,(R u126 Z2990 126)⟩,⟨⟨Z263,Z4982,Z263,Z263⟩,⟨Z1119,(R (R Z6822 u44 44) u108 108),Z1119,Z1119⟩,Z1987,Z3467⟩,⟨⟨(R u1 Z414 1),Z5158,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1286 93),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2315 109),Z3813⟩,⟨⟨Z579,(R Z5476 u112 112),Z579,Z579⟩,(R u60 Z1429 60),(R u49 Z2577 49),(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4830 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1002,(R (R Z5725 u96 96) u103 103),Z1002,Z1002⟩,Z1799,(R u128 (R u126 Z3196 126) 128)⟩,⟨⟨Z290,(R (R (R Z5008 u56 56) u96 96) u120 120),Z290,Z290⟩,⟨Z1147,(R (R Z7071 u16 16) u80 80),Z1147,Z1147⟩,Z2048,Z3564⟩,⟨⟨Z477,(R (R Z5323 u56 56) u120 120),Z477,Z477⟩,⟨Z1337,(R (R Z7778 u44 44) u108 108),Z1337,Z1337⟩,(R u109 Z2364 109),(R Z4006 u96 96)⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z5533 u96 96),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R u29 Z1473 29),Z2628,(R Z4520 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4890 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1026,Z5796,Z1026,Z1026⟩,(R Z1865 u108 108),Z3323⟩,⟨⟨Z329,(R (R Z5084 u56 56) u120 120),Z329,Z329⟩,⟨Z1187,(R (R Z7303 u16 16) u80 80),Z1187,Z1187⟩,Z2156,Z3633⟩,⟨⟨Z503,(R Z5382 u103 103),Z503,Z503⟩,Z1369,(R u49 Z2495 49),(R Z4102 u112 112)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5572 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u93 Z1531 93),(R Z2731 u125 125),(R (R Z4630 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4752,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z957,(R Z5633 u112 112),Z957,Z957⟩,(R (R Z1632 u16 16) u64 64),(R u113 Z2921 113)⟩,⟨⟨Z189,Z4954,Z189,Z189⟩,⟨(R u93 Z1088 93),(R (R Z6781 u16 16) u80 80),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z1960,Z3434⟩,⟨⟨Z385,Z5131,Z385,Z385⟩,⟨(R Z1224 u56 56),(R (R Z7429 u16 16) u80 80),(R Z1224 u56 56),(R Z1224 u56 56)⟩,(R Z2239 u108 108),Z3735⟩,⟨⟨Z548,Z5445,Z548,Z548⟩,Z1416,(R u49 Z2529 49),Z4258⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4804,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z988,(R (R (R Z5683 u56 56) u103 103) u120 120),Z988,Z988⟩,Z1751,Z2999⟩,⟨⟨Z275,(R Z4991 u96 96),Z275,Z275⟩,⟨Z1128,(R (R Z6925 u44 44) u108 108),Z1128,Z1128⟩,Z1999,Z3493⟩,⟨⟨(R u65 Z441 65),(R Z5166 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1299 93),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3847⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R (R Z5484 u56 56) u103 103) u120 120),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,(R u60 Z1433 60),(R u49 Z2589 49),(R (R Z4408 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4842,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1006,(R (R Z5733 u96 96) u112 112),Z1006,Z1006⟩,(R Z1814 u103 103),(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z294,(R (R Z5031 u103 103) u112 112),Z294,Z294⟩,⟨Z1158,(R (R Z7078 u16 16) u80 80),Z1158,Z1158⟩,(R (R (R Z2081 u103 103) u112 112) u120 120),Z3575⟩,⟨⟨Z488,Z5342,Z488,Z488⟩,Z1347,(R u45 Z2384 45),(R (R Z4034 u56 56) u120 120)⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z5537 u96 96) u112 112),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,(R u93 Z1486 93),Z2670,(R (R Z4536 u96 96) u112 112)⟩⟩,⟨⟨⟨Z162,Z4909,Z162,Z162⟩,⟨Z1032,(R (R (R Z5807 u56 56) u112 112) u120 120),Z1032,Z1032⟩,Z1871,Z3337⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z5094 u103 103),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1196,(R (R Z7346 u44 44) u108 108),Z1196,Z1196⟩,(R Z2162 u44 44),Z3642⟩,⟨⟨Z507,(R Z5398 u112 112),Z507,Z507⟩,Z1381,(R u113 Z2509 113),(R (R Z4108 u56 56) u120 120)⟩,⟨⟨Z907,Z5588,Z907,Z907⟩,(R u126 (R u93 Z1535 93) 126),(R Z2759 u62 62),(R (R Z4658 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4757 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z968,(R Z5653 u96 96),Z968,Z968⟩,(R u49 (R u1 Z1679 1) 49),(R Z2942 u125 125)⟩,⟨⟨(R u65 Z221 65),(R (R Z4962 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1099,(R (R Z6788 u16 16) u80 80),Z1099,Z1099⟩,Z1971,Z3454⟩,⟨⟨Z395,(R (R Z5140 u96 96) u103 103),Z395,Z395⟩,⟨Z1239,(R (R Z7435 u16 16) u80 80),Z1239,Z1239⟩,(R u45 Z2298 45),Z3760⟩,⟨⟨(R Z560 u79 79),(R (R Z5456 u96 96) u103 103),(R Z560 u79 79),(R Z560 u79 79)⟩,(R u60 Z1420 60),(R u113 Z2549 113),(R (R Z4300 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z992,(R (R (R Z5698 u56 56) u112 112) u120 120),Z992,Z992⟩,Z1760,(R u127 Z3042 127)⟩,⟨⟨Z282,Z4995,Z282,Z282⟩,⟨Z1137,(R (R Z6935 u16 16) u80 80),Z1137,Z1137⟩,Z2031,Z3501⟩,⟨⟨Z459,(R (R Z5174 u56 56) u120 120),Z459,Z459⟩,⟨Z1316,Z7495,Z1316,Z1316⟩,(R u45 Z2333 45),Z3866⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z5499 u56 56) u112 112) u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,Z1453,(R u113 Z2603 113),(R (R Z4454 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4851 u96 96) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1016,(R (R Z5757 u56 56) u120 120),Z1016,Z1016⟩,Z1825,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨Z299,(R Z5042 u112 112),Z299,Z299⟩,⟨Z1175,(R (R Z7190 u16 16) u80 80),Z1175,Z1175⟩,(R u45 Z2096 45),Z3613⟩,⟨⟨Z495,(R Z5355 u103 103),Z495,Z495⟩,Z1354,(R u127 (R u109 Z2420 109) 127),Z4062⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R Z5554 u112 112),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z2680 u120 120) u124 124),Z4556⟩⟩,⟨⟨⟨Z173,Z4914,Z173,Z173⟩,⟨Z1036,(R (R (R (R Z5828 u56 56) u103 103) u112 112) u120 120),Z1036,Z1036⟩,(R Z1920 u103 103),Z3357⟩,⟨⟨Z354,(R Z5104 u96 96),Z354,Z354⟩,⟨Z1200,(R (R Z7400 u16 16) u80 80),Z1200,Z1200⟩,(R Z2185 u108 108),Z3674⟩,⟨⟨Z512,(R (R (R Z5408 u56 56) u112 112) u120 120),Z512,Z512⟩,Z1401,(R u113 Z2513 113),Z4138⟩,⟨⟨Z922,(R (R Z5594 u56 56) u120 120),Z922,Z922⟩,(R u29 Z1555 29),Z2770,(R (R (R Z4694 u56 56) u112 112) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19522 ok19522)
