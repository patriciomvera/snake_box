import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s21073 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 12080144436) (lf 1106053) (lf 1106053)) (node (lf 1351139264859291684) (lf 123157382692916) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 14430150867) (lf 13959987236) (lf 14430150867) (lf 14430150867)) (lf 16577880275)) (node (node (lf 96217938911367) (lf 98966247473176) (lf 96217938911367) (lf 96217938911367)) (node (lf 34638307581975) (lf 14362214486) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 17181802604) (lf 53332287348809) (lf 53332287348809)) (lf 3350935)) (node (node (lf 3825410071) (lf 10469900316) (lf 3825410071) (lf 3825410071)) (node (lf 1466539) (lf 1130522266879852612) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 9076870049835984470086) (lf 1826911) (lf 1826911)) (lf 3375433)) (node (node (lf 1351843) (lf 11274879016) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 12349194296) (lf 117111747289221) (lf 117111747289221)) (lf 15638257863) (lf 878287699444989976))) (node (node (node (lf 4630814725) (lf 112155421147203) (lf 4630814725) (lf 4630814725)) (node (lf 1360147564766552106) (lf 123157516910646) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 119311307530437) (lf 135251071254566) (lf 119311307530437) (lf 119311307530437)) (lf 1135041812513849524)) (node (node (lf 46732801187861) (lf 918817894384107544) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 1130504671472320532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441764505) (lf 9076770962947600744504) (lf 119311441764505) (lf 119311441764505)) (lf 3490079)) (node (node (lf 118759605084308) (lf 7895990176750040891422) (lf 118759605084308) (lf 118759605084308)) (node (lf 8389107741) (lf 130855843250203) (lf 8389107741) (lf 8389107741)) (node (lf 141302345474257) (lf 1108019662711341172) (lf 141302345474257) (lf 141302345474257)) (lf 3424597)) (node (node (lf 1368103) (lf 8264961094718503436332) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 127557308629096) (lf 48933166964805) (lf 48933166964805)) (lf 128108541542568) (lf 1135014318682636312))) (node (node (node (lf 13355835527) (lf 14362001475) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 123158187999296) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 129755526299716) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7852597337)) (node (node (lf 6641530511650192507012) (lf 711654508266242076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288719541) (lf 1130537658029604902) (lf 106115288719541) (lf 106115288719541)) (node (lf 614427) (lf 1044949475913433156) (lf 614427) (lf 614427)) (lf 3522861)) (node (node (lf 1302559) (lf 10603790366) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 1130537662458789992) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 1153056760509939822) (lf 1892515) (lf 1892515)) (lf 3440993)) (node (node (lf 8486322024707295297670) (lf 100067235512366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710789) (lf 13959856148) (lf 59928551710789) (lf 59928551710789)) (lf 68726792233005) (lf 954870333855924252))) (node (node (node (lf 13624500363) (lf 7084261376612771282968) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573461) (lf 123158993305676) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441649815) (lf 15973613678) (lf 119311441649815) (lf 119311441649815)) (lf 14020088513050675216444)) (node (node (lf 118207768879239) (lf 8265006121918684200988) (lf 118207768879239) (lf 118207768879239)) (node (lf 499739) (lf 16846274670) (lf 499739) (lf 499739)) (node (lf 6510321693) (lf 972891882009591878) (lf 6510321693) (lf 6510321693)) (lf 3391803)) (node (node (lf 532511) (lf 1134993975838375966) (lf 532511) (lf 532511)) (node (lf 140750441922744) (lf 16509927542) (lf 140750441922744) (lf 140750441922744)) (lf 15638241445) (lf 3424633)) (node (node (lf 1044936279962468516) (lf 864790089333997620) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 121509793800333) (lf 134150485868566) (lf 121509793800333) (lf 121509793800333)) (lf 62129856700463) (lf 13087522846)))) (node (node (node (node (lf 1597573) (lf 954870336271843392) (lf 1597573) (lf 1597573)) (node (lf 130303739125901) (lf 9298023804341949300790) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134419) (lf 134151425392676) (lf 14430134419) (lf 14430134419)) (lf 8389566579)) (node (node (lf 95668115988614) (lf 100065759117336) (lf 95668115988614) (lf 95668115988614)) (node (lf 93696104730989123407855638) (lf 16912449648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106505241) (lf 135256305746036) (lf 48934106505241) (lf 48934106505241)) (lf 3514795)) (node (node (lf 3825410069) (lf 756691606333358110) (lf 3825410069) (lf 3825410069)) (node (lf 2056363) (lf 1130537660042870852) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 1062968273274765400) (lf 6376054815) (lf 6376054815)) (lf 3375437)) (node (node (lf 1351717) (lf 8265096200508301541416) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 15570419816) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040911015) (lf 878300893584719896))) (node (node (node (lf 11074183301) (lf 1008918479804039244) (lf 11074183301) (lf 11074183301)) (node (lf 855780147877691534) (lf 105560633049152) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 117112149942421) (lf 1153029267886997542) (lf 117112149942421) (lf 117112149942421)) (lf 7986667575)) (node (node (lf 117108257235091) (lf 10201186328) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772813353) (lf 140754333892628) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008925627905638552) (lf 9076870042139403075640) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3260709)) (node (node (lf 1302683) (lf 7822230222052832739358) (lf 1302683) (lf 1302683)) (node (lf 16980123837) (lf 17181573147) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 1153049062452035672) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424599)) (node (node (lf 88859811120685952352403462) (lf 105564659515436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047028807) (lf 1044953870336065624) (lf 7047028807) (lf 7047028807)) (lf 16040960235) (lf 878288799225069596))) (node (node (node (lf 891803995751956615) (lf 15033720928) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 31339638579237) (lf 639048) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254343) (lf 17181474884) (lf 65426915254343) (lf 65426915254343)) (lf 1693418338862825528)) (node (node (lf 1237015) (lf 92369446043676) (lf 1237015) (lf 1237015)) (node (lf 101717107875993) (lf 16845930564) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056413) (lf 1107999870696734788) (lf 2056413) (lf 2056413)) (lf 3506479)) (node (node (lf 855771350710796430) (lf 112160789856286) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 140754334629998) (lf 12953575583) (lf 12953575583)) (lf 8929278100447367282850) (lf 3162467)) (node (node (lf 3825541159) (lf 864786793483468846) (lf 3825541159) (lf 3825541159)) (node (lf 1495254456089550922) (lf 936856484565254164) (lf 1495254456089550922) (lf 1495254456089550922)) (lf 139104127590605) (lf 10469531676))) (node (node (node (lf 112711552835723) (lf 7084306412609045069848) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025301) (lf 14362001486) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 127557845188696) (lf 135804116066455) (lf 135804116066455)) (lf 141304224653501)) (node (node (lf 100615985488007) (lf 1134992876326420508) (lf 100615985488007) (lf 100615985488007)) (node (lf 352283) (lf 16846340214) (lf 352283) (lf 352283)) (node (lf 8389369933) (lf 1098992671576195142) (lf 8389369933) (lf 8389369933)) (lf 3375425)) (node (node (lf 4362313753) (lf 7822230227550390878248) (lf 4362313753) (lf 4362313753)) (node (lf 614467) (lf 129756331868268) (lf 614467) (lf 614467)) (lf 16443547845) (lf 3539321)) (node (node (lf 3154485291) (lf 105565196386356) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 9002893895968383074326) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040935598) (lf 954870334929666092)))) (node (node (node (node (lf 1204363) (lf 12885450816) (lf 1204363) (lf 1204363)) (node (lf 1062952877763674276) (lf 1135007169977581622) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933972254741) (lf 1153022670682914852) (lf 48933972254741) (lf 48933972254741)) (lf 68727329169461)) (node (node (lf 12013707411) (lf 8265006119719660945432) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 129752775098476) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 1153029269094957112) (lf 53332287332377) (lf 53332287332377)) (lf 3211529)) (node (node (lf 101715094462613) (lf 7895981169550786134046) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575917) (lf 138002669551686) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 1071984268622545000) (lf 14967038111) (lf 14967038111)) (lf 3490125)) (node (node (lf 99517413531813) (lf 963862686750916648) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630151028807) (lf 16509943926) (lf 56630151028807) (lf 56630151028807)) (lf 9076870068535266164902) (lf 918817891968114712))) (node (node (node (lf 188423) (lf 138546787237955) (lf 188423) (lf 188423)) (node (lf 1071961176664227982) (lf 112163071557696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307415701) (lf 118759604551736) (lf 119311307415701) (lf 119311307415701)) (lf 1112522164304265398)) (node (node (lf 99516339658901) (lf 117657945423896) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655849) (lf 1130504671606538262) (lf 3825655849) (lf 3825655849)) (node (lf 778333) (lf 936857587298123844) (lf 778333) (lf 778333)) (lf 3260711)) (node (node (lf 10478164998020038606868) (lf 98966650126366) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 1130534362850115672) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 9003074085033454960744) (lf 1892581) (lf 1892581)) (lf 3359067)) (node (node (lf 127005875314855) (lf 963864885774172204) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047159881) (lf 1108004265119367256) (lf 7047159881) (lf 7047159881)) (lf 15772246187) (lf 878300893853155356))) (node (node (node (lf 598057) (lf 16912449603) (lf 598057) (lf 598057)) (node (lf 64325255864341) (lf 14362001480) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151174) (lf 129755660517446) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056315)) (node (node (lf 84023517546404981246148614) (lf 8264925057125391384604) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288604825) (lf 2056400) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728715) (lf 9076770969544670511172) (lf 1728715) (lf 1728715)) (lf 3424565)) (node (node (lf 8191210140077751713934) (lf 7896161313535881281566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 13959807116) (lf 1581121) (lf 1581121)) (lf 7047258149) (lf 3375473)) (node (node (lf 7046766629) (lf 116559910174766) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 1107999867475509268) (lf 114912724082829) (lf 114912724082829)) (lf 1135037413930598572) (lf 86866250981406))) (node (node (node (lf 112711552966797) (lf 8264898033328603856920) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759956) (lf 963886876006727764) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 135254426697816) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9335178535360133824700)) (node (node (lf 7895918115861830975622) (lf 1008892084881047580) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548467) (lf 1130511270958104632) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 8707836089169320017990) (lf 16980386013) (lf 16980386013)) (lf 3547567)) (node (node (lf 6510092317) (lf 819747496393097256) (lf 6510092317) (lf 6510092317)) (node (lf 1663171) (lf 1062977064804384872) (lf 1663171) (lf 1663171)) (lf 7047274567) (lf 3391869)) (node (node (lf 15772000427) (lf 12080185396) (lf 15772000427) (lf 15772000427)) (node (lf 1504262754990153798) (lf 1107999867609726998) (lf 1504262754990153798) (lf 1504262754990153798)) (lf 1657386792662171752) (lf 1135001672419401772)))) (node (node (node (node (lf 303109) (lf 138546787188803) (lf 303109) (lf 303109)) (node (lf 1062952877763625100) (lf 12214452278) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400632852) (lf 118758396592166) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664461493)) (node (node (lf 7748434236364146507923) (lf 1008889885857742872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 698140415546802196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288921) (lf 1107999869891428408) (lf 6510288921) (lf 6510288921)) (lf 3490077)) (node (node (lf 101165338640532) (lf 7084333437505344225310) (lf 101165338640532) (lf 101165338640532)) (node (lf 4094074909) (lf 140754334302278) (lf 4094074909) (lf 4094074909)) (node (lf 141302345490649) (lf 1099008065410072684) (lf 141302345490649) (lf 141302345490649)) (lf 3490127)) (node (node (lf 8412526040113757855906) (lf 138549740404776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117661100425350) (lf 1071957875914293304) (lf 117661100425350) (lf 117661100425350)) (lf 7584161833) (lf 954870333587488792))) (node (node (node (lf 4764917767) (lf 1135023662652096579) (lf 4764917767) (lf 4764917767)) (node (lf 7717969971) (lf 9298113881832055013440) (lf 7717969971) (lf 7717969971)) (node (lf 134704470204565) (lf 108864805060676) (lf 134704470204565) (lf 134704470204565)) (lf 7986913337)) (node (node (lf 117110136316053) (lf 138548666662936) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639449) (lf 1130504672680280102) (lf 3825639449) (lf 3825639449)) (node (lf 778315) (lf 9002902928456405270596) (lf 778315) (lf 778315)) (lf 3391789)) (node (node (lf 990878240020267148) (lf 8265006123018195828766) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592311) (lf 1062977065811017832) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 1153056760107286632) (lf 1876131) (lf 1876131)) (lf 3490139)) (node (node (lf 6715398561535624495238) (lf 138550008840236) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13758980235) (lf 1099009160492515438) (lf 13758980235) (lf 13758980235)) (lf 62129722662957) (lf 107212853280796))) (node (node (node (lf 11476770955) (lf 8264843990133075312664) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 16912449608) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 17181491270) (lf 119311441748119) (lf 119311441748119)) (lf 2056427)) (node (node (lf 87421443301511) (lf 98966515908636) (lf 87421443301511) (lf 87421443301511)) (node (lf 864792845495894168) (lf 16846258284) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9224371956932425629850) (lf 9076843027138708570180) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408183)) (node (node (lf 6509813789) (lf 116558836432926) (lf 6509813789) (lf 6509813789)) (node (lf 106115624304824) (lf 14496661592) (lf 106115624304824) (lf 106115624304824)) (lf 6778560549) (lf 3482023)) (node (node (lf 128105521160359) (lf 138550143057966) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306155323589) (lf 101165136543766) (lf 130306155323589) (lf 130306155323589)) (lf 1135037413527748780) (lf 963857187447791646))) (node (node (node (lf 918828892453707914) (lf 774702706307989528) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1499191) (lf 1135023662652325972) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 135255500439656) (lf 53332287348821) (lf 53332287348821)) (lf 141304157438144)) (node (node (lf 7896026205551422750854) (lf 116558702215196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 1130538758749208632) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 9003056051943247773766) (lf 14832803997) (lf 14832803997)) (lf 3162439)) (node (node (lf 794689) (lf 8265006128515753967656) (lf 794689) (lf 794689)) (node (lf 97926090784102505085681668) (lf 1071939184216621078) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7986798631) (lf 3506557)) (node (node (lf 8633859947400709554314) (lf 116560312827956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1835217) (lf 9002758795676143108132) (lf 1835217) (lf 1835217)) (lf 7986913395) (lf 98961281540148))))) (node (node (node (node (node (lf 1138821) (lf 12214362166) (lf 1138821) (lf 1138821)) (node (lf 1351139265865949226) (lf 12080513076) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 16309199059) (lf 118758262374436) (lf 16309199059) (lf 16309199059)) (lf 16577880243)) (node (node (lf 86871016292486) (lf 7084369463003828371480) (lf 86871016292486) (lf 86871016292486)) (node (lf 65424633159703) (lf 138552827412566) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 134156391448686) (lf 6510288983) (lf 6510288983)) (lf 3416479)) (node (node (lf 5972893719) (lf 138548935098396) (lf 5972893719) (lf 5972893719)) (node (lf 1466523) (lf 1130531062973005892) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 9076897071433748742214) (lf 6510338135) (lf 6510338135)) (lf 3408201)) (node (node (lf 1368227) (lf 954855485617061928) (lf 1368227) (lf 1368227)) (node (lf 1026937276964839618) (lf 13154500676) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 15638257831) (lf 711652308504789016))) (node (node (node (lf 10000375941) (lf 954875276826345539) (lf 10000375941) (lf 10000375941)) (node (lf 1360147564766552102) (lf 12214730806) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 134704738771155) (lf 17181229094) (lf 134704738771155) (lf 134704738771155)) (lf 1103514964915290292)) (node (node (lf 83418980840614172431630340) (lf 112160387203096) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 1130522263658627092) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 9003056044246666379320) (lf 123709622509721) (lf 123709622509721)) (lf 3211553)) (node (node (lf 237595) (lf 8264925058224903012382) (lf 237595) (lf 237595)) (node (lf 12953559221) (lf 130855843356782) (lf 12953559221) (lf 12953559221)) (node (lf 141302345441489) (lf 8707908156658962727000) (lf 141302345441489) (lf 141302345441489)) (lf 3473749)) (node (node (lf 30239724216359) (lf 100067101294636) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 130855843512430) (lf 57729259987013) (lf 57729259987013)) (lf 128108541542568) (lf 10200834072))) (node (node (node (lf 11208417415) (lf 14362894422) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 12885819456) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 130855037943876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7852597305)) (node (node (lf 7822122132367603810436) (lf 711654510547943452) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107974297) (lf 140754334040102) (lf 101717107974297) (lf 101717107974297)) (node (lf 104576584825608356753915930) (lf 1062963874422947908) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3359023)) (node (node (lf 10551960982613777399830) (lf 7896125284738862252062) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 1130538761970434152) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 1153056760912593012) (lf 1990891) (lf 1990891)) (lf 3473761)) (node (node (lf 1384489) (lf 864786790799114286) (lf 1384489) (lf 1384489)) (node (lf 12249124504285601153092) (lf 134150351650836) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 110016824868412175078228012) (lf 1008913529384468508))) (node (node (node (lf 7453250302387237781643) (lf 8264852997332330070040) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447573) (lf 13691125836) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 16376266868) (lf 135804250415255) (lf 135804250415255)) (lf 14020088513050138345532)) (node (node (lf 118209782161559) (lf 864776897878818844) (lf 118209782161559) (lf 118209782161559)) (node (lf 516147) (lf 16846323828) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 1044949476047650886) (lf 6241820749) (lf 6241820749)) (lf 3473723)) (node (node (lf 794655) (lf 10604118046) (lf 794655) (lf 794655)) (node (lf 140750441906360) (lf 1044942875085570116) (lf 140750441906360) (lf 140750441906360)) (lf 16443613413) (lf 3449251)) (node (node (lf 127555698237606) (lf 7822284277342989189172) (lf 127555698237606) (lf 127555698237606)) (node (lf 130305886822541) (lf 135249997512726) (lf 130305886822541) (lf 130305886822541)) (lf 61030076637231) (lf 107213658587176)))) (node (node (node (node (lf 1138823) (lf 1008911876090257472) (lf 1138823) (lf 1138823)) (node (lf 130304812884133) (lf 105565330604086) (lf 130304812884133) (lf 130304812884133)) (node (lf 8929188018558074372242) (lf 135250937036836) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 8389566549)) (node (node (lf 1204243) (lf 864774696171208728) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 2056219) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401625) (lf 17181868148) (lf 5973401625) (lf 5973401625)) (lf 3547567)) (node (node (lf 466969) (lf 92369580261406) (lf 466969) (lf 466969)) (node (lf 2056347) (lf 1130538759554515012) (lf 2056347) (lf 2056347)) (node (lf 6375989279) (lf 1108004269548552280) (lf 6375989279) (lf 6375989279)) (lf 3391821)) (node (node (lf 29140078370853) (lf 9298113868637915480104) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 15838855276) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577781959) (lf 878301993096364056))) (node (node (node (lf 13221666949) (lf 112163273179212) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260774) (lf 1135012667535720512) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470319253) (lf 1062963872409681958) (lf 134704470319253) (lf 134704470319253)) (lf 135805928259798)) (node (node (lf 99516339626131) (lf 7896161310237346398232) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655861) (lf 1130494776001740822) (lf 3825655861) (lf 3825655861)) (node (lf 119311374647448) (lf 9076897063737167347768) (lf 119311374647448) (lf 119311374647448)) (lf 3326245)) (node (node (lf 1269907) (lf 7896017198347805163550) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 17181925584) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564909264) (lf 9076870059731589120088) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3473751)) (node (node (lf 100617059377319) (lf 11543314476) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745221) (lf 1062968268845580376) (lf 57730333745221) (lf 57730333745221)) (lf 15906726091) (lf 878294296783290396))) (node (node (node (lf 598021) (lf 15033172035) (lf 598021) (lf 598021)) (node (lf 29140480991253) (lf 1008922871206674504) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 13960265798) (lf 48934106488855) (lf 48934106488855)) (lf 1693418338862694456)) (node (node (lf 47830836387863) (lf 6641602571436743295004) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288703145) (lf 13288824902) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827027) (lf 140751448604740) (lf 1827027) (lf 1827027)) (lf 3522863)) (node (node (lf 999886538786652302) (lf 963857187447881758) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292335) (lf 1130538762775740532) (lf 12819292335) (lf 12819292335)) (lf 7315726437) (lf 3342691)) (node (node (lf 7046766631) (lf 105564793733166) (lf 7046766631) (lf 7046766631)) (node (lf 1495254456089550916) (lf 936857584076898324) (lf 1495254456089550916) (lf 1495254456089550916)) (lf 139104127590573) (lf 13087506460))) (node (node (node (lf 95118293049477) (lf 756688305114120216) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322458773) (lf 1135030259721961550) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 129756868477016) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445872513900345131228)) (node (node (lf 118208171532423) (lf 10469572636) (lf 118208171532423) (lf 118208171532423)) (node (lf 1007659) (lf 2097179) (lf 1007659) (lf 1007659)) (node (lf 8389369885) (lf 1107999870830952518) (lf 8389369885) (lf 8389369885)) (lf 3408193)) (node (node (lf 6509797401) (lf 9297969753449839362088) (lf 6509797401) (lf 6509797401)) (node (lf 680003) (lf 135253890007158) (lf 680003) (lf 680003)) (lf 16443547813) (lf 3187075)) (node (node (lf 7181033515) (lf 954862082686779444) (lf 7181033515) (lf 7181033515)) (node (lf 1504253957890457670) (lf 1044949472826425366) (lf 1504253957890457670) (lf 1504253957890457670)) (lf 16040902830) (lf 1008900880973979692)))) (node (node (node (node (lf 1597579) (lf 13087801408) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 12214403126) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135043605) (lf 9003056033251550101540) (lf 64327135043605) (lf 64327135043605)) (lf 139104664576213)) (node (node (lf 14161191059) (lf 864774698855563288) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 138004279705704) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 972891881070067768) (lf 5973385289) (lf 5973385289)) (lf 3326217)) (node (node (lf 119307280507029) (lf 8264916051025648255006) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575901) (lf 1130531063107223622) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 1099005866386817128) (lf 1843297) (lf 1843297)) (lf 3539277)) (node (node (lf 95119098552453) (lf 117659019165736) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217785703672605851654) (lf 2097294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1908841) (lf 918841536568459288))) (node (node (node (lf 319495) (lf 639043) (lf 319495) (lf 319495)) (node (lf 8781505959233624260750) (lf 1008911876090347584) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771093) (lf 127555697705016) (lf 134704738771093) (lf 134704738771093)) (lf 135805122822326)) (node (node (lf 117108525703317) (lf 9298167903037351002136) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825655833) (lf 1130531059885998102) (lf 3825655833) (lf 3825655833)) (node (lf 761939) (lf 7969885260326791331908) (lf 761939) (lf 761939)) (lf 3309863)) (node (node (lf 103914386137229) (lf 8264961087021922041886) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091053) (lf 1130537661385048152) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 1153051262549065832) (lf 1925349) (lf 1925349)) (lf 3391835)) (node (node (lf 127004935774343) (lf 117659287601196) (lf 127004935774343) (lf 127004935774343)) (node (lf 12101532535098123534404) (lf 1099005861957632104) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 9224444023324234301610) (lf 878301993364799516))) (node (node (node (lf 4899282969) (lf 16913031292) (lf 4899282969) (lf 4899282969)) (node (lf 64324987297813) (lf 123152819290184) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 130855172161606) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1024123)) (node (node (lf 87421443301523) (lf 95667980976156) (lf 87421443301523) (lf 87421443301523)) (node (lf 7084382990303170461848) (lf 16846094424) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 2056403) (lf 1153040265016705092) (lf 2056403) (lf 2056403)) (lf 3473717)) (node (node (lf 2080612377) (lf 8265096195010743402526) (lf 2080612377) (lf 2080612377)) (node (lf 1441187619047702584) (lf 140747421614100) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315693637) (lf 3408241)) (node (node (lf 7046897705) (lf 117659421818926) (lf 7046897705) (lf 7046897705)) (node (lf 130305886871749) (lf 140751448211476) (lf 130305886871749) (lf 130305886871749)) (lf 1067481769849749676) (lf 918821190502998046))) (node (node (node (lf 774704907278172292) (lf 92369177608216) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002839869819446395028) (lf 117661971955796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 129757942218856) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141304224555201)) (node (node (lf 7896026205551489900690) (lf 10469621788) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548459) (lf 1130522266074546232) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 9076770970644182138950) (lf 15101304989) (lf 15101304989)) (lf 3178821)) (node (node (lf 532505) (lf 8264961092519480180776) (lf 532505) (lf 532505)) (node (lf 1728707) (lf 1099005861823414376) (lf 1728707) (lf 1728707)) (lf 7047274535) (lf 3416479)) (node (node (lf 11745452171) (lf 112162266251316) (lf 11745452171) (lf 11745452171)) (node (lf 15034097868) (lf 9076770944255903072278) (lf 15034097868) (lf 15034097868)) (lf 202317723713644) (lf 11543273516)))) (node (node (node (node (lf 565253) (lf 1335368) (lf 565253) (lf 565253)) (node (lf 1433647) (lf 116560447045686) (lf 1433647) (lf 1433647)) (node (lf 102762974708232082422267924) (lf 127554489745446) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 139104664330421)) (node (node (lf 1220629) (lf 83570400493592) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1130485979774369812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973286937) (lf 8560262128882793775160) (lf 5973286937) (lf 5973286937)) (lf 3359007)) (node (node (lf 118757524684948) (lf 7527055295275178770462) (lf 118757524684948) (lf 118757524684948)) (node (lf 8389107765) (lf 138004280246376) (lf 8389107765) (lf 8389107765)) (node (lf 141302345490641) (lf 140753327751276) (lf 141302345490641) (lf 141302345490641)) (lf 3539279)) (node (node (lf 8412490009117514285188) (lf 7084333445201925619756) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 126457193447558) (lf 1098979473678565432) (lf 126457193447558) (lf 126457193447558)) (lf 62129453998121) (lf 1008913529116033048))) (node (node (node (lf 4765048839) (lf 1135023667417153620) (lf 4765048839) (lf 4765048839)) (node (lf 12282405043) (lf 116561118134336) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406084) (lf 13960249412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986815065)) (node (node (lf 99516339626117) (lf 6420178592157042720796) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543145) (lf 1130511269750145062) (lf 4362543145) (lf 4362543145)) (node (lf 1007711) (lf 9076689904751377694788) (lf 1007711) (lf 1007711)) (lf 3440941)) (node (node (lf 990895282651873428) (lf 864777997390446622) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592303) (lf 1130533264412213352) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 1153055660864077932) (lf 1925351) (lf 1925351)) (lf 3318163)) (node (node (lf 8486322024707362447522) (lf 8264952088618760306734) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772246155) (lf 1108016359747272814) (lf 15772246155) (lf 15772246155)) (lf 68727060930637) (lf 918841536836894748))) (node (node (node (lf 13624254603) (lf 85772107743256) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593222676) (lf 7896161338824648720460) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610110881991) (lf 14497218648) (lf 122610110881991) (lf 122610110881991)) (lf 2072701)) (node (node (lf 100615985504407) (lf 8264961085922410414108) (lf 100615985504407) (lf 100615985504407)) (node (lf 864792845361676440) (lf 15972810779) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510321749) (lf 1153049061109858372) (lf 6510321749) (lf 6510321749)) (lf 3424567)) (node (node (lf 253977) (lf 117658348077086) (lf 253977) (lf 253977)) (node (lf 1153027620231151800) (lf 15570403432) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15906709733) (lf 3506545)) (node (node (lf 128105521160357) (lf 7896026217641687826484) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724033677) (lf 108861718052886) (lf 114912724033677) (lf 114912724033677)) (lf 1957999) (lf 1008913529518686238))) (node (node (node (lf 7527046286980775231620) (lf 94568200896536) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339772698647) (lf 14227996756) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603593) (lf 17181769832) (lf 48934106603593) (lf 48934106603593)) (lf 141304157438144)) (node (node (lf 1253401) (lf 117658213859356) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 140754334187576) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 9076843028238220197958) (lf 16980353229) (lf 16980353229)) (lf 3211591)) (node (node (lf 10625756967207314882584) (lf 105564391079976) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 97926681079912863791333380) (lf 882796795959738406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6912794663) (lf 3539325)) (node (node (lf 1417261) (lf 963869283820683316) (lf 1417261) (lf 1417261)) (node (lf 15034097868) (lf 101166076067876) (lf 15034097868) (lf 15034097868)) (lf 16577896691) (lf 954870335466537012))))) (node (node (node (node (node (lf 1204357) (lf 13087719478) (lf 1204357) (lf 1204357)) (node (lf 1351139265865949220) (lf 138550545711156) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 14295916691) (lf 127554355527716) (lf 14295916691) (lf 14295916691)) (lf 16309182643)) (node (node (lf 95667109314694) (lf 819738700300075032) (lf 95667109314694) (lf 95667109314694)) (node (lf 93694038668630720082395158) (lf 15033303136) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348761) (lf 135255903092846) (lf 53332287348761) (lf 53332287348761)) (lf 3449251)) (node (node (lf 204821) (lf 7084306415907579953182) (lf 204821) (lf 204821)) (node (lf 2056371) (lf 1062957274601717828) (lf 2056371) (lf 2056371)) (node (lf 6510338127) (lf 1153056757825585222) (lf 6510338127) (lf 6510338127)) (lf 3424585)) (node (node (lf 1400995) (lf 1134999473396236328) (lf 1400995) (lf 1400995)) (node (lf 954875284410613892) (lf 1704078) (lf 954875284410613892) (lf 954875284410613892)) (lf 16577847527) (lf 878288798956634136))) (node (node (node (lf 11074117765) (lf 954875284275494988) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 138550679928886) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307530389) (lf 8560118003799113007142) (lf 119311307530389) (lf 119311307530389)) (lf 1135041811574325428)) (node (node (lf 86321931657363) (lf 963853888912998424) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 1130531059751780372) (lf 1515577) (lf 1515577)) (node (lf 123709622493337) (lf 9076843020541638803512) (lf 123709622493337) (lf 123709622493337)) (lf 3178789)) (node (node (lf 253979) (lf 95668115193886) (lf 253979) (lf 253979)) (node (lf 12953559213) (lf 138005085552756) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976714764496) (lf 9003056061838852423768) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3359063)) (node (node (lf 88859811084653856798556166) (lf 864785691287486508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 134154378395764) (lf 4899528773) (lf 4899528773)) (lf 15638249640) (lf 10201096216))) (node (node (node (lf 13355901063) (lf 1135030259721961539) (lf 13355901063) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 138551351017536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834291348) (lf 134153572876356) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7852466233)) (node (node (lf 7822230218758660702340) (lf 86871887822876) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288719529) (lf 16845832248) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827037) (lf 1071971073677705284) (lf 1827037) (lf 1827037)) (lf 3408175)) (node (node (lf 105014031999119) (lf 8265060166213724373022) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575607) (lf 140754334580840) (lf 12953575607) (lf 12953575607)) (lf 1925315) (lf 3490145)) (node (node (lf 2751782949) (lf 7822284274044454305838) (lf 2751782949) (lf 2751782949)) (node (lf 1495245658989871172) (lf 936849887495389204) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 139104127639757) (lf 1134992876326379548))) (node (node (node (lf 95118293049483) (lf 86871619387416) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973625493) (lf 138552156323916) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 16510484598) (lf 118211661586583) (lf 118211661586583)) (lf 114852565098911132447113276)) (node (node (lf 100615985488019) (lf 105563585773596) (lf 100615985488019) (lf 100615985488019)) (node (lf 516139) (lf 16509747227) (lf 516139) (lf 516139)) (node (lf 8389369941) (lf 1062963874557165638) (lf 8389369941) (lf 8389369941)) (lf 3506491)) (node (node (lf 6510092319) (lf 138549069316126) (lf 6510092319) (lf 6510092319)) (node (lf 565315) (lf 140750642839620) (lf 565315) (lf 565315)) (lf 15906676933) (lf 3473785)) (node (node (lf 127555698237604) (lf 8265006135112823734324) (lf 127555698237604) (lf 127555698237604)) (node (lf 8707854109071898132676) (lf 7969822184643240591382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040935654) (lf 11275624488)))) (node (node (node (node (lf 1204359) (lf 1008913531800387648) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 1008906378532159542) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 17181212708) (lf 1744981) (lf 1744981)) (lf 8389566517)) (node (node (lf 1543675923) (lf 7527136356769936703512) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 1269900) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 17181884534) (lf 53332287332425) (lf 53332287332425)) (lf 3383707)) (node (node (lf 729113) (lf 6420241643651337650206) (lf 729113) (lf 729113)) (node (lf 9224227824150015983770) (lf 140750642962500) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 140751985573976) (lf 15101321431) (lf 15101321431)) (lf 3440973)) (node (node (lf 88255274378863047984037892) (lf 116559507521576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 15973073006) (lf 1630279) (lf 1630279)) (lf 16577781927) (lf 878307490654584856))) (node (node (node (lf 13221798021) (lf 1135019264605519939) (lf 13221798021) (lf 13221798021)) (node (lf 1071952929991475342) (lf 12885491776) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510599237781) (lf 9003056034351061729318) (lf 121510599237781) (lf 121510599237781)) (lf 135805928259766)) (node (node (lf 117108525670547) (lf 8265096191712208519192) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558553) (lf 10066550806) (lf 35737953558553) (lf 35737953558553)) (node (lf 123159866687640) (lf 1153055657374416952) (lf 123159866687640) (lf 123159866687640)) (lf 3162407)) (node (node (lf 1269899) (lf 8264952079822667284510) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 1130531064315183192) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214430691536) (lf 9076897081329353392216) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3490135)) (node (node (lf 127005338443943) (lf 112161729380396) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973286981) (lf 1071975468100337752) (lf 5973286981) (lf 5973286981)) (lf 16040943819) (lf 878296495806578716))) (node (node (node (lf 335897) (lf 15033983072) (lf 335897) (lf 335897)) (node (lf 64324987412501) (lf 1135023662652096584) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254295) (lf 118760544075846) (lf 65426915254295) (lf 65426915254295)) (lf 1693418338057388088)) (node (node (lf 47832447000599) (lf 94568469331996) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288703129) (lf 16845946950) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 8560262135479863541828) (lf 1827019) (lf 1827019)) (lf 3375413)) (node (node (lf 999903581552459926) (lf 1134993975838097438) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292319) (lf 140754334679156) (lf 12819292319) (lf 12819292319)) (lf 7852597349) (lf 3342701)) (node (node (lf 3825541157) (lf 11677532206) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082885) (lf 1044949472692207636) (lf 114912724082885) (lf 114912724082885)) (lf 139104127393965) (lf 774706001822973982))) (node (node (node (lf 112710479093893) (lf 7822176175558769311768) (lf 112710479093893) (lf 112710479093893)) (node (lf 6936804533563976614036) (lf 15033172046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 130856380121176) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445872513900345000124)) (node (node (lf 118209782210711) (lf 8265060165114212745244) (lf 118209782210711) (lf 118209782210711)) (node (lf 94905178124558540946620442) (lf 2097275) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305045) (lf 140751448621126) (lf 15101305045) (lf 15101305045)) (lf 3473729)) (node (node (lf 532509) (lf 98967321215016) (lf 532509) (lf 532509)) (node (lf 1614019) (lf 1062968268711362648) (lf 1614019) (lf 1614019)) (lf 15369543845) (lf 3219847)) (node (node (lf 11745468587) (lf 98963563282484) (lf 11745468587) (lf 11745468587)) (node (lf 1504262753983479878) (lf 1062963871335940118) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 131407344877742) (lf 1008913530458210348)))) (node (node (node (node (lf 1597587) (lf 112155286896707) (lf 1597587) (lf 1597587)) (node (lf 1062952877763674252) (lf 8265060179407863906358) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726248130400632900) (lf 1153049058962374692) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104664576181)) (node (node (lf 12013723795) (lf 9298023787849274884120) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 129752775114860) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385241) (lf 1044949475108126776) (lf 5973385241) (lf 5973385241)) (lf 3277077)) (node (node (lf 119309428007063) (lf 774706004842872862) (lf 119309428007063) (lf 119309428007063)) (node (lf 8389140541) (lf 1062958374113345606) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348696) (lf 1108013065641574504) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359055)) (node (node (lf 99517145063557) (lf 1008898683024703528) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821732469624815622) (lf 972878684111962168) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584161895) (lf 83568118751256))) (node (node (node (lf 581639) (lf 1008922871206674499) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 12885540928) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 130854232637496) (lf 134705007206597) (lf 134705007206597)) (lf 7986913385)) (node (node (lf 99516071190661) (lf 123155503644696) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543157) (lf 16845668388) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 8560181070686570725444) (lf 761931) (lf 761931)) (lf 3326247)) (node (node (lf 121506572181645) (lf 100066161770526) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091037) (lf 1130538760896692312) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 9076870068527682142312) (lf 1990885) (lf 1990885)) (lf 3440987)) (node (node (lf 100617059360903) (lf 123156845821996) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302231115) (lf 1108013061212389480) (lf 5302231115) (lf 5302231115)) (lf 1941613) (lf 878307490923020316))) (node (node (node (lf 9740205152083657146372) (lf 5829873772398985314328) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 93089501971846011145191444) (lf 15033172040) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151126) (lf 134153707094086) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2072827)) (node (node (lf 100615582834835) (lf 810733702350274588) (lf 100615582834835) (lf 100615582834835)) (node (lf 864792845495992488) (lf 15570526312) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1728667) (lf 8707908145663846449220) (lf 1728667) (lf 1728667)) (lf 3522869)) (node (node (lf 253981) (lf 954849989938020382) (lf 253981) (lf 253981)) (node (lf 141300197744825) (lf 13288702022) (lf 141300197744825) (lf 141300197744825)) (lf 7852564549) (lf 3441009)) (node (node (lf 101716168335525) (lf 9298167915131978907694) (lf 101716168335525) (lf 101716168335525)) (node (lf 112713566560397) (lf 9002983966861419020308) (lf 112713566560397) (lf 112713566560397)) (lf 1135037413930401964) (lf 954849988058832926))) (node (node (node (lf 918820095354028164) (lf 7084324427007554584600) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857884217955877012) (lf 9298167936022699835476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 130857453863016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249042656)) (node (node (lf 7896026202252887867526) (lf 7896161312436369653788) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548443) (lf 1130531062167699512) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 1153040265150922822) (lf 14832804045) (lf 14832804045)) (lf 3195205)) (node (node (lf 794649) (lf 100066832859176) (lf 794649) (lf 794649)) (node (lf 1613893) (lf 140753327194220) (lf 1613893) (lf 1613893)) (lf 7449927751) (lf 3441021)) (node (node (lf 15772016811) (lf 12080234548) (lf 15772016811) (lf 15772016811)) (node (lf 1712332) (lf 9076870023447705403414) (lf 1712332) (lf 1712332)) (lf 202317723713640) (lf 11677491246)))) (node (node (node (node (lf 2483200005) (lf 589891) (lf 2483200005) (lf 2483200005)) (node (lf 1360121175480811558) (lf 117659958689846) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 102762974726246480931749908) (lf 130853024677926) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1135041812513980628)) (node (node (lf 46731190542357) (lf 1134990677303164952) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 1130494775867523092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103971162662587912732344344) (lf 8781623057767711047736) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3440927)) (node (node (lf 972878684850667668) (lf 783713201815928862) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094009373) (lf 129756331991148) (lf 4094009373) (lf 4094009373)) (node (lf 123709890961617) (lf 1099009164921700462) (lf 123709890961617) (lf 123709890961617)) (lf 3375445)) (node (node (lf 8412526037914533249156) (lf 810742495758942252) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 1107986672933322808) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7047028777) (lf 83570400452632))) (node (node (node (lf 10134610055) (lf 14227767363) (lf 10134610055) (lf 10134610055)) (node (lf 12148170899) (lf 117660629778496) (lf 12148170899) (lf 12148170899)) (node (lf 8117540287063797563540) (lf 118760409858116) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7986815033)) (node (node (lf 117108525670533) (lf 7084261378811794538524) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543129) (lf 1130522264866586662) (lf 4362543129) (lf 4362543129)) (node (lf 778267) (lf 1153030369411907652) (lf 778267) (lf 778267)) (lf 3457325)) (node (node (lf 990895282651873420) (lf 9298023791147809767454) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 1130534363923857512) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 9076897093423981297774) (lf 1990887) (lf 1990887)) (lf 3375457)) (node (node (lf 8486285992611741450374) (lf 98967723868206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053954476615417994) (lf 1108019658282156148) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 68727060930605) (lf 107212853329948))) (node (node (node (lf 11476787339) (lf 6420178589958019465240) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740197) (lf 116561923440716) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881943) (lf 15570960488) (lf 122610110881943) (lf 122610110881943)) (lf 14020088513050675347548)) (node (node (lf 118208171548823) (lf 100066027552796) (lf 118208171548823) (lf 118208171548823)) (node (lf 516157) (lf 15973179502) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 1153051260133146692) (lf 6510321741) (lf 6510321741)) (lf 3522871)) (node (node (lf 4362330137) (lf 9298167906335885885470) (lf 4362330137) (lf 4362330137)) (node (lf 1153027620231151800) (lf 15973056622) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16443580645) (lf 3375481)) (node (node (lf 101166412513444) (lf 8264961099116549947444) (lf 101166412513444) (lf 101166412513444)) (node (lf 130306155323533) (lf 13959872534) (lf 130306155323533) (lf 130306155323533)) (lf 62129856929839) (lf 1134993975838007326))) (node (node (node (lf 918828892453707908) (lf 95667712540696) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424767508519) (lf 138552693194836) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401685) (lf 134156257230956) (lf 5973401685) (lf 5973401685)) (lf 17248813248)) (node (node (lf 1677910037) (lf 9298167905236374257692) (lf 1677910037) (lf 1677910037)) (node (lf 1564827) (lf 1130512371275055172) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 1153049061244076102) (lf 14832738461) (lf 14832738461)) (lf 3293511)) (node (node (lf 303139) (lf 954855485617012776) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 972868788507312166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040927463) (lf 3383707)) (node (node (lf 1351112876580225060) (lf 117659824472116) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1728595) (lf 107763145932836) (lf 1728595) (lf 1728595)) (lf 16443662547) (lf 1135006070465912884))))) (node (node (node (node (node (lf 1335429) (lf 918839882200670272) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 8265006136212335362102) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309215443) (lf 130852890460196) (lf 16309215443) (lf 16309215443)) (lf 2007157)) (node (node (lf 95668115988618) (lf 8264961083723387158552) (lf 95668115988618) (lf 95668115988618)) (node (lf 93696104730989123407855654) (lf 138553498501216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401673) (lf 17181818990) (lf 5973401673) (lf 5973401673)) (lf 3482023)) (node (node (lf 3825410069) (lf 8264898036627138740254) (lf 3825410069) (lf 3825410069)) (node (lf 1400987) (lf 1130533261996294212) (lf 1400987) (lf 1400987)) (node (lf 6376054863) (lf 1044953874765250648) (lf 6376054863) (lf 6376054863)) (lf 3457353)) (node (node (lf 1466531) (lf 7896161319033439420456) (lf 1466531) (lf 1466531)) (node (lf 1026932878448541828) (lf 14496677976) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16040911047) (lf 878296495538143256))) (node (node (node (lf 13221601413) (lf 1008918473160097859) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971407) (lf 954868679756546112) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470319301) (lf 9076626837863919976486) (lf 134704470319301) (lf 134704470319301)) (lf 2023543)) (node (node (lf 99516071190675) (lf 83570400542744) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558581) (lf 1130538756333289492) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866687700) (lf 1153049060304551992) (lf 123159866687700) (lf 123159866687700)) (lf 3195173)) (node (node (lf 1286299) (lf 810734799580200990) (lf 1286299) (lf 1286299)) (node (lf 12953559197) (lf 138005219770486) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942040) (lf 9076843038133824847960) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3408215)) (node (node (lf 88859811120682653817520134) (lf 8265006130714777223212) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286983) (lf 135253890023542) (lf 5973286983) (lf 5973286983)) (lf 15638233256) (lf 13087473688))) (node (node (node (lf 13356032135) (lf 1135030264486920288) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 13690830920) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 135253084520516) (lf 1761367) (lf 1761367)) (lf 7047159865)) (node (node (lf 7822230220957683957892) (lf 756690506821730332) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288719513) (lf 13154607172) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810643) (lf 1098992671441977412) (lf 1810643) (lf 1810643)) (lf 3457327)) (node (node (lf 122606218043535) (lf 9298077834343338311710) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 1108016358472204398) (lf 12953575599) (lf 12953575599)) (lf 1990851) (lf 3514795)) (node (node (lf 57727112241189) (lf 8265006131814288850990) (lf 57727112241189) (lf 57727112241189)) (node (lf 1495254455082893380) (lf 7969822183543728963604) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 139104127639725) (lf 1135014318951071772))) (node (node (node (lf 112710479093899) (lf 6715371531134182948888) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025317) (lf 14227767374) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 2097360) (lf 135804116164759) (lf 135804116164759)) (lf 141304224719085)) (node (node (lf 118208171532435) (lf 85769423749148) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 16509788278) (lf 417835) (lf 417835)) (node (lf 6241820701) (lf 1071971073811923014) (lf 6241820701) (lf 6241820701)) (lf 3350935)) (node (node (lf 237593) (lf 774711499716657192) (lf 237593) (lf 237593)) (node (lf 581699) (lf 1062958373106712646) (lf 581699) (lf 581699)) (lf 15906676901) (lf 3506553)) (node (node (lf 1400875) (lf 9298023803242437673012) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 8781478923887937257494) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 131407344877742) (lf 918841537910636588)))) (node (node (node (node (lf 1597575) (lf 1135012667535679552) (lf 1597575) (lf 1597575)) (node (lf 846771849111306380) (lf 100063074910262) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327403610181) (lf 9002839860469435924516) (lf 64327403610181) (lf 64327403610181)) (lf 7852433461)) (node (node (lf 10134659219) (lf 864774696573861912) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 138004279689320) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 936856486981173304) (lf 6510288981) (lf 6510288981)) (lf 3178761)) (node (node (lf 5973155865) (lf 7822194193255813709854) (lf 5973155865) (lf 5973155865)) (node (lf 4362575925) (lf 140754334285892) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 1062977069367787624) (lf 15101321375) (lf 15101321375)) (lf 3457357)) (node (node (lf 88255274414891845003001860) (lf 8265105207707556298792) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 16375726196) (lf 47834058006599) (lf 47834058006599)) (lf 15503777959) (lf 83567716098072))) (node (node (node (lf 882795696851353733) (lf 13690830915) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1071961176664260750) (lf 8265060184905422045248) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771141) (lf 13960151096) (lf 134704738771141) (lf 134704738771141)) (lf 135805928128694)) (node (node (lf 86321931657349) (lf 116558433779736) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543159) (lf 10067337238) (lf 4362543159) (lf 4362543159)) (node (lf 123159866671256) (lf 1153056756886061112) (lf 123159866671256) (lf 123159866671256)) (lf 3211559)) (node (node (lf 1286173) (lf 9297969747952281223198) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 1130533263338471512) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 1153056759033544792) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211609)) (node (node (lf 100616656707719) (lf 116559775957036) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047028805) (lf 1098997065864609880) (lf 7047028805) (lf 7047028805)) (lf 16040943787) (lf 878297595318222876))) (node (node (node (lf 598041) (lf 917571) (lf 598041) (lf 598041)) (node (lf 64325255864357) (lf 14227767368) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 127556637229126) (lf 65426780905495) (lf 65426780905495)) (lf 1693417238545760312)) (node (node (lf 47832447049751) (lf 7084333436405832597532) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973658265) (lf 1704091) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056415) (lf 8707836088069808390212) (lf 2056415) (lf 2056415)) (lf 3391797)) (node (node (lf 999903581552459918) (lf 10603839518) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 140754334695542) (lf 12819226783) (lf 12819226783)) (lf 7047258181) (lf 3285391)) (node (node (lf 57728185999397) (lf 8265096203806836424750) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323595) (lf 1062963871201722388) (lf 130306155323595) (lf 130306155323595)) (lf 1135037413930598604) (lf 864777994370547742))) (node (node (node (lf 112711552835717) (lf 7895963151853741735960) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 16912449614) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 134154915053656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445872513899808129212)) (node (node (lf 6715326495144419672198) (lf 112160655638556) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564861) (lf 2097403) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 8560262136579375169606) (lf 15101305037) (lf 15101305037)) (lf 3522881)) (node (node (lf 794653) (lf 7084369471799921393704) (lf 794653) (lf 794653)) (node (lf 1630403) (lf 1098997065730392152) (lf 1630403) (lf 1630403)) (lf 1892455) (lf 3375485)) (node (node (lf 11611234443) (lf 1135006070465953844) (lf 11611234443) (lf 11611234443)) (node (lf 1504262754990153802) (lf 1071971070590697494) (lf 1504262754990153802) (lf 1504262754990153802)) (lf 62129856946281) (lf 107213927350316)))) (node (node (node (node (lf 7158066364012550996100) (lf 116553870278723) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 112162400469046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762089264516544363790356) (lf 101166210285606) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664461525)) (node (node (lf 14161207443) (lf 105563317338136) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 130851414171758) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 1071971072872398904) (lf 6510288969) (lf 6510288969)) (lf 3277079)) (node (node (lf 119309428007061) (lf 94568603549726) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094074925) (lf 140750777180230) (lf 4094074925) (lf 4094074925)) (node (lf 123710025179345) (lf 140753059315816) (lf 123710025179345) (lf 123710025179345)) (lf 3457359)) (node (node (lf 6641602578041397330052) (lf 123156577386536) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 126458200121538) (lf 1044936278150021176) (lf 126458200121538) (lf 126458200121538)) (lf 7584161865) (lf 954846689523949592))) (node (node (node (lf 2617434119) (lf 1008922877850550356) (lf 2617434119) (lf 2617434119)) (node (lf 3691421747) (lf 8265096213702441074752) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 135252279214136) (lf 121510330671253) (lf 121510330671253)) (lf 7986913369)) (node (node (lf 117108257235077) (lf 10201464856) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825639465) (lf 16845684774) (lf 3825639465) (lf 3825639465)) (node (lf 778323) (lf 8707755023276515573828) (lf 778323) (lf 778323)) (lf 3375405)) (node (node (lf 846763051944411276) (lf 864777995108745246) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 140754334449752) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 9076897090125446414440) (lf 1876163) (lf 1876163)) (lf 3473755)) (node (node (lf 127005875364007) (lf 11543642156) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772262603) (lf 1071986463216615532) (lf 15772262603) (lf 15772262603)) (lf 62129722712109) (lf 85766739353628))) (node (node (node (lf 9597722763) (lf 7084252369413516525592) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 917576) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748167) (lf 135253218738246) (lf 119311441748167) (lf 119311441748167)) (lf 2056435)) (node (node (lf 118207768879251) (lf 9297969746852769595420) (lf 118207768879251) (lf 118207768879251)) (node (lf 833265998702641304) (lf 16846225512) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2056395) (lf 9003056050843736145988) (lf 2056395) (lf 2056395)) (lf 3359031)) (node (node (lf 4362330141) (lf 9298113863140357341214) (lf 4362330141) (lf 4362330141)) (node (lf 141300197728441) (lf 1704076) (lf 141300197728441) (lf 141300197728441)) (lf 7852564517) (lf 3457393)) (node (node (lf 128104447402149) (lf 123156980039726) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871693) (lf 91269531746326) (lf 130305886871693) (lf 130305886871693)) (lf 9298226494919463764140) (lf 954870333990141982))) (node (node (node (lf 918828891447050372) (lf 774702703623634968) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424645268) (lf 123159530176596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 134155988795496) (lf 1777753) (lf 1777753)) (lf 17249042624)) (node (node (lf 7896026205551489900678) (lf 9298113862040845713436) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056381) (lf 1130537659237564472) (lf 2056381) (lf 2056381)) (node (lf 16980353237) (lf 8707908146763358076998) (lf 16980353237) (lf 16980353237)) (lf 3342661)) (node (node (lf 6510092313) (lf 864783492666884136) (lf 6510092313) (lf 6510092313)) (node (lf 46734412161093) (lf 114359276781590) (lf 46734412161093) (lf 46734412161093)) (lf 7986798663) (lf 3473789)) (node (node (lf 15771984011) (lf 8265096207105371308084) (lf 15771984011) (lf 15771984011)) (node (lf 15034097868) (lf 91270471270436) (lf 15034097868) (lf 15034097868)) (lf 202317723697256) (lf 864790088998453300)))) (node (node (node (node (lf 4630683653) (lf 1597512) (lf 4630683653) (lf 4630683653)) (node (lf 1360147563759878182) (lf 9298167919530025418806) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 102762974726248130400518164) (lf 134151559610406) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1135041812513980596)) (node (node (lf 46732801155093) (lf 10201137176) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 16845537300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 9002983986652628320312) (lf 123709622509781) (lf 123709622509781)) (lf 3473695)) (node (node (lf 118759605084310) (lf 7822203200455068467230) (lf 118759605084310) (lf 118759605084310)) (node (lf 8389107757) (lf 138004548681836) (lf 8389107757) (lf 8389107757)) (node (lf 141302345474265) (lf 1108016364176457838) (lf 141302345474265) (lf 141302345474265)) (lf 3391829)) (node (node (lf 8412526040113556504708) (lf 98967589650476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 114362498007110) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15638249700) (lf 1134990677303123992))) (node (node (node (lf 11208351879) (lf 14228676692) (lf 11208351879) (lf 11208351879)) (node (lf 16308936883) (lf 9298167925027583557696) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406036) (lf 127556503011396) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986683961)) (node (node (lf 117110136348821) (lf 711654507863588892) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825541145) (lf 1130531060959739942) (lf 3825541145) (lf 3825541145)) (node (lf 680011) (lf 972891881875374148) (lf 680011) (lf 680011)) (lf 3506477)) (node (node (lf 8117414155484147122316) (lf 105563719991326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 1099005862830047336) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 1153055660998295662) (lf 1892547) (lf 1892547)) (lf 3408225)) (node (node (lf 8486322021408760414342) (lf 8264961095818015064110) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 101165002326036) (lf 1679437) (lf 1679437)) (lf 62129722466349) (lf 954848888547205148))) (node (node (node (lf 13624270987) (lf 6641539518842936737816) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740181) (lf 117661435084876) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 15839395948) (lf 135804250415303) (lf 135804250415303)) (lf 14020088513050675347516)) (node (node (lf 100615582834823) (lf 864776895597117468) (lf 100615582834823) (lf 100615582834823)) (node (lf 499755) (lf 15972917358) (lf 499755) (lf 499755)) (node (lf 8389402717) (lf 1153056757691367492) (lf 8389402717) (lf 8389402717)) (lf 3359035)) (node (node (lf 6509813785) (lf 123155906297886) (lf 6509813785) (lf 6509813785)) (node (lf 140750441922748) (lf 16375709812) (lf 140750441922748) (lf 140750441922748)) (lf 15638241477) (lf 3408249)) (node (node (lf 127554691580068) (lf 100067638165556) (lf 127554691580068) (lf 127554691580068)) (node (lf 130306960629957) (lf 118757322850326) (lf 130306960629957) (lf 130306960629957)) (lf 62129856897071) (lf 10603749406))) (node (node (node (lf 96217938911371) (lf 8264952076524132401176) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508503) (lf 123159664394326) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106603545) (lf 135255768875116) (lf 48934106603545) (lf 48934106603545)) (lf 3187075)) (node (node (lf 204823) (lf 123155772080156) (lf 204823) (lf 204823)) (node (lf 2056383) (lf 138002669535300) (lf 2056383) (lf 2056383)) (node (lf 16980353181) (lf 1153051260267364422) (lf 16980353181) (lf 16980353181)) (lf 3342663)) (node (node (lf 319523) (lf 1008898681950765096) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 140748629590054) (lf 125908377247941) (lf 125908377247941)) (lf 16577798375) (lf 702645109250031640)) (node (node (lf 11068532865973856059428) (lf 9298167918430513791028) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5839167571) (lf 108862657576996) (lf 5839167571) (lf 5839167571)) (lf 16443662515) (lf 1135014320561684532))))))
set_option maxRecDepth 524288 in
private def p21073 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x379e37c876b0d1d379600680110105378e0f682289bc310546efc7750e431d8c3904d598ca635626eecc630c6a31926edc5490cae180426c4dd986760d4a3b0c7750c961a1634287609baf137c32e437b86ca0dea6eac76b0df106360be818c912705b40b388928cbf194c32f465d8ca6197254cc10501fe2a626e9c6530636197a6e8c57d0b3d373e32b85fd09b1373630d866c80fb05341a7808880f301e4001807c91170d344454dcb8c2e184c2a443cb863e1704331414d825205321e3c3c7096a0f2a6e4c4e90b763562394c7290d39238642d885982b62312337c66f10b205b4448466f82ce05cc470436389f619ba1b0c36305de0d826e3c02b0709371602d83d100ed0e7e022836f08d2162c1cf4c3398d230cc31f8c789b87370c618863d18e1370e323863b186d36ae2af8382886b0dbc6d54427884e10d426c4daf852e36ba6e0c24306190e761b78581073936fe01580c4992736fc6498c950c7632626dfcdbf1a0e18fc68a4dbf8c8e18f46854dbd811e03d25dacdbb176a2ec43238b9c9b7736ec5d4863d172936ee31f863b172d0e661b783989b730db40c0802d002d36de20084d89b6b07b41074db38ada00b41c34db18eda1a9a6d7c5fb0c610e6623083989b5b16046d34dab88c20e72355c09106191a0634086aa80c704b40314da986de0e626d3c36f073536962c3858f0455367e1b78d9e9b470894186469f87d61a1c34f4da18b5217926cfc58f073503be04780ee8d3313cc34c4d9d866204ea38ac7150efa1cf26cdc0bd015a005a6ccc0a9016e005a6cbc5430c3d36560f6822e827713e409d4d9386de0e7a6c8c36f0b1e0e7a63ac12718e907060c1858f0381363e193835e9b1b0ca41af4add824e2b726a5c77d0e291a563a786948dab17ec30e468b8d161b52698c6550cdd1c963b686f48e2f1df439246878d0e1c5a35cc7730d7131f66aa873e8e5b1d1c39647298d0a1ca2361c1270d8531d627e8add864e04f24b3c3251ae91cbe37a876d0e5d22fe27e8d4a8d8713fc45f428b8a3613bc361828b0112295c4e68a490bc2259c33b8a2d15ba2e340b68173010e23ac44f814d066a04f406c80670109259e277867314b21d444d58d4b064a23ac1ac8167113e0b442d289810b3231d245fc335027921de306831b0cc10a2e52b84ef0d8622fc339828b18fa0c8c1ac8d7f1a9e16944b388eb024e351c09e8269017e0f7443b8a591302293c2de85990c1634c24b3cd4b11d521de4b3804d10ed362e2d485d098fb22fc1458c7d064e23aa63ec28b11d631f427786c3117e19cc0938d4b027a0f741ac82d10b4a26042cc89ab18e616f452c4c7d89de22fc339828b0a36148c4758127027a0f441ee89f11a8e352c0938a591356227c30685bd18d62b6463e849509b210ac5274d898da21d8c3ba4d8783da08aa6c2c57f0b3d169e298862c8b4b169429885a6851722fc33986c30a360a2a4f7c53d0a8617923b8c5310a6617923abc5850c590a2e52b828b1b051a3634387568d070c744f7428b825205340648a5902ce227c44580dd1426294431483211afe27c418c860d055608dc3b787710eea1a3434186850dae1d7c368828b0c92095c0d085930b3206240ef89809b0705544a04d6b864a0d6218cc3191ad5360616883589aff0b346a648bf8d86146c2778677117e35f60b68a2c917f28b46be8127025222fa6bec8eb0caa2e0419a813d1a8e35e46bb83d100ce136404980171ad235ee0b089409af301b409e4d77830a061c1864d7583da08526b9c3b909b135c6179822a9adf195419985cd0ce135b62cc85f4913b194c44e4d6b8ca613ac306866093c327841a94d698102053a6b3c0970299359637586cf8ee61b3a5c0c37106e61362515c47d07fe1062508cd570bed283e2de820293df13ac2de8662917f058445f49ed8ca60ad430683530cbe27866aa86ea8ea3194c18f85bd0be61d443a9868d0d061c543b88663096235424d2c32d0162351a4cec13d02720cb406248e9846e0a22473c2c9023d22762758660913702e4090488b8252036c0a646ad8aba167a2f5c569071117a63b586ac811317a429d85ea810f021c00580888d87226c361874982c228b2361c6c3069a2502361c6c314ad1bbe34586ee8d871b0c50946cb8d161b2a361c89b111628b40b686c3069e2502361c4ef066e28b415783530dd21a34361833711d119fe33f87490a5d222e2778523111623ac1898a2c91170bfc17e82ef027a351c1ee889d06220c5c18f89e1145602c405f86711116289c13482b3092a30c244ecd4b134a05cc187899c913713bc339834906aa0d141a3889a8d8f1d64363489b92820bf4177815b02aa2274473889b141e04f46a380670162021c5c089ec913b0cdc44e8d650d1a1b0c474ca49139a178411081e911d6352c4d5489d85fa0bbc4748a11113a04f46a380670162021c4f78b8185562e026b2ca491aca17844e64d658ea223ac6a585f30b7a26aa4cecd4b1a8e21dc058899c9ac708843a88d618efa1b0a6afc08f002d3576094814e9ab7100421f4d598be6198c6abc7531aab1dcc3b8469b8efa1a6a350c7470d41354e178829a9aa312d41f74d4f8596353619183589a97049c0388699866204f2344c6890d3135262a18533066a13fc6a3813b0ce202c4311413b824e02cc09d4d47824e04ea6a2c5e10be9) (ReplayFast.packedGroup 6 0x9c3ac4e8d87921c3c39b4e8b84ca06721bdc55906f53a2611d829c8d2b160413b40a38d2a028a0dec58f03793a1e2b5819c9d0b132c2924e838ada0672354c56d03351a5634a86a89d0310cc06246d981620cb427e8d4684971a443478db10bd2063c0c681a5034e0c5c12581e9067e1b84216c6d90511109621684249b5f16346d74e7f858e0d6273ec34506b539ee11d826c83eb07d42a44e7988720e2a73bc53b0b9d39d61a4835e9ce713f47334e718ab61682737c4f10cd50a3e14780f49cdb13b421e4e6b8aaa0df2734c55f070d399e1938d469ccb0d240a44e63847a026272bc4fd0271389671283949c8b143c0a54e1d88720a826fbc3b900c51ace3598e2a9b9b15941c34dc98ee237426bcc9ef1cb535a62878d5c9a9313cc09c4c9b9702395a507c58d1bed21de3298dc888bb161422e477d863e38723b9c6591a911d8e18f8a0e8eb30db4731473b822e1cea3a5c03b1c891d1e31a8c9a8797194c1e547458caa373239cc4fd1af119963298664831f05f40c74131824604c21bcc36506f1050e0928142835305fc0d4439586ce0e520d2c17f03491cd61a78d688d07194c34146f18ca621da330c6530cc1198e32986628bd70eac2f546dd8de21b72399c7470e651c663a387448e231d1c38c46e78e8e1c42349c6e70d251c3e3ac870e8e0f1d6438347058ec61c12368c7630da11b8e3b986e28dc31dcc370470b8ee61c2a398c77d0e611b5e3be86d68a5f1d2c29744c38e6a130a39bc73709851cc639884c28e671ce426146e38e66130a176c6e305d91b8637082ec9c87049c72148bd89e622f2711c49f1c4538ae01d8e2a84ef0dbc13b4e15830238526f5c3731bd532ae01d8caa86c719541b14dc786da371a6b5c3471ad50e6602283989b570db46d54435808a10d234cc1270d310266095809883f306140fc41bd830606f20ddc18303750ef61b883bc826f049c09b4139824e04e209fc127027d067e0c0819e833b06040ce4199830206620cdc181033506e60c181b8870b0db41c2438b86da0e2a2d9c6590b6519b632a866c8cd719543354245830e0912205c3730815065e0c08196829704a40a54151825205420a4c129029119c632a8670913b0c8444e438786da0e1a1c1c36d0705070602381c09b670db46d94d6f89f635ba731c3db070d3986200846a8433034c00b421384260bcc10c46e589860bb437287388bd7007c2f54e5f8b0e369a71bc5651c6d1b963a386e48d6b1b9c35a4e5d87720fa272dc5850c55396602f80848bb313f42ec499d8b16267238fc7730e3d17ae1b2854f0bd5395e6e784d9012e102a6c8c0471b21384e04984d888bb11743154437886e384a1bec36506f9069e0bf81a69cab01046c94e538b1a18aa728c5ab09b138ee0228e3a884b109426c4e4f80823772726c4f5087d392e2af84311c591b7e3be86df05d939262c080f69c8f07642d24e4584f638aa222c5fb0c59110622084c708890e261b683889c8713e409c4e418afe168271fc5a30a6a18aa71bc36d1c6d098e13484330c45097e131825f061938f604680d09c77160421a46fd851e0c32359c6b30df938de0138e3687c30f841ea84d89c73160c2d14e3787c60e1a0dfc183037d38d61b2801b06f938ce0888dbc9c5b0db47164e318b0607642d0476d8ab6167a37ac76d0de915e60bf85790506069a717c5fb0c5538b601583889c5705fc2bd81a69c53160c2cf476b86da157c1c446f98df204043b5868f00a9389e21880c29c4b1c9437d473b886609a406246b38e761aca239c4cd07c911762a185ec88b3117422c84d888e311c426584729b3f011c6cf474f89421a5e200846e8bd710441be42a186da17aa14fc29f05f20a821cbc36f072d0e6e3a7869684ef01041cd427384ee0bc41394e2389da14342924e2181ba14442374e1f816613e421f499d88be0e5a07bc55f0b3d03ce07b800d01e518960c08025032d188631285350c4117660088067133917562ec85330ba9387632984e9079617041018e1b8eee1af63ac86bc947318343078a389c3319dc29546c18de21b026fdc1751bf5385e0f482209c2b15b40cf4e1388521362708c05700e5383e2fd861e9c1b17ec2b4861e829f0bd4177850f029d382e278867697670d2c14c4b9797662e5a704c5310a66179a5cbcb95172e19045cd4bb39766191c3218bae97672ea43228bb29c0f17845d14e05811e0312701c0570109317602b80768c67195433c462f8c5e14f431945ef98be31842f78c5c9c0338040b3817511fd380645a8dfb82de216a6b3c1291ace1362056c0ad1bf536561a38d9491c323840aa88649bff05b442d452d82ea225a295c52d098a14aa36dc7630db537f631488889bf713e46a34df98a62179a431cdf910c621860bc816310c1218e6fc886302c222426fcc15b02ea05cc49c4df78c5a18ac14b846c90af0a54236413d824e04f2337c66f02f205d40b78856917b143c2924855917a05cc0b0816d10a922f645e885702aa218245ec15b02ce22f26fac05700e9377602b80829b87377462e4c339b8630ca0f7c18503de005a6f9c57d0bc934b61a38358995715ec1c9c3670725328665586430c823282655ccab0c8e34b26f8c36700760e526f7c23b0619326e31c8637193537b60c185890a9137ae04b8459081537a617a84d88d4f1a9c3b6c76d0d21)) (q (ReplayFast.packedGroup 6 0x940cd4b058056389a0cdc567041a066a54ac12b025a3dea548cb1d1b723e045828f6b152a010458a83a916723a3c54840a38aae094c0514f8182521b4c1d28b151b72010454a4db99b722a327bbc5691eed36e67c18b39163a0c1c09582f5024e04b409486d3075e2c146dc802707b63e027c2c30705ea049c096807500f200941084393874a0e4a7c1cb1d1b5a2c540948a8d1d1e2c141d286d29f03084403d4f7f89460e5a7bec4eb0642198a0dec0470379389e09581271c4d040e081844b1bcd3dee29b8539002d1f6e3cd87c302a61f6a7bcc3a51ed5365e6cb85d09db3156c76c85d29ebf00a47af4f77885e0e0a7bac03507293dce01480c69bdb16a46f64acf958e3db45674f71852618b27b7c53b0ba53db62b283d9070d043e01a81cd021e0152078c12b05fa0c0c09480f101f2045414d4f6b82521b4a71ec03101fa38f27b4c53f0a8a17923a2c4f7065e1d127b3c1ab0592078a7b2c5650ac610ea2d6c6590b5a13627b1c4f900be015c26c82f702793d8636180231e5d03ae07380eb002d06c60d881de9ebf09ac7214f5d83e608ba7adc36d06e20f9230cc4dd1e2d185630a86190a9103b61a6851101da05327acc53d0a62188a7abc34d01b605227aac51101ba052a395c3eb0d0e1caa7a9c51101ba05327a8c34d01d20522102c5691c3a0e24036813e8403081416f82009e8b12847a24f4f869219f27a6ccc1074a338a0d7c1af053d3d1e3298f469e7b16ac1de4f21866a19b2760c4e91d823c8278fc4ff1e3d3cbe27f8f2e8eeb1dd4368825a9c8715ac0cf423189fe3cf2116c23105f608b26bdc0b31c851b2e19686ca8797137477283ca8da71b4c6bd8a2c8e670ed43994f4b83c63d0c0ee4f4987fe1cc27a3c7330cc53d16059843c9e8715840cf4f4189e6269279ec0b11e5f0cd46a34ef9866a1b0c1ee836283ff183418f85bd0cbe1dd43bb86d10d7a07fa773c6770a4d360e28684a30a492936306860f14991b3636b86cc949f13c4797477d83d21df2369c9410da63be23a4c3471b011b4e3a48ee71356360c4758327027613cc75a8d47016227c4527809b1cfe284c11b83170556183c12c86d30da21af43ba8ed714b219cc79d8f3d0b6a0d1c79189cc9e7f0ca43398eae9e7b19cc79d835d1e62045c1ee852a9e770ca46984f3986460b341ae4f378c160ffc788cf110ee93cd6345864e84b70c5c0c582b704b51b2e058813687df088436583ee9e670d1c6bf4f318ce619b46988ea98ac63aa42e94f2f8ce634c2773cee712813c662748662913b07a436f42a98ec2227212ac317046e0aa40c582551e320812796cc0d1902159c0cc4f2b8ca62962350c6a10d911c6e276871a84af0f2425c851483ff062c0ff82e704ad3ca60d5822a8d130c9c1ae41318d7e1a240984f2789b6123c28a4f258ad6159c3384f2383d2080a790c5c109d2199278fc3351a613c7627483ca9e370cd409d4f1386223c4c375835305ca0b8c10182591e331b4435d4f138d721b3c7894f17876a0f2278ac50d0a513c4e10182e704b11a2e34587689e231c8420c4f0f836a2eca3a4c749128139fe1a28e7e9e1b0b141ac481b8c96145438c87668e93206c3a44f0b832209b2784c56507111cce39987789e0f27843304f05835e0a6236dc6110db53c0e76283c28c9b16643264a4789e61a646a3802300ca029400b46db8636291a34ec3410a12033c314814305121b6c34e4f01880a026260dc1c518353bfe37787689de7083c2b3819c90373b9c1928ef9103613c43398eaf1de6128c6c18a1314a218bc47580cf0c52351c0898be290373b9c40d8ef8948f096436887750cc1206e1928a57103e206c6c18a5911d604ec45f8eb509e6293c523806b00ca351c30584e50b76026c052865d002e1dd43bb87210e1e1a341e484bf083211dc23e8a5101c23bec4c08efd8b3217da77dc2d1023d3be60b18a549def0c947674ef5880211b2143c1a3050d3bce2788d310b9a3ba2778c50d0946149a777c3b507dd3bb605c82709dd700fc00b4ee987ea14aa773c15b113d3b963bc87190a293b8e27286f09dc309a43104edf8a1e222a76ec58b072d3b6e6e786228d3f142c067838f0d3e050a76cc53b0b3d36266c482588b6301842d883bc9daf139430586609dab182c44e4ed3817e351a768c72108293b3e1a3835e9d9b121c6794ecb89e6399a38dc50d0e353b2616883608e37127c29346cb8d961c6a763c6850ee93b1637387789d870ef426c4ec18eee1c3c1e441f1841e07c42e74ebf887e10ec75ec02b1b9935361a282c11a993aee2198620832f00a40cb4eb98b822dd275bc56103313ad62798adc9d6713cc09e4eb1808a36a2757c345058e0d726f3c033074e15ec02a8de707293a06047811300463a0209ac023018e049c09a84d89abf00f46af41a58af6069220ec7310e3a1072756c09104893aae19f86c784421b1c1764e5f8082397a735c4131cd51cde34387369d53150c3114ea7864e0d6236fc6df0d6e080a752c02503353a4e2b68e928d4f1a9c0c74ea38a2235722ffc5ff04893a860218291037d3a7e014856b04d60672228c72708a13a7601383849d3715b4016838a9d330d146bf4e978036015274ac5430a66188a749c02d0711116e22d845709b1028e051818e9d2310c46e347598ada1d62747c55f0eb138760158e1c8eb3) (q (ReplayFast.packedGroup 6 0x2a1a143c223116a056c816895e84472a1c47f815502ce257c45a83491f0e3ce45009041064a3bdc7648eaf06ba275c4cb8a2117660a9411b822320020a1a820c8ff02ce22d40aa895f06923ce450089b506c22a1454382d103fe265a819cf57069e40cc0488149061a07cc10c4f579e5e02948198f56830f06e4021811881b73d5c0c380daa06b13f40579034880b03542024187830e0bc412087391f452346491815511a13eae2888faaa07f16642684f2d9402265c4da818b150a3cb45434c238396308a808d01104893dae27c833100d63daa81ec60b13ed3cb62de8f2c8cbf16f432f503b861e096281cc5bd13d940de014820ea06b01b409c50339ec23e8a818c3150cc506362ab818c9ebb1b0c7b08f8118ba3d722fdc4450bf6401a6edc58b1bb53ea62668fa8a05f0d0451046e183d20c5c370502d864e39d232fc60d0cbd40ae36782589bf3000c00880c49b170cd473a45a99b1616a46fc436386660d8a814c3330619036e0d582c901b50fa627a83f907d1177e2b486228b2b177c2ca85f4a04f18a423e864aa04b100c186502380220034042474d8d6a1d3225ec22107de1b1425e86e0a043183c53a46058c0a10241224fdfa0423f7c4f25021856a0aac503501f83560d2c6c3501d9ea618ba80dc6751ded406618d8f18a01340244eb4d818692360280bc241053940561a4832506bd404e19c8a20a02327bc119500f8b6a181c3384f0d868e3c32806c345058a0d6a805c5810a9140267e48a849fbf0abc4ee4fb1867629026cbc5fb1eb218b25d9cfdf13ad10161208bb2880710142018244850b068414246db8ac6365a18ccfb10eed088e18c8a00843f088c172821e814313ac05086daa00f14c430f4ca783a2329a741c02d1d053a1e10a8211004a3a1a802c32f18360d72801ca21200318a453f4fff8c5231c27e2c8ad1f8a01da7fec31104053a9600080c2949708bc115803f1bb922b6005800100ed2266197861b09ee19c2443c32d01623a943654495910e126c24a8a4a910f22b42498898855b0ab44438a06855b290415688b49ff70c8c6964455896611527fcc1f300ce37da519c5bd0cc91da65198fad145d1b7636e87689fef010c1164185830a060c1154ff5863e16f43b18e1b0cbd06b60d6822c9fe714ec2e84ff181d2039400b4db789ea36da7f7c0010109306e60d8f209fdb0d247da46098c1219fa7f5c5fb0b4e18720cac32d017606527cfcf8d065a049c27e86d90e7217647cf8f8a9d4b3fac752826c9fd709b42b582709fd3011407a44bf8e161c7c1e284bf0829199618f82031c361992782c34d1e093e3e11d8f8e9fcf0c7c76b4fe58b8208027f1c1e903f9054628881509fc30d246ae4fdf867e28827eec62907fe11f406784549fb30d246bf4faf89a6132421e4c1b84d23cba5fbcbf7183630125fbc1cb03a22fda787c0df1e1d22467d78979057e224212ec32b04ba3f627edc34906b9018e266806500c53f66103830c9faf053401e8d5c9fab0cac05d806b026d380e70181489fa7377c32e4fd1958a074c56b4fcf8afe18b27e6c5970be93f2e20584d89f9317845364fc78c8617d27e2c00501e93f0e1a38d4e9e0b03a47824fc1862a19827dfc5b5040506560ca826c83d707ac2ee82209f7b04540a64fbb8b2e17da7dcc377078d086606c82189e03034c7804fb7871e0faa7d1c0811f453eb678e8ec51f590a1e14386dd0ef53ed66ae80571f2d3ece05580bb002d3ec63878f16910f0af4157888692e70aec15789729f5f0aec15e88709f5b13a42e08f169f5703ac0a64fa987723e5a7d3c2af12653e9618082f3060e07d27d1c07f002d3e860a68d6701e93b4e34686ec946f3e3451b473589fa0cb476987391a8e1cd42ec8f9f8156005a7cdcd471f3604f20facd7703ea0c327cec33d067224ca7cdc02300ed3e6609e8d4700463172318c5350a6218c27cbc14d1aba00f40424f95804e0e2a7c9c01101e93e461fb8c6683f301740fc4f7b89f23dea7c7c34d06193e361968ed289a316ec5088f1887cb13441f24f198b763c627c5c32d1a8d1a7e1a0869e9bd313ec6f44b3987462ce27b1c1271ec5043e1d3810e8bb3000c2ec42058ad208121c9c03507253d162008f4483ff0adc0ff428f812a0a3a1bdc02106f5069601d81a49cd7007c7354ed389f23b4a6d7c4631b5d26761b7899c9f130d246b449ed862a27b2650cca10c6a18f431d8c9e8e73049c39c473582521cd21efc327027509862b383de812309840484ad58ad22b52354c02d0d51293e1948a4e9e4313fc7904e15805a38526f4c65507b20f346f48d309f0f0d247a94f838a1e12942934f81827a3d8403b4f7b9a8e04f402b8d9a9ed702f409f4eeb865e02e430d8270976706ac5d94205870613f41024a478662291a73cc32d0275036e06d834d0531389e115822f00ae3baa6dcc3151dad0f9e1fc83e686c717341b143df804a08340cf43d387a60f7c26c4b398036153c2b88b3900aa1a4434787251baa0df423e8f74967315c400d854f092a122c712837c963b141c1ff872b08a5024604885fe95ab00ac73c4acf8cce2b2e2918674958f00842ac818c8edb2a44563876d15963dac1d28ace8edb2b543b68a90958f2b545488a8d004e2b1c7b583a50eda2b2a58ac3dd07e91db62c0876c95ab2a445468f6b1c6e2b541d78ac68337) (ReplayFast.packedGroup 6 0xd6c0ea81d705ee0c1454d8101074e2c4c7498b2d163610bc21882711c29042617b82ff0a460d64319410186b6075c54d86590cae04042b785770aea2d0c59e862d035617b2080c35b03ae075454d8af5006a070c080856b0ada2d0458186390c8a006c5a18b2d1ca6111c2318f750df22aca080c35b03ae075454d8af5006a0e340e18657099e134c5538b03003604245a086391686394c2238f750dfe1a4c02a8a0f08c60404559410980360d6c0eb81d515ea070c32c86570caa1b4430e819104d61034552810900aa1a44392855306f22cec1df85d6954f0d6c0eb81d515ea195c32a902f0b1a414c5a14a9b86b62a6c817858d154e190c323863d166a41445a54aa786b62a6c817858d03aa2bdc57c4a9b86b6075482a905f06b607545648a9b20922d3254dc03506b6070c32b86550ad641841358a9b1d2e1a44392861d081a38d254dcb39021204045518a9b1b5e18f455350618cae1954368505f86b6075482f4e538cae394a82fc64320a90e8e1d18e6aa0bb162c22f862aa09b2c243208b009c6b153c1d78e349c9718d463f4e159c2a2cde016830905ee2cda133c6570caa099a1adce4b06b63db632b86551eda099c5714f6d8caa19045698aef0cea148c5684dbd807a36f2133c2670da1392e1ad81db15ad2cde3ac8f6d04292cae08580548d67195c315862d088e09e4359435b83c6415417f830520b615fc14d8b2b05ee0bfc824835b14260abc5164b2b83021584805904d1d262b341d39049005a0c2417b8305166e2cac725842f1eda3a3c13882151c29416e2b0859e8d671acc6f8500b8cb2195c1b7900aa0b3023c08980f4a0af042474b50518ada195c32a9050a07b16040f14af78caa18d481e8af7085e2ca282ad04915f52b2e32a8acb2079414e31c863f16822cb4828c42f0c393a5e1d78e96a09f0ea41d78afca09b412458c904b874a2c3a824c2f705fe1954823c3590ced3f3e32b8fcea08b2bec31e8b4ea087162c13b5041899e0bfc809503d8c7a18ec57950338a6218aa817c6590cae06041b6856d0a912c4e58983a5160515362a7854d16113d961948f64a04315a46ad4589864e04da2bec57d0b12077a809c14d0da5241628783490299154e00d855306f9212648288489be315ec6f84bc584a62f12800c4f508753a960068ea49f570d247d54f658ce619b26adc4ed093e356a728cf650b9e19647284fc1865219cc1af4eed8b320ac4327466184760b0c77643c18ec23f02170c48f0c1613a432983ff0a063c9c39e873f0e3e355420a86610cba0b841e087309fdf0a9c1a9472d8e5a1d9a7eec581072d3e4e2e486170ce13c4677186111e213e0e7c983af075230e2798c5091fb92ce601a8b38821f006408745d9824e17620a1c3410285101616484049e0302a47804e2789da3e0a183c3070eda16d417a82148f530064600424b803a092a3c2c4f11e6106160c28e2682bf057c3d4816b0f09057e0ac815f0f0109b61378e1d04d93f2e18f86609f6301641864ccd8abe33327cac7c10c161f1a455c00b000201ca2c7c58f0a9116ce24c8497113d0f8e1f188aa83ef07dc2d94f93987e0e946274f918022001403b4f8f89fe19c27c0c05d06193d7e1d78cbe9e8f04a47c74f459f66351a666c027071132ce6598ccd074a33ba659c3a9075e32ca796c4ff0d86015c7c04c1998320e12789c62917e53b06241848f12a13906241848f14e5185619786150ce1306619680bb004e04da11fcc03038a306211ec23d060a08fc7e54d9399c20ea46834c258aca0e0a455c5651f2921a624c8483091e22aa433c867055e21a25fdcc251b2607445fd4d9383a6309660281cd038a30926c6cd931b1714f420542a98c160aa25d9c5611c812ca629e85310c3924160bc81631209289e24b848f144d2bb60058f9295d7170418f8ec08287142406781428d9b151c29b862284b31b3412c445588aa1bc24ffc2c706c125e60b0892c853f037c0da829e909325e40b089068dbf18940cb8136851b0c3414682288da315ac30f469b8d3640844ff469b8c1a40f2332c4f91e89180e27c813c8b5301ac05781368977000c7f742ed800600040414287848a0c32124c8fd02da28fa111c603048908761558cac81b7036c10e83631f21087606d82231e5e3d847908335024e1954424884d050e22d4052821d148205844af9033148226d41188a01062e3cbc7908f5f01363c7c2da860713ae3ec40f48f230d7a0c5c7898aed15d6303412482ec843b26d406d8223050e22d41188a01062e3cbc04d8f1f0b6a3c8430383351d5e40b4510895f046e0954092902f132e1d244eb81e91e461b7c35b86bb09761a6c6b086d10286087413d8258850f05cc0ad8a411b16257a111c0db11fe05540b6895f14820d246c640db950a2a1c1118a4102da05cc0b0831511fe22d44af80db117e36745308a7709d216ec43b8fc913ae0d3c7a98a6d07ee29fc1da850716520ffc7a340db844629040b0895f02e622d40b688ff150a2a1c42689b50b7a0a1c5368fad14c21b645008f2d01b6404c4f64287950e2a144da85bd13ae32042d48fc9190d088e5438a850446199445f8a6109d216ec1438bb31d92265c6abc65d1aae3bf2332c223064e2a1c54289b50b7a0a1c1ef8a7709ca2ecc33281e913ae0d1c3a48f39132e07fc5004bb387be182c53b46658cca)))) (q (q (ReplayFast.packedGroup 6 0x163c03d85d716ea057c0b587870b821e820afc8470b821fb2061c7c30f8e030c3d6840f0795054e41487bb02d61e4a061c15f0b1e40543c085f10f85027e2c280150012030c04f81770bda054c2c7c15f0b1e1e6c0b490151019163e0b8816b202a1e320bbc09f002a002406185e30f821e040a9815f0f8605dc3da83491f2a163c1af45e3802a002406180130bc6054c304860b0f4213ec2f3460982d6182427d860b108d182600480130bcf01ec5a945e38f3205ac41b81538a3a2f4a04fc5450a6e00240098153013e178c20987990fd205ac41b84f109de175c41d882500f63ae22f1c09f00120db40098b6500f613bc27d85e302d6179c3cc409f8a8a14dc1b687c10f021eb42098107013e32443d886090f6a05dc3e184f109de1f1c2eb87bb0b823372304c53f001e0db41918ecf05960b043d787ab037e1ecc0d18c2882a7054c2f6c7810bda057c3e190150be305dc3da45ed89e23e520a9c153013a17c43c681710bda1e6a2f8d01502be17b627885e78c161e820a9c7c10f3205a40a98809202a1f5a2f1c837013a1e6a2c7c4fb0012004c199832f00f61ec404f8b528b0b0db42c28b81161a0dbc7bc8b168b1b18343fd426f84ea045c1374585903e0dbc58c836d2095155639f851486e313c432a837106e604a42aa457790a615dc41585c10fdd15de2dd85bd0fcd15d63c4878b0f421e643c080a1846e02821bcc379189915362a6881e8ae30d24751456d868e378a2b5c50f09e6149a2aac50f09b1154e1a78f528a9f13146a3415f82be1f6a2a6c36d06de0e5426bccb3074e0ec41d68cb488c720ec30787fe881f14143de43a389de3d6a1cac53f0a6e167a1c6c4eb1e063df21bec68d0be10de6638844f17bd0c162988f6e84cf143c29342518c3619820ebc31f0b7a137c33141d5864e3dea0e4cedf203906a62ce859712110646276852482ff0d841ac83290ce9042608489950b2e25fa084c5990b3a294a010c02106f904062788f6480730a2c293401f803e04043548b3715a100d65668ae908922b4a00fc01f0322164c0eb81011eda3f444c0401f959a2b4400f847706f200e400f8477209a007c01c8035167100e601a801f08ee135c0eb81010992134c581803908762d04207897c8073007c23b8378806b135c01a8b03003e11dc0eb84c90caa134c1bc843b16822934322840f0c6e27ac57a8b4304ca05fc5524035803e11dc1c68657099e134c320863b06f22d2c0e58a0f1581007e0d4801f006a00e43218af2807300d400f81a9007206a408440398c862bea01ac56d09ae2d0c59681d70cae133c17f80350a6218ac2319012806b15b426b8b4303522cb4581801f03ae040432c8657030200d401c858d0a923f443f1403995ea075c55f803b0036072454980390d1e2caa01cc5e91baa1d2c7158df1156609e422381131b7900d657a8b030c0e040432c865705ee132418284d3030209c42218aa5033a0944209800912d215242c681c9157d007e2bb801f0a9e152c2a68b01160e2b3c587401f8aea06a40eb81010cae19540ea856b1d3e00e4185861d081a2c3c57d8aa9003e0df437b8693006a415a01cc1011d3e15ac2b881a90ada075c32b865503a62be45788aa1003e1874206837d0de637541338daf1ca62ac422380390729099e0e58ab8835318d413381a903ab0c2c5a641a98c6a15b40ea830b169d05fe581855505262afc01d857b02fe0d9c264865509a6026c2098e6b08861bcc2f48dd50d6637c46558585088e2cf431782790352178c3048a7c8527195c2c68f7083ab18d413384d703ae196432b84c909a60c2c2f684430b1e15c41d1862b0c5a111c231827905261ad401d85531be2179c37f821b03a91ad655d8a9d155639ac01c8e24874718d4185858d1586161431a826703ae135c18585ed0992134c221858f0aa609e43178447074637c22a9c63504ce0c2c35a855287470e8c37d46b587461aba2a9c03b0c6a15c418581d70aa606a21d1c7250745154e2a98b488b1f2c0c5528e6b08261bcc2f48dd50d6615bc2c68585157e2cf401d8df11956111c2c7862e8d67195c315862d088e0a4c6f88abe8bdb135c0eb81010bda099408b853105ae0a4c56b8ac303961aca31ac56d09ae0e340eb81010cae133c26484d3165a2c0459a857104ce10ec5998635154617b4298862b10ae18b231ac38d0cae134c2678a0f157a00ec73584130de617a46ea8cab1be2111c6bc862f1662163e13c81a90bc229ea2bacb3306f315ac1bc456d8aee15b42ba86350616163a2bac5750aed15b626b8b450c4e15b4133904487472d3458783a3155117b60148e8a8b1f099c599457789ae2cb41858b448aeb189c56590448adb2d1431a8b4c86f3040432b86551d3e0de22a9ca490bc2295a26bc1010b490de67d7861c86b70e9457f430b8a4609aa0ebc1010b4a075a135c6550ce9075e13581d716262c6c3ac8a8e84d70ea40eb8b11075e09ac57e41d78322075c1d8810106b61aa4817830b0c7a18d457b8267166e2c92185c4cf06de0604264865909ae0c2c2b68ddb02021aa459b8b2686b7195c580835b20ba2c2a1adc63d0c6a2bc41338b0884d7040459b86a883af0ebc0c841d58d6a06a20c8cad703021584805410183220404566419186b607540eb8181032215ac56b8ac50c862b8a0c8c6590cae0dbc2c74101871a) (q (ReplayFast.packedGroup 6 0x151e0c0854681d70604075435b83020d6a185c181061514fe0c0853e85270604149424b8302092a00bc181002d00de01b8578811b13140a6401d803a02323c5c4cb08851e262798d82865f0cbc31147878b7a137c6ac478599960ebc68b478189be3b94771458f8576163a2b5c34f0a1e3ef42b542e3856a0c544f68dd305c636223bdc2b502ed1b96200849f08dd1a9e27d86708a9f153c0a645438a86174a087c3ff0a0e0ed437240a38aae0064087824f039a1a9a046c08d01451d860008da88eb3137c30687610de11d2e19a8f8e8e6b0b1c317462b800a000407a4207803e081a30ac49f0c2909fe13f862a88ff13b423f4251865e09422f3c4fb1f250bee2ae8e0e84fb0bec13e43d787ae179a32fcfd71f410a361a5828c8acf1b642b345d786521e122d1caed1f89152619685d6847b0c0c11e4541862e197a12ec01f04b914e62838fb686133e3460c427d861215220c1c655205106062d185410a72060c0c0827d0fc9168e0e185a3030606045fb46ff854e08dc81d46fb990a30d46418637022e31b21e0c4e50c1611f41e046f98a1a11ba13ec59f03bd04fe27f813e84f71be413d827d17b109ee141827b182d1be661b827b17c5168e2a085390b451bde60481c5183d1bd6086810b020a2f1a379c10b01fe2f92377c7770ef61af43778ffd05ca0d4a368c2f71a8d1b365e583a517911ace092850b076a3a3213fc1270caa0cd46bb422f869607b4117812706620c34120824304fe019403580168d530d247e04341819e0aac314834111d1198e1c78ecc8cc30d3c6b44659869e082a154c32709e63acc1548d468ca335747eb85468553241431d8f8884ff07b41148d750552083a105c50f1ad200240a64207840e082c186427b84fe09ec610427d97c609f45eb463b80ae008c00446339aba0bbc09e462b89e2143c19a8d471d663d846b4814d00ae0022010c55900661bd4010461d808236a230ac50d1cc1182601383e3071615a433845e78b56016c1de40098012357a0eac00903a9177e0048faa8baf00247a245d1801218522e7c0091f6516160048ff08433002410c457780123d5a2b9c0091f3d159e00487348a9b00247d141f5801207d22a4c0091f49151e0048f7a830b00240c2453f8012291a075c00901d50d6e0048d98861700246cd41ef801207ba149c0091b95092e0048548802f002400b41db83b62eca0e3cda70a760ef207bc67501b501562188dbe806b13947884033803200c402a40078caa2bbc00382f705fe411a003c03515a2001c5778033156e0a4c1858ae90c762b4a019c01f0342077c1ad80190066071c2b98a8b01ee0a9432884cf05fe0c2c56983b1021a404c02a886b0c760324088824b153d0d6e00f8ab481ef007c2a88ab4806b2b5c003ce4715de133c17f80070b022b44185869501ee35745698ac9075a1b4a003caef000e0c2c56840078cb237cc5778007099e0c2457082ff0456134c2358035052b29a44e985e11501001e26784d31f9e14fc14a846d06162c44004830b0a7e3f3c14a857f0cb2195c82085a5058a0d6c319855f093e152400383888a7f195c248c57f0c55024e0498d67090b0bbc6a3447f8802127c21d437387c6177c338437186e20dcc4c48485130d0dce248847f131d0dc6436887108f221ba154c0090ace37b204fc0b11e150026004853f0a8e0aa409383730b0a153425184f31e821b3431585771dbe143c1b886631702027c5a545778aee05843f04585909a05e42bb42a98b0a21342a684770012129425185770f9620fc0ab87e11dbe0dc4402866310a60abc15445858d5215da29bc7210e190dce7c680090a6e151c09d85e706e50026004881302e61e9a2bbc009102515d62628f968a8b04541b043a38b6a186203dc34500f50e562cc8c7886df0d1c6c3436d864a1d22108c4990a2901ee1608e8880270d1c75340098012004a03ac6f109063b92004c00907f1005626f8ee503ad004e40f83950c11003e1938e7e8013151429b854d001219cc28f85190a46003c2e883a30aee2a4458f8b80801f0c947b4836f0a9a002429185190a3e19cc2a2853f0a6e0054007836d002601d42da85cf0eda22fc5c082ff20920a9403d89051f7a3e5c6c38e3105223a8407a82cb093e15d433081670f7101ee29f853706de0db42cf86610da501d635983a31f0a2e0418482108013161427784f30026002403a84f109da14dc2a3861d0a9a147426285d70da201ea2ebc00f00263bdc0428b5080f7151429b85d70aee01ec69d46d18a7e151c2a684a30c56151429b85d1074615dc63f89ff0cc51ad608b83608b0b153429f85370b3e161428b850f0c121b4a359ca8d17020bdc184801f041d178e1638d6a89f30c8c2f1437386da0dcc05984f88d5305c43e54463864a360204fc09f08c51a4e79084331e5d198e40286291085084600f82108cc3413c5894635803e0c2417b82108c130dbc1b6860907523d32304c36f06da32c41d78ce28be31c3c3a1435d85820d722f6c60f1455179e19a861e827f0cd409f45e3858239f227cc4f90885054e19181528b1f182c0bb458d8cfa036a207c2b10346309a14cc2cd06c105de18a8f0682bf0c6c4f08ee2813f182c2c6407b8b0a01ec04f415384760b04138407b88ee13b427b84f500f5030e11d82c1068a0a6203dc5450a6e002400981530186) (ReplayFast.packedGroup 6 0xe4c20e850902d2033c401834501920574273812305720b1c7578f3f05e221440d2829c82d3057427381230af60d941b5836708a605a439386530e3e21441bd8414883b11f40ae439382ba10743e8847d072510760ae847b0fbe0e4e2bd815d06ce0da448280c9163a20ca15cc3930af619cc0ae809d1082207442887c9109e11ec76a82b90f690e4e2bd815d025e13cc733809b0726106c2f481250a1210721c9c57b0ce621420d2c6530c4e069215ccd550e0505760ae8811057220f43e4881d013a210427681670f4a1294243839310a219cc79f82670c5e200c3ef88330c52033c3318eb117e50e4e04e8841103a121c091865309d6213c3dd8832834b0dac1b381a48573106c41e812f07be3e3420f8673109e21442f487a5103a200424382b90b2e183428483930e5a193a20fc3df09e604bc1b38369083e149c2f487a5103a140424483930e5620ca20fcf8d07be13cc733812f013a0d941b384330d2610c42f487a510022144065860d17d23ac465c441b813a21021c6c4870da50d8e33983628503138c1e28537082d02761c684a30502107c04e804f0f21027620f838d0946127c04e804f0f2d02762bd838d08ee0d941b5841b09c61564391841701363b2c3328725013919961e187c48ab30d941b48664883f0a041c6849f08ee0d941b48815102e138c20d881907861994391441b89c615ec1c6847706ca0dac1b48a4f020216d430387ae85030e3424f828109461e5c2bd841b0f7e0aa40ad87d48837059c3cb4281871a11dc14086e305020274391870705020e34251847702ce0d941b3878f0f561e7204ec4e70af60e34251847706ca0dac20b8415013a181c080879e85030a041c684a30efe013c3db43c386ca0dac20f4281878615ec2778e6701360aa41c684a308ee0d9420d82810c0e04043ee815b0f3d106e2bd838d09461c746a5841b0ce62064027879e883715ec15484ef0a1a14a477c88310fba142c2ac43c38af60aa41c684a308ee1b4c1e1804f024a106a1f5c7931eee19aa1e1c04f0f050e3628683eb071a15ec261882f0552214442784e90da616ec1e146658e1e0f121e1c36506d20f0c38587531f750e360ae88110a1a0fac427882f0f920e3442884c389e219cc29343eb87d6130c0aa87c88987057440887df1f0e1a3c3e443eb8a1a213c1f584c30af7057440844c389de149429382a9007222fc0ae83650f9e1f343398eb5064e1f741ed83dd0f3616f466743eb8a1a13bc293852502ba130c4088125024e001c277850d0ce63ad473383d101361364200857b10a105760ae884e82d30dac1b3879482bb20cc40e859702ba1f241f58665107a124c0b487b50f4a1c143aa8d450fea154c3d346658a1a127c3d381730cca1e921f5c81d06ce0da442084870a0e1ed438083b39a960faa0aec15d105e213c40e87b90f822144797809b07661b643e143b389260d94400860f0f6a0ecc14047b98f8620f4427881d0b2e0d4478d84a50cee389c38d87b9090e1ef23e1c1730f491f0624984b28f7b05843ec47bb86d60da43da85070e621c0201cc4ef007214923dcc36506ce34a467a8e4919a51ed61b283670f551b9628686e48f670d6c00b838108791ec601382a08f5b001c26c47a782c21f7a3d0c3971b5214c400083868f330e1c23f46659eaa03743a784010cb3410c236449b86621a640328d4700d61962228c36506d63b8c3088de0878f124c40e415d82ba213a0d2c1a508a10ece38f870282bb1e641e387a7076605743cf43b3903a0f1c3cc87a70f5a165c19e8f410ffa0ad41d988391b3a1fc42df878d1da617da1d9c59706ca0d9c27184930f420ecc382870c878f1eb440e87b10f4e0cf41df836506ce165c1e385b50b7e1d2c44c87f30c2e20047b5830f056a0e1c1a986ed0e0e0ecc243849b108219943d243c786ca1ecc3a9870b078d1ece7dd881c8f630d941b5836706d220f42cb84e309260ecc381870b0e3e0f0c20a85b50c0e1d2a3d7c3c30a6e10523d6c7c902ae1e9a3d5c59707651e9e0b687c90f4e1f7c13f834f077e0fd404488330fea178463047a78f3221423d0c36506d20f123ccc36506d21e623cdc49b09261e0c09d87d48ec31d841c2438d8b760d941b4838c8f330c5427485bb1e063c623cac1a50e4e114a392c4eb06ca0dac30584148dc713ac1b2836b1daa182c6f045e98bd21f7a348c50f09e614a2347c1670f4917a615487c88af720f420ec65306ca0dac1b484e50c1610722acc36706d20faa261c50b1065106e20d850b0f2912ce1b2836b0c1613946f08db88837139420d441f8c16139420a441b86ca0dac1b486530c163b44261439386d60d9c065845286f7181c0804281883612cc20f41a586d20dac371410f866a13fc7ae403389e219c2010c50f0af2053200dc57b0ab2006c01080330d221a3c3928db10bd237541bd8ac7031e38ac0d28f750726138c18b81e9046e0a04087479387b230923c6c31106a5024e093809309b1180e19a8f2c8183005c06080c500ca180a31dc33102790df61be87768303060431d465983021962105c181041508be0c0822e8ca3060432842a983020aa2004c181001107560c081d48bbf06042ef45d18302402a2a4c1810a91173e0c085d08b0b06042e745798302161210cc181043115de0c085768ae706042b945678302159a2a6c1810a99))) (q (ReplayFast.packedGroup 6 0x16941078039005a3e0a308c7010c222a02050c0a10d07021c332c089052a2e32050c28701422a0411ec9b314a21a0c2cb85bd14210286297841b02ee19940038edf1f120d241438325047a1a4c4fe8a1d0e0a028453946939dbe143c09484ef1f2e017c02e902509b108f628784ef1f120b3411e84a5113508f6192834902523e5c02f805d047a0c32332c28706de2a0438e861182ee14bc143832108c6297c81f899286df05544ad4287883614bc0bb8693050e23ec1ef8f41064e3b2c45f86110e92026c1b789fb14e226c44c8831b0eea3b5a1b7c9fd136607fc4c9428791f6106c0bb86930a5e19941a3812707be13cc7a083271d6a3b2c3088621014a1d546ee8f99007e07b42f1836f15c627bc143475587be18441ef872d8c422e3a349c41b02ee199447d841b0a5e05dc1ef8f410c423d041ef8611010e022414a8bb88ccb0aa447d4177947a05b451e852f083605dc33287090a1e0d3c6ae814d00fe086481a88fa8ccb1d8c34988fb1e821d546ce872d0cc91d8e380849b11f51d560b0894b12863eb44884751864213ac2dd83191e3105de51e816d147a106c297817711f50646252819082ef05dc384c16112b519960b0870882ef3d04332850f1dbe1d440bb84e514e505de30881770a120abc4ed4751827635ec398c2ef1f691cb627284e914b51cae1bb83c48e4f05b447d4725855e3762348c3f50d21106e53f816f11f6058c4ad852f0e460d4420d870720361c02391ca7f02f228f2308c9fd0c2229ca2d4c3310b511c26284892a8e0329a44d98fad14bd106e51e841b14fd14063418e1b0ec5106e0b788fb02c614bc1ef841b0a0224444a88ec1063e3b5c380877909fa1b6438c8e671256026c01a84b71e4d14060b1841b0a5e0f7c1a4871d18ea1b647da85010e111c764d98a5f0efa274a386c3c318e9106e4ad852f07be106c53485050e1327f4720878114e5106e37186cb0162019420d470789fa31d481a8e6700ce029410c84508e0b287415589fc8d8f0d2475344c189821b1a381c599056e193a380c92112861df4488411d81620472371c0af00d61622297c52f1161195e32b8dc08d270cf44ad449b89e6126a20fc41f071114be0b98692813b0274297467f813a19fa16ec5e105b91a4e45886930dc51bf61a3832503da1bf46b546e382ce23ea1e4c5bb07910b762dd88770be60b7c16e8d628d271a4c0ad895a8d271a4c2ac469f865a1222349c2a914791a3e2f087508ccb0cec4e946638a9a3fe22f8c16f11f515662ac8a7e8bd3141445245a1863e1e1a2a3c0810a8d15ee63a8739015a019c2bc84508ab305d445845378a0a29a2284c60d0ef5139e2cc825b056e3cd20afc2b502bd12262798eb31a8e008c010c34d0042015c6b4447b9e5e06043614453868a0b14753441f800a102a20bc095082d107679780a50d863d8422880670431105e02180f482bb19cc77b409d813a05bc0ae441583e615e20b4c5e10686385a04ec09d02d2212a1b3c3490a220d9c2b843e39aca1bfa0b4c1690f910dae2bf828187661682102c33506d60814140813e878f038436183c380ce01b400b43b38aba156c3a5439382760bbc7a9416982d20e4c24c84970f1d0e4e0b4839307be10521c9c48f10790dae0158e1d1e121d2a140c3e30e9505a604e884b02d20a0420a43698a2215c41a486c31e5e0d9e0c0814c85030a047c381630fbd05a60b4884086cb14141e5428182ea1e920d2c40901ce02ac73141698f9205740d283b302d20a04797850306ca0dac04d80b3082e107441142818a060d941b484dd072505a623d828102d2140c20f836506d205e41c9880682d30a0423d841f013a209c04e880b02d220d41b385c11b3a1faa1b3c36506d23c0c818428188f6107c04e836506d20a0441383c5013a0f7c1e1883485030a041ef847b083e194c1e3841f08a60d9c0b187d286cf0d9c1b4829d01922c7441044538a060d941b48392878f140c1b2836b06ce0da441183c50e121c5c3988453024a03241e3428188f6107c1b28369013602cc140850309120e4c41144b38e161552244c2810a06107c2444281813a20d4140882689130d941b5841c88f720b423d809b01660a0441c447b813a211426e850306ca0dac1b38369078a1c2438b8453019205e40b1880f053a1f7220fc09d09be13a44134417813a105c41a84e3104d0f0e38687210785106e10c829c882f136c26e88228767069420d815d02c60ecc1ef815d082e05e43e7441787be02741b28367027640d46bd82f105de019c7808219002e05240208679197a0f6c67643b3907a0574281841709be140c27e836506d60d9c1b486d902f2107c3fb8e6701360ecc3fc44179072105c0bc880e882f136c27e836506d60d9c1b48e67013620c41d9c41707661c72228c34f0a9a052220fc4e508a1106e0d2841b07be3cbc04d815d0a060d941b5883d09b6107620b871f0e7e3c9a20dc09d109610560bc8810834b06943d243c7853a1f521c9c5150be20f121bdc67b01b50ae619a84ff0c1204fc0158ad5071615943a5429d8692023473341a5813a05d44254169813a12cc405415d9096027604e8841034a05a415c857b02ba0d9c1b4881d0f9217a419388330d3e2c7440180cb1d5e1e92140c36506d60da414041a5878e05720b4c41b0726142420e8169034a032c3d241a58af6) (q (ReplayFast.packedGroup 6 0x1f4e3e987428fcf3d847028f2e8fcb18a449a40cb819a032c49a45378a0614da3e8c7d1042315c40ba82110fca1a043f3816f1f5a216c7b088b88fcf05d445447e580fa21ea3f1c88f1f5a22523f0c5bf07ee346a3efc50514691f760ba88648fb7144c80d47d9860a39c23ebc1ab03c11f561a58dee8fa71a3477e45a18bc2168235fd02b0e7d095e18e85bf04ae1afc791421184221f460ba88a284230844373c17510f91a1e0b1817510b908463de821102ea15c41b488b900fa1f422d9c1e906860ed42f083ee84af137438c86e704ad084610888b7115217842828eef0d0e1d0c26e85b30a2908460b588f3120214142f08eef0d0e1d0c479850509ba08423e8c77d10f51f3e432815910b5125e24b85148f9b062c43947cb8b822a22316c4e111dd064e0c9862c8f93227c1bb88ae879313a41e4411d859a047204fc2cf013d0f1e06b83c68ddf0c443774567824e159a3e3c33b067a24923e2c50512391f0e2f085bf0be51f06075814c8f7f0c446ec47bd82f214b2184cdb918fa0c221ddc9b70b7626e20fbc3bb03ed1ebe0cf8029004a04fa183c76d0f5e0c1a235c58108d51eee6508d2485f70bec23847b98766167a302c60508e1093e1278bc48f6f0b440f1422f8ada06d411747b58eda2a343d7c5b51f091eae30789568f4f0d6c0904473898a11ca316c3491f0e03b416b83588b4f14d42d34605880e18b2222c58b088907060e0903d03c6416c0ee446f89c2136c47c4223861a1814111846e8f4b07b41928ef312cd1e7e2988e768d571354302421382561aaa0f8c1f104251e76003830c8c0b134c302830c87cb131c1f2479b880211ac02286968f2f160423845cf89f6173a3cac60d13f1196606e85110cb238823c8c03d01dd1e3e1988d468f07038406b87828b8f171c74a874a8f0f017c1de47859472279c30589e285670acc4b747838c921b0a3bfc2450a7a06fa31dc6490c751dee30584188eeb3d341d783a919611dce6cf8e5f1b0d004600884091d85172e07085ca8c9301943244499891e126445745ef89b617ba3b1c24103051c8e26f84dd14c91a06288834f1aba0534073854c8bdf137452e425f81c23bea03ec16f04be01f42c4c1631189097e03e825f0ae111d6247858884bf0cc409d8475117e01f40b1825f1e6617bc391868112ad1c8e2f18f33068e16a40f681271e5e1b0c0c186df814a1c8a340c5130c4224bc30783f718c517be0b185130cb618841fb8c630c16183449445cb81ae005a2c4c4dd0c1616ec6eb87770ef21c3c38c82568ae305d425bc16310c911d60b1817500fa21940b1825f117e01f44a483df02c625640b1896302c624940b181a5129d0c262828f2684bf01f410ec16303df05e449f41a58a0a14bc38a8f2680fb144436f833100fa0d3c0f68d5d029a01fc075806b206e04da060c4b7006901f636f807d0a220d240a680e70ae23e1c06081a50d8d03061a48fd7066202147da8003018216220edc5e1115106962888349029a039c7eb81291faa07bc7da8add0b12132412f407d82f201f4296419b8082005a03ecf5305f2037436f839301da14440bc85cb00fa1a0403e80ed0726144410e407d9ea60be42d48f5501ba0e4c45f833101da144428982d5034a08c44d280b10d9619e42638065002e0c241f9804108ea3fac13a819b03b61e1403e85ef1451172e0bc85130ec619f416785cb0c4205e452289e90c1a322a3b1c09f043b144c33e85cb0c4227a45058a3904391a0605881188b9704a427f86c31e3e3c841eb85cb1db5027e198809e896712cc30c409d8d02027236fc6df0e0b05e40b788e48dbf3e1c6fd46b5805a0a1c339868394fe17c4145c02d0e0a3c8414384ff1e761b7c1ef89a51e5e0a2c3b186831d521ad43804683850e0a2c3828ef70d051d8e0bb80da8923090c24847559f360164393c30d01223ab43a585438a6a150a382c02d050e19cc14587048e470614384c9ef1d591c160bb8a7e8dbf0a2c4ad815b11610a2e01684ff050e0ca415483491cce2b747b0828b01421b7c20e80630aee1d2422888ad07ee18bc82c81110b4a324a36fc287055200b427f8add052a022436f805700ce0fdc5d146df805a13fc1438f610516269438283491cce022414a83290142086400b8e65008200fc36f81171d4d1b7e07d8efb0dbe31b46038c1d18a600640e28de68e0b0a1c0448295055222fc1fb8c608ccb21a453f428b850e0aa42ac4287850e1c2401686c30cca019c39186931ec23cbc14a8089147a05cc4588f1b014a086410283c31c8a310c0208c6118a63be41d2828a8ccb00b439187050d26180c332471d81122e32382c7050e131c9c51e4705805a1c8c19988bf0d861a4c2448065147a05cc14a80890e0a321c797850f025213c432a866711621dcc05283bd1b9e136478d840a8e0b18bc7908c83190a3184291863718d91c0677c852a8c9f124c307864e8d270d3c13f4417882e08a2324c06b002d18462cc8efd201e1922300c5bf0405153e2f08e16812f180404b840a8a5f141420dc5e11ddd0dbe1a58f28850f1c2451e423d868e19d46c7417782c6256a031c34f03da0cc42d480a108a2153410c80631ab9028606980a50a9d00b6541802d06de0a1a016ca810a5e106c0bb8287014218444828eb1047a143c4828f8900fe08641a3832503da35ac231806f1f7a) (ReplayFast.packedGroup 6 0x13a4166895903460c24775440d9d32091c799840d02ee058c3e041a3888e18bc48589350b320ac40d18629194a38e461347c1888e18bc28989350c52129c638435d848e0d74799816a8f6705bc466435d82c6245a0e9c3470582074c1ae47af8b7e1f4c28a411d894e04720cac32d059e065400f8e7a8dcf05bc46e4195859e0cb411d84050dce3c3c0ca801687770eec4d641d39ff619e20e6c1cd194e30420e6c1cd03a630523d3c23b1e1e1b9c053477b807a3fda373c12d0fe103e636586d91f2222b407c468780fe020437345d982de232211ec513047913a6298853309d1152627e85d90a910f2e1e5830c8c0b369472a4587984631ea0dfc043037d11d6223862f1bfa144c25488691a5d09f66c8827d0459105e27f8c9b0e950f2e1808416877f1814236427d845227bc3b8858704f908460b78900834b05dc0b581750f9e05d44308f8d10ca111c434851309523534079862f1112033c789407b965238bc03d4177834a05ac0bb41a5879605940b5868702c6123c1df821107be08c403e81a50efa11d20d2c96112ae06944a647518b960462343c16302d61a1c4a486d9091d16864b189170b42253a399c94f0bc2258a343c16b0fb9123e0b788c48797058c0bc816b127d05964de81598d0e05ac0ac81650e661b641ef81631236247c24782e112421f1403e83cb12190c2617c8d4e82e3120c016416582b21a1c0b5875102ca05c445d8e79123e0c2448e475182c624620acc68702d605644ec473382c605bc45d4159924a056411888d28dcf029c09046878d0e05ae0bc816b0dce26f47ec89ca8dcf05ac373464d8a7a401a00ac5031196235446b8483002905ae3a8816b0e6619347c38513051640b433a8f2f0d86120c3aecf87069205fc39a8111022e380c732804106f11d460b5817913d11cce0b788d88c9b05ac0ba888088330ac4326416b82d605e40b78fd90831138638c87111aa2145220cc8e504620cb436c813b148a28c451d877d05c226a403e802c82d705ac0bc851309c214b40ba885b1f1a0da427f8e67093222bc25488b1013617a4454808909b60ffc79388b70bc21d4439f874305961c7c3468c9d1f8e10622acc5e11469138629681750646144c42d88b91f1a1264270855906cf0d9c3e844e19f1a22bc26f84e105c2228a270cf8d115e182c45f84fd10f63e2c7e5809b1e6d0d9e27e8e6706ce04f20b5c4e102f21ccc0b588970692353c3a8c873116e16640ed85f50eb61c6444f84978a0a125a399c16b11511ca615783c08e2f120c24788f48bd3140c2f446f186223f8a370ca6f0bc22a2236ec0dd02350f0631483c08d4312ec62e464b89421e9a216c237067e1b8421644558c1a192c3ae875f0e2e355422a468b86821b74813466589ea1eca06ac0d5202d072e3328c1303962fe204cc2f1013119960e881c51859194e1d887fe8c9f00ac1c3448b81f6122a10bcc25042d09a608f826902350cce27b83328b9f1a2c32745c9821603fc5f345bb9f92275a245c48b0cc9050e2f081430d42385a274c5c90b9d134619a84ff1e4a1eba258cf310e52050a24dc6cf0dd61efa18cc2c306310f260c58c06863308ec4434315856a3762053c0a7016a005a110c4ff134a3c6c78f8ea91e41055e45a81571146088418a82a90632216c32988b6863322e428683f509350c5647088a304420c5438d8f8d0ce622dc44088b9115216ec80c84e906310f1618f84d0862b13cc110850d116e22bc45483b5062a0fd4294431589c619cc45c85bb0c160c541e44221914622dc11083c5005a12c445c885b0ca71d4445444b18fee3e3445c88810b7613a4378876f0eee1b5c34683411dfa2224229887284430f142588221117112c6765809b078a00b445b88b9115e13a42dd860b1fa628aa1e2c8a30d52238433986a905160f1477b8fc1010e0d1431788890c522e421e2c67306523b3c1e288b6893713c4339852887df124c66743c58fee21ec3e0887c85bf0ffc3bd422189d2194c458885b115e22a41ff850702461ccc76a41cf867614220abc8a3112e22d40ab88b7039e08846ff849b10f908860e781db067622a46ff83b50662122444482af0f86376416f830f04420fbc44086c509623e3438587c907891f0e376868d0fea35123c6c629190919762838f48839f073c44b43159d8a19720e7c16110c9055e45a81570f1a073c45088791f5a229a0e7c78d039e21d43f1888c839f228c3c6887b062a3c643bb868d0d7a16ec2fb85931fca1bbc0c481cf054a0794439478d916e228c45c88970f1a1a4c6ff478d90f616fc044878d10fa01e40ed8b5c8f1b21f419d827f069a0c4443e8f230d721bac3a9878d0f861fe23f1c65b0fc5055e0ab88a28e57138c1da872a82af219445b889710f60cf40ab885b0b7e22a440488811f1a22bc2718f170e161d4c4034809862216fc15a83530dda1a34403cfbb0da51f0628588a88b6714443e0450b8a1616ca402c2f303e63e6a401cd9514960bb43d24801847609d2199c3330ce2226474342179d36085a3ffccc1075a341a3b1c1ed06961d8a3fec1db10f91fee61f83ad18d11fe644282af111d1fde15488648feb165c44f47598c521d621aec32306b91fce1958f4688eb245423a890e8fe307cc3ea47ef86220c3c4cf4415882a3d1a3f6c9c10a5e28623f5c62912e91fa6469852f11e5))))) (q (q (q (ReplayFast.packedGroup 6 0xc5626e81a283eb0c3c0fa41958162065215bcf8d0a9109461938366849f11dc32941d3861e0c520e7c499092904ae095876282cb05944dd41a5848e069200dc3a50035004609580108183234c2f088f2802b058c0e980c1002a0f7c24740c182c6073c0b180c1002a2562060c0150da6058c0ac824f03a60adc00a835b0c1e030404d8e6709fa094425c896515d62522128c48d09b614543c0873f04a2251a060c48d018225921adc4db125e0c7c76b87790e32125c49340c181821e02127c163049d096e163811e849f0adc0e9801509b612340ac893104b63cbc04d824f0e861a3419389631216165c3a485f506531ccc49242b7802a058c24742939eb21d2a12dc1a3129d094e53e82271449062e15b818b0b32303c75b8ca284a30ddc25f424f8c1e0adc2ce85cf04b5089e30782ab0d1507f607188e683f30f8c0fac3391fdd07ce2de8a6483df0b243eb41d382c600540f74151825a05420e7c015122d068e2828514833f031c0958e1282a313d426c83b90cc903b625084010a220374236874f0b1604a432a8db7076e0a4c800865907a6054417786a6802b0054076819f07be068a0cfc015050e067c07641a39f0e17c20cfc3930e09005600a819f01da0f7c0e781a302f2290a0e7c1791351068e07683df0a263c6c33d85d50fc205e4518419f82de005428188cd120223cc477848309ba16fc259401581da144c00a8f1b014719d403fc3f918cd005638283490a26068c373816f00fe00541288902802b056400a407f84f203b409481590a261954051870506920ca403f8fa906be199c1f488ab1c06034c0cf85ff1f6208620cfc34900060e040cf8f9680ff0564223827901461c14194834901da185c30986550c5e04a42898749039e39940a6807f099a074c002807307d2199c73a41d38bfe0c340fa8227044a18742d28590839f111c13c87050692144c0bf81150906074a0cfc0d301b20ca42658665022a0fe47ed866708e5028e32a844704f218bc07684f50252056428981cf02d6028c3828349065239940fe8fa903e605342f38671204638440cf84cb0b8a07e418682450a7a3954127825308760f645f88d0b089633aa129c4f508620f9a127c51307f22f4460082531a41028e0e7816b0caa09e4223862f09ea04a438283490652179c33881f3033e08640fe80a30996100c7c08d5c814713d41278113022210ec1ec8eb11a1630046908c99014633aa127c5131c9a0fe408a8c01049e34820fec279061107ce27a8003016e0e043c58f96839f13d4289834f039e05340a484cb010201fc1ad844307f20e047088b56839f0d3c32a82790252144c06c80d30e0a0ca43a481cf0a9a08640f9830d0efe40420e7c34f016e0e04220811502fd05de270876681db03b4206816b03fa29f453389d109be141403a81cf06b903b60bb8f2f013610340b581fd13a21074145835d01da105220ec1fd02ee10343618f2f0a26120c0bc875d147510360fe8177013205641b28a7d135e299c7d68a5c86cb107404cd0350132034c331821881330d3c228814d014a0284265809883fb05dc206817903fa3e1c7aa8553146226a44e586030efa29120fec179081a05dc145850308f207f40b5836509b614543c0873f14ca29bc385872b14b10d960bb840d02f20a2c797809b03fa05ac23c82e98a06136c24041fd88f2140c26d81590a2a1cf439f86b9083a0d943c08a451372299453783270e920c5c1da8999031607f417482eb0cb90d960ac899f13ea27cc1b28a04883b0d3c09486551e5e13fc2bb83351f3607cc393440d89b605dc0ac84fd02f210742238f871ea603b42068a270fbe26a41778a0b0c1e0c5c6a382370556145404d86be883b05e40bb84fd09b6056414585371c8210740b584e908ea126c73344e982b210740b584db1e5e126e04d84818aaa1c7c2f6441d8e0e10744f484758f02291220ac9af082a286a1d1c70b074510560f4830f054e126c3df86ff0dd6181c35c8fbf0e95095e3078256881b27a47c389fc84a3120c128435d94763e1c53943098c5223720bbc46f02de23e43828f870e2e1c147c388fb0e0a05dc1a4851303470b1c0bf41778e0a3e1c0d181771205068e38281a302d6140c373860f055618a440d41a386521d240d187b284af0aac813425185561d6210ec4790f01075e1668d2c82e31374316415982b21ef40eb89a5098a1b641188159048e08740b5834f1ea609447de81710a2619e4686851307e509460eb8f8d048e08740b589a5098a0d3c6ae8f530a26129c343421d82b208720ebc1590e09074e31788dd1ffe23ea0acc25103ae056419183670516091c0d28f8d0a26095c33a81d302ea11d212bcf8d06460d9c28984a910d20a2c12381a50caa3cbc7b080ab08a2153420a862f02ea37f45d8425182b237ea0ebc57102b30c8c12382cd04a205620bbc7b30422196c01681d70ef21c640bb847902de23e20bbc5030a2905660b18177048e3ccc2d0815882ef0b34191824702ee0946696816a82ef05dc0b1823112c905de7ec81768347084428181a302de14543a187410d1a1a1437388ef119218a415884fb0c21068e28187af0bb105de0b182471e6605dc128835d03462592128c4810da5068e0b18963081a091c799815902c6095c0b181a304a225620d1c1a31291095e12b88c48347091c799817702b2) (ReplayFast.packedGroup 6 0x150c20541599e5e02947b086c31e3619542798edf0a1e091c22381270a7e171c03280d901120ef41c984d9007e010420585fd0676111c317812f046e0a9c13d81f5022e1ba41bc86d70c520a242258c56825f288c50c82b50bc21bea00dc03b01423b7c15483b7088e18bc287824701f605047978f1b0d863d8409780a500ce22fc1e18219072613441028be3007e01046058c4715ca2b9c6108c57038a006a0a0c6771c4e18843c28d42825f00ec76f84470c5e0aa41db812f0c062e42097c0151e5e02943618f1b066a13cc3048f610caa04bc07d81411dbe111c31782a9076e05ec3518db10a1e091c09381fb0a7e171c03283bd0726136401f840b0bfa00cc1308c21188e302c0e28ac681ef00542c640a1802a00ec123844701b63d3c13580f70cfa0cd47978f1b014240240448159001e18bc0ba81790e1a03640b88bf51a02112c2538d2a82f31b0c19a84ff024e1d520acc01501b60224804867d117e0fdc007862f02ea347a01dc17902b21f1c01d831b056a14241a984b50dd2352c4a78539128105e60b0815882eb0054801415982b205d40bc803b1d96026c1ef803513a105e60ac8175007627240bc899b0b7a15043bb868d1f76270a0bccd9d02f227120acc17502b20f7c01d81a50076068c765809b07be00d44d781e90c1a3fd20d3c1e91465068e1ef81a3034b29ec0bb8eca834722fc765809b006a0f7c0d78a5c82f313cc1988d4702ef026c01a4175802a00ec32d80f6806b0ffc23e803482df00544eb407d82c2257a01dc03b12ca058403e403b80fa00ec0b08924807701f40b08f2f01363c6c19d830f12b2258c0e9860f0dd21bb40fc8d611a961a344a785070bc2153c20d85f3043e35b42fa81eb07e216542a585c300761d340d3414398e2045c61b407d80fa13f40b7832707be31d445f8e67013602941e18175137225944ec8343151205dc7578a6f028628920bbc0151512259453e8a87048e188423e860f0962139c512899901be3bec2918087174905d627e8e67014a40d40ba867302021c0439d836082eb00541ef8a77001e01d20b7c9cb02b3290c04380890ab22e32095c4b1143d049600a8a6c80fb01f40ac816f07be021c283896513b229945448a7d01120494370812a82df021c0b78673172505be00a808907ee2a1470389d682b3291478d815882d700545204159810e141c49f89cb147628c45218089024a1564095c3ff09c60ed420d8a970e6d01f603e8a3502560f7c533412b94de0f7c1238f2f0136175c00a8a8514c2275c4da84e3062e07a430086bb0e4217b203ec07d1b3a299a03eca35001e253c1138a1880eb0054510822712bd00560bc816f002a37ec095807502b201f20b1c0430ad9056632d823c80eb01f4095801502ea12dc12885e90cb600b40ac84df00e905660b181a480fb14b400ac12b02ee05640b58f330cb6005403e802d0a06137c03a88d882d7005409581590b12196c03e802d07ce05aa0acc12b034605640b584df0cb6005403e835c835f0b7453341a38256058c00a88bf1292058c00a8d9d12b2005432d807d05c200b20bbc12b11ca00540bb806302c624fa0bbc0151b3a196c03e802d02c624fc51d821d02d505c602080451cc9056603180148257058c0ba8513025629144818a891172259420a81af07be09444ec80890e46299453e83f714de14dc14586e10a5e0ffc59183b516421cda095c16302ea04ac382821110b6231400a8f8708c623ec4648599090605642e68d6f0c0e23cc0b888dd1dda1d943b3868d0e3217d40d185e108de234c0f6833282e33e1c47d84830a06005423188c90bc6234c0b585e102ee1c0a0acc70502ea216c0b188c51f0e23ec2418503002a118c464817111de145439e87411a961a140ac88dd061210620acc17510b6005438285e30fd104ae0b1831502560a2c2018251035e1f72095cf2f01361b0c0b181750a26111c09583a3035e22fc033888910ca056443d8881062e18bc6fe8483046e0ba4457830b083a02041fc8ba6883b22a445b887d0112178419f8b47032d0e8e095831502ea144c20e88a307ee22a426e8503088e3cbc289862f1bfa120c6858515095210cc39f83a30e95107628184471e5e026c00a83df046217bc720841d00c6118c0b585150e7a352c218843b05d229ea21dc4471c82140c2f785150e821a1431482e908322632218ca230fda285a20ec4471c82058c218412b8a060c54797809b02c605d409581af117e22dc432848302b2220445482e9115e107443e85e109c21d6c7e6889e82570c54281816302ea003c45b88650906228c26e88a90a2a1cf439f8d4b0e1614bc30c887d0b7e04ac43d443192b20ba4498431582c605d45218897127e00546ce8063035e01f451d8a35139628c41458479062a1c54297441d864e15ea095c12b0caa049c7b086fd08a1007e09380b1058639ec00f87d4882b1f6c00a42519f0e094210ec503043910361798df6835f22fc00a40d58592035432480df035d100e3e8807d00290d761ae802c87d307b440143e789be0d721f1c30911f50f4e5d38b77089e2e7a1dcc4ad170d065e0f484c1097904e6312819702710ede3148a0a829336a4758804102910e4e10c814a834b06940b5885e86cf0abc4ef435d8a0601d20a8c1510cc90d6e16187a6842f3a7410b42df89ca0b7a171c60d05c5)) (q (ReplayFast.packedGroup 6 0x2246884049917e006c14586c31e5e029432483fb07be0ae43c18f870382021c02481b30f721dd43694063802a0fec08485a51a2500d628684a31dcd009600d828b01ee13cc45f801f87ea360a00dc025065a006c0eb80251e82006c2238035003e018c0ca8318803f00d40128f41065a006c22381ed003e018e0ba862f01f100d611880258036018c0128035013222fc06a8ecb01360f7c502899f13f211f40508fe68133006c0318035064e03543a48025013225b450289f31406267c2cc83c48133006c0318035064e0d1c76580a5015e3ad409381ed001e06144f782450f3900d60128063003600d40598677013204aa059c02500c6006c349812a806b27a4012c02507be006c03180d51d96026c15480b3021e0c6c30680351436256411b82ab04b20d02087c25312c9035676580a5015e0d1c1ef8673149e04043448ef71d521cec38040b39d96026c193874907be3cfc2f182c70c4202cc306803514f626340c589ae81672a244cc8a7d025e26e2012c01b00c602cc32d8677013204ec012810f0c52035449a409981321a4206aca23067a035481c8a1b1b3a268a09dc025076e043e0318447004a18bc059865b0cee18346a18621094a389c1c68d2e8167043c22380250c5e018c00d82b5016619dc0b08a250c5232bc2b589648167006c3498f1b02c224d40598958821f00941db84470c5e018c00d813b02822824087893c82771a4c49f8f1b1416089c51d410f855608dc34e40d5867a057a059c2571dfe07d2012c0d50036018c05980250cb6188433b8edf056a183465682c9021e258c4ac8db91d8e050a087c16101ab006c03180b3004a196c31086770f0a006c52184f301aa196c4d48a3b0b7a07fc01a8d3b12f6026c2ea8405059235246a383c305e23c3a06ac3311a8e026c01a8a3a81670d2c76f84f31e3602cc252813b1af619dc1798527099610f470f85690c3e27bc525402580c63b7c0878963021e00940318edf01aa259479786c309a2026c09f8917121604bc4ac40d580360d2c76f84f3088e049c19881ed0d3222fc6a380d50136256415a860f02861d7c367871f207617b411a84e30306251a0a1c47d0c1e1c0c485410f82c200960128f1b1489009651d80250c1e11f452286c300c63cbc05284d11ec2006c223813f021e0f0c0da8143022e08fc4bd414386963c3c14f83010486396c0c2410f80c6134409f8f2f014a0cd432a801b069613cc22381271f3220147cd8221021e08a4146865700b6396c0db840b09b20a0428c87bb1d2a179209fc01b088e1014164813f07863c3c14f849103dd04fe00d81ab066a0d2c2798f99100a08cc3b88dd103dd0096031801b0a7e1a6451d860f148a111c06a81b5001a049c1a5833103da195c2d481850ee2009431186f712f503561a5901f1af20352031c06303d5036e00a8a8680eb00544cb4063828604fc00d8063068e0f7c06d809900e9059600a895e80eb005403a8a7681b7005406d826b0cea05e47974143827e006c03183270e920d1c09381ed0dc63bdc3d2826b061a07b433a86df1e5d04fe0078062825f183c23e84e6823b17043778f1c80fb00544da406380c6005432d837a804b067401280af027d018e00a801b00fa018c1b28a86807716fc2718f170d661c4c17586c10c01006e01d801b023a0f7c1548f41001e24c44fc84b113bd047601d8f41003604bc76f8143023a059405981a482cb27e439489de8287047400d803b025e3d04502844700763b7c00d862f1e823cbc78d89f913be11f431482af0285047601d801b023904be01d801b023a00ec00d8f4102570584498411d9e8227a2050cddf05bd027e00a895d02c205da01dc015003600ec0b282310d9626947c689d5098a273c04f8923111626fc3948fed138d027e00a8f8d139e05844e3800f096226fa01dc01b0076027c1a48d7f03d5027e223801b0076027c31781750142196c07cc6791919028600a801b03d608c4543409f802a222c26289a5140100ee00a801b042200ec1ef8a770036084401d83df0142111c04f80f90239027e00a82cd0162111c31781751afe0be404f8187025624cc2078906825700542588a20814300540d189f6807700ec0e9812f014100ee00a803b034608c4095895c8423003c03ec01500fa05aa0f5c0151401074e00a81d28077005401d83df13ee08c453a403b82ee00ec00a8161046225720e9c1d3065a07ac0b0813b12a507ae00a8a3683a7005401d89e4834700544ee84b1125905de00a8a3f04622792097c01502c224cc7d383c08143005449c84b1140d00ee00a8978803705dc00d803b025e028476f81a5013602cc0d1417780760284097817703490716722814d035f0bbc7cc41a589e6143c6a487311a8d068e18d860d03f2286a0bdc0151441056600a8a150efa2682097c12f13b200ec05082a91dbe04bc7978f1b0136272c18789d11382183c0fc412f8142006c097803b1dbe0224223862f144a1b843c6412f80763b7c223862f0a1e091c7978f1b0d863d8405281590786019c044820501b20e4c01f804102e209ec09741718d863cbc05283c31ec2143c0338393007e22fc2688f1b05523b7c16a811703be22f43dc83dd052504be223862f048e04bc5098f590d5a3e0a0acc03b1e5e02943618f1b066a1954279850f088e049c0ac86031f36391402d84d9082e) (q (ReplayFast.packedGroup 6 0x1492055c6291425028e1a4832506b204a412e8192812b0c740988202811b07d40aa81a881031664038ca111ef901ae2988ff280b30eec02c85bf03e501663e58a62801340b40048369055219d2004c2a90516006c00481c080af099409c400980b20d24004828b0036015c5768f97028e0aa408683b880b3016400480570516006c1a482a90d8e0a940e0816f02f601f40668aad155e01ac6a781eb02ea10b2035c04d00e901661a4832706b20a2c00d88bf02ae015c154806b02ea18bc02c406b864e0d2402b8071001201ac0c0809480d7015c00482a9205a05d431780d5174d002602b8349064e00246b581ed00e201ac032808108a219242a681628013015c1a483270d8e0024038c13d011a13147eb400980ae0a2c00d80ad004601c47c680ab08a22bb400440718516006c02b80ad00460aa403880a30fce05d43178059038102b602b828b0036399c14e84fd0b4501c602b82a90046028c0ba862f00e1028e02b828b00360d2419380ad0ca2114405180f480e3093c3108c8880b303fc5f14057855206541548071117e01f4154828b003601647328349029a01c445f8137002a07042628add00ae021401f80c3011205bc09281eb0d1e036c26885c9058a0f2403a413780e222fc02c8e65069205342628add00ae0a74011828b00360aa419385470a9a3c340408241015608941518625205a12a433a836b02b22fdc1b8407180b239941a4814d098a2b7402b829d00460c9c7cc80710a9a07b4040407185520d240a683271cca13147cc8add204601c2074c0ff17dd0166145801b06920c9c09380e9026e3f8426284cf15ba399c011857900b20c341478358826f0a2c00d80e501d21c340ab82a908f6075409b84a909161bd4160824f0c4204145ea413781d2075423d828b00360394386815705520c9c0c0813d0992057c09b82570b09057e16084a90916093c3108b6e826f122c254824f0c42042c64f408d826e04f4719808c81ab0aa433a8089002a3cbc23d8f6107ee023c06a8f510c5e2eea051c4c515ba06041938d2d008615b41a482a905ae1dec11485af01461794268857c801308642ef82a9095200242628add0302073c5c3400986923f84004814c82b308fc03a409580ca0d242ba8e6681030d24193812701023f840a6809500120c342648e6681030d2419384c5099e084c733407180e201fc032834900d616cc35a801b064e049c3248fd7099e0fdc0ac81ed010208bc1e5845082b3022400a8c60827705ac11d823304920914157816102be04ec11881ef00361b640fe828b02b2154c10e423b82d6096415282610486055c15a81d30476218c3378f05056d09860b58261056a07aa130c16b054a05b40878119803602c414580e30231096615e816a84af01747a342538c1a074a10fc3ab0bd61cbc10f4015802a4022128c0150b75055e00a8156849f005434d4249802a3f7a122c0150559090e00a8890847b00547ce4233802a25ca113c01513a9088600a88fc843f005424e421d802a26fa108c015141907f600a8a1e83f300544e741f5802a25120f7c0151265075e00a8a2e83a7005443f41c1802a22d20dbc015116506d600a8912836700544d341af802a21c20d5c015120d06a600a88ec834b005453541a3802a23c20cec01512b9065600a8a8483170054530418796521ab20c2c0b90c3610fa0c1c8c502da24fa0bcc4f3134a00d20bbc50f1ad23d8c105415f802a236c0b68a068277050409d815e82e30054124415f802a23fc0b68a4082870054468414188c604ec09fc10f02aa059209dc01f00360b3c058828b0d9616a4097c0650ea104ae2798f8a821f005447f410980360a2c7aa81af1ea500ee01d89290c1624ba01dc60d0f5500d607b84f300360a2c01d803481f303e43dd8ca1194618fc69b40f98c0e1d1c6508d270c8a329201dc01b0516049c07b850d09e619546c1801f0d863d846e284d9080e0ff479784a31e360cd408780f90b260ecc31180330b6a0f743ec81fd02f20cdc01d8109056a0d9a087c01b051603dc251801f1eaa03743018171023d03e607b833501f200cc36184f300360a2c58a8d8282131fbc1a986ed0d1a17dc0b0896281f303dc79780f902223c6c19a86c309e6006c14581270a1a19546c1801f1ec2371426c840706e6026c26884a30a4e181c3338f5902560efc13b810f0072042452185971752124c51d410f825e2e1c08786d302c2124c4aa412f948628ec5188a2d13520ddc2df83ee82573cbc279801b0516360c36180a50a1a128c16483f500720f0c26b804717ee25ec3fd81610351043e36985970ff504263f78161126a07e4498403b927e27a451d8a311352290c51a8317007503e607b84f300360a2c6c184a3023e0f1c1fa40d589fa0f0c00b840d027902ce00a89a70ed228fa050c3db1d3902661278f5f0ffd012600a8a54803f0094371801b05163e1c198801f03da0d1c3a4800f1dee1e9403285cb00920fa41a386ab13de02643ab86f88133049c1358675061a1c247974049804a007c77b8d6b00360a2c25181171e5e19d200fc8bf00360a2c02484f3003d018e031898b0c1a25a2031c60b0c1e25aa024c015004a0f7c024869b0c4222fc33a8ec900c5012600a8025117e006c145878307f6012477d80988093005401288bf1e5e0fec08b800f0092026608485a52012) (ReplayFast.packedGroup 6 0x22dc05187fd038201f442d82310325028e05180bf810a2192051c1ed064a055c035868100de028c1074085838201f40aa885a80d7017410a80bf00d6021205fc1c100ba0d242878fd7120a04a46b5828f000e02fa035c1c10d5222e403e885b1efa1ddc35e876f0dae22dc48280c9069221ec03585011b42080403881e705ca0b9c0e881890b2621cc0f2836f04560a941428888810b070403e885b0d5222e445b805d042a01c42c9832109d635642ed8f7d0eee1af41a4850f1fae2414094808510f6140410081e703a2062443981e515b208ac0978c80842b070435488b9116e0d242878fd7120a04a42da85bd10f602166b58635051e02fa02ec1c1116e01f442d86a911720c8427583490a1e3f5c7c4887d11521ff47da80850d1e356402e887b0b6a0c9410a426b833a30f2132c04f02ad098601c818516c50936126863f0c6e2e6a126cbbd0c8a2e720edcde5018d006e00d828a82ef076c0bb823102aa231a09dc13b02c2093212eccc9033a33aa12cc02707b637d212bc0350db2012203ac05100e907a60f4816102aa237a02fc4ed08023bd402f84d884ab18a4511424d82da230a124c2cf0b49091601c8c3a8483090412181a3007230e47478b548487068c62542418072392434a8b82847708ec6018185034600e46028bff1c922ff211fc50d1b6d00f60438085007a241211dcc0107f230042918c0c846f00041c4421d846e0c5c10e41af80a2013c0d741ab8356056c0d7423582ce2162113c4f300363bc414541ff8c0e356c03141f98ce63ba20f5c16102aa23920f4c93702da23020edc1770462242201cc3ad007106d62cd803883670ebc01c405180a200e2025c04b007106a62438038834b0ea401c41a3874e00e20cec3a50071062e1c88038830b0ec401c41778b3a00e206bc4a101ad02f605e817682e313dc0c2416981f608d204bc467012d05961f884b907d90546698832f0cd5035e200879b0d2e035c0a8413b91c6055449d413781720b34090411d86f2112c2248be2819f2f6c1bc844d18ad02fe0f68325068e0c32046c173026d013e027803880fb01f413c800910ca055c279808d0ce63be478a828b01e6033c5ee408d82ae22fc43d8eb5001222e445b85bd011a0f741ed8039017e21f4043808903b62eda05fc009064e3ad476785231716393c0f4408d82ae22fc43d88b9011a21cc45b85bd063e002405f8fc318be220430686db18c502fe432887d1e461adc6b08169115102360ab88bf10f601f4765809b011a220412a80b38b7a22da046cecb017e22bc2728157117e21ec30588b70b7a355a03ec157117e0c9c76588b71152222443d807d117216f4347887d1e1a21cc77e81ff0ea622046aa80bf1fce22ba03ec889068a055c45f887b064e19cc80284d11df2403444087cd1801012603e818b011a02cc16680490156047409d8ffb044d04ee0ca850b034904762e082cd1f1a1df478e87771ff61c3c0fc8fb900710236024808d02c902ce024808d0156091c0b58161013e07ac0da813b02390236055801b005a1b2c7aa85530d41012602481b3015601240b881a901663eb40b681a2809302ac166807d1fb20234024877d033908d6093812910a908ce09086f502ad08c62cb80388133026401c422f8072169404c4221807208841ce86cc844b16940cd41e9988231441d08c6a834f0e3c01c41818c161e52039cd5d029a197c03981810da101ce576862b00e5030e1f1816d0185057e0af82bf05760ac4441415f82be219a029c053007105ee0bd803883371dd401c414389ae00e2055c0ab028603dc0048e00828702ac091c16502b60702055c0ab1fb203da055c231027d017e02f819a80933fec0a14039809200e4516408188420f9201cc039113e02ac04040398da63e1c01c40ab8092089204ac4011ca10126024816d11d501261a8804902f205cc44f40398072227c117808182ce23aa01cc2330da6012476f8a570072118c4c0862f0b4a02ac1ca403994ae012448280c90d5229647958edf14260024475850f14a226ac2de8095139a2924283808113e2295c52c89ab0b7a284c52880490c5e02ac1558c7f08aa175423b8038810300244758fc30102260204ac5bd09d60c84091833f03d2069c44e80950c0e093411a809b13e20c8c1668270846708bc6be88ea845f294400d889f0da605cc0048a2c844b28b400486d284432f241d78bcc843f113c67142119d2609b20a0c38720420e12097c12900860b441ab8fe1051e368a055c0ab14a102c60a08075064a39fc058821f1f0e050409782110b3a18bc0ba85a507f23452097c6b50c5e0fe43148c64816304fc371801f003602c436582cd025e0a2a10fc21f202a04fa10fc299003d08760f48eaa83df07bc50142198946046a0ebc173038106ce0d9816d119906a60eb816d03510676110815503390186030830c82330b0c08c42138c0a09f2065c0cb1bf9080e0f28e2903b907f63f2895a83eb183c47b41f38a6a40ca0f7c60d0c1e29e20f5c1d702c207d20eac79908fe00ac6ad41cf8822087a0c9c37d1ef905ee6c983b1074e338a09bc1371485058e2638e8482bf0af4159415985b60cac40041478fd6264a09ec45b1b1904e6272858e826f15644e541319e120e1415086a681b7100420480c481ab143425184c2819b178450c40c3876e28f2056c52b1c16)))) (q (q (ReplayFast.packedGroup 6 0x640378047007e0b2c010404780de01940e0403f80320c9c39c8e7318ea01bc012800900ce22fc16b80570c42390c185803f170e01f4023824103bd01f62fd8470807f00fc02082fb03bd015e06d8057171e37940418041018a40041ed824318dd015e0278253036d006663a8067064e1ce473988bf09fa01bc01283df0db202942e5870d023e097c02b824f0c4208ec5f08b8f18de006401f80410dee307c0818c5480df009475a8ecb09e6013c03e82271e820f7c00d80a51b06148c310806f05a20fd41ed870d00a21694031814300822e3a037c04f00fa006c2798d83044e148c1ef8f41064e047c03b83f480d704340858b9480cb0434379403d80d6006a012c06f00fe1b0c0378f1f07ae0024193835f068e021c1a28361183613fc3368f2f0ac6089c03e809300de089c004832706be0d1401e86c3098614ac2868ef9051603cc456862f1b52009201ec06f1e3e13fc193866d0ac6002403f85cd1d6a3b2c00f815702ba01941b08fc118360d1401e83d703f2024e09384331d02098c6cb8dcf0a2e14341458089174e056c065832916f101be004867300de002404386730012024c037c21b00dd024e339819504a21c7203bcc751ce61ce4033808f1c0a005c070801a80e7018c0da81ee80db169400a8d8480d7038c12d405b83da1dcc114401f9e82007a029c0f70012043c0b3804b058e0d340bf40338292069c62b4021848e00840558f8d0066014c08c80490162212404f816b02c208f409c895880a70084091403380421b6409140218042075a012c11d019d0086012800900421b6401a402180120084244803305b2014a019c025117e00cc7c6857309fa00846a387391d66019c10580f5024e37141ee83db00b6148c0368e45008a01aa036c025024e13f445f80210e723acc0338d47041603d401985731f1a37141ee83db00b6148c020806a80b7016c722804102c9016e2878527028a03ac64d81d88067009445f800909fa00846a387391d66019c07a850f024e016c6e283dd01261364062842b084a00cc773405b8042122400482d300a7057c6174021804a22fc28784fd05de0bcc17b814f1fae053402983c30042408c073809307aa084c112405385de0cb428780bd02990096004805303ae0094279810880a7075c0828073025602ec34f832d1d6613cc0ab812700a601b47cc80770b4608146b4805b05fe1162082c0730d3e080207ac4f305fe0bdc1058d4680e7014c0eb806d00e602f42798f990266055c00482db020901ce02981d700da13cc28781570012053c31984891a8e3e6c4568f9105a603d46fc849f040901b6279850f03890086279850f00da0f0c1e88021011e039c2428072817b08540eb84f30a1e149c6a4808f1d660bbc05e839900d5085636180090ced02f66df842901790816085810d186104160858105177d075e10280530012095c0eb4205801205aa029c205001222fc012805302ad08160048025117e055c0b9897a8403002416c41f589de39720f3c5a5002a167a0cbcbb10c722eba00ac55f002a065c6cf81a183ea30ea034c069199500562af801503ce06845bf8d9f00d506860f3801507f2157c29181a116fa00e45bd41a18a46367c0d08b8683cf0fe4298827703ce080410a8523040908562af853104ee01aa100c53104ee157c03581e707f2157c2918c3c83cf14c413b855f034300e40d18c38802b00542b081a103b9065e00a819683b33e240a780330ced06261a383591b9235c207fc0ff197e068c65840ff8072067467040fd83ce330a00ec189198900562b0855f0aba070c11d80151876318c1228c5b03ea38ec5ee801d1782045c07f804a803b104c07e801c802b00542af8241041e1a545c34015843a08540ec8e090d2a080400a8c86843b148c1fc41d98d2a07646e4822c842b157c1fc852300d5083e120826b189908160ce8c4c84032e142918b9283eb067462541e7833a33920cbc56103b9064e327843700e314c4038800b1b4d062e64781b3192906260ce8ce682df3ac408d416d99d2067466341658b4a050a097ceb1028503963338ebe819307d446b40bf836632ea059ccff033a3372051c0a3199e061466a40a3836600e4691406180c2136204ec09d199e068c65b409d80720674678409b99f6067466c408584aa2a02038c53306fe0ef2037c0f702de048c1a3833507be1d247538f2f022e0fe4102822e80d731240ce8c5880d30674676405d879a10da025c06f10f6017444b806b117201a4432804b069a0704287815702da05347eb885b01ca1a7c1e188811cae026c05982e280df017444b807102ad01ae02e889700d22194025834d038209fc6ff404b916e01a4432806f00960d3c02e889711120ce40e0850f02ae05b40a6885b08f622fc2b388b900d621ea025c88900ba225c43e88b70096216c18980850dda1a3445482311a89021602e8725112d012e45b805d112e21f419c87a302ae22fc45487fd011221ec70b8adf06222b6c36286c9032e012c028821d0d721c4411c8f230de205942dc85b7031e062c04e4071917e37fa037c06910ca070445b86610ffa1c72035d039110101a602e8161112d017605f81c10d5222e402e887b038201f442d88b70b7a08c4038405d8382055c051805d12ce01a4037808510ca2414075806a80bb017405f40a382ae07041b188b90b6a) (q (ReplayFast.packedGroup 6 0x340d9821d1a65003603c80030366343a001c00d18e600dc001800d00a62a447ee8dad00021dac0bc83cd019d00de006807919a9000e00680531522000c1fa8cc280071e8406580370282000c0008da7038e14c41c1842702c5014e59d8b070abe1742006c16d009e003201bc1931b8d00360c2800d006e18745d54037830a00346848b2f1522032c01b80a5080213641e68071070e000c00081c6806f02845b6403180a609da006ca9101ca00340be8157088e02ec22f84611d2631fc5f68c010f52367c018855103a230ac14180370d5e1ac46d8839b031e38f40688247179e022c02a4157952203940068157085e34644ce8e4a82af36a40ab839682fb02ac058810d1b52055e298823681cb055c05880ab0ec1003603a80bd079a03943d684571b520e5c0068d8a82db164c0518cc3043a3372046c08d19aa069465b408d8366023205fc1a5017d05a60d28cea82cf337c0ce8d0482b3340c0d28d36820f02940338e9c81930604064403d807a07ba074c401038902ce10e80b281cb029405e84210f5902360ce8cf680b7367c02d403d834600f203cc58103cd002e0058cfd036632f2026c4d509a60132005c1a5001501362118c9a805f069c62c400b833a336a002c00b01ca0e6400280e51b9a08740d040058016039410e8005012617543cf832503ce10d40cd8db30aca38dc0f840058016039410e8005015602c4612802f0336156c6c2804180220972017c0b1184a02ac71d839f0022015a002c1570016039410e80051d7a00a40118c0102fa0e640cd855b1b0a372476c81e70b4a097400e81fb009a15bc3cf81c30cce19a40b68db50aae17e407481670d4a19fc2ee8893120100160ab8001001603940628077043a001c020802f000a01e40cd818b08c2041c1104079800e039403b80c502ae05a40018c2508420702017cf2f0f1e1752002c15702d2001442a8079005e00040028db3033610d42308fe9060a0a3c1a68206805f00bc6128565085e108405d84d90c5616ac14885d303be056203cce3700f20824106819b086a11847f481b10fe60b6a020c00b01ca087471d8b571c6e0682008c01b0186039c0eb400b801603940628077043a001c02080111db2079c3cf8669011a0682074c7a9031a3002046cdb31b9a38dc6da84ba802300440cd815701623092020c0e5001608740208157015602c435a8c250336156c6c283d28083039410e80411b92079c2d281ad0f3e024c04680e880830394062800b00ee0874003801183363a446128dcd1532108400181c0801703940628077000e010400883971b5214ec3cf800b077a024c33481eb03ae049c2128d468023001c0728077018a010405d80ab02ae00440058f3d08b6049c7528a988023039405580c500ee001c6d3853b0f3e0c1400880930c762152020c12901b60534020861d069e396422d41eb8126039425580ff82d6075a072c0e503d6079c1fa858101fd07ae07283f5013103966d985651c6e07ac072809306ae07c42ea40e587ea03920f7cc69034a3132072cc25014a03ac0af80e483d73af4119413b846204ea032c065187e00e4634416782ce05cc46741e382aa0ca20ecc0cb0b96119c0e941d783d6060a0eac5ad03ed065e12681971729074e033812d1ae5072605586670baa0c1c04ac0cb0129071606581e700da11aa0bfc40102fd070679e84d8836f079c0368796812b029404a41b588d203e20a4c149088a04e20d7c2a101f100ce0fa8032803f007c01941ab9cde00ca0cac21900650646113803282ff39b40194179847e00ca02fc05f006505d60ff803282d705e40194141828200ca0b2c7890065058e0ea803281ab0354019415f82c600ca056c0ad006505767788032829f064401941498dca00ca0a2c267006504fe30a8032827311fc0194133839200ca095cd5b006504967658032824724140194101820200ca08ecfc1006504667c48032821f389c019410d9efe00ca085cf41006504266c18032820b293c01941039d6600ca07bceb5006503d638d803281df3ba401940eb9c3200ca073cedf0065036e7228032819f388c01940cb8a1a00ca062c519006502f628b80328177127c01940b1894a00ca055c4a3006502962768032813f143c01940938ce600ca03fc529006501f6290803280ef147c01940758a3a00ca037c51b006501ae278803280cf13bc0194065830a06cc61e4057999206cc68a40538a620e22026c69900650126019850d093e017a023c58303cd01161a28d531cfd00ce02380f7008a043c0b381c11f0e0d2434180530c5e05d40198124808f04fc022c01901ed00f60c28c4e804b0c9c1ef80768033006400d803e8033006403780251f1a00f42574025804a0f7c01fc04f0095009601f806f004a093c396403f807e01bc03a403f80de0064012803f008a013c0db815703a639cc3068ebb07f2318a022c32700121d24043403f80123f0c043403d8db202c4024402183ba078c0148f42803300640378021007a0702010c019009a03ec037800908a606aa00cc06f004a006413283df016201241f9824f0c42318a00cc06f004a0c9c00488bf18ea39cc39c8067003200fc3c880ef008601140108077008e0b5c02b8e430872083c0ef4047864e00fc45f80191ce600243c8802101de010c39c806f1e9606ba010c06f00420b2c03581c0807f) (ReplayFast.packedGroup 6 0x2c40138101020a047474a8f590ac60bf412585fd00420fd2013c00900460874058800300260b3416882c7022a048c01385a5010e161c3108056804f16940de81bb037214c47ac800102020e24015402380520b441638005004601440a3402380120b442d280530085004e002801a800700240018125022e004a001c347023a000a010c0bd079e1eb2001c009004208744ff80090042087476483471e723bdc0018023004e048c00480b10c420014016810d133a36442988199007605dc0e581471a6d00b6310802b07b600ec0bb8b728057188401d817719f2067466b40278012008410e85448043008c0108f670042008c00480b1000a009c015807b0c4100ae01080e70012001c01180b100560c8c1ad8152805705dc01d8d1280430084011c34703ce16946e485831ae21d22010c021000a0024317802d016218845948fc30d5a009c086812302ee2fac10f8d14804300143178dc280070d1c00480b107ea000c192836d03da085c02d82248007175402c8002802f039c317400f835231c2004c009004200f43db8005008e005c741801b17ee008c4854009804200f43db8005001e011c00b8e830c5e002408c8bf7028e319412c8b60802f0b34059400f80420014163811f06c2003c037817b073e3644022400f808e0b1c090800f1a9a00ac08f808f018e10a406f80171cfe0bdc0e983f5029d00f601080051b2200f2023c02100c900a60028734804b0d1414d82f11d5d00860128021058e011c02240218b4a0014168801b0242079c6e485830312026c010846300660272012c0050c5e15fc00282c71cfe048408f8325052e38fc6a68020800b02ac00285a5005200142d282d1015606dc0e281e70b06057c20480e907ea00940ee8f730241015e0318b8e80533f0c04d400581aa001416680570052017463b86211c1a193409f82771711017600282d11f0e00640bb40298c0e00a43da8005058e0b3402b80d51f0e01841ab835500ba001c05580cb025602a421b81110b62088a030c19101ea00ee06481550075015e0558057000a0b1c00c8061032a03540a182cd02923b847c3808b171d018600280ab02860b1c1668057029203547c3805d8076055400c80c880af001416880ab02860b3406a8447022211a40bf862101f6015c0398bc318de073c622405798ee31e431b8c68805302ac0328007005202ac08d805700ce042406580a1079a2a343d684650079015e05580cb02fe0e040514029800a019c055810901960b1c166800701aa044401486970b4e383c09c805d07b62a32014c00500ce05741ab81090156032c166800700ca019c01580a1079a040c0cf401f88e2050c2d38e2c800b001c05580cb0242047c070801f000a0c8c05380b900ce074c0ae846500c2050c17c821080470554464401f804602ac08f8121011e001c06a80cb0c4200a407b8057003e02bc6e28135012e03e2014c621011e031c01581b50285008e05280ab023e0384090808f000e03547c380cb0e1a008c05b80a280471884063802b004600a40a18d9f03c22fec031817704c23492030c0ab0242047c07080a7016a0c8c071800700c202540ec81ae80c304b4065814301321194234807d01f2024403040a581ea02ac08f80e10c9602540a1846901f2001c06580a5025a11940e481d509b21e1c5da40b98156047c04a814308d230ca04ac0ab023e038c090800701aa032c56a802b01f2172c23380b9025a029404a843703aa1e1c5cb40b98056169c1c540b39ff6026e7ec810b006602cc313809a81670b347ec808706c2024c6a68089000a02cc7f58b99177219145d640b3859a0d840498089000a34ac65486470c8a34d40c38d3c813b18bc6368c350c7e3212019c1e30065026e166809d013602cc7c3808701aa0b340028187032d02ce04e8d4d010902760448fd9010e2e3204dc09d1f0e026a04ec08501ce026e0438dba810b0a543148085019a2702002c09d01360014058889902e20f640af409d817202c409082cd0cee0272051c1d901ad027605980b101720294085815d021e1d1401680a3059a05bc04e40b38492028e058889a813b04ec0f481a7035233ba04dc0b1017205fc090811b059e1694097400587ea02c40778005113204dc075408d81561b72045c2ed03b5020e05f809a810302ac00d81d680e3027c0eb4053815605f4029405782ca006a02ac14b029a0d3c25d4037879a1eb2019c0c11201009e0138055006e01c400d80e701be015c01982ed070900ce1768ddd01063c240194071806e12aa02bc1771741009e0138b56808705a468a402780aa00dc7498107004e38dc74e87b107aa0e2429a85311bd610d4003807100860f8404f80c50c6203cc0d58115022609cc02b81bf17f5015e031814702b1010e01b83891d2604a4181812705ea2a54079813104de010c08a8bfb00c6015a038c03707123a4c055845902520c0c09382f5160a2a54098827500860b5c5fd817500af05dc59f40558732066a029cfdd1dba015a01bc0b1007d003668b81a519d9000e01b8003001a03f4548805503462c7c6848071018a014c5b44071801a346a02ac003001a3392029c0271cd21dac04083e0806f00340018d0f034a3392006c003001a02341fa83db16ce06945b8400d80060034059809c801b000c7478b6703462db410e8b748007000c1ba80790146))) (q (ReplayFast.packedGroup 5 0xc005803f002e060a00ac00b0036004602780088017013c005400382aa05840ad80110096000c4724011802e0042002c0051976068c66840138026005200dc01301590066009861d1d62052a000c6770002051200bc10b000600d2009c0130016027c11a80190027032c009801b00e1004e008809f0025005625d902300be00c2009c93f02e6012a008c15b0095003604f80548017000c02540098002012a002c039033a33ca000c0130156000c0058001043a004400280e70c5e0e64021400580060202000c00100d6002403f809f000900260058001002602c4055800d002e00540044017817a01ac3c98de9079a01340d540158156004c073862f0732002c00180ab0022020a006c00b0026044c0008f2f00d6000c05880ab07d600240738399018618bc041400b801600040f3853d00d6169400a80b1001a05442da80131bd60fd43b680208017169400a8013022a02c40058e930405003600180ab002202c410e800b00da005a005c07900da000c05580408003000c33b800d07ea004c08a80b10002002c74981e50162002c7498001001a000c0558287003a004c08a8c59039a00240d380e712e226144c1872912ed002e000801d0015000600680030156007400980b10b4a079c03680150a7a160c000801102cd000605e80750ed6008c00080f0801b000c006806700fe027c040400d803a02c40068dab00d10036006801d8732004e001816b002604a40eb4013800602ac008801303ce14f403c85a5002a01b4058801d00ea087405e83f502ce008e20f8036803b000c0558011002601e403680b104ba005e6668b6a8027000c05580130012039c008862f043a3232009c017002602ac001816b0276039c008862f0085005e055861d01b60012009c0030156004c0088d14802702ac00b800480130874001816b01560a1c0f4802f000605ac09d8edd002234e2002c0ff0007000c00480b1000a004c073812302320d2406c80d3026600a410e8077000e008c04484bb0c3a0e1412e80850039008e04f81291f5213646f5813d0a6a14f40f384bb0712066a009c03d004e00ac011801300060024058802d03ce37246a68583165200ec012821d00663472016c009005a0874022402d807a00b40118013000602240198d110c7a325a022c009004e02c4009802b09f200ec3108003011200cc69f403d804e00ac011801300060024058800508ba01b40f986d5006600f410e84f9007634fa01ecd11192e190c68e402d8026000c0168008804f004c0028027000a00243178013000600b604480331a3e08746a0402b812600a60118360804f0f8c0aa81fc804700240118075059a) (q (ReplayFast.packedGroup 3 0x22001c003007e004400982688007003400a8003000a001c06340018006003c00280011be9001e00a800f000e004c004801b00060122006c013007e004408d4003802600340014015801e408c004803f0aa6000a009c009007e0374001400f801200fc7aa800280172d6c3208b5e8013002c0048005018618bc1438011001d002601f80e70005001600b803e8003013c004800300360004003803f01ce001400a8f5501ba03b42a9808d036e004c00f4015802a00141ed800b050e06a45ac40058016000c01f80e7002e0074061862f0032001200ec003007e03740db80648003000c0058067000200fa00dc1290007) (ReplayFast.packedGroup 1 0x2000c002400180f20002001c06d0003001c00180010015001e008800116b10016008801308e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21073 : (runProg 6 (evenMask 217) (s21073,get4 s21073 0) p21073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h4 h8 h16 h60 h63 h64 h68 h80 h88 h100 h103 h120 h124 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u7 := (R u16 (R u8 (R u4 Z358 4) 8) 16)
  have u6 := (R u16 (R u8 (R u4 Z364 4) 8) 16)
  have u24 := (R u16 (R u8 (R u4 Z370 4) 8) 16)
  have u40 := (R u16 (R u8 (R u4 Z371 4) 8) 16)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21073 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4467 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1118 u6 6) u24 24),(R (R Z5646 u63 63) u127 127),(R (R Z1118 u6 6) u24 24),(R (R Z1118 u6 6) u24 24)⟩,⟨(R u109 Z2110 109),(R (R (R Z7504 u24 24) u40 40) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2933 113)⟩,⟨⟨Z343,(R (R Z4990 u63 63) u127 127),Z343,Z343⟩,⟨Z1377,(R (R (R Z5859 u63 63) u120 120) u127 127),Z1377,Z1377⟩,⟨Z2247,(R (R (R Z7681 u24 24) u64 64) u88 88),Z2247,Z2247⟩,Z3328⟩,⟨⟨(R u4 Z573 4),(R (R (R Z5189 u63 63) u120 120) u127 127),(R u4 Z573 4),(R u4 Z573 4)⟩,⟨(R u93 Z1493 93),Z6544,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z7792,Z2382,Z2382⟩,Z3652⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5381 u63 63) u100 100) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R (R (R Z7107 u7 7) u24 24) u88 88),Z1756,Z1756⟩,(R u113 Z2604 113),Z4052⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4591 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1172 u7 7) u24 24),(R (R Z5701 u63 63) u127 127),(R (R Z1172 u7 7) u24 24),(R (R Z1172 u7 7) u24 24)⟩,⟨Z2164,(R (R Z7576 u24 24) u88 88),Z2164,Z2164⟩,(R Z2995 u124 124)⟩,⟨⟨Z478,(R Z5025 u120 120),Z478,Z478⟩,⟨Z1411,Z6192,Z1411,Z1411⟩,⟨Z2272,Z7716,Z2272,Z2272⟩,Z3465⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z5229,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u29 Z1510 29),(R Z6613 u40 40),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2475,(R Z7815 u40 40),Z2475,Z2475⟩,Z3710⟩,⟨⟨Z936,Z5449,Z936,Z936⟩,⟨Z1820,(R (R Z7146 u7 7) u40 40),Z1820,Z1820⟩,(R (R Z2676 u120 120) u124 124),Z4116⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4691 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2186,(R (R Z7647 u24 24) u88 88),Z2186,Z2186⟩,(R u60 Z3066 60)⟩,⟨⟨Z506,(R Z5065 u103 103),Z506,Z506⟩,⟨Z1440,Z6440,Z1440,Z1440⟩,⟨(R u45 Z2310 45),(R Z7742 u40 40),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3534⟩,⟨⟨Z724,(R (R (R Z5276 u63 63) u100 100) u127 127),Z724,Z724⟩,⟨(R u29 Z1565 29),Z6664,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),(R Z7851 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3760⟩,⟨⟨Z988,(R (R Z5531 u63 63) u127 127),Z988,Z988⟩,⟨Z1930,(R (R (R Z7230 u24 24) u40 40) u88 88),Z1930,Z1930⟩,Z2754,Z4164⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4926,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,(R (R Z5810 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2224,(R (R (R Z7663 u24 24) u40 40) u88 88),Z2224,Z2224⟩,(R Z3181 u64 64)⟩,⟨⟨Z547,Z5143,Z547,Z547⟩,⟨(R u29 Z1471 29),(R (R Z6480 u24 24) u88 88),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2333 45),(R Z7769 u40 40),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3591⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z5308 u120 120),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z6980 u6 6) u24 24) u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2552 113),Z3860⟩,⟨⟨(R Z1039 u68 68),(R Z5598 u100 100),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1968,(R (R Z7340 u24 24) u88 88),Z1968,Z1968⟩,Z2797,(R (R Z4252 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4528,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1131,Z5661,Z1131,Z1131⟩,⟨(R u109 Z2122 109),(R (R Z7509 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z2947 60)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5001 u63 63) u127 127),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1383,(R (R (R Z5871 u63 63) u120 120) u127 127),Z1383,Z1383⟩,⟨Z2251,(R (R Z7685 u24 24) u88 88),Z2251,Z2251⟩,Z3337⟩,⟨⟨(R u4 Z579 4),(R Z5204 u120 120),(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R u93 Z1497 93),Z6560,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),(R Z7798 u40 40),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3671⟩,⟨⟨Z883,Z5398,Z883,Z883⟩,⟨(R Z1762 u100 100),(R (R (R Z7112 u7 7) u24 24) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u113 Z2614 113),Z4072⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4604,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1195 u88 88),(R (R Z5713 u100 100) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2171,(R Z7596 u64 64),Z2171,Z2171⟩,(R u60 Z3009 60)⟩,⟨⟨Z489,(R (R (R Z5035 u63 63) u103 103) u127 127),Z489,Z489⟩,⟨Z1415,(R Z6232 u64 64),Z1415,Z1415⟩,⟨(R Z2291 u124 124),Z7728,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3493⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5240,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),(R (R Z6625 u40 40) u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2485 u80 80),(R Z7822 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3719⟩,⟨⟨Z962,(R (R Z5463 u63 63) u127 127),Z962,Z962⟩,⟨(R u4 Z1828 4),(R Z7152 u7 7),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u113 Z2708 113),Z4124⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4706 u63 63) u127 127),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1309,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z1309,Z1309⟩,⟨Z2197,(R (R (R Z7651 u24 24) u64 64) u88 88),Z2197,Z2197⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z512,(R (R Z5087 u63 63) u127 127),Z512,Z512⟩,⟨Z1447,(R (R Z6456 u24 24) u88 88),Z1447,Z1447⟩,⟨(R u109 Z2316 109),(R Z7746 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3542⟩,⟨⟨(R Z771 u80 80),(R (R Z5284 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),(R Z6700 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2521 113),Z3765⟩,⟨⟨(R u4 Z997 4),(R Z5538 u120 120),(R u4 Z997 4),(R u4 Z997 4)⟩,⟨(R (R Z1948 u6 6) u40 40),(R Z7249 u40 40),(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,Z2777,(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨⟨Z283,Z4941,Z283,Z283⟩,⟨Z1349,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1349,Z1349⟩,⟨Z2235,(R (R Z7667 u24 24) u88 88),Z2235,Z2235⟩,Z3199⟩,⟨⟨Z555,(R Z5155 u100 100),Z555,Z555⟩,⟨(R u29 Z1480 29),(R (R Z6488 u24 24) u88 88),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2337 45),(R Z7773 u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3614⟩,⟨⟨(R u16 Z789 16),Z5345,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7011 u6 6) u40 40),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2556 113),Z3864⟩,⟨⟨(R u29 Z1044 29),(R (R Z5607 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1974,Z7359,Z1974,Z1974⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4551 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1143 u88 88),(R Z5670 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2151,(R Z7521 u64 64),Z2151,Z2151⟩,Z2965⟩,⟨⟨(R u65 Z440 65),Z5007,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R Z6082 u6 6),Z1394,Z1394⟩,⟨Z2255,(R Z7696 u64 64),Z2255,Z2255⟩,Z3352⟩,⟨⟨Z594,Z5216,Z594,Z594⟩,⟨(R u29 Z1502 29),(R Z6572 u40 40),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),(R Z7804 u40 40),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3677⟩,⟨⟨Z920,(R Z5404 u120 120),Z920,Z920⟩,⟨Z1771,(R (R (R Z7116 u7 7) u24 24) u88 88),Z1771,Z1771⟩,Z2626,Z4087⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4643 u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1199 u88 88),(R (R Z5724 u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2177,(R (R Z7636 u24 24) u88 88),Z2177,Z2177⟩,(R Z3049 u124 124)⟩,⟨⟨Z497,(R (R Z5046 u63 63) u127 127),Z497,Z497⟩,⟨(R u60 Z1422 60),Z6252,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2297 45),(R Z7733 u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3503⟩,⟨⟨(R Z696 u6 6),(R (R Z5246 u63 63) u127 127),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u93 Z1534 93),Z6640,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),Z7834,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3733⟩,⟨⟨Z971,(R Z5495 u120 120),Z971,Z971⟩,⟨(R u4 Z1838 4),(R Z7156 u7 7),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u113 Z2726 113),Z4140⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),(R (R Z4731 u63 63) u127 127),(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1323,(R (R (R Z5778 u63 63) u100 100) u127 127),Z1323,Z1323⟩,⟨Z2210,(R (R Z7655 u24 24) u88 88),Z2210,Z2210⟩,Z3105⟩,⟨⟨Z536,Z5110,Z536,Z536⟩,⟨Z1456,(R (R (R Z6464 u24 24) u40 40) u88 88),Z1456,Z1456⟩,⟨(R u109 Z2322 109),Z7752,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3566⟩,⟨⟨Z776,Z5292,Z776,Z776⟩,⟨Z1606,(R (R (R Z6893 u6 6) u7 7) u40 40),Z1606,Z1606⟩,(R u49 Z2526 49),Z3826⟩,⟨⟨(R u4 Z1005 4),(R (R Z5571 u63 63) u127 127),(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1954,(R Z7270 u40 40),Z1954,Z1954⟩,(R Z2782 u120 120),(R Z4215 u100 100)⟩⟩,⟨⟨⟨Z293,Z4947,Z293,Z293⟩,⟨Z1356,(R Z5839 u120 120),Z1356,Z1356⟩,⟨Z2239,(R (R Z7671 u24 24) u88 88),Z2239,Z2239⟩,Z3209⟩,⟨⟨Z560,(R Z5167 u103 103),Z560,Z560⟩,⟨(R u93 Z1485 93),Z6496,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),Z7777,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3620⟩,⟨⟨(R u16 Z793 16),(R Z5355 u103 103),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7022 u6 6),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2578 49),Z3874⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2002 u7 7) u40 40),(R Z7375 u40 40),(R (R Z2002 u7 7) u40 40),(R (R Z2002 u7 7) u40 40)⟩,(R (R Z2861 u40 40) u64 64),Z4363⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4583 u100 100),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1147 u88 88),(R (R (R Z5686 u63 63) u103 103) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2159,(R (R Z7571 u24 24) u88 88),Z2159,Z2159⟩,Z2990⟩,⟨⟨Z455,(R Z5016 u100 100),Z455,Z455⟩,⟨Z1407,Z6170,Z1407,Z1407⟩,⟨(R u60 Z2261 60),(R Z7710 u40 40),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3456⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z5224,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1506 29),(R Z6600 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2467,(R Z7809 u40 40),Z2467,Z2467⟩,Z3686⟩,⟨⟨Z931,(R (R Z5417 u63 63) u127 127),Z931,Z931⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z7124 u7 7),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u60 Z2646 60),Z4096⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4667,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1267 29),Z5736,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2182,(R (R Z7643 u24 24) u88 88),Z2182,Z2182⟩,(R u60 Z3056 60)⟩,⟨⟨Z501,(R (R Z5056 u63 63) u127 127),Z501,Z501⟩,⟨(R u60 Z1429 60),Z6408,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2303 45),Z7738,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3528⟩,⟨⟨(R Z719 u80 80),Z5263,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1554 29),Z6654,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),(R Z7842 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3739⟩,⟨⟨Z983,(R (R Z5508 u63 63) u127 127),Z983,Z983⟩,⟨(R u109 Z1906 109),(R Z7167 u7 7),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2747,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4916,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1330,(R (R (R Z5788 u63 63) u100 100) u127 127),Z1330,Z1330⟩,⟨Z2219,(R (R (R Z7659 u24 24) u64 64) u88 88),Z2219,Z2219⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z543,(R (R Z5126 u63 63) u127 127),Z543,Z543⟩,⟨(R Z1464 u124 124),(R (R Z6476 u24 24) u88 88),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2328 109),Z7757,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3574⟩,⟨⟨(R u16 Z781 16),(R (R Z5297 u63 63) u127 127),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z6975 u6 6) u24 24) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2532 49),Z3830⟩,⟨⟨Z1024,(R (R Z5586 u63 63) u127 127),Z1024,Z1024⟩,⟨Z1962,(R (R Z7332 u24 24) u88 88),Z1962,Z1962⟩,(R Z2786 u120 120),Z4231⟩⟩,⟨⟨⟨(R Z297 u72 72),(R Z4962 u120 120),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1360,(R Z5848 u120 120),Z1360,Z1360⟩,⟨Z2243,(R (R Z7676 u24 24) u88 88),Z2243,Z2243⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z564,(R (R Z5177 u63 63) u127 127),Z564,Z564⟩,⟨(R u93 Z1489 93),Z6528,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),Z7784,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3642⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z5368,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1734,(R Z7064 u7 7),Z1734,Z1734⟩,(R u49 Z2590 49),Z3878⟩,⟨⟨Z1091,(R (R Z5637 u63 63) u127 127),Z1091,Z1091⟩,⟨(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),Z7498,(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120)⟩,(R u49 Z2895 49),(R Z4439 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4511 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1119 u6 6) u24 24),(R (R (R Z5649 u63 63) u120 120) u127 127),(R (R Z1119 u6 6) u24 24),(R (R Z1119 u6 6) u24 24)⟩,⟨(R u109 Z2115 109),(R (R Z7505 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4991,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1380,(R (R Z5862 u63 63) u127 127),Z1380,Z1380⟩,⟨(R u60 Z2248 60),(R (R Z7682 u24 24) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3331⟩,⟨⟨(R u4 Z574 4),(R (R Z5192 u63 63) u127 127),(R u4 Z574 4),(R u4 Z574 4)⟩,⟨(R u93 Z1494 93),Z6548,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z7794,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3653⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5390 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1759 u100 100),(R (R (R Z7108 u7 7) u24 24) u88 88),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u113 Z2605 113),Z4055⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4595,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1173 u7 7) u24 24),(R (R (R Z5704 u63 63) u120 120) u127 127),(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨Z2165,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2165,Z2165⟩,(R Z2996 u124 124)⟩,⟨⟨Z483,(R (R Z5028 u63 63) u127 127),Z483,Z483⟩,⟨Z1412,Z6208,Z1412,Z1412⟩,⟨Z2275,Z7720,Z2275,Z2275⟩,Z3470⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5230,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1527 93),(R Z6615 u40 40),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2478,Z7818,Z2478,Z2478⟩,Z3712⟩,⟨⟨Z941,(R (R Z5453 u63 63) u127 127),Z941,Z941⟩,⟨Z1821,(R (R Z7148 u7 7) u40 40),Z1821,Z1821⟩,(R (R Z2678 u100 100) u124 124),(R (R Z4117 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4692 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,(R (R Z7648 u24 24) u88 88),Z2187,Z2187⟩,(R u60 Z3067 60)⟩,⟨⟨Z507,(R Z5069 u120 120),Z507,Z507⟩,⟨Z1442,(R Z6448 u64 64),Z1442,Z1442⟩,⟨(R u45 Z2312 45),(R Z7743 u40 40),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3536⟩,⟨⟨(R Z750 u7 7),Z5279,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u29 Z1567 29),Z6668,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R Z7852 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3761⟩,⟨⟨Z989,(R Z5532 u100 100),Z989,Z989⟩,⟨(R Z1945 u40 40),(R (R Z7235 u24 24) u88 88),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2759,Z4172⟩⟩,⟨⟨⟨Z244,Z4932,Z244,Z244⟩,⟨Z1345,(R (R (R Z5813 u63 63) u120 120) u127 127),Z1345,Z1345⟩,⟨Z2225,(R (R (R Z7664 u24 24) u40 40) u88 88),Z2225,Z2225⟩,(R Z3182 u64 64)⟩,⟨⟨Z548,(R Z5144 u120 120),Z548,Z548⟩,⟨(R u29 Z1473 29),(R (R Z6484 u24 24) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),(R Z7770 u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3594⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R (R Z5309 u63 63) u120 120) u127 127),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6995 u6 6),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2553 113),Z3861⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z5601,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1969,(R (R Z7341 u24 24) u88 88),Z1969,Z1969⟩,Z2803,(R Z4276 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4535,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1139,(R (R Z5662 u63 63) u127 127),Z1139,Z1139⟩,⟨Z2133,(R (R Z7510 u24 24) u88 88),Z2133,Z2133⟩,(R u60 Z2958 60)⟩,⟨⟨Z406,(R Z5002 u100 100),Z406,Z406⟩,⟨Z1384,(R (R Z5906 u24 24) u88 88),Z1384,Z1384⟩,⟨(R u60 Z2252 60),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3339⟩,⟨⟨(R u16 (R u4 Z582 4) 16),(R (R Z5207 u63 63) u127 127),(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨(R u93 Z1498 93),Z6564,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2397 45),(R Z7801 u40 40),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3672⟩,⟨⟨Z894,Z5401,Z894,Z894⟩,⟨Z1763,(R (R (R Z7113 u7 7) u24 24) u88 88),Z1763,Z1763⟩,(R u113 Z2615 113),Z4076⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4608 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1196 u88 88),(R Z5715 u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2172,(R Z7607 u40 40),Z2172,Z2172⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z491,Z5036,Z491,Z491⟩,⟨(R u60 Z1417 60),Z6244,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7730,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3496⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5241,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z6628 u40 40) u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2486 u80 80),Z7828,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3721⟩,⟨⟨Z967,(R (R (R Z5472 u63 63) u100 100) u127 127),Z967,Z967⟩,⟨Z1832,(R Z7153 u7 7),Z1832,Z1832⟩,(R u113 Z2713 113),Z4128⟩⟩,⟨⟨⟨(R u8 (R u4 Z154 4) 8),(R (R Z4707 u63 63) u127 127),(R u8 (R u4 Z154 4) 8),(R u8 (R u4 Z154 4) 8)⟩,⟨Z1315,(R Z5769 u100 100),Z1315,Z1315⟩,⟨Z2198,(R (R (R Z7652 u24 24) u40 40) u88 88),Z2198,Z2198⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z519,Z5089,Z519,Z519⟩,⟨Z1450,(R (R Z6458 u24 24) u88 88),Z1450,Z1450⟩,⟨(R u109 Z2318 109),(R (R Z7747 u40 40) u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3543⟩,⟨⟨(R Z772 u80 80),(R Z5286 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1590 93),Z6704,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2523 49),Z3774⟩,⟨⟨(R u4 Z999 4),(R (R Z5541 u63 63) u127 127),(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R (R Z1950 u6 6) u40 40),(R Z7257 u40 40),(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,Z2778,(R (R Z4188 u63 63) u127 127)⟩⟩,⟨⟨⟨Z290,(R Z4942 u100 100),Z290,Z290⟩,⟨Z1353,(R Z5830 u103 103),Z1353,Z1353⟩,⟨Z2236,(R (R Z7668 u24 24) u88 88),Z2236,Z2236⟩,Z3205⟩,⟨⟨Z556,(R (R (R Z5156 u63 63) u100 100) u127 127),Z556,Z556⟩,⟨(R u29 Z1481 29),(R (R (R Z6489 u24 24) u64 64) u88 88),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2339 45),(R Z7774 u40 40),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3615⟩,⟨⟨(R u16 Z790 16),Z5350,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7014 u6 6) u40 40),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2557 113),Z3866⟩,⟨⟨(R u29 Z1057 29),(R Z5610 u100 100),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1999 u7 7) u40 40),(R Z7371 u40 40),(R (R Z1999 u7 7) u40 40),(R (R Z1999 u7 7) u40 40)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),Z4351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4552 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z5671 u63 63) u100 100) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2156,Z7554,Z2156,Z2156⟩,Z2978⟩,⟨⟨(R u65 Z441 65),(R Z5008 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,(R Z6148 u7 7),Z1395,Z1395⟩,⟨(R u60 Z2256 60),(R Z7705 u40 40),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3359⟩,⟨⟨Z595,Z5217,Z595,Z595⟩,⟨(R u29 Z1503 29),Z6580,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,(R Z7805 u40 40),Z2435,Z2435⟩,Z3679⟩,⟨⟨Z921,(R (R Z5407 u63 63) u127 127),Z921,Z921⟩,⟨Z1788,(R (R (R (R Z7117 u7 7) u24 24) u64 64) u88 88),Z1788,Z1788⟩,Z2628,Z4088⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1200,(R Z5727 u103 103),Z1200,Z1200⟩,⟨Z2178,(R (R Z7637 u24 24) u88 88),Z2178,Z2178⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z498,Z5049,Z498,Z498⟩,⟨(R u60 Z1423 60),Z6272,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2298 45),Z7734,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3505⟩,⟨⟨Z714,Z5253,Z714,Z714⟩,⟨(R u93 Z1535 93),Z6644,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),(R Z7836 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3735⟩,⟨⟨Z972,(R (R Z5498 u63 63) u127 127),Z972,Z972⟩,⟨(R Z1839 u40 40),(R Z7160 u7 7),(R Z1839 u40 40),(R Z1839 u40 40)⟩,Z2731,Z4144⟩⟩,⟨⟨⟨(R u4 Z161 4),(R (R Z4732 u63 63) u127 127),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1327,(R (R Z5779 u100 100) u120 120),Z1327,Z1327⟩,⟨Z2211,(R (R Z7656 u24 24) u88 88),Z2211,Z2211⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z539,(R (R Z5114 u63 63) u127 127),Z539,Z539⟩,⟨Z1460,(R (R Z6468 u24 24) u88 88),Z1460,Z1460⟩,⟨(R u109 Z2323 109),(R Z7753 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3568⟩,⟨⟨(R u16 Z778 16),Z5293,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6916 u6 6) u64 64),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2528 49),Z3827⟩,⟨⟨(R u4 Z1009 4),(R (R Z5576 u63 63) u127 127),(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨Z1956,(R (R Z7271 u40 40) u64 64),Z1956,Z1956⟩,(R Z2783 u120 120),Z4219⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z4951 u63 63) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1357,(R (R Z5842 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2240,(R (R Z7673 u24 24) u88 88),Z2240,Z2240⟩,Z3306⟩,⟨⟨Z561,(R (R (R Z5171 u63 63) u103 103) u127 127),Z561,Z561⟩,⟨(R u93 Z1486 93),Z6508,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),Z7780,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3632⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z5358,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7024 u6 6),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2579 49),Z3875⟩,⟨⟨(R u93 Z1082 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z7381,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z4367 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4586 u63 63) u100 100) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1148,(R (R Z5692 u63 63) u127 127),Z1148,Z1148⟩,⟨Z2160,(R (R Z7572 u24 24) u88 88),Z2160,Z2160⟩,Z2991⟩,⟨⟨Z459,(R (R Z5017 u100 100) u120 120),Z459,Z459⟩,⟨Z1408,Z6172,Z1408,Z1408⟩,⟨(R u60 Z2262 60),Z7712,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3460⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z5226,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u29 Z1507 29),(R Z6608 u40 40),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2469,(R (R Z7811 u40 40) u64 64),Z2469,Z2469⟩,Z3688⟩,⟨⟨Z932,Z5420,Z932,Z932⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z7125 u7 7),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z2647,Z4104⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4668,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),(R (R Z5737 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2183,(R (R (R Z7644 u24 24) u40 40) u88 88),Z2183,Z2183⟩,(R u60 Z3060 60)⟩,⟨⟨Z502,Z5059,Z502,Z502⟩,⟨(R u60 Z1431 60),Z6412,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2304 45),Z7739,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3530⟩,⟨⟨(R Z720 u80 80),(R Z5264 u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),Z6656,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),(R Z7847 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3756⟩,⟨⟨Z984,Z5516,Z984,Z984⟩,⟨(R u109 Z1917 109),(R Z7168 u7 7),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2748,Z4156⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4920 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1333,Z5796,Z1333,Z1333⟩,⟨Z2220,(R (R (R Z7660 u24 24) u40 40) u88 88),Z2220,Z2220⟩,Z3158⟩,⟨⟨Z544,Z5133,Z544,Z544⟩,⟨(R Z1465 u124 124),(R (R Z6477 u24 24) u88 88),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2330 45),(R Z7758 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3575⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z5302 u63 63) u127 127),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R Z1654 u88 88),(R (R (R Z6976 u6 6) u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2549 113),Z3831⟩,⟨⟨Z1030,Z5592,Z1030,Z1030⟩,⟨Z1963,(R (R Z7334 u24 24) u88 88),Z1963,Z1963⟩,Z2787,Z4236⟩⟩,⟨⟨⟨Z298,(R (R Z4965 u63 63) u127 127),Z298,Z298⟩,⟨Z1368,(R (R (R Z5849 u63 63) u120 120) u127 127),Z1368,Z1368⟩,⟨Z2244,(R (R (R Z7677 u24 24) u64 64) u88 88),Z2244,Z2244⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z565,(R (R Z5182 u63 63) u127 127),Z565,Z565⟩,⟨(R u93 Z1490 93),(R Z6532 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),Z7785,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3644⟩,⟨⟨(R u16 Z800 16),(R (R Z5372 u63 63) u127 127),(R u16 Z800 16),(R u16 Z800 16)⟩,⟨Z1735,(R Z7097 u7 7),Z1735,Z1735⟩,(R u49 Z2591 49),Z3879⟩,⟨⟨Z1095,(R Z5639 u120 120),Z1095,Z1095⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R Z7501 u24 24) u88 88),(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,(R u113 Z2921 113),Z4444⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4512 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1121 u6 6) u24 24),(R (R Z5652 u63 63) u127 127),(R (R Z1121 u6 6) u24 24),(R (R Z1121 u6 6) u24 24)⟩,⟨(R u109 Z2116 109),(R (R Z7506 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4994 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1381,(R (R (R Z5865 u63 63) u120 120) u127 127),Z1381,Z1381⟩,⟨Z2249,(R (R Z7683 u24 24) u88 88),Z2249,Z2249⟩,Z3333⟩,⟨⟨(R u16 (R u4 Z576 4) 16),Z5197,(R u16 (R u4 Z576 4) 16),(R u16 (R u4 Z576 4) 16)⟩,⟨(R u93 Z1495 93),Z6550,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2384 45),(R Z7796 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3654⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5395 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1760 u100 100),(R (R (R (R Z7110 u7 7) u24 24) u40 40) u88 88),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u113 Z2612 113),Z4056⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4596,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1186,(R (R Z5707 u63 63) u127 127),Z1186,Z1186⟩,⟨Z2166,Z7582,Z2166,Z2166⟩,(R Z2998 u124 124)⟩,⟨⟨Z486,(R Z5030 u103 103),Z486,Z486⟩,⟨Z1413,Z6212,Z1413,Z1413⟩,⟨Z2281,Z7721,Z2281,Z2281⟩,Z3488⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5234 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),(R Z6620 u40 40),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2483 u80 80),Z7820,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3716⟩,⟨⟨Z959,(R Z5454 u100 100),Z959,Z959⟩,⟨(R u4 Z1822 4),(R (R Z7149 u7 7) u40 40),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4703,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1304,(R (R Z5752 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2188,(R (R Z7649 u24 24) u88 88),Z2188,Z2188⟩,(R u60 Z3068 60)⟩,⟨⟨Z509,(R (R Z5072 u63 63) u127 127),Z509,Z509⟩,⟨Z1444,(R (R Z6452 u24 24) u88 88),Z1444,Z1444⟩,⟨(R u109 Z2313 109),(R Z7744 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3538⟩,⟨⟨Z767,Z5280,Z767,Z767⟩,⟨(R u93 Z1580 93),(R Z6672 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2516 113),Z3762⟩,⟨⟨(R u4 Z992 4),Z5535,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R (R Z1946 u6 6) u40 40),(R Z7240 u40 40),(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,Z2768,Z4183⟩⟩,⟨⟨⟨Z281,(R (R Z4936 u63 63) u127 127),Z281,Z281⟩,⟨Z1347,(R (R Z5816 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2230,(R (R (R Z7665 u24 24) u40 40) u88 88),Z2230,Z2230⟩,Z3183⟩,⟨⟨Z550,(R (R Z5147 u63 63) u127 127),Z550,Z550⟩,⟨(R u29 Z1474 29),(R (R Z6485 u24 24) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),(R Z7771 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3595⟩,⟨⟨(R u16 Z787 16),(R (R Z5312 u63 63) u127 127),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7000 u6 6) u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2554 113),Z3862⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z5603,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1971,Z7346,Z1971,Z1971⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z4310 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4536,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,(R Z5667 u100 100),Z1140,Z1140⟩,⟨Z2136,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2136,Z2136⟩,(R u60 Z2959 60)⟩,⟨⟨(R u1 Z408 1),Z5003,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1388,(R (R (R Z6054 u6 6) u24 24) u88 88),Z1388,Z1388⟩,⟨Z2253,(R (R (R Z7687 u24 24) u64 64) u88 88),Z2253,Z2253⟩,Z3341⟩,⟨⟨(R u16 (R u4 Z583 4) 16),Z5208,(R u16 (R u4 Z583 4) 16),(R u16 (R u4 Z583 4) 16)⟩,⟨(R u93 Z1499 93),(R Z6566 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),(R (R Z7802 u40 40) u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3674⟩,⟨⟨Z906,(R (R Z5402 u63 63) u127 127),Z906,Z906⟩,⟨Z1765,(R (R (R Z7114 u7 7) u24 24) u88 88),Z1765,Z1765⟩,(R u113 Z2616 113),Z4080⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4615,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5716 u63 63) u100 100) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2175,Z7620,Z2175,Z2175⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z492,Z5037,Z492,Z492⟩,⟨Z1419,(R (R Z6245 u24 24) u88 88),Z1419,Z1419⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z7731 u64 64),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3498⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5242,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),Z6632,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2487 u80 80),Z7830,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3722⟩,⟨⟨Z969,(R (R Z5480 u63 63) u127 127),Z969,Z969⟩,⟨(R u4 Z1833 4),(R Z7154 u7 7),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u113 Z2719 113),Z4132⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),(R (R Z4708 u63 63) u127 127),(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨Z1317,(R Z5772 u100 100),Z1317,Z1317⟩,⟨Z2199,(R (R Z7653 u24 24) u88 88),Z2199,Z2199⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z522,(R (R Z5101 u63 63) u127 127),Z522,Z522⟩,⟨Z1451,(R (R Z6460 u24 24) u88 88),Z1451,Z1451⟩,⟨(R u109 Z2319 109),Z7748,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3563⟩,⟨⟨(R Z773 u80 80),(R Z5290 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1591 93),(R Z6708 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2524 49),Z3817⟩,⟨⟨(R u4 Z1003 4),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1951,(R Z7266 u40 40),Z1951,Z1951⟩,Z2780,Z4195⟩⟩,⟨⟨⟨Z291,Z4945,Z291,Z291⟩,⟨Z1354,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1354,Z1354⟩,⟨Z2237,(R (R Z7669 u24 24) u88 88),Z2237,Z2237⟩,Z3207⟩,⟨⟨Z557,Z5160,Z557,Z557⟩,⟨(R u29 Z1483 29),(R (R (R Z6491 u24 24) u64 64) u88 88),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2356 109),(R (R Z7775 u40 40) u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3617⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z5351 u63 63) u127 127),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7017 u6 6),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2558 113),Z3868⟩,⟨⟨(R u93 Z1070 93),(R (R Z5613 u100 100) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2000 u7 7) u40 40),(R Z7372 u40 40),(R (R Z2000 u7 7) u40 40),(R (R Z2000 u7 7) u40 40)⟩,(R (R Z2839 u103 103) u127 127),Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4555 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1145 u88 88),Z5675,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2157,(R Z7556 u64 64),Z2157,Z2157⟩,Z2979⟩,⟨⟨(R u65 Z446 65),Z5010,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,(R Z6150 u7 7),Z1396,Z1396⟩,⟨(R u60 Z2258 60),(R Z7706 u40 40),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3417⟩,⟨⟨Z601,(R Z5218 u120 120),Z601,Z601⟩,⟨(R u29 Z1504 29),Z6582,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7806 u40 40),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3680⟩,⟨⟨Z923,(R Z5408 u120 120),Z923,Z923⟩,⟨Z1789,(R Z7121 u7 7),Z1789,Z1789⟩,(R u60 Z2633 60),(R Z4091 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4655,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1254,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1254,Z1254⟩,⟨Z2179,(R (R Z7639 u24 24) u88 88),Z2179,Z2179⟩,(R u60 Z3054 60)⟩,⟨⟨Z499,(R (R Z5050 u63 63) u127 127),Z499,Z499⟩,⟨(R u60 Z1426 60),(R (R Z6356 u24 24) u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2299 45),Z7735,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3506⟩,⟨⟨Z715,(R (R Z5257 u63 63) u127 127),Z715,Z715⟩,⟨(R u93 Z1536 93),Z6648,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2508 113),Z7838,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3737⟩,⟨⟨Z979,(R (R Z5502 u63 63) u127 127),Z979,Z979⟩,⟨(R u45 Z1873 45),(R Z7161 u7 7),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2734,Z4148⟩⟩,⟨⟨⟨(R u4 Z165 4),Z4904,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1328,(R (R (R Z5782 u63 63) u100 100) u127 127),Z1328,Z1328⟩,⟨Z2212,(R (R Z7657 u24 24) u88 88),Z2212,Z2212⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z541,(R Z5123 u120 120),Z541,Z541⟩,⟨(R Z1461 u124 124),(R (R Z6470 u24 24) u88 88),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2324 109),Z7754,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3570⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z5294 u120 120),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1639,(R (R (R Z6973 u6 6) u24 24) u88 88),Z1639,Z1639⟩,(R u49 Z2530 49),Z3828⟩,⟨⟨Z1017,Z5579,Z1017,Z1017⟩,⟨Z1957,Z7275,Z1957,Z1957⟩,(R Z2784 u120 120),Z4227⟩⟩,⟨⟨⟨(R Z295 u72 72),Z4955,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1358,Z5845,Z1358,Z1358⟩,⟨Z2241,(R (R Z7674 u24 24) u88 88),Z2241,Z2241⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z562,Z5172,Z562,Z562⟩,⟨(R u93 Z1487 93),Z6512,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),(R Z7781 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3633⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z5362 u63 63) u127 127),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1712,(R (R Z7030 u6 6) u64 64),Z1712,Z1712⟩,(R u49 Z2587 49),Z3876⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120),Z7393,(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120)⟩,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z4419 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R Z4587 u63 63) u100 100) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1169 u7 7) u24 24),(R (R Z5697 u63 63) u127 127),(R (R Z1169 u7 7) u24 24),(R (R Z1169 u7 7) u24 24)⟩,⟨Z2161,(R (R Z7574 u24 24) u88 88),Z2161,Z2161⟩,(R Z2993 u124 124)⟩,⟨⟨Z472,(R Z5019 u100 100),Z472,Z472⟩,⟨Z1409,Z6184,Z1409,Z1409⟩,⟨Z2264,Z7714,Z2264,Z2264⟩,Z3463⟩,⟨⟨(R Z614 u80 80),(R Z5227 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1508 29),(R Z6610 u40 40),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2472,(R Z7812 u40 40),Z2472,Z2472⟩,Z3707⟩,⟨⟨Z933,(R Z5433 u100 100),Z933,Z933⟩,⟨(R Z1815 u100 100),(R Z7126 u7 7),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u60 Z2648 60),(R Z4107 u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4671 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),(R (R Z5742 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2184,(R (R Z7645 u24 24) u88 88),Z2184,Z2184⟩,(R u60 Z3061 60)⟩,⟨⟨Z503,Z5062,Z503,Z503⟩,⟨(R u60 Z1432 60),Z6424,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2305 45),(R Z7740 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3531⟩,⟨⟨(R Z721 u80 80),Z5266,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),Z6660,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),Z7849,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3758⟩,⟨⟨Z985,(R (R Z5520 u63 63) u127 127),Z985,Z985⟩,⟨(R Z1920 u103 103),(R Z7170 u7 7),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2749,(R Z4160 u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4923,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1335,(R (R Z5801 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2222,(R (R (R Z7661 u24 24) u40 40) u88 88),Z2222,Z2222⟩,(R Z3179 u64 64)⟩,⟨⟨Z545,(R (R Z5137 u63 63) u127 127),Z545,Z545⟩,⟨(R u29 Z1468 29),(R (R Z6478 u24 24) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),(R Z7762 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3579⟩,⟨⟨(R u16 Z783 16),Z5305,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1655 u80 80),(R (R (R Z6978 u6 6) u24 24) u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2550 113),Z3858⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z5593,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1966,(R (R (R Z7335 u24 24) u40 40) u88 88),Z1966,Z1966⟩,Z2791,Z4247⟩⟩,⟨⟨⟨(R Z299 u72 72),(R (R Z4978 u63 63) u127 127),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1369,(R (R Z5852 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u60 Z2245 60),(R (R Z7679 u24 24) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R u4 Z567 4),Z5185,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u93 Z1491 93),Z6536,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),(R Z7786 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5375 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,(R Z7100 u7 7),Z1736,Z1736⟩,(R u113 Z2602 113),Z3881⟩,⟨⟨(R (R Z1116 u6 6) u24 24),(R (R Z5642 u63 63) u127 127),(R (R Z1116 u6 6) u24 24),(R (R Z1116 u6 6) u24 24)⟩,⟨Z2083,(R (R Z7502 u24 24) u88 88),Z2083,Z2083⟩,(R u113 Z2927 113),Z4463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4519,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1128,Z5658,Z1128,Z1128⟩,⟨(R u109 Z2121 109),(R (R Z7508 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2946⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4997,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1382,(R (R Z5868 u63 63) u127 127),Z1382,Z1382⟩,⟨(R u60 Z2250 60),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3335⟩,⟨⟨(R u16 Z577 16),Z5203,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1496 93),Z6552,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2393 45),(R Z7797 u40 40),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3656⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5397,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1761 u100 100),(R (R (R Z7111 u7 7) u24 24) u88 88),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u113 Z2613 113),Z4064⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4603,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1190,(R Z5710 u100 100),Z1190,Z1190⟩,⟨Z2170,Z7586,Z2170,Z2170⟩,Z2999⟩,⟨⟨Z488,(R (R Z5032 u103 103) u120 120),Z488,Z488⟩,⟨Z1414,Z6228,Z1414,Z1414⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z7722 u64 64),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3489⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5239 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),(R Z6624 u40 40),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2484 u80 80),Z7821,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3718⟩,⟨⟨Z960,Z5459,Z960,Z960⟩,⟨(R u4 Z1827 4),(R (R Z7150 u7 7) u40 40),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4704,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,(R (R (R Z5760 u63 63) u100 100) u127 127),Z1307,Z1307⟩,⟨Z2189,(R (R Z7650 u24 24) u88 88),Z2189,Z2189⟩,(R u60 Z3072 60)⟩,⟨⟨Z510,(R Z5084 u120 120),Z510,Z510⟩,⟨Z1445,(R (R Z6454 u24 24) u88 88),Z1445,Z1445⟩,⟨(R u109 Z2314 109),(R Z7745 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3540⟩,⟨⟨Z768,Z5283,Z768,Z768⟩,⟨(R u93 Z1581 93),Z6695,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2518 113),Z3763⟩,⟨⟨Z993,Z5537,Z993,Z993⟩,⟨(R (R Z1947 u6 6) u40 40),Z7241,(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,Z2769,Z4184⟩⟩,⟨⟨⟨Z282,Z4940,Z282,Z282⟩,⟨Z1348,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1348,Z1348⟩,⟨Z2231,(R (R (R (R Z7666 u24 24) u40 40) u64 64) u88 88),Z2231,Z2231⟩,Z3195⟩,⟨⟨Z551,(R (R Z5153 u100 100) u120 120),Z551,Z551⟩,⟨(R u29 Z1477 29),(R (R Z6487 u24 24) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2336 45),(R Z7772 u40 40),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3613⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z5317 u100 100),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7004 u6 6),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2555 113),Z3863⟩,⟨⟨Z1042,Z5606,Z1042,Z1042⟩,⟨Z1972,Z7349,Z1972,Z1972⟩,(R (R Z2835 u120 120) u127 127),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4547,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1142 u88 88),(R (R Z5668 u100 100) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2150,Z7519,Z2150,Z2150⟩,(R u60 Z2962 60)⟩,⟨⟨(R u65 Z434 65),(R Z5004 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,(R Z6080 u6 6),Z1389,Z1389⟩,⟨(R u60 Z2254 60),(R Z7689 u40 40),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3351⟩,⟨⟨(R u4 Z585 4),Z5215,(R u4 Z585 4),(R u4 Z585 4)⟩,⟨(R u29 Z1501 29),(R Z6568 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),(R Z7803 u40 40),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3675⟩,⟨⟨Z907,Z5403,Z907,Z907⟩,⟨Z1770,(R (R (R Z7115 u7 7) u24 24) u88 88),Z1770,Z1770⟩,(R u113 Z2617 113),(R Z4083 u100 100)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4619 u63 63) u127 127),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1198 u88 88),Z5720,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2176,(R (R (R Z7635 u24 24) u40 40) u88 88),Z2176,Z2176⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z496,(R (R Z5041 u63 63) u127 127),Z496,Z496⟩,⟨(R u60 Z1420 60),(R (R Z6247 u24 24) u88 88),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z7732 u64 64),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3500⟩,⟨⟨Z671,Z5245,Z671,Z671⟩,⟨(R u93 Z1533 93),Z6636,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),(R Z7832 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3726⟩,⟨⟨Z970,(R (R Z5493 u63 63) u127 127),Z970,Z970⟩,⟨(R u4 Z1834 4),(R Z7155 u7 7),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u113 Z2720 113),Z4136⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),(R (R (R Z4719 u63 63) u120 120) u127 127),(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1322,(R (R (R Z5773 u63 63) u100 100) u127 127),Z1322,Z1322⟩,⟨Z2209,(R (R Z7654 u24 24) u88 88),Z2209,Z2209⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z531,Z5104,Z531,Z531⟩,⟨Z1453,(R (R (R Z6462 u24 24) u40 40) u88 88),Z1453,Z1453⟩,⟨(R u109 Z2320 109),Z7749,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3564⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5291 u63 63) u103 103) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1593 93),(R Z6712 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2525 49),Z3823⟩,⟨⟨Z1004,Z5567,Z1004,Z1004⟩,⟨Z1953,(R Z7267 u40 40),Z1953,Z1953⟩,(R Z2781 u120 120),Z4211⟩⟩,⟨⟨⟨Z292,Z4946,Z292,Z292⟩,⟨Z1355,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1355,Z1355⟩,⟨Z2238,(R (R Z7670 u24 24) u88 88),Z2238,Z2238⟩,Z3208⟩,⟨⟨Z559,(R (R Z5164 u63 63) u127 127),Z559,Z559⟩,⟨(R u93 Z1484 93),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z7776,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3619⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z5352,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7019 u6 6),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2575,Z3873⟩,⟨⟨(R u93 Z1076 93),(R Z5615 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z2001 u7 7) u40 40),(R Z7373 u40 40),(R (R Z2001 u7 7) u40 40),(R (R Z2001 u7 7) u40 40)⟩,Z2841,(R Z4356 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4563 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,(R (R Z5679 u63 63) u127 127),Z1146,Z1146⟩,⟨Z2158,(R (R Z7567 u24 24) u88 88),Z2158,Z2158⟩,Z2989⟩,⟨⟨(R u65 Z447 65),(R (R Z5011 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,(R Z6155 u7 7),Z1406,Z1406⟩,⟨(R u60 Z2259 60),(R Z7708 u40 40),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3427⟩,⟨⟨Z607,(R (R Z5221 u63 63) u127 127),Z607,Z607⟩,⟨(R u29 Z1505 29),(R Z6598 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2466,(R (R Z7807 u40 40) u64 64),Z2466,Z2466⟩,Z3684⟩,⟨⟨Z930,(R (R Z5411 u63 63) u127 127),Z930,Z930⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z7122 u7 7),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u60 Z2645 60),Z4095⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4656,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),Z5733,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2180,(R (R Z7641 u24 24) u88 88),Z2180,Z2180⟩,(R u60 Z3055 60)⟩,⟨⟨Z500,(R (R (R Z5053 u63 63) u120 120) u127 127),Z500,Z500⟩,⟨(R u60 Z1428 60),(R (R Z6404 u24 24) u88 88),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2302 45),Z7736,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3527⟩,⟨⟨(R Z718 u80 80),(R Z5260 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1553,(R Z6652 u64 64),Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z7840,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3738⟩,⟨⟨Z980,(R (R (R Z5505 u63 63) u120 120) u127 127),Z980,Z980⟩,⟨(R u109 Z1905 109),(R Z7163 u7 7),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2738,(R Z4151 u100 100)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4910,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1329,(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),Z1329,Z1329⟩,⟨Z2217,(R (R Z7658 u24 24) u88 88),Z2217,Z2217⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z542,Z5125,Z542,Z542⟩,⟨(R Z1463 u124 124),(R (R Z6472 u24 24) u88 88),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2325 109),Z7756,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3572⟩,⟨⟨(R u16 Z780 16),Z5296,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1645,(R (R (R (R Z6974 u6 6) u24 24) u40 40) u88 88),Z1645,Z1645⟩,(R u49 Z2531 49),Z3829⟩,⟨⟨Z1019,(R (R Z5580 u63 63) u127 127),Z1019,Z1019⟩,⟨Z1960,(R (R Z7320 u24 24) u88 88),Z1960,Z1960⟩,Z2785,Z4228⟩⟩,⟨⟨⟨(R Z296 u72 72),(R Z4956 u100 100),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1359,(R (R Z5846 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2242,(R (R Z7675 u24 24) u88 88),Z2242,Z2242⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z563,Z5176,Z563,Z563⟩,⟨(R u93 Z1488 93),Z6524,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2361 109),Z7782,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3641⟩,⟨⟨(R u16 Z796 16),(R Z5365 u103 103),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1723,(R (R Z7060 u7 7) u40 40),Z1723,Z1723⟩,(R u49 Z2589 49),Z3877⟩,⟨⟨(R u93 Z1088 93),Z5633,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z7489 u24 24) u88 88),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R (R (R Z2866 u24 24) u40 40) u64 64),Z4427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R Z4588 u63 63) u100 100) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1171 u7 7) u24 24),Z5700,(R (R Z1171 u7 7) u24 24),(R (R Z1171 u7 7) u24 24)⟩,⟨Z2162,(R (R Z7575 u24 24) u88 88),Z2162,Z2162⟩,(R Z2994 u124 124)⟩,⟨⟨Z475,(R (R (R Z5020 u63 63) u100 100) u127 127),Z475,Z475⟩,⟨Z1410,(R (R Z6188 u24 24) u88 88),Z1410,Z1410⟩,⟨Z2269,Z7715,Z2269,Z2269⟩,Z3464⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z5228,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u29 Z1509 29),(R Z6612 u40 40),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2473,(R Z7813 u40 40),Z2473,Z2473⟩,Z3708⟩,⟨⟨Z934,(R (R Z5442 u63 63) u127 127),Z934,Z934⟩,⟨(R Z1817 u103 103),(R (R Z7137 u7 7) u40 40),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R (R Z2675 u100 100) u120 120) u124 124),Z4115⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4672 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1287 93),Z5745,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2185,(R (R Z7646 u24 24) u88 88),Z2185,Z2185⟩,(R u60 Z3062 60)⟩,⟨⟨Z504,(R Z5063 u100 100),Z504,Z504⟩,⟨(R u60 Z1433 60),Z6428,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2306 45),(R Z7741 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3533⟩,⟨⟨Z722,(R (R Z5267 u63 63) u127 127),Z722,Z722⟩,⟨(R u29 Z1564 29),Z6662,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R Z7850 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3759⟩,⟨⟨Z986,Z5527,Z986,Z986⟩,⟨Z1924,(R (R Z7227 u24 24) u88 88),Z1924,Z1924⟩,Z2750,Z4163⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4924,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1336,(R (R Z5806 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2223,(R (R (R Z7662 u24 24) u40 40) u88 88),Z2223,Z2223⟩,(R Z3180 u64 64)⟩,⟨⟨Z546,(R Z5140 u103 103),Z546,Z546⟩,⟨(R u29 Z1470 29),(R (R Z6479 u24 24) u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),(R Z7768 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3589⟩,⟨⟨(R u16 Z784 16),(R (R Z5306 u63 63) u127 127),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z6979 u6 6) u24 24) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2551 113),Z3859⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (R Z5597 u63 63) u127 127),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1967,(R (R Z7336 u24 24) u88 88),Z1967,Z1967⟩,Z2794,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨Z340,Z4986,Z340,Z340⟩,⟨Z1370,(R (R Z5856 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2246,(R (R Z7680 u24 24) u88 88),Z2246,Z2246⟩,Z3318⟩,⟨⟨(R u16 (R u4 Z570 4) 16),(R (R Z5186 u63 63) u127 127),(R u16 (R u4 Z570 4) 16),(R u16 (R u4 Z570 4) 16)⟩,⟨(R u93 Z1492 93),(R Z6540 u40 40),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2365 109),(R Z7790 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5377 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,(R (R Z7106 u7 7) u64 64),Z1755,Z1755⟩,(R u113 Z2603 113),Z4051⟩,⟨⟨(R Z1117 u24 24),Z5645,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u45 Z2084 45),(R (R Z7503 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2928 113),Z4464⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21073 ok21073)
