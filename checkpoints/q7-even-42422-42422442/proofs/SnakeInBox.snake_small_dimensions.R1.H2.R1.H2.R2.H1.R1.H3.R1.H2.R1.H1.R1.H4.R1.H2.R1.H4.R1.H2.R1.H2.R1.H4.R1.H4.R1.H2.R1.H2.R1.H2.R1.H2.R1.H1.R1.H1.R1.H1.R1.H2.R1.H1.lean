import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s39982 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 57349) (lf 57349)) (node (lf 972878684850651272) (lf 6420241635954756255760) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 833265998702641304) (lf 7527136367765052981292) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1810643) (lf 7969822184643240591382) (lf 1810643) (lf 1810643))) (node (node (lf 79791760605869320014209028) (lf 3490139) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 127004935774343) (lf 94568200896536) (lf 127004935774343) (lf 127004935774343)) (node (lf 1728707) (lf 7379562420672666271798) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 7969822192339821985828) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750407) (lf 89620667334684) (lf 25840603750407) (lf 25840603750407)) (node (lf 1062952877763625100) (lf 810733700471226396) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663051) (lf 76974940848136) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 8781695121958818873412) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 810733705035423890) (lf 13087801408) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 65424767508519) (lf 105563719991326) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974708232082422267924) (lf 118756651761676) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7986913369))) (node (node (node (lf 1597587) (lf 3391789) (lf 1597587) (lf 1597587)) (node (lf 1288081172555022350) (lf 7084369458605781860368) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 104466222563498) (lf 117659287601196) (lf 104466222563498) (lf 104466222563498)) (node (lf 1810637) (lf 118758396592166) (lf 1810637) (lf 1810637))) (node (node (lf 110512261243017) (lf 3244397) (lf 110512261243017) (lf 110512261243017)) (node (lf 31338833158153) (lf 8265006119719660945432) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 123157516910646) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 9076689888258703278118) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911367) (lf 10940039198) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071952929991475342) (lf 109961632350236) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629957) (lf 118756383326216) (lf 130306960629957) (lf 130306960629957)) (lf 62129856929839)) (node (node (lf 100615985504407) (lf 117660831105108) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 131951999451166) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 118756785979406) (lf 135804250415303) (lf 135804250415303)) (lf 2007229))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 8265060158517142978576) (lf 1466531) (lf 1466531)) (node (lf 1548461) (lf 109962840309806) (lf 1548461) (lf 1548461)) (node (lf 15101321433) (lf 127555697705016) (lf 15101321433) (lf 15101321433))) (node (node (lf 42333143932939) (lf 734170311808974864) (lf 42333143932939) (lf 42333143932939)) (node (lf 1044928033423917192) (lf 117657945423896) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259987013) (lf 8265105220901695832128) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 130855037943876) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9731948680) (lf 810743601377476654) (lf 9731948680) (lf 9731948680)) (node (lf 29140480991253) (lf 7084306415907579953182) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040845455) (lf 118756383326216) (lf 16040845455) (lf 16040845455)) (lf 16175194349)) (node (node (lf 7896026205551489900678) (lf 5756068777307456864272) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1515577) (lf 7527136365566029725736) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 101165002326036) (lf 53332287348821) (lf 53332287348821)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3342663) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113757855906) (lf 8855139800492854706200) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 105565196386356) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 129756868477016) (lf 1990891) (lf 1990891))) (node (node (lf 95118293082253) (lf 819744752580083736) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068316684945203691532) (lf 8264898035527627112476) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119310502125765) (lf 131954818023496) (lf 119310502125765) (lf 119310502125765)) (node (lf 13355938164705535279146) (lf 8560262128882793775160) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 46731190542357) (lf 963870386754863158) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447589) (lf 8855220868584682405918) (lf 103916265447589) (lf 103916265447589)) (node (lf 7584096273) (lf 9076689871766028861448) (lf 7584096273) (lf 7584096273)) (lf 16443662517)) (node (node (lf 10330573028832560971784) (lf 7526974222785304559632) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953443865) (lf 8855401018067335692328) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288921) (lf 9076689878363098628116) (lf 6510288921) (lf 6510288921)) (lf 3178773)))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 1138821) (lf 1138821)) (node (lf 1279072875734867988) (lf 7527046280379342618640) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 499763) (lf 900814489111822380) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 8707908120375079010326) (lf 1728715) (lf 1728715))) (node (node (lf 92919001325703) (lf 3440993) (lf 92919001325703) (lf 92919001325703)) (node (lf 6715398561535624495238) (lf 8264925054926368129048) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734412128261) (lf 105565330604086) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547845) (lf 8560172045895129923620) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365067) (lf 10940022812) (lf 87420906365067) (lf 87420906365067)) (node (lf 11142112669538808283150) (lf 98966515908636) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13758980235) (lf 81372987424776) (lf 13758980235) (lf 13758980235)) (node (lf 16175177957) (lf 8707908146763358076998) (lf 16175177957) (lf 16175177957))) (node (node (lf 1237015) (lf 13423108168) (lf 1237015) (lf 1237015)) (node (lf 65424633258007) (lf 918821191039942686) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426915254343) (lf 135249326424076) (lf 65426915254343) (lf 65426915254343)) (lf 7986683961))) (node (node (node (lf 1409359877) (lf 3375413) (lf 1409359877) (lf 1409359877)) (node (lf 105014031999119) (lf 100065222246416) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575901) (lf 98967723868206) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 1507384) (lf 6510338135) (lf 6510338135))) (node (node (lf 7379454317793297612932) (lf 3482023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10920940896786378440712) (lf 8265042148516679974936) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14430052551) (lf 7896107289032050409536) (lf 14430052551) (lf 14430052551)) (node (lf 15638257863) (lf 107764488110136) (lf 15638257863) (lf 15638257863))) (node (node (lf 6420178585566483398790) (lf 864783498371137576) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466419) (lf 8855355975473992138780) (lf 1466419) (lf 1466419)) (node (lf 1062970472097464516) (lf 6125057697579801018376) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16175194343)) (node (node (lf 118209782161559) (lf 688195) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968418983) (lf 94569274638376) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 91268994875406) (lf 118211661586583) (lf 118211661586583)) (lf 1974497))) (node (node (node (lf 11074183301) (lf 3506497) (lf 11074183301) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 1008885487811330064) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 11677630510) (lf 4362592303) (lf 4362592303)) (node (lf 876645) (lf 108864805060676) (lf 876645) (lf 876645))) (node (node (lf 24740957888517) (lf 819744752043212816) (lf 24740957888517) (lf 24740957888517)) (node (lf 1400875) (lf 6198817663272125448220) (lf 1400875) (lf 1400875)) (node (lf 4899528713) (lf 123158187999296) (lf 4899528713) (lf 4899528713)) (node (lf 132506789404841) (lf 127557845188696) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10109185075051545919507) (lf 95668451049518) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 64325255864341) (lf 8264898036627138740254) (lf 64325255864341) (lf 64325255864341)) (node (lf 130856783528078) (lf 7305739390291907379208) (lf 130856783528078) (lf 130856783528078)) (lf 16577896691)) (node (node (lf 31337759301653) (lf 7526956208386795044880) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655861) (lf 105564391079976) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348809) (lf 127553281785876) (lf 53332287348809) (lf 53332287348809)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3244369) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 711652309645639704) (lf 1368103) (lf 1368103)) (node (lf 175926223028284) (lf 8855337974269622157364) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990819) (lf 134155988795496) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093893) (lf 10200834072) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238057828838834188) (lf 7527046286976412385308) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119310502125705) (lf 13690896460) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943819) (lf 8707908139066776682552) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801187861) (lf 13087719478) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 98966650126366) (lf 134702591025301) (lf 134702591025301)) (node (lf 1513271053890682896) (lf 9076842994153359736840) (lf 1513271053890682896) (lf 1513271053890682896)) (lf 7986896951)) (node (node (lf 101715094462601) (lf 85771570872336) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 131952670539816) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441666201) (lf 1228822) (lf 119311441666201) (lf 119311441666201)) (lf 3277079)))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 1138823) (lf 1138823)) (node (lf 121506572181645) (lf 783705505637187600) (lf 121506572181645) (lf 121506572181645)) (node (lf 417835) (lf 8265060173910305767468) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 107763145932836) (lf 6510321741) (lf 6510321741))) (node (node (lf 92918464454789) (lf 3162467) (lf 92918464454789) (lf 92918464454789)) (node (lf 8486322024707295297670) (lf 7379508360984463310872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840344261) (lf 8855337975369133785142) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 107763280150566) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387271) (lf 783715955963707422) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384971431) (lf 7527136358968959959068) (lf 131403384971431) (lf 131403384971431)) (node (lf 42336231399437) (lf 82472499068936) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177901) (lf 9076843038133824847960) (lf 16175177901) (lf 16175177901))) (node (node (lf 47830836371475) (lf 1008918477656555596) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104730989123407855638) (lf 963857187447930910) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 7231952416195958210572) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7047159865))) (node (node (node (lf 2483134469) (lf 3359031) (lf 2483134469) (lf 2483134469)) (node (lf 122058542669966) (lf 8265006115321614434320) (lf 122058542669966) (lf 122058542669966)) (node (lf 12953559221) (lf 8264961095818015064110) (lf 12953559221) (lf 12953559221)) (node (lf 1843423) (lf 1900648) (lf 1843423) (lf 1843423))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 101716168335497) (lf 7896125281440327368728) (lf 101716168335497) (lf 101716168335497)) (node (lf 127007083520135) (lf 918839882737614912) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040911015) (lf 129754720993336) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140973577) (lf 810742501865848876) (lf 1140973577) (lf 1140973577)) (node (lf 12282405043) (lf 1080949679992766492) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 7969732104954111623176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040911023)) (node (node (lf 100615985488007) (lf 14362894422) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505322647) (lf 7084360464600666636328) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 127552879132686) (lf 135804116066455) (lf 135804116066455)) (lf 16107962560))) (node (node (node (lf 2617319431) (lf 3195205) (lf 2617319431) (lf 2617319431)) (node (lf 95119098552453) (lf 123154966773776) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 131953073193006) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 130855037943876) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 1080971122617221136) (lf 95117487743115) (lf 95117487743115)) (node (lf 11611234443) (lf 7526983236581629083676) (lf 11611234443) (lf 11611234443)) (node (lf 5973286981) (lf 112163608428616) (lf 5973286981) (lf 5973286981)) (node (lf 128108474212521) (lf 130857453863016) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12013723795) (lf 11677491246) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 8264916051025648255006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583932489) (lf 8560172030501967134728) (lf 7583932489) (lf 7583932489)) (lf 16577880243)) (node (node (lf 31337759285257) (lf 83572547584016) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655849) (lf 109962437656616) (lf 3825655849) (lf 3825655849)) (node (lf 5973401625) (lf 107762072190996) (lf 5973401625) (lf 5973401625)) (lf 3293449))) (node (node (node (lf 13356032135) (lf 3490133) (lf 13356032135) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 6715371531134182948888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115624304824) (lf 8265060178308352278580) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258149) (lf 7969741127546529169444) (lf 7047258149) (lf 7047258149))) (node (node (lf 7526974222789667537028) (lf 734173611149213724) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739125901) (lf 94568469331996) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595131529) (lf 1080981565829988436) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 8781713129760258621496) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190675) (lf 963875879145439267) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 8264961087021922041886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 7231790286609372577804) (lf 14430134419) (lf 14430134419)) (lf 135805995245751)) (node (node (lf 119307280490633) (lf 711647911599128592) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719513) (lf 95669054717996) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311374549144) (lf 118757322850326) (lf 119311374549144) (lf 119311374549144)) (lf 3490073)))) (node (node (node (node (lf 1204363) (lf 3309863) (lf 1204363) (lf 1204363)) (node (lf 120958896808076) (lf 7379508356586416799760) (lf 120958896808076) (lf 120958896808076)) (node (lf 1548459) (lf 1008900880974118956) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 129753378816036) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261111941) (lf 3211625) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727112241189) (lf 7084369463003828371480) (lf 57727112241189) (lf 57727112241189)) (node (lf 918844288368394372) (lf 1080963973643927606) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274535) (lf 7305739406784581795878) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745239183) (lf 900809546275553310) (lf 11745239183) (lf 11745239183)) (node (lf 131403384938639) (lf 105563585773596) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 1114120) (lf 59928551661581) (lf 59928551661581)) (lf 130307497500845)) (node (node (lf 87421443301523) (lf 13690830915) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669491) (lf 8265105202209998159902) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748119) (lf 90169483231246) (lf 119311441748119) (lf 119311441748119)) (lf 1693418338057388088))) (node (node (node (lf 4630814725) (lf 3359035) (lf 4630814725) (lf 4630814725)) (node (lf 319523) (lf 8265042144118633463824) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 8265006131814288850990) (lf 12685058221) (lf 12685058221)) (node (lf 1826975) (lf 2015350) (lf 1826975) (lf 1826975))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 128104447385737) (lf 1008889885857841176) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486466154191170060422) (lf 963875879145603136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 108864805060676) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79724123619464) (lf 11543085091) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308953267) (lf 123155772080156) (lf 16308953267) (lf 16308953267)) (node (lf 16040681615) (lf 7969741112153366380552) (lf 16040681615) (lf 16040681615)) (lf 7584211049)) (node (node (lf 6715326495144419672198) (lf 15033983072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 8264961092519480180776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 82473304375316) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3219847))) (node (node (node (lf 2617434119) (lf 3342661) (lf 2617434119) (lf 2617434119)) (node (lf 99517413499013) (lf 7379400274593406222360) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 100067638165556) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 129755660517446) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835723) (lf 13087408144) (lf 112711552835723) (lf 112711552835723)) (node (lf 8633859947400709554314) (lf 86871887822876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 13422461000) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 8560172056890246201400) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1220629) (lf 12080021539) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 7084333437505344225310) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583932433) (lf 7969885227341442498568) (lf 7583932433) (lf 7583932433)) (lf 7852679253)) (node (node (lf 10330428896601853558792) (lf 6641530507245635469328) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543157) (lf 112161460944936) (lf 4362543157) (lf 4362543157)) (node (lf 5973385289) (lf 8707691946493453205524) (lf 5973385289) (lf 5973385289)) (lf 3244303))) (node (node (node (lf 40133852274697) (lf 3424599) (lf 40133852274697) (lf 40133852274697)) (node (lf 96218610196615) (lf 8855193843688383250456) (lf 96218610196615) (lf 96218610196615)) (node (lf 680003) (lf 12080283700) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 127554355527716) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046286980976582788) (lf 819744752848519196) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1062952877763674276) (lf 8264925057125391384604) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044945627757707400) (lf 123159664394326) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429734148749316948012) (lf 9002902928456405270596) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 99516071190661) (lf 1080969474624847936) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 864777995511398430) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 1146892) (lf 64327135043605) (lf 64327135043605)) (lf 135805928128694)) (node (node (lf 972861642219094152) (lf 7379454313390888255504) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101716973658265) (lf 8855247897879028072492) (lf 101716973658265) (lf 101716973658265)) (node (lf 761939) (lf 101165136543766) (lf 761939) (lf 761939)) (lf 3440925))))) (node (node (node (node (node (lf 90119) (lf 3408159) (lf 90119) (lf 90119)) (node (lf 1286173) (lf 6641602564839673528336) (lf 1286173) (lf 1286173)) (node (lf 864792845495894168) (lf 864785692092792876) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810635) (lf 7305793441184017317910) (lf 1810635) (lf 1810635))) (node (node (lf 84122371432583) (lf 3318163) (lf 84122371432583) (lf 84122371432583)) (node (lf 100617059360903) (lf 7084333434206809341976) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 7527136373262611120182) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 8560118002699601379364) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961448974183116652550) (lf 107212853379100) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1433647) (lf 7896017197248293535772) (lf 1433647) (lf 1433647)) (node (lf 7181279307) (lf 6789032397843495747592) (lf 7181279307) (lf 7181279307)) (node (lf 15906726093) (lf 9003056050843736145988) (lf 15906726093) (lf 15906726093))) (node (node (lf 810731505810817156) (lf 109962102210632) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424767508503) (lf 7896107270340352737310) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726246480931749908) (lf 127552744914956) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 7986913337))) (node (node (node (lf 7158066364012550996100) (lf 3440941) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1288081174635470870) (lf 7379517363785671557136) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1548349) (lf 123156845821996) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 127554489745446) (lf 14832738461) (lf 14832738461))) (node (node (lf 6198790635083801870468) (lf 3285391) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728185999397) (lf 105563317338136) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027736550504451858498) (lf 131953610063926) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6912794663) (lf 8560262118987189125158) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671480967) (lf 10603749406) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176664260750) (lf 918820091528314908) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121509793800333) (lf 127552476479496) (lf 121509793800333) (lf 121509793800333)) (lf 13503521126143666995246)) (node (node (lf 118208171548823) (lf 123156241842260) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 6420241649148895789096) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 127552879132686) (lf 119311441649815) (lf 119311441649815)) (lf 1941725))) (node (node (node (lf 10000375941) (lf 3408193) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 8855355968876922372112) (lf 1351717) (lf 1351717)) (node (lf 1548445) (lf 8265060175009817395246) (lf 1548445) (lf 1548445)) (node (lf 15101305049) (lf 129754720993336) (lf 15101305049) (lf 15101305049))) (node (node (lf 24740957921293) (lf 734172510832263184) (lf 24740957921293) (lf 24740957921293)) (node (lf 8560118005452542083208) (lf 8855446045267516456984) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 40136939708425) (lf 8855401031261475225664) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047028777) (lf 127556637229126) (lf 7047028777) (lf 7047028777))) (node (node (lf 9731932296) (lf 819750800632234030) (lf 9731932296) (lf 9731932296)) (node (lf 64324987412517) (lf 7379454321087469649950) (lf 64324987412517) (lf 64324987412517)) (node (lf 130856783528134) (lf 127552476479496) (lf 130856783528134) (lf 130856783528134)) (lf 16175194345)) (node (node (lf 7896026205551422750854) (lf 6420151563962208682000) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 864783493069537320) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 107762072190996) (lf 48934106603593) (lf 48934106603593)) (lf 3449251))) (node (node (node (lf 11208302727) (lf 3457357) (lf 11208302727) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 85772107743256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 7527172400960118521908) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 134154915053656) (lf 1925315) (lf 1925315))) (node (node (lf 112710479126669) (lf 864780748853870616) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068532865973856059428) (lf 8855193845887406506012) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147973) (lf 963882476215369804) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 8707836081472738623544) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801155093) (lf 1008906383028650038) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447573) (lf 95668115193886) (lf 103916265447573) (lf 103916265447573)) (node (lf 1513271053890715720) (lf 8560262102494514708488) (lf 1513271053890715720) (lf 1513271053890715720)) (lf 16443547829)) (node (node (lf 84122774184073) (lf 702640712344371216) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543145) (lf 117659019165736) (lf 4362543145) (lf 4362543145)) (node (lf 5973286937) (lf 9002983966861419020308) (lf 5973286937) (lf 5973286937)) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 1204357) (lf 1204357)) (node (lf 1279072875734867980) (lf 774698306382430224) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 499755) (lf 8855337969871575646252) (lf 499755) (lf 499755)) (node (lf 122060556353738) (lf 91270471270436) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 110511187370119) (lf 3490145) (lf 110511187370119) (lf 110511187370119)) (node (lf 8486322024707362447522) (lf 95667712540696) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681079912863791333380) (lf 7527172402059630149686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 8560181053094384680996) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387275) (lf 10469531676) (lf 96216999387275) (lf 96216999387275)) (node (lf 11142328850567594852390) (lf 819740899725983772) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1925323) (lf 7231790284410349322248) (lf 1925323) (lf 1925323)) (node (lf 132507057823949) (lf 9003056051943247773766) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 30238650343447) (lf 13422362691) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633159703) (lf 7896125284738862252062) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 90169349013516) (lf 48934106488855) (lf 48934106488855)) (lf 7852597337))) (node (node (node (lf 2483101701) (lf 3391797) (lf 2483101701) (lf 2483101701)) (node (lf 104464276177038) (lf 7379562399781945344016) (lf 104464276177038) (lf 104464276177038)) (node (lf 4094074925) (lf 7084369475098456277038) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 1605700) (lf 6510338079) (lf 6510338079))) (node (node (lf 7379454317793767399558) (lf 3252619) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716168335525) (lf 8855337958876459368472) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503794375) (lf 8265042170506912530496) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 108863999754296) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187857) (lf 11275624488) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 112160655638556) (lf 3691421747) (lf 3691421747)) (node (lf 990904631520952460) (lf 90169080578056) (lf 990904631520952460) (lf 990904631520952460)) (lf 132507192058031)) (node (node (lf 100615985488019) (lf 1597524) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 8264925063722461151272) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 101164599672846) (lf 135804116164759) (lf 135804116164759)) (lf 1974465))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 88255274414891845003001860) (lf 1080943082922999824) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592287) (lf 8265105211006091182126) (lf 4362592287) (lf 4362592287)) (node (lf 876647) (lf 118760409858116) (lf 876647) (lf 876647))) (node (node (lf 42333143932933) (lf 864780748316999696) (lf 42333143932933) (lf 42333143932933)) (node (lf 3154485291) (lf 6420178592157042720796) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 131954281152576) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608430249) (lf 129756868477016) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10134659219) (lf 963865988708352046) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 8855193846986918133790) (lf 64324987297813) (lf 64324987297813)) (node (lf 130856783495310) (lf 7969822176946659196936) (lf 130856783495310) (lf 130856783495310)) (lf 16443662547)) (node (node (lf 48929945346069) (lf 684626313834856464) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558569) (lf 7527172394363048755240) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288983) (lf 129752305074196) (lf 6510288983) (lf 6510288983)) (lf 3178761))) (node (node (node (lf 13355835527) (lf 3375445) (lf 13355835527) (lf 13355835527)) (node (lf 30239724216359) (lf 8264852997332330070040) (lf 30239724216359) (lf 30239724216359)) (node (lf 175926223028280) (lf 109963242962996) (lf 175926223028280) (lf 175926223028280)) (node (lf 8929278100447367282850) (lf 135256305746036) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552835717) (lf 10939990040) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532865973856010252) (lf 774704903452196892) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595147913) (lf 117661435084876) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 8781695115361749106744) (lf 16040943787) (lf 16040943787))) (node (node (lf 83417800140907063963435012) (lf 900825489529700416) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 7084369466302363254814) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 78074720927756) (lf 1728595) (lf 1728595)) (lf 7986798647)) (node (node (lf 119307280507017) (lf 6641539514444890226704) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974313) (lf 7084333445201925619756) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622395033) (lf 101165136543766) (lf 123709622395033) (lf 123709622395033)) (lf 3375385)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 103364630315148) (lf 8264925050528321617936) (lf 103364630315148) (lf 103364630315148)) (node (lf 1414164371881738282) (lf 8855355984270085161004) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6510321693) (lf 108862657576996) (lf 6510321693) (lf 6510321693))) (node (node (lf 110510650499205) (lf 3309923) (lf 110510650499205) (lf 110510650499205)) (node (lf 1384489) (lf 7527082313574408159256) (lf 1384489) (lf 1384489)) (node (lf 112713432342661) (lf 109963377180726) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 118758396592166) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956871) (lf 810737553727979550) (lf 9731956871) (lf 9731956871)) (node (lf 131403384971407) (lf 864776895999770652) (lf 131403384971407) (lf 131403384971407)) (node (lf 7315497029) (lf 7305586267904576503816) (lf 7315497029) (lf 7315497029)) (node (lf 132507057627309) (lf 9003074076237361938520) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 30238650327047) (lf 1008918479804039244) (lf 30238650327047) (lf 30238650327047)) (node (lf 93696104703966975552176150) (lf 1008893184392724510) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103366625961301253300994070) (lf 81373390077966) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1693418338862825560))) (node (node (node (lf 4630618117) (lf 3408183) (lf 4630618117) (lf 4630618117)) (node (lf 999903581552427150) (lf 105562780467216) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953559213) (lf 100067235512366) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 1933420) (lf 15101321375) (lf 15101321375))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 128105521160359) (lf 8265060162915189489688) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503909063) (lf 7896125303430559924288) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 130854232637496) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140957193) (lf 864785697394393132) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 10469670940) (lf 12148170899) (lf 12148170899)) (node (lf 1062970472097415308) (lf 8560027915313891016712) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1080995317913796782)) (node (node (lf 118208171532423) (lf 15033172003) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968320663) (lf 810740297540993064) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 7305793436785970806798) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162371))) (node (node (node (lf 4764803079) (lf 3227973) (lf 4764803079) (lf 4764803079)) (node (lf 125905692598437) (lf 131951059927056) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575607) (lf 7084369478396991160372) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 134153572876356) (lf 1990885) (lf 1990885))) (node (node (lf 112709673787531) (lf 9663963152) (lf 112709673787531) (lf 112709673787531)) (node (lf 15772000427) (lf 711654508668895260) (lf 15772000427) (lf 15772000427)) (node (lf 7047028805) (lf 963880277192114248) (lf 7047028805) (lf 7047028805)) (node (lf 132506789159081) (lf 135255500439656) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14161207443) (lf 819754099167117364) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 8855211861385427648542) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5167980561) (lf 8707745983091911983112) (lf 5167980561) (lf 5167980561)) (lf 16309182643)) (node (node (lf 48929945329673) (lf 5829873768000938803216) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825655833) (lf 918826688598081576) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332425) (lf 118757188632596) (lf 53332287332425) (lf 53332287332425)) (lf 3326217))) (node (node (node (lf 7305658333200028598407) (lf 3539285) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88859811120682653817520134) (lf 7084306412609045069848) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 112162266251316) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 8560036937906308562980) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046280383705464964) (lf 756694358065217564) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304812884133) (lf 7084333436405832597532) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906121) (lf 14362001492) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722712141) (lf 9003074058645175894072) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 99516339626131) (lf 963875884313002048) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 100066161770526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309182611) (lf 82472767504396) (lf 16309182611) (lf 16309182611)) (lf 135805189939383)) (node (node (lf 119309428007061) (lf 8264852992934283558928) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107875993) (lf 7527082324569524437036) (lf 101717107875993) (lf 101717107875993)) (node (lf 1008925627905540248) (lf 129752439291926) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3522841)))) (node (node (node (node (lf 1335435) (lf 3326247) (lf 1335435) (lf 1335435)) (node (lf 990895282651824268) (lf 810727103401459728) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1564851) (lf 1080958476085788716) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 134151425392676) (lf 15101305037) (lf 15101305037))) (node (node (lf 92919001391241) (lf 3309929) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833174537) (lf 8264961083723387158552) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 12214501430) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 7969822193439333613606) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911371) (lf 89620801552414) (lf 96217938911371) (lf 96217938911371)) (node (lf 131404458745999) (lf 7527172387765978988572) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939107644646129676) (lf 101164197019656) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15906480301)) (node (node (lf 100615582834835) (lf 13691805772) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091751) (lf 8855401012569777553438) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881991) (lf 1163278) (lf 122610110881991) (lf 122610110881991)) (lf 1693417238545760312))) (node (node (node (lf 9463472261) (lf 3391803) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 8855337954478412857360) (lf 1351843) (lf 1351843)) (node (lf 12685058205) (lf 8855301942174068244526) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 107764488110136) (lf 1843297) (lf 1843297))) (node (node (lf 909820592747806859) (lf 3416479) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 128105521160329) (lf 1080947480969510936) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 1008911876090396736) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 118760409858116) (lf 1908841) (lf 1908841))) (node (node (lf 79724123619464) (lf 11544059948) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308920467) (lf 131951865233436) (lf 16308920467) (lf 16308920467)) (node (lf 16040845511) (lf 8560036922513145774088) (lf 16040845511) (lf 16040845511)) (lf 7584194665)) (node (node (lf 7895918115861830975622) (lf 16107462768) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 8855256902879259574312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 90169885884436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227907))) (node (node (node (lf 4764917767) (lf 3162439) (lf 4764917767) (lf 4764917767)) (node (lf 125906229502117) (lf 7526974227183351070744) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 7379562419573154644020) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 130855172161606) (lf 1990887) (lf 1990887))) (node (node (lf 86321394720901) (lf 774708756306296856) (lf 86321394720901) (lf 86321394720901)) (node (lf 1417261) (lf 6641584557038233780252) (lf 1417261) (lf 1417261)) (node (lf 7047159881) (lf 117661166649416) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110232232) (lf 9002893914660080746552) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 29139004465171) (lf 12080930868) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 7527055295275178770462) (lf 99517816152213) (lf 99517816152213)) (node (lf 7584096329) (lf 8560181037701221892104) (lf 7584096329) (lf 7584096329)) (lf 7852679221)) (node (node (lf 10330573028832560988180) (lf 6715317483540607893520) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339638497305) (lf 1008898681950863400) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973385241) (lf 7305793440084505690132) (lf 5973385241) (lf 5973385241)) (lf 3408145))) (node (node (node (lf 79791760533807327459983364) (lf 3539287) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 92369177608216) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 117659824472116) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 129753378816036) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 864780749122306076) (lf 1171471) (lf 1171471)) (node (lf 1062944631225090188) (lf 95667980976156) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262138234951729288) (lf 131955757547606) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429734148748914294828) (lf 9076689904751377694788) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 99516339626117) (lf 12885426211) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 7896071241543333707806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632900) (lf 101164465455116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1112522164304265398)) (node (node (lf 972878684850667668) (lf 7527028265980833103888) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288604825) (lf 98967589650476) (lf 106115288604825) (lf 106115288604825)) (node (lf 778323) (lf 118757322850326) (lf 778323) (lf 778323)) (lf 3473693))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1279055281468375052) (lf 7084324422609508073488) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 864792845361676440) (lf 8265006130714777223212) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1827027) (lf 8560172038198548529174) (lf 1827027) (lf 1827027))) (node (node (lf 92918464454791) (lf 3375457) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005875364007) (lf 7527055291976643887128) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 8265006136212335362102) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 9002839860469435924516) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961448981879765196810) (lf 963859940924637212) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 61026049810471) (lf 8264952078723155656732) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679563) (lf 78074452492296) (lf 1679563) (lf 1679563)) (node (lf 15906726061) (lf 9076843027138708570180) (lf 15906726061) (lf 15906726061))) (node (node (lf 810733704834072708) (lf 109964249694280) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 30239992635415) (lf 8265042151815214858270) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400518164) (lf 129751768203276) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7986815065))) (node (node (node (lf 1089541) (lf 3457325) (lf 1089541) (lf 1089541)) (node (lf 1288081174635470862) (lf 8264961079325340647440) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4362575925) (lf 131952938975276) (lf 4362575925) (lf 4362575925)) (node (lf 1810589) (lf 134151559610406) (lf 1810589) (lf 1810589))) (node (node (lf 7379382255801213173892) (lf 3342703) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112224777) (lf 900803493995544600) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736542807803314182) (lf 7527172407557188288576) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040927463) (lf 9076770953051996094502) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222791) (lf 13087522846) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664227982) (lf 7896125283639350624284) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886822541) (lf 129751499767816) (lf 130305886822541) (lf 130305886822541)) (lf 16175194347)) (node (node (lf 100615582834823) (lf 688163) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669463) (lf 7527046293573482151976) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 135249460641806) (lf 135804250415255) (lf 135804250415255)) (lf 1941693))) (node (node (node (lf 11074117765) (lf 3440961) (lf 11074117765) (lf 11074117765)) (node (lf 29140078370853) (lf 112159850332176) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 112161863598126) (lf 1564735) (lf 1564735)) (node (lf 123709958095064) (lf 130854232637496) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 42333143965709) (lf 756694357259911184) (lf 42333143965709) (lf 42333143965709)) (node (lf 1044936279962468488) (lf 123155503644696) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5973286983) (lf 117660629778496) (lf 5973286983) (lf 5973286983)) (node (lf 108807456308923179341512744) (lf 129755660517446) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1204243) (lf 900815593925050414) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 7527028273677414498334) (lf 31339638464533) (lf 31339638464533)) (node (lf 122059348295822) (lf 130851011411976) (lf 122059348295822) (lf 122059348295822)) (lf 16175177961)) (node (node (lf 1253401) (lf 6641512492847125954576) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 8265006128515753967656) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401685) (lf 108861583835156) (lf 5973401685) (lf 5973401685)) (lf 3482023))) (node (node (node (lf 13355786375) (lf 3178833) (lf 13355786375) (lf 13355786375)) (node (lf 8412526037914533249156) (lf 6346391613663047041048) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441187619047702584) (lf 900818887158333492) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 135254426697816) (lf 1925283) (lf 1925283))) (node (node (lf 112711552868493) (lf 963877532842246168) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068532857727317475340) (lf 92369446043676) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 110514274869385) (lf 1008918473160163404) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 9002983986652628320312) (lf 15906726091) (lf 15906726091))) (node (node (lf 29139004465157) (lf 12215148598) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973625493) (lf 8264952079822667284510) (lf 101716973625493) (lf 101716973625493)) (node (lf 1513262256455483408) (lf 8707836055084459556872) (lf 1513262256455483408) (lf 1513262256455483408)) (lf 134706416615604)) (node (node (lf 101715094462613) (lf 7895909104260166680592) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543129) (lf 8855446054063609479208) (lf 4362543129) (lf 4362543129)) (node (lf 123709622509769) (lf 8707908119275567382548) (lf 123709622509769) (lf 123709622509769)) (lf 3162391)))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1335429) (lf 1335429)) (node (lf 10478164998020038557708) (lf 94567664025616) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 516147) (lf 109962706092076) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 1343524) (lf 1810525) (lf 1810525))) (node (node (lf 110512261111943) (lf 3514795) (lf 110512261111943) (lf 110512261111943)) (node (lf 8486285992611741450374) (lf 6715425574329711493144) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 7896107283534492270646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 8560262117887677497380) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956875) (lf 13087506460) (lf 9731956875) (lf 9731956875)) (node (lf 11142328850567594852366) (lf 8264961085922410414108) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1663115) (lf 7305577260705321746440) (lf 1663115) (lf 1663115)) (node (lf 132507057823917) (lf 8707908156658962727000) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47830836387863) (lf 13423370312) (lf 47830836387863) (lf 47830836387863)) (node (lf 93694038668630720082395158) (lf 8265060166213724373022) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254295) (lf 101164465455116) (lf 65426915254295) (lf 65426915254295)) (lf 7852597305))) (node (node (node (lf 4630585349) (lf 3424565) (lf 4630585349) (lf 4630585349)) (node (lf 122056462221454) (lf 7527136352371890192400) (lf 122056462221454) (lf 122056462221454)) (node (lf 4094074909) (lf 7379517380278345973806) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 1622086) (lf 6376054815) (lf 6376054815))) (node (node (lf 7379454317793767399556) (lf 3277175) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 92919941079177) (lf 109961363914776) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512007) (lf 8855337980866691924032) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 118759604551736) (lf 16577847527) (lf 16577847527))) (node (node (lf 9346855575561) (lf 13087604776) (lf 9346855575561) (lf 9346855575561)) (node (lf 7717953587) (lf 963856087936303132) (lf 7717953587) (lf 7717953587)) (node (lf 1062962225558880396) (lf 6789140484234552836104) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16175194287)) (node (node (lf 118208171532435) (lf 14362632278) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642742935) (lf 8855220874082240544808) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 107761669537806) (lf 135804653068487) (lf 135804653068487)) (lf 1843393))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 88255274414894044026257412) (lf 9664364560) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 117659421818926) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 127556503011396) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217805837) (lf 918823943845543952) (lf 42334217805837) (lf 42334217805837)) (node (lf 7181033515) (lf 6641539521041959993372) (lf 7181033515) (lf 7181033515)) (node (lf 48933166964745) (lf 918844280784126024) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789388489) (lf 135254426697816) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12013707411) (lf 1008901984982138926) (lf 12013707411) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 92369580261406) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1071978770662473870) (lf 8560117987306438590472) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16443662515)) (node (node (lf 31337759301641) (lf 7895891089861657165840) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558553) (lf 7896107275837910876200) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348761) (lf 90169885884436) (lf 53332287348761) (lf 53332287348761)) (lf 3211529))) (node (node (node (lf 11208417415) (lf 3391829) (lf 11208417415) (lf 11208417415)) (node (lf 56628540203047) (lf 86871619387416) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926223011896) (lf 918833285667848244) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315726437) (lf 91270471270436) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552966797) (lf 10201096216) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 8264916049926136627228) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906181) (lf 123158993305676) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 9003056044246666379320) (lf 15772246187) (lf 15772246187))) (node (node (lf 83418980840614172431630340) (lf 918839888039215168) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460773) (lf 7379517371482252951582) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167571) (lf 78074720927756) (lf 5839167571) (lf 5839167571)) (lf 7986667575)) (node (node (lf 119309428007063) (lf 7379409277394614468624) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107974297) (lf 7379481350381815316524) (lf 101717107974297) (lf 101717107974297)) (node (lf 123159866687688) (lf 107762206408726) (lf 123159866687688) (lf 123159866687688)) (lf 3408153)))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 1335431) (lf 1335431)) (node (lf 120956816359564) (lf 95667175669776) (lf 120956816359564) (lf 120956816359564)) (node (lf 1564861) (lf 112161729380396) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 118758262374436) (lf 6241820749) (lf 6241820749))) (node (node (lf 92919001325701) (lf 3342691) (lf 92919001325701) (lf 92919001325701)) (node (lf 31338833174565) (lf 8264952076524132401176) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907571875973) (lf 8265060179407863906358) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986815079) (lf 127554489745446) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938927759) (lf 819744752982736926) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015105872015) (lf 8265006121918684200988) (lf 105015105872015) (lf 105015105872015)) (node (lf 5167947789) (lf 90169080578056) (lf 5167947789) (lf 5167947789)) (node (lf 15906676941) (lf 9076897081329353392216) (lf 15906676941) (lf 15906676941))) (node (node (lf 47832447049751) (lf 1080976073842098252) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 1080950779504394270) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 82472901722126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1693418338862825528))) (node (node (node (lf 2483200005) (lf 3424567) (lf 2483200005) (lf 2483200005)) (node (lf 1335331) (lf 7527172381168909221904) (lf 1335331) (lf 1335331)) (node (lf 12953559197) (lf 7527136368864564609070) (lf 12953559197) (lf 12953559197)) (node (lf 1827031) (lf 1949806) (lf 1827031) (lf 1827031))) (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402121) (lf 112160387203096) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430036103) (lf 8265060184905422045248) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 134152767569976) (lf 16577781927) (lf 16577781927))) (node (node (lf 1224988445433233416) (lf 918828892922937388) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16308936883) (lf 8855401011470265925660) (lf 16308936883) (lf 16308936883)) (node (lf 16040681671) (lf 91268592222216) (lf 16040681671) (lf 16040681671)) (lf 1974385)) (node (node (lf 118209782210711) (lf 15033720928) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 8264952085320225423400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 8560172033800502018062) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3187075))) (node (node (node (lf 1543626759) (lf 3260741) (lf 1543626759) (lf 1543626759)) (node (lf 99517145063557) (lf 6346382606463792283672) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575599) (lf 7379517383576880857140) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 118760544075846) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049483) (lf 10939924496) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745452171) (lf 8264852999531353325596) (lf 11745452171) (lf 11745452171)) (node (lf 4899512329) (lf 1008916274136907848) (lf 4899512329) (lf 4899512329)) (node (lf 1080992019110461640) (lf 7305793459875714990136) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14161436819) (lf 864790095440904244) (lf 14161436819) (lf 14161436819)) (node (lf 101716973740197) (lf 94568603549726) (lf 101716973740197) (lf 101716973740197)) (node (lf 7584096333) (lf 9002893888271801679880) (lf 7584096333) (lf 7584096333)) (lf 1108019665060905138)) (node (node (lf 48932092846101) (lf 6346382602065745772560) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953542185) (lf 7896125290236420390952) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288981) (lf 127553281785876) (lf 6510288981) (lf 6510288981)) (lf 3162383))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 7379454317788934766616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 963869282075836468) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 101166076067876) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046286980976582794) (lf 774708756574732316) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 7527055294175667142684) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296258756) (lf 15033172052) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129722466349) (lf 9076897063737167347768) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 86321931657349) (lf 1008911880586788928) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 7379562407478526738462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1089988771729391762) (lf 90169349013516) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 135805928259798)) (node (node (lf 119309428007049) (lf 8855148803294062952464) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288703145) (lf 810742496564248620) (lf 106115288703145) (lf 106115288703145)) (node (lf 123159866572952) (lf 134150485868566) (lf 123159866572952) (lf 123159866572952)) (lf 3375389)))) (node (node (node (node (lf 1597579) (lf 3457321) (lf 1597579) (lf 1597579)) (node (lf 1302559) (lf 8264952072126085890064) (lf 1302559) (lf 1302559)) (node (lf 1564843) (lf 11543412780) (lf 1564843) (lf 1564843)) (node (lf 1843421) (lf 1359910) (lf 1843421) (lf 1843421))) (node (node (lf 110511187435657) (lf 3342697) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999399) (lf 100065759117336) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026930679425286276) (lf 8265105215404137693238) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 8560118003799113007142) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671480971) (lf 963859941058854942) (lf 10671480971) (lf 10671480971)) (node (lf 855780147877691534) (lf 900805693018800156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886871749) (lf 107761266884616) (lf 130305886871749) (lf 130305886871749)) (lf 8855504637150434525356)) (node (node (lf 118207768879251) (lf 117658683621460) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091735) (lf 117658348077086) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653084887) (lf 101164599672846) (lf 135804653084887) (lf 135804653084887)) (lf 2007277))) (node (node (node (lf 10000343173) (lf 3506491) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 109960827043856) (lf 1368227) (lf 1368227)) (node (lf 1548469) (lf 105564793733166) (lf 1548469) (lf 1548469)) (node (lf 6510321753) (lf 108863999754296) (lf 6510321753) (lf 6510321753))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 828755251310133384) (lf 10201235480) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4899528773) (lf 1080969471202066496) (lf 4899528773) (lf 4899528773)) (node (lf 7584161865) (lf 127556503011396) (lf 7584161865) (lf 7584161865))) (node (node (lf 79724123619464) (lf 11543273516) (lf 79724123619464) (lf 79724123619464)) (node (lf 8929043885775664726162) (lf 6420223629252828135454) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14966907023) (lf 101164197019656) (lf 14966907023) (lf 14966907023)) (lf 1657386792662171752)) (node (node (lf 7896026205551489900690) (lf 16107044931) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651826838) (lf 100066832859176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 91269397528596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260675))) (node (node (node (lf 4765048839) (lf 3211591) (lf 4765048839) (lf 4765048839)) (node (lf 125905692565637) (lf 702645110390882328) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819226783) (lf 7527136372163099492404) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 134153707094086) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743109) (lf 783715955561054232) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403964965) (lf 7084306414808068325404) (lf 59926403964965) (lf 59926403964965)) (node (lf 5973286921) (lf 8855446071655795523656) (lf 5973286921) (lf 5973286921)) (node (lf 1080992018976014504) (lf 8560181064089500958776) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 46731190509587) (lf 12080144436) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573477) (lf 783713202218582046) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510157841) (lf 8707754990291166740488) (lf 6510157841) (lf 6510157841)) (lf 7852564533)) (node (node (lf 84628054252196339615170568) (lf 7084252365015470014480) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825639465) (lf 1080956277062533160) (lf 3825639465) (lf 3825639465)) (node (lf 6510288969) (lf 8560172037099036901396) (lf 6510288969) (lf 6510288969)) (lf 3457297))) (node (node (node (lf 79791760605864921497911300) (lf 3359067) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100616656707719) (lf 6715389545532692463640) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 123157382692916) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 130852890460196) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603766799) (lf 918823944650850332) (lf 25840603766799) (lf 25840603766799)) (node (lf 1062952877763674252) (lf 7379508363183486566428) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044953874296258696) (lf 131956428636256) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175177963) (lf 8560262135479863541828) (lf 16175177963) (lf 16175177963))) (node (node (lf 6641530511650192507012) (lf 12886237248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1499191) (lf 8265006123018195828766) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 107761535320076) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 135805122822326)) (node (node (lf 7969822186296669536392) (lf 8264898028930557345808) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864792845495992488) (lf 7896026213243641315372) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1558297154291384394) (lf 130851950936086) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3490077))))) (node (node (node (node (node (lf 1106053) (lf 3473695) (lf 1106053) (lf 1106053)) (node (lf 1279072873654419468) (lf 7379472327789397770256) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 516157) (lf 105564659515436) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 8560181045397803286550) (lf 1827019) (lf 1827019))) (node (node (lf 110510650499207) (lf 3408225) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005875298439) (lf 783709903683698712) (lf 127005875298439) (lf 127005875298439)) (node (lf 55531042086981) (lf 8855301946572114755638) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 7305793448880598712356) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448981879765196806) (lf 1008895937198424092) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 61026049777679) (lf 8855247889082935050268) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 81372987424776) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 8560262136579375169606) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 810733705035423876) (lf 963880284506996808) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 65424633258023) (lf 109961766567966) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 134149814779916) (lf 1761367) (lf 1761367)) (lf 7986815033))) (node (node (node (lf 872488965) (lf 3359023) (lf 872488965) (lf 872488965)) (node (lf 10551960982613777367054) (lf 8855256889685120040976) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362575917) (lf 8264952088618760306734) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 135251071254566) (lf 1826911) (lf 1826911))) (node (node (lf 7379454313395251101828) (lf 3457393) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728185999369) (lf 7896107267041817853976) (lf 57728185999369) (lf 57728185999369)) (node (lf 98531217821732469624815622) (lf 900825484228100160) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 9076843010646034153510) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745353871) (lf 819747502097350696) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959233624260750) (lf 8265060165114212745244) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629901) (lf 134149546344456) (lf 130306960629901) (lf 130306960629901)) (lf 132507192090799)) (node (node (lf 118207768879239) (lf 1335380) (lf 118207768879239) (lf 118207768879239)) (node (lf 100617327796375) (lf 8264916056523206393896) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 90169483231246) (lf 135804116164807) (lf 135804116164807)) (lf 134156258083004))) (node (node (node (lf 13221601413) (lf 3473729) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414894044227608610) (lf 963849490866536464) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592311) (lf 1008901980485746734) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 134152767569976) (lf 843877) (lf 843877))) (node (node (lf 42334217707533) (lf 774708755769425936) (lf 42334217707533) (lf 42334217707533)) (node (lf 1044936279962452104) (lf 131951596797976) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7047028807) (lf 8855446067257749012544) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404873) (lf 130855172161606) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1543675923) (lf 918829992434565166) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 756691604454309918) (lf 64325255864357) (lf 64325255864357)) (node (lf 130855441318030) (lf 7231952413996934955016) (lf 130855441318030) (lf 130855441318030)) (lf 132507124990184)) (node (node (lf 13745439023113) (lf 7379382255796850196496) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813337) (lf 8855301938875533361192) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603545) (lf 118757188632596) (lf 48934106603545) (lf 48934106603545)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 3211601) (lf 10134610055) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 7084261376612771282968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 8265042163909842763828) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 129757942218856) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049477) (lf 1008913529116033048) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532865973856059404) (lf 6641602571436743295004) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668906183) (lf 1080976068271833164) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726059) (lf 9076770962947600744504) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190509573) (lf 12214362166) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025317) (lf 8855247890182446678046) (lf 134702591025317) (lf 134702591025317)) (node (lf 1513271052548505616) (lf 8707908112678497615880) (lf 1513271052548505616) (lf 1513271052548505616)) (lf 2023543)) (node (node (lf 119307280507029) (lf 8264843985735028801552) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825541145) (lf 123156577386536) (lf 3825541145) (lf 3825541145)) (node (lf 123709622509721) (lf 9076843000750429503508) (lf 123709622509721) (lf 123709622509721)) (lf 3211543)))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 1597573) (lf 1597573)) (node (lf 103914386137229) (lf 7379481334988652527632) (lf 103914386137229) (lf 103914386137229)) (node (lf 516139) (lf 918828887621337132) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 101166076067876) (lf 6510321749) (lf 6510321749))) (node (node (lf 84122371432581) (lf 3539297) (lf 84122371432581) (lf 84122371432581)) (node (lf 8486322021408760414342) (lf 7084360455804573614104) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943859833552900) (lf 8265042165009354391606) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041038983332) (lf 101166210285606) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 87420906365063) (lf 756694358199435294) (lf 87420906365063) (lf 87420906365063)) (node (lf 96218744414351) (lf 100066027552796) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 82472499068936) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 9003056061838852423768) (lf 16175177933) (lf 16175177933))) (node (node (lf 47832447000599) (lf 112161125466188) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855654) (lf 112160789856286) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 118756651761676) (lf 65426780905495) (lf 65426780905495)) (lf 7852466233))) (node (node (node (lf 1409392645) (lf 3522869) (lf 1409392645) (lf 1409392645)) (node (lf 122058542669974) (lf 864770298930003984) (lf 122058542669974) (lf 122058542669974)) (node (lf 4094009373) (lf 7896026214343152943150) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 1769560) (lf 15101321431) (lf 15101321431))) (node (node (lf 1006739467) (lf 3408249) (lf 1006739467) (lf 1006739467)) (node (lf 128104447402149) (lf 918817892505059352) (lf 128104447402149) (lf 128104447402149)) (node (lf 118210990497927) (lf 109964048269376) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 127555697705016) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140973581) (lf 783720904101576748) (lf 1140973581) (lf 1140973581)) (node (lf 3691405331) (lf 1008892084881096732) (lf 3691405331) (lf 3691405331)) (node (lf 1062970472097464460) (lf 7305649318299359805448) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16040943791)) (node (node (lf 118209782145171) (lf 14362001475) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 95668786282536) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 118756785979406) (lf 122609976533143) (lf 122609976533143)) (lf 16175079617))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413531813) (lf 117657408552976) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309023) (lf 123156980039726) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 129755526299716) (lf 1892581) (lf 1892581))) (node (node (lf 86321394720907) (lf 918841536031588368) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745468587) (lf 7084261378811794538524) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 8855355999663247949896) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388457) (lf 129757942218856) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14161191059) (lf 11678277678) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 7084324430306089467934) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510190665) (lf 7969876220142187741192) (lf 6510190665) (lf 6510190665)) (lf 16577880275)) (node (node (lf 48932092846103) (lf 8855121781696298680336) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362543159) (lf 8265042157312772997160) (lf 4362543159) (lf 4362543159)) (node (lf 5973401673) (lf 101165002326036) (lf 5973401673) (lf 5973401673)) (lf 3227913))) (node (node (node (lf 13355901063) (lf 3424597) (lf 13355901063) (lf 13355901063)) (node (lf 88858040197222780681601030) (lf 6641584554839210524696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575609) (lf 7896125296833490157620) (lf 12953575609) (lf 12953575609)) (node (lf 7047258181) (lf 6789149506826970382372) (lf 7047258181) (lf 7047258181))) (node (node (lf 6346382602072256233604) (lf 13087473688) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125925) (lf 8855211860285916020764) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502109321) (lf 131955086458956) (lf 119310502109321) (lf 119310502109321)) (node (lf 1071986469458493610) (lf 9076843020541638803512) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 86321931657363) (lf 105564055699520) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 7527091324072197799966) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 81373255860236) (lf 16309215443) (lf 16309215443)) (lf 13798700558169410289718)) (node (node (lf 101715094446217) (lf 7526983229984559317008) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719529) (lf 7527055302971760164908) (lf 106115288719529) (lf 106115288719529)) (node (lf 123159866687640) (lf 108861718052886) (lf 123159866687640) (lf 123159866687640)) (lf 3424537)))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 120958896808084) (lf 7084360451406527102992) (lf 120958896808084) (lf 120958896808084)) (node (lf 1548467) (lf 963864884029325356) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 127554355527716) (lf 6241820701) (lf 6241820701))) (node (node (lf 110511187370117) (lf 3178857) (lf 110511187370117) (lf 110511187370117)) (node (lf 22542605918217) (lf 98966247473176) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026932878649893058) (lf 112162400469046) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274567) (lf 135251071254566) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671497359) (lf 864780749256523806) (lf 10671497359) (lf 10671497359)) (node (lf 131404458746023) (lf 8855301932278463594524) (lf 131404458746023) (lf 131404458746023)) (node (lf 7315496973) (lf 91268592222216) (lf 7315496973) (lf 7315496973)) (node (lf 15906676909) (lf 9076897090125446414440) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546404981246148614) (lf 13691543628) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 10603888670) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 82472901722126) (lf 119311441748167) (lf 119311441748167)) (lf 1693418338862694456))) (node (node (node (lf 4630683653) (lf 3522871) (lf 4630683653) (lf 4630683653)) (node (lf 303139) (lf 900799095949033488) (lf 303139) (lf 303139)) (node (lf 1581245) (lf 864786791604420654) (lf 1581245) (lf 1581245)) (node (lf 14967038111) (lf 1998964) (lf 14967038111) (lf 14967038111))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 101716168319113) (lf 963853888913047576) (lf 101716168319113) (lf 101716168319113)) (node (lf 15503777927) (lf 112163071557696) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 135252279214136) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724190736521) (lf 1008900885470511148) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282388627) (lf 117658213859356) (lf 12282388627) (lf 12282388627)) (node (lf 13624729743) (lf 6789149491433807593480) (lf 13624729743) (lf 13624729743)) (lf 7584211053)) (node (node (lf 118209782145159) (lf 15033172035) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925158) (lf 7084369471799921393704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 8560181040999756775438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195139))) (node (node (node (lf 2617368583) (lf 3293509) (lf 2617368583) (lf 2617368583)) (node (lf 125906229469349) (lf 6420169582758764707864) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 8264961099116549947444) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 127556637229126) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093899) (lf 9664225296) (lf 112710479093899) (lf 112710479093899)) (node (lf 15772016811) (lf 8855148809891132719132) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 1080973869248577608) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110461608) (lf 7969876246530466807864) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 945853788350218387) (lf 1008905283517022260) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101716973740181) (lf 6715398556030482104350) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510190609) (lf 9076680864566774104072) (lf 6510190609) (lf 6510190609)) (lf 2007157)) (node (node (lf 48932092846089) (lf 6420169578360718196752) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953542169) (lf 8855355982071061905448) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332377) (lf 129752305074196) (lf 53332287332377) (lf 53332287332377)) (lf 3211535))) (node (node (node (lf 22541666230281) (lf 3408215) (lf 22541666230281) (lf 22541666230281)) (node (lf 100617059377319) (lf 8264898033328603856920) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 1080962874132299828) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 118758262374436) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980775231620) (lf 810737553593761820) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 846771849111306380) (lf 783712102706954268) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 972888033719779464) (lf 16107044948) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13429734148749317144620) (lf 8707755023276515573828) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 99516339658901) (lf 1008913531800387648) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 7527136360068471586846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 91268860657676) (lf 48933972254741) (lf 48933972254741)) (lf 135805928259766)) (node (node (lf 828746454143238280) (lf 86871082516496) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 8264952087519248678956) (lf 106115288703129) (lf 106115288703129)) (node (lf 778333) (lf 91269531746326) (lf 778333) (lf 778333)) (lf 3391773)))) (node (node (node (node (lf 1335443) (lf 3375405) (lf 1335443) (lf 1335443)) (node (lf 1288063580368977934) (lf 98965710602256) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1466539) (lf 8855401020266358947884) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 101166210285606) (lf 15101304989) (lf 15101304989))) (node (node (lf 110512261177481) (lf 3359083) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727112241161) (lf 864774696976515096) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026932878448541828) (lf 117659958689846) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798663) (lf 9076626837863919976486) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745222795) (lf 10603487262) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260774) (lf 8855337961075482624028) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 112713566560397) (lf 108860778528776) (lf 112713566560397) (lf 112713566560397)) (lf 1957999)) (node (node (lf 87421443301511) (lf 117653516222531) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802505339063) (lf 123155906297886) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881943) (lf 108861181181966) (lf 122610110881943) (lf 122610110881943)) (lf 2007261))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 1400995) (lf 918813494458548240) (lf 1400995) (lf 1400995)) (node (lf 12684992669) (lf 8265042160611307880494) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348696) (lf 118759604551736) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 24740957888523) (lf 105564055560256) (lf 24740957888523) (lf 24740957888523)) (node (lf 1044936279962468516) (lf 8265105198911463276568) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166964805) (lf 12885590080) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161833) (lf 129755526299716) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731948684) (lf 13087637548) (lf 9731948684) (lf 9731948684)) (node (lf 1482805) (lf 6715371534432717832222) (lf 1482805) (lf 1482805)) (node (lf 16040648847) (lf 107761266884616) (lf 16040648847) (lf 16040648847)) (lf 132507192107241)) (node (node (lf 7896026202252887867526) (lf 16107724912) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 7379562412976084877352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 1212436) (lf 1777753) (lf 1777753)) (lf 3293443))) (node (node (node (lf 9597689991) (lf 3293511) (lf 9597689991) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 8264843990133075312664) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 864796144030826654) (lf 8265006135112823734324) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892515) (lf 127557845188696) (lf 1892515) (lf 1892515))) (node (node (lf 112709673787525) (lf 810737553325326360) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403915789) (lf 756690504942682140) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028745) (lf 123158724870216) (lf 7047028745) (lf 7047028745)) (node (lf 7449976939) (lf 9076689898154307928120) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004497941) (lf 864791194952532022) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573461) (lf 8264925058224903012382) (lf 134702322573461) (lf 134702322573461)) (node (lf 7583899665) (lf 9002902895471056437256) (lf 7583899665) (lf 7583899665)) (lf 7852433461)) (node (node (lf 10330573028832560988168) (lf 7379400270195359711248) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825639449) (lf 11274977320) (lf 3825639449) (lf 3825639449)) (node (lf 53332287234073) (lf 8560181044298291658772) (lf 53332287234073) (lf 53332287234073)) (lf 3391763))) (node (node (node (lf 79791760605869320014209030) (lf 3391835) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 127005875314855) (lf 8264916047727113371672) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663171) (lf 131953475846196) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 134151425392676) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603750411) (lf 918841536836894748) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709974640019669132) (lf 7527082315773431414812) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044953874296242312) (lf 76974940848136) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057873101) (lf 8707908145663846449220) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 702645114753925252) (lf 12885450816) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 31339772698647) (lf 8855301933377975222302) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 108861046964236) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986913385)) (node (node (lf 972878684850667656) (lf 92368640737296) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864792845495992472) (lf 100067101294636) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 135249997512726) (lf 1827037) (lf 1827037)) (lf 3522845))))))
set_option maxRecDepth 524288 in
private def p39982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a6c25250978c3a3f6a1d7c3a9075e108284ac23d051d424e35484e30d021b62848c3690ec9020642e878c80ff006407b400180fe0004040508f87460a3a846c0bd028541fe23d907e8b5f16bc305508b82320502844c7f71005421e16b8420a10b14fc0a05005a00a2142841c20f030941fe025907ea10308e43518272a0ff13b424e507d90be2064138504588b6411283dcf9710b920664418818a0f3181c29450778d5a3dec7fcc6610e65167e2cf85998b32182a2ddc47d09ca3fe22dcc5b90c0a16ea83ac7490d1219aa839c5f5095217ba838c6891ff53cfe23d8f3ea0df1a7c2c784a68fa3220c3e8506d80c202a21dec6b300ca12e21ddc3bb08360ef2835c03b026e1df2834c67f0db11f6645587d8a0cf168c25c50658016001c0dc5063800e06ea3f4c8a30fd10dee15d84f301550dde1bd841706ed3e5631a84a90b6507060388f94837b070400981bca0c341848318e1705423902831c2a5054e383a830cd231a360a8c68a505f8476011412f505d889618ac7e9505b87ce0f8c54750598a0a151282bd0571b8e38fc0e48df0a0af415c6e081cf1b71415e0ea81cb1bd5415600c80d71e91209645488248173152c2a180b90251414e165830ca0a31a34133504f8dc61cca826c0b101dd412e20a90498c6608c2823c11d004541161bc83fe8523116c22e8290a08711641da5041829606ea81fc64f207b1944399503b818e2c9a44ec83f113940e61af817c8f6b1ed444b50378296060a81ac0b1025140ce31a860a8efb02c407947798ef2196c3be4f619ec2182a818c23d205f1ad4148502d8c363f6a815c4551f4140a62ff86030a85409e23d861b093d409631c822e906b22cc41a50238eda2a72810c47b0d12127a80fc2f906020b440784f9d88ba3e7280ec4550e65406e31986449f9b02c40784fcb9f963f3280cc23f05a2008a7ffc69f00a612947ff807ea003014c8004f159e520fec0be4ef588aa11c242dc11302811ed63da885b09491e4600a866a8f1b1a8c252c4750949125e23d84968f171e443c6878b1dcd1e4677a87911e2909260158248a02f11d402e84a6a02b0cc421050138f061e047705011809605fa807c23d0d6219aa806c1530b3215d2805c6310a89402615886b100c60a32803c05f1fad092611b84c9052e0144124880f80fa203c802c8b90f99400e7f48864a00311d4252807d1fff216c45b87ca9ffb0b3c18e486f916621ba7fdc47b09de3fe6020849c9fef020c0a14ff589da1b527f9c6a50dad3fc61e983e519013fbe22484649fdb221c31f4feb8d862f1a6b8c42908cd22c63cb87c38f8622c2245c473091500c601880391ae1128e23a84a29fd322dc42d4fe79c1a38c414c8e1c9fcb08dc1244fe380c202927f0c23d0d6219ac00b828e9fbf11cc33784d309153f7616784209fb718c43224fd98e96182a7ebc2cf016e04a207cc14b02fd03d607a800901f13d0622d8f409fa73f4c31f4fd5889e062c1114fd388d23f46445888d10913f3e2ca818790f220120c0c1810016061a056c23b007e1a2c1b382b704c902ae056800701551ee602584988f6f00143dc87b68fdf22cc3f74fcd9d923abc3c48ed29f973f2c75687871d993f2e3c887851d6d3f2634084969f8f168425c4fc5816e0c3c0944fc38cfe1b5a7e0c33908413efe19883b69f7b012c0c14fbb803206ea7dcc47b047601340114fb78d0a148424f4fb58d1a013424d4fb39172203a40ac14d08411f063e088149f63186c7d7c5050a553e8e128802290033e8c4004fad847a0a427d5c15103713ea60a581b89f4f187c7904fa5824e0c8a7d1c8bd11093e8616783229f3f0fec7bc4f9d8c72049c1184f9b847a1adc1484f9990aa1f8e45187e2914322ac450482f8c3614aa3e4c7c9105d3e5e45c88509f2b1adc1474875917a21d27c9c7f7110d208645d882090f31f0c43c4f918c46215e21a82189027215c44188128a6318842984f8f88663db2791c6231e453e3641688b30ff13e263128f889f17214445c88989f13110c10c4f878d7e091473c4f85859e0c7a7c1c6a70da91c66167871904a60be27c0c64f0eed1b7636e878b0f1a38fa36ece410f1e397a36dc6db0c9e1b727bfce471cc61e447344f7d848a383a7bdc6ad0eed229e03b8d188f8b1f144534f79886611c27bbc3fb08e13dd61fb8f269ee7107c1934f7181d208627b7c23f048210827b6c2cf05f93dae220871b0f4d3da62238f449ecf210c3fbc8bb0fed3d961ff8e289ec7093c21c82f69ec3054c1174f5f86a23d76421882b917620aa7adc47f0902182a7acc3c91eaf0cac1a84f558b8a15b42bf4f538ada16527a8c3551e993d3e1988f4d859e10e42104f4b887605dc10b4f498432085421d8182985b11242238c2c9e8f09ac70e4f4586560e427a1c3f303fd3d060d0822e9e7f1a2424e4f3d901a205e45b88169e7703f46cd4f3990821192425c7c9109522463da88910c99209e45e88269e6f052c0114f3584aa0b0a799c44b08d23cc61128f2f90823cb645e8800901322344044f2b817a0bf2794c3f51e4f10c42384f2588720be2791c0ed1e4310fc10c47fd88921f1e21484690186212410587c70ff91f6e3fb88bb0fb511b633086510886189410b87a702ee1d92235c46d080e11aa78fc6130852082278ec62b0896088a78dc3cd088e11aa78cc50b0a85) (q (ReplayFast.packedGroup 6 0x44d444c5159866211641dc51578c9e098a8aac4391ed9454e0ce8156a2a3066c80c514f8d06098a8a6c6050c89452e42c87c1049516be2d485aea1fb1a9487e5149807e0bea8a3c6ab0d06451684a828d04ca3d3c13151438d1a09928a0c43308e2107417e513f8d1a098a89ec041093144ee03081e9014544e631a90a2a26f18d42d951359f66092a899c06509d6029a898c04109e2029a897c177225b10ec895c623042d435601c90d5049520ce41983908a6718ec3d8452d8a5a180c29951298e261d1a893cfaf0a0a17fc2a1506f86321ac47d6430182960c0482048b7863222da744ce8920dd44962b9875102ad21f643e8854a2470fc4238486585e21296373911a806700cc28a84a48acf18fc3ef8886894b159c43388651f2e3fa4252512186620dc288fc6b50519041e16b866a820b181430485488007041c0018104a23b1bac88dc0b305b1446622b88a8a22f1a9433e873f0dad291e2e585d5148d3f7e2898fdea22b214c2b350038f1a400c2b251138cfa1b5a888c7f71e3d443e20c8218a21b1a1424f49cd8bc2172c4e6510b9fd21e32837c03320dd32363a490c8970719dc2464b6d96da2e0c0c58c8c96db063c0c68b6c894f063c25347bb8f76040a884c72d0a8d441e35386d8a20b10d410b510388b608aa880c0b501e143fe1998156a1fb1d0c36a50fb8d4e191a87cc23d0d62425401190f7866e055a45ec8bd1ce91f6631182148f771f643dd507b80661a5c837907b094d43d6303864490a721a442950f38c6608b2878c685219942060208065210143be032889ea1db1a0485250eb8a1202ea745c63904591296252848a9d133e2c85a4e879d123a2c2698e86a1d342d4337803711323e5c2464aa78b9617845535075a0ea1e3285ac66f0d8942ce35784b8a10312e432790a4a0eb400c2b4481990324202837c5151fbd3a2626384bd1d1109c6138878ca0731a1424d502f8c0a18242a250138a1a008a7fac0cf00453dfe30f843b04313dc630f821484e3218440d82709ed31d0c36d48bd9cf20a7473648bb9fb618c486f48b78d620a32459c63120b122b60dd81bf1157116c454c6390461228e35b84b8913f1aa425c4577839615da44acf5b2169224e35690b2911b1a6c81746dd8dba3dfa445c47b20e9217e02e885e910711d48374881829a40e243fc77f202521363408ff4848f188c7b84237846e091a126c2370499092e11b824a891f11cc247427587863da211cc23904e909be11c826e894f11d42534271847209c241bc84d106d202e426880a8fff21343ff47f3909a1fca41dc88d107521c6446888a907f223443847f1911a1fc23e9c83f0fa51efe44187be90c722a4431481d915220723eec8a90fb920b6459882c8fbf22ec3ef47bd91761ef20a4c8bb02911b8645e86e08bfb22f42fe4831917a20c243ec8a3115921a645588688f6722dc3d946e1913e1b82326c8950c9920f6449864c8bfb21f42fe483b910217f23efc87f0bf9104e41e84128f7b20ec20941498fbe0522002c7bd00091eee3dd80048f671ecc00247bf8f7e0012873c61f20350dee0fa837aa10301748404291847a0a42828c23b20a14036240900c8f1b01743c64031806a00c23dcc47b0f713de622a8f789f6f11ec7db4fc988f63f227e2c0691f890b6611f82d8851b08f4146428b847a0a2a133c23b04cd099611d826484c308ec13042638476098a144c23d0511126623d8498893f11ec24f44b988fa12e219ec241067915d6240857484bf08ec12f449b88f6126a2a5c6b30a953e6e0388f9a9f6b11ec7da4f6b8c423daa872c41f083a0eda871c0230cba0a32870c19900450c06084802285f70bec20c8300a1bf180c2a450dd8e5a1d1a86dc15903f5436608c813e877b13a423e85a10779411620d84152089435e02084f4a13b17fc3018544a0131a1484e4f4f88b23d3a147c2b100c608f480486b106220c5c14750d5867e060a40dc83f1035434e0a580f90046038c31190d18a1214ba147c28f219f0e5c21050cd8a0a14ba865c63520b143263568774a18f1b8c78c47b58d2e1ed2862c23d052208aa861c6090b79430631a85b6874708f41d186b5051542fe31c90bd8a0a150a82ac62320a9229611e88a4a17715ec85cc88710db22ec43650b79ece118a85acfd90c16054c2ba50b39ff21dd284cc239060e09c2246c473091909ce11c8272a0fb10f4210502f84724264183907c876701b411e83b3205d070611e81c0a123047c01141c187420702847c6892121229635a908e913b1f4c44e86c48b5b07bc45245a78b5a169a833c06f20cd16c629e860a8a9711f403785b10971151e2a386070a951f5645b87d4874b07b41d250b18a0a167a857c1f1114b00f405447238e46206c41f88a4a0ff1a0483f449d88f6011c24e4839917a20e420950ad81da05fa323c7490ee90d261a4857902d9129632384a4a15700f405250a9847a0702853c67f0e863fca852c47b093922e635386d690a3182430385b28103214445c805d01011f9622983b5082e11c22bbc0370aee051c2468197109e22dc3f2509d88f6011c84e43a58b4a0e940de436386c60d5c21050a38a0a1522850c7510eed427e8129034a0cf1aa423e84e720cd217e23a838b20de420440cc81910bd4276292849aa137148c28f860a8b4f169c3054fc788fa1a9c2738fc6a133) (ReplayFast.packedGroup 6 0x92a985c3fb0579204e33d8812a29719ec01c914aa613029405381f5057d09c602e8270902700e4409488d80ba22328a5cb830696452a983c0390cf63f923c8c0170f21204e24588131fc909c635182708e7f1cfc39949d9a60e27140b089d8a60f05a40b189c0a60b21643e98000a6031a140239300a607058c12553018a4a127a97fc6e30e821cca97cc04525f14b9633e92e4a5fb1a1424b52fb83c6028a97cc68705ea098a79ecf3d1fc94bde02180eea5eb429c3d3480f8cf600e44078fe4a5e7011c29452f1809606125d2c2df052e2e92977c66d053e1b12976cf2f08cd458e0389162a5d7209442340278992009a974c81309154b9e23e8542a5cb1d1436b4a07946a277c0668a06a5c7046409e52e187f20af296fc6ab0dad0ace35582b30dad4afe02492be913b014c44e489b913642d296ec6e3201d4b6e12c82f6a5b3445424550058916401403e52d78c56102a96ac6ab05194b4e23e854ca5a3027c36984f8a59f112c23344e389ca138c1604221831a08828c2c6b700e24612966c0cd04154b2e13b83f305891bfe37f870b0cd5283e50885d3141d4426254812722111ba6374860aa59308fc11e831ca58f184c8e252c59f12010c93552c3835a06cc01152c18bea16e295fc36f24f94af616a8322a57711ec23f8528a5731c2437e866aa56f1d843b1866a8eb31da43ac8796a56b116c31b81b5045d4ace3148cc4a563196c3278764a55f3e243128443042e010c24f90210e121e9a956c45b034208aa955c637034608b2954c637034608ba953c45b036208aa952c61325294a8e282929b0a514a863099295253f3e4c31f529d8436451c296529b8d12451c852929981d2086a400c6090c0e16da205c22505d7200431f42e585d6102c17252978c6a430c2a65295885e030c10552938c562e02948c4570f614a3e13b8320a51b044c25a8546a51709f41dd5289810a0502943c59b0a894a162b685c70afd4a0e4218464a4d71894935482387b2208a940c427245949fe04d8142a4fb1a2c133527b8c4a3d2a192c3f304fa0af2190c325083a0c82926c43b249949e608c872d064549de3878528a4eb3f642ba4c5587b20f3c62a5273834e07fa938c68304cd475e1ec91d6a4df187c7a5526d81c63e22935c443042d49a60718214a4cf1ad4145526582de498e2b88156a4c311547bb525f896a416292ec0690511496e16586f5019a0b9a92cd0a90a8d495e3af86bf0f3549560b881790045494e90e879aa4a310ac12283dd06a5493e28680baa49b05dc109524b8d0e098a924c4551ee93fe632d8ff8a48f187c7ed524584f20a0c20052438dea3342920c74f0ae948fe3a89194a47b10241c6523b80da0a22130c68704c148e6208834ea46f1ab4399523584c248ce34586870f4d48c60718f9090530d4441c8828a45f17542bf522d85960b9a915c5050a51208e3af8427243e210c232840f081a0b9c1a8882d1045487e410882b243d48a639681190a91489e241922582b215f2911c4b70a8d48862b685c50b29487e173841106a148763e488b4a4071434901521b8506410a380c70d0e0219aa90cc08f0285485e1349214a247114c891521582320c72909c3b5076e06a4449521187de11c2907c24f06660dc28f3c43f01c2084c0b781750106026c80c91e6a41b186c322520581ba4812905c3d508c948261278370a40f1aac36a520581a2008a901c10d0175480612782bca3ff0cc41ba51fd8c0e14ba8fdc685214909d6418876d04e947e63e48872a3ef187c7d38217008603540b78022844f113c31681950eda089c1c891f5906a20128f9c6b1051547c630f8216a3d710fc8f551ef852e3a523ffc7ff10e547b642588b4a3d7187c8d751e98baa2c728f3c0e104260bf417b817523c5479617b91e38d0e09928f0c3fb011207fa8efc24f23b647763ce82f8a3b7093c1b951d981c23e228ebc75f0f2d4756259866aa3a709ac1c751d18bce3f6a8e7c0690045473638991cb81ca0bf28e4c6331e8146de22e91b6a38f3f643b251c582be08228e1c3792383107c17c51bf8c3e44128dec18f072146ee2158615019a46e60b4820ca36f045482451b5822a0c8a8d9c6ab051546c63e1879aa35f038410c51ad8fee1fb28d5c45307d23c9a8d4c04904bd469e0c48767077146965a980cd15ad468e13b831ca3431a0c130519f8c3e08628cec1e32081466e01f8262a1df13ac87751998296079c02181828423010c0c282110c153cde0338f36a32f1d94198907ca32b053419e5193a2ee1082837c06920dd464621f8184a31f18dc11740818ab202028c6c04502852e0e2bc8b82916f01a445b481f9072207c173518b808a098a040c0810915435633d90d4a31318dc11851878e9a0cf2841c04321054616346804d2289460e03683a121294606024868b06de09928bfc047093145f6346804d093d45ee2298f74913b1a5c267802b0ce222728bcc2d9084145de37582d8a2eb053c2ba51738cc219443b241c18556070244ec89d00f945c6346804d2149166e2cd85970c15451e0258f3e90d3138c85242af855e451a2d8c5370b611f3e43487cea00319fc36a469b8cf6122a013c69b004e04cc800516f8a0e1bba8b6c331077145ae0a5822ea2d3011c87651678d52459627386d8a2c71adc146516180c602a28afc1eb1fc545763458264a2b7))) (q (ReplayFast.packedGroup 6 0x519e0c58de8a8cb00f41b85463a8c60f841e68bb8a8c72a6c1e58a76a8c30ccc0a58370a8bf107c1bc544d884e5132a2ec2cf087a1c443d3836705f1516e420846a9f4b1cb47d24b5196a24d0c5c9545988360ccc37dc41104611be685b82048c931bec32486f8a8af1c44992536788724d9c1b85455849e0beaa29c1990821514637882e6a89f1c4c17d52238e62008c8489222a89b0dc4210824305920b82a25c2d70ddd51269e285b4a88f1af43cd5427a4f6509aa22d2eb2501510e2f49441895213daa1fd3f5263550f63cf8f5b256d50ee12a8370a8731bc43ce82e3286f090c1b954358f3a0dd2a13d4270f6150c630b93a0a84f509c1f69434a85303d46bc5427a8620f04a14943719422ce46118447268a3d9ca13543788720b3c388915505f202f41b387a716721834214820b1ece4dd2a14d43107824ea4a1b9429285950dea1883c1167211ac21488430fee4c6c67687110c4233d430b820b017a4332a1ad43106622ce421494351e9e308c67a93430fee210c234846b08960f8c5cf8be704ee4c9aa1acb39286a313c6118cf50c2e1ff2a1acb3908521c446278cf50892185c23488430fee4c6c1058ced017a50ce31090cca86332841e78e28a85f05e41b8542d88c64d142148aeca853210c3fb9428a85710a498d54299672509e611934319e950965d580fd1691508e16a8420a84312a42a3541f834e12bc2dc541d8a8e42a419354198c721cb4a0c541b87c611aaa0cc1272145505e12093c8a82b068c9a051fd8bfe47f2744cf2d104e3a2441c50e1833e4382a09c05f014d411e21c842106e2096480c44118246411a1c7c411060a0e3aa08c451044942460929090a81f0ccc7a641218bd207fa08dc1210235503612c817906ed4a660bd9298a8170afc03182c6a81303f42289382a80f367492e8e1ea80b20943fd54038c0e4ddaa00c2591f994ffe81a80070ef94ff60b9817b00454fee797821ea7f30f941e78a9aa7ef1d5c3cb53f59ece11a29f9c1a126814fc67978468a7df112c1f292ed26654e1e3699386a7db0f8c1f28a76a7d711242258b5ea7d34b0c11753e78dc60be29f2c0bd25014f8e0c781daa15b010c85653e18c4643329efc6b1047a4f7633593db85a610829ecc26b07963a3a9ebc41f0832041a55fcabf032a29aa9eac41f08320dca08dc11b00454f4e0b88022a5a711fc96953d1953632740c68b70a79f0cd43aa53cd86e60dd40248262a7971f1442347f18fe22122377c50b0ddd4f2619980229d130c241c2821e8d271a4c74453c782e6008a9e2c6090a854f0e0228378a7830c7c9db8322a77f141c28482d8820f3dbc0838420a77b112c2238b70a777011482653a988924ea29dcc06911494ede0349094a76b086410b80430ef94ece7b3846aa763366c9d7cbc51872321492e8f469c4f388c713877f1c494eb66bc812f1b354eae7eb90351ec54ea62238c30a74f02c47b153a5866a10829d1c195043d4e86597931b19c94e7e329864f0ef54e7619a8378a7374d9c1bc539988423dbc169866aa5cf11fc973538b88724e2a9cbd2ed1fa94e56023849ea727346470e939180c60a227a8c2cf08723d4417b430b88220c2a9c7c0b705b14e3612c82faa7170be49c4c35508414e1e13b80a105894e16169916ea70718b41125381889608929bfc43f01da0bf29bec0fd0316087a9bdc45b08414de6127932506e14dde16986eea6eb0f042355373832a4dc63168222a6df095c163536da27e098c01f84fea6d70f8423553698662476a9b3c41f05fd4d9639287290cd54d8e21d8216a6c3093c163535f8c6a15229aec43904b64cfe16782f88e4f1c9c395866aa53b188c94e40818abe02028f3d33f23cd1ed625e87b4806712f401952ef8d324bba917c60f245d3a262698e88a0f7131c83d50558012415294dc689253543c628290f0a65318a4994530d8cf24c32192c08906494d6e0889288844318b411051c5885a47128edc43923b52276152889c954f17745535359885e4b329abc63121454bfe30d90cc8d3700e434d51af8d5a4bfa5c1c03717054676030919c9dcb10fc8d7488380b6220a3c5c45720911e163c5877f0f0e1e1477253418c724d02841c68721054c561af9314a6271a24989513f809a44fa451c071114541460269050a6ab110c3d387150e06182c2b7866aa6a7115c954535184f63e1291cd23905c14b3630c92cca69f18642338f6725994d36309842d0bc218fc7c992c6a6973ed480482f6a693086496280f2a68f09dc8215345884e118a94dc4970c464a6a9a1c61725294c6e30c931aa68311740938232a1e343c429551f7887e47da99fc0e124994cf613d872b1f094cee0c58f1ca67318a4309863ea66f0f942355103836a440a7e7cfcf04454cd620e841505f14cce316818d04454cc608b813aa65f1414310871b0a5d4cb631c932b822e08c2994c5c11ea5468e22c91a2a64f068422d83b4a64b107c20b824f05f1473e18f83230162473a8e0c43923820dca991c06920614c5e98b8548a643012c8fd531f8c46086298ed1710a594c6e062820aa63317546535317a06a01ac2a15083808a0bd413343958a3a14843054393872a10341c94291852208ba03fc043041e01fc8415315829a461a86acfb321a94c4e025849e90d31a04434531180c2052c0f181bea61f16843bc530d8696) (q (ReplayFast.packedGroup 6 0x12ec40888131142370c32484ed0e763722265c28b12ea25dc21c864b049e4cfc17c841d05a6132c823827f256d5306a60864b29c60fac9d483c11e9a2ce421490b71565538e095828b0c96538c3d854c182560a2c7a6864b049e10e45508b1519764ec465a85db0c2e53043fc87ef0ab2331ca2a94e305f2407c1e083eb083a001c0ed8c850312062c84f8b7ca9c7093c21c945728aa0dc4a70c043203d537e3b694d78ada3f3e3168fcea7632a849d88b14a35b46b40f054318c2e535a559c42928622acaa6ed035000e3f32325c64b0e22536e14587b0a7db2a84a6d8b148c974fb421c864b298b189493583690f4d192e7a693ed078210e4a62864b1ed61e9c71b860d08d6210c42287f70fde2acc5708b2f14be176c03b8e2f1a3207842fa84ef0af238aa325c28b27da3d34201837d1c6610e416d833f02560da43b0876306ce36fc70680350cea09344068811102e228432586f78e6a1ec2325ce331c1a19d417c82d305f60b6c32486f70a1e192c36f901f1c6a003c01d900f1a32387414b805104e553167a693ed051604ac5e28aa1162a01dc68c94db1ed632d40628cbb1af205849d3803b298a36faa6dc3691b7e4ec60b08cbaa75f32145e28c39275e4ec47a380fd05122df49d0c19f1d1547be9d08e7923de350a9d0cd35053e0a947364ab388524e84104931b02c22acaa31d46329862f12a6cc6170852535e0b08208a9ab1cc484a831ca99f0a2c66454c7834a486a1aec41f06ba0be29f6c28b1c523d347f0d3ed178a0f9c5504f4d85162d26a138cc8825b04b469e428b88720a2c1fa8b4908e130c615f82bd0d9602925a4c3f50872106c20e91de85172f9c1458b4908aa0b3c9c587050e2e1eac1f48f4d06aa0cd46188ff31fc23f9a618c28b169211541678f5107ee04ac18f902b00d24e9ca638d1896932f9c14583e907ee534c14594cf07d20fdc21c88a718622d243ce8355007a517ca6654d384d2531c9c94c318516533c1f483f7114e2d2412c803b05f5229e68c88a700ee2a225a4c28b07d20fdc095913b014640945a4435588720d546184d359a560a6469a54d182c24a12a67c46f05173de414554cd88720964a4c54cb87a62ee2a64c00f004205faa63c07715895316009817ea9870f441f38a9aa9371ac4399428b887252441455391a7b61cca145c28b173d36c6008828885170a2c8d58ca085172f9c1be828b2935312e1e88e28851709a47cd828b23e6499c92e828927221aac0368db101fa312aa50c6a729421ddaa60c0c5040d52fe30394bd81aa02eaa5dc4111d1552e62558546a96b1c04a59c6ef0cd552c62828da0a9372f9c7a38c4ea8cf15b47e7542586620ed29eec0790bc6077a618c2ef08412d269ee8b4918622a24a338b5e96932d2402f8d9b284a03f47a38b70a7bb018403393dc9693229c53b8bb928ce2d229eed3dd114e50946cd48a79e8e229c54d547b845e019c1185465887205ec0738212a8c3028c9d3803d0425501e70e8d9b060e38d29eecbab114e2a229d5cd19026635e284fd09f04554e9e01d80a29adb10441154d059a0a04cc6b652978bfe180c2a65151887252c2625cbab18620f4475b876d252e312a818c76d1d6d3406682812f1a013f5e282854c9b633414a0382a71b613696364866a9b473f5c81a82fc9b4312a46cfc6350a85365620f82f6899745441279047087211c461c84cb058e1aac7d6806900da08aca3244cb887211c46429151049e411c61c897512ee04ac03184cb1542367c5be93ab01fa062c6ca94610371367e8128da1049e10e4a30949b0c6e367c1184da1849e10e401e803b28f5367e9619019274d132e82380632062454415a8f9b087211c46428c39025602540508cab29662df49d580fd1b3e36946d18d9d0706132c6ca81eb1b414546823843908e230e44bb812b178a38a49ee8331084245441dc86b5051a01a495394659b3603f45be51519c524f74198806d051a1aac71882a3054e383468c825922a251929eec26905164e4c35582a71c61411e21c8471187225d44bb9047049e0afca5a8c8506620edc8ed86a70e9219fc9ee54b5887211c4a5a8aa107a638a2a5bc03b014952d621c84711872411c12782bd0256025404494b316fa4eac79d54b392ea25dca295047887211c44bb812b178a3d1c7148e1d190a0a6c19883b51a320184a32819b208d512631a9448a963096c33f8372a95f1ad4a56c069051952ae02f80a72953002409454a78aea182a68acd1505420a6c7054d159a2e0a5468a54a5a94a0a7414d8d22a94b388c1538d16a9471ffc94254a18ca61b5a1adc35b0841527e41887f4a8cb10e40309465014552760d0949d264d514e31c822f28a608c2a4ec3b90d6a0a34034822aa8cb0964a32549b80c206faa4cc03b05ed411e21c8421208e05e480c549784b64702a4ac3d1280d524e43687eca923115c238548f80c6447aa46c0632129522e35287329b5f363c6a0812d1b5d522616382bf2063018c818548787ca38a2a42c6bd19bd520e1678fa4a90311747a6535d8e1a4d727d2c45d1f4951fe07382f69ea7171c7a9547d831208baa3dcf63083e0dc2a3cc0790bc60782a35d1f328d551de1d191f31f360a2492e947580da4a5aa39c007051151c607693e0a8df40bc2da546da4ce3e6c144806d0b7151ae7cd925d0a8d51a622383cd08cd) (ReplayFast.packedGroup 6 0xdca97bd2f729f5549e01e82bcaa4b004400380f2aa47007400780ee95132a24210542f84aa50baa0ed04d01de507400e9392aa431b1c25584f899ab10ec66a551fa84e547601f8370aa371bd47214cd582ee53ec9264aa99552178c2ed8cd495532ae42ec8aa8a8c7518c7144fe3a0ca3f8a9fcd51b27f23212a8dccc9079a2b12a8cc30d2a2f10c477a55158e5a428aa89d3a50cd5544616a80d721d5543e2238462aa1b03cc10d54ef958601dc5f254d5895251be31a946e9733063c0c58b98a4b3496419053c3914e010c9e14837906e22d2a69c2d5249d521e11f823d063d5116141921b00ce0c8269ad0911a6950ee7588e7505be3632a16d1f50719509e1b894f904c54fb613d8320a7271cbc398866aa5d306c40d58022a37b049c9a090d594be01b418e4d3586424af41418022974f010c02283769513107c16a80ef008650ea52fd4d50645229e82680ef00220b54a6a92bc8d331ac484a430d80420c3434c833107d210f4453862524d63e241b487a71c6e1294210839f0f6238e43a2877f1c61229e21e8021061a1a641f487b114be35e457094ed0e1e0d9c7198e0d05be229a52fc30d0d320fa4095802107d60fb43d8843d01ea4ebca768d1927da2e9c5448a5f0ffa185c5ed80771571301601586210a1e1e9c71b85250cf238ac26a92e904952bb669a8d22914f00846028aec8d33229c01087b10d323e2481dcd7915c23416310870f21991a6618688a71a0a1ec421e802102561a6481d926b258a0da4a76877d0262366a81dc43d23791a66186903b114e34143d88735052610f468c82b1056e0aec01d8e1d1c1a38c434c939324d60da40b994ed255e38ac26990b521aa22629c9c021061a229c68287b1087a04ac8dec0f529da0da48bbd1bd1b7d40ee4538d05284d229e18683f707ea229c03a9393175732845f3826b189d229e5f394d3114d2a265d58a8895c340ec57680c51821214e05b91768ac7214c2b14a5f94be01dc570542788060c329d7d3a7007600440774ba794fe01dc5d34d05861a509c1fc93ae9a0334040988d04a6fb5114a84503b818640ea94cc62308764a628decb39158a058467a4f4d8de253ba1c4c76d23790c369be830d0c4a10ec010926b1f124b140b983890662116c95a8f6f0842129405987a705b21d84331865900461dd40d883b887133d341868f89017a49ac0ac927b290e10ec627937505963324213950927f2210c42287bd0fde1f0ca168757158a328467a85db03b60e243cb550b8ae2182aa48c43b02f650eaa43d49126f91bee31c8f5b0df54df69be8b49158a521c6645509884e11a29becb9f189e0c3493581590c4a3d2c5628cf50bb646ac650937d07a6062c3f581daaa0f18d47eb55059e5a209c10f8309031209a41da537d98623cb49be8b9eaa072014a80c7ef03b553fe95a85eea78f10ec311912f048e41549e39362a9fb1d5c0ac9284a3ab15242a3850b23a9264e4c88993004505261978148a9230c3421d9490a9f753e48c58370a9f30dc43458374a8b318e4a2c54f780de06fa408c5050a921c94408537b86624deaa16c821285a1ef2a7ac7ef29e7076ca78c15924d553be1b9842104860b2417154678c5a171ca3344cb8a0a132a9e6c3730d0e4f329dfd3bf08414df69be8ca0a9db188438787a6a9d7501417354e9836a5092a73c0670371538e1f3807703c1513616582e0a85b0ca4a1b82e0a7630af416386ab1f592d4602f80a2954343342948a6b808e4132455c63704650c3659c843d061a00840958c4f180a030c5a488ab199211245a8833114d650b46bd8d9d29c6210c826845b1042010ca264a6b99920f9456248ab989e10bc07d80fd1542112453588ab16a3030c9fc881294d729ac5a88f67266d2a8655093b119762df42ed94310c723a2c3fc823103121fbc22d81db07a63212602c021189e301460c94270852112453f94e588d23d9ca1854e39af63674a6dd035000e4132a67c4a911295306289869a975701dc5d554a588ae08c2a4ad1630a8d502e31c90a29e4f115c793430d886252441865375889a32829b4c6391e810c367a68c4f18621eac5cf8b3901fa0b2c21780c319fa33d49a187f50ff6209c412830d0e6e0b9a856c76d0ada17140ca8594a08f1ad43bb4f4d8042308a74ac4571ee934ee13594949a6f0a8c74a4d2983420cc4a1294af077130c62288b9e95672ce40618c22914334dc69482a31a7520462a487290cd61bfc265c6890a510a2ea528d1b1c3e0a7c72040218042132c14584390c4a1e9c325c7110f61192606a940b0045132e0108f2329b61d8c010864b0e225154073849f0c96093c388873505260b6c19f8e331c1a38ac33a823710222284289864880432ce4265864b08720b3c12782f7299e00847b58f4d15661fdc4219375049e476c1bb83331861132ea67842900423dac7a684cb0c9530c6021817e89972acc3fb884308d611a41e09369275100863ce84390c96093c99f84cb00420fac9d483c128aa02f44bbc813167122c64588844902710a423388430fee082c30b8cf4804310e4325824f267e5304095828b1e9a1ec43b18761049e10e4a2b945506e20be407590ad047e0b4c0108013256e30c4364900f2251132e21c864b049e4cfca60850f05163d3414982db067e2a8465d93b10bb6132c1b48dcb1b76371c33a85f5046e)))) (q (q (ReplayFast.packedGroup 6 0xb048be84fe9b1f363c16f8e76abcb17544f84a9f8bc22a7aaf1d2ed04492dae22892d696832d041e88b6aa633177498c55e18aae2f2a8e9c44d23a5282e2ea8a0aabbf03840a14a9f8baa2a7aaeec62b0896102aaedc6090a99374e0e98d4103a2374a55bc5d5156d57662f08798abaf18a47e941d39d5a34f40e98dce94430f4c51055d5822e4aaaae9c117255957469ac8f672a11573e33386550ec9573604d8140ab97116c99655c988962e7a966c0cd0dea4b32130d13f04c2417c29655c7a5621ccaae2c2850e620c8281ecff30d4a40f2ae1c75f2ae957062e8818d2a064cca1a1c3430f354cae31c84572655485613b9214ab7f069414183baa9cf417c8d48212a7a310841cb831c957f2afc9e84791aae61e4433554a980be52a40525193a0a2099c3438528973356e4a734abf97322afa5dcc019066e464a1e5c3cb17722ed41e18bc4a8ff0944a3f55bd81ce56ce0ba821287570eacad955bb807e028aadcc019002604a23c8c791003a04a2adbc53f09e956d615f82bd01421b52ad9c1512b5d56c61fc8255012a0af2ad7c75106792a262278a88ab5b049419051b9885a46e2acdd26b02de566c95651b98c2e46e2185c26b07a20c2c8e9559d8c4605d4ace537383364dcaa3ec63928f956ae0d3805f03fd4fa631b93e8ab5301b47d555a788ae4092597c15f165d569605e8f88ab47091470655a1865655d2acfc42506a156760748214ab374b1408d5599836a4d02acbc4b500e556567c492c526921df495e53a188224e8401155938ada12142bd559182c64a12ac7c44f19415636165842b0f79562e389937eab13142c38e5587878e0d42ac2c0090032060aac1d26b258a060aac0cff90ec955fe31c8f6f0c46091c2828f610df555f61eb93b3238955ae128956aaaf71104210557982a6182aabbc6890ec936963678da4aaeb10b418f903aaae7006c00a8128aae31db42e28796aadf0f1c1c8556d8d7601d416053e38ba24f8aab5c0eb05ed55a63a985710679559e1e1950eaacb110438d830d1ed55466ab2951918bd55961ec83c91909558e19c83b6869f0cac1a750df8bfe437aab0c5730ea9557e2b98156aabb0cec210555b8032002c0785559803203c2908c4532421555e42187f7207633d2aaac6d30bd2554e25484fca87f10a4a1f55518e220be2597c163165d553e7b3903aaa9b0f5c85b91c4aa9708ec11e82be863f05a418f5549830205846e05547807603c27bbc4571eed551619b83b8aa87111c6505541831a076a409c4470792204a97bc2bf25ee0b12a9fc6f10e7954f6345804504cd54ee21b847097b71de41938eb68ebb1d243bb475b8ebe2f6a326c75b0eba1932a9cc1692a6f1d7c1a855358c421c3c2828aa0aa5b17148eb5519879e315aa82c41504614b369169405259954063a492b10eed53be0c08dbe86830d041705463a346107c9a3541d8e5a4a3a9e1d5010ff14ebe1ec8466a6e70cdc9a348538626214a97bc03f24f94bce17b91438d0e450a8fac337084145de022868304c9450e01f8264a1631144a82503b885a185c0b48208980b113c9b94b498fee0822570c04d22852a260ca862d072247d411147c1817a14b21e5c3cb18ae0f5464243cb878a0f2c62f431f9f1a0d42186c2fd05f201148ae402182560084186843d063e0cc422c87c10c4a49ac21082d526922a241f4836916912a260958021087a1f04312830d063e1164198842105aa4d249358173210e3dbc9628a8923562b845a4d4ed0f612b8622c833104ee0edc3ce92bb2a592a263e0831f24f646ac5444ab380860de23e0c7c1063e46ac3d84a899fc238a24bbc04500860dc23e0c02120761f0421e812b004203d4a76836912ee45da3e0c30d063e00840958a891a0a04ac010830d063e1f04544c459066210f454492f692ef1eac5a4431f861a3e7418f48e78b3e38ba42ccca1064f1db467c431f863e1ec41938d05064e3e2401087c195c235e2193c31f0f620c9c18f93f910b21f041868021258a49ac312843d025638a41b487a729da1d043be83211b360ac4453c1311a31216605e8327063e4fe442c93bd12ed216618f8cc88f830c7c193840328c50c7e18f80211f122acc6bc431f861a1eac22a8327087a008419f812b2a320fd418f862524d64b147b7836902e60d941ab87a7084238dc70682d50cf24d2467e850f0a4a157c71580390d3621643e0824b061a04ac4538d19026201dc6cd88e72121229e9d3805f00c6496488b8fe6863f0084a8c83f5061a1eac22a8327087a0cfc09580f52a464ebc31088a70f4e4be438a93c31a3238347b7841f066a53bc6029393063e1afc96f8e30914f008418684552a320fd409580f50c4214143ce92f3114d0c9e5a48ca100420fdc21e830d24c20c9c93d90b1156635ea858c3d117cd0c9e5a4830d08aa0fdc21e9261025649ec01080f50c424bdc199941d064e001c0bc803b040207dc85881c2a83b04ac010830d087a49ec22a83f724c24bdc19a8f6f01ea1884a91941d0f4e1c549c9541d804204aca91830d0ec64e4a193c12b00420c3421e927b08aa0fdc93092f7066a107c7b780ef0022413419390950c9e5072a11c1c303f14bdea1192f685c7109c171412d9b1a04b46d555338c723d6aa98c42705cd54be003817eaa5b0cc401192b70d5a5112a95c43d001e4adca94c3750092) (q (ReplayFast.packedGroup 6 0x58bc3878746ac7310ecb1bc625276958d633f868306e558ce51e854f148958c607a8e2f275657a2550c621154158be3a290ed0a5158b621e94c4ac574b8431596298896516c112539b954e38ba3e8c7d10da646c49cd55f9963232dc0628a32a5df2ccc2eb8a62a2b7175c6244ee79a720802336ce5f1a4239847108e150cda4bbc015915a9d3710f4a76917d06e538067008ee707163a6aaf9c57b107f20fc424539b8fa21b4c9cd84fd09f21d1c14987352c22011cafc553382c2076aa56c45308aa3e6a9cdc63b0fa21b4c3a385370a7a12a49cd82930e6a5844387877d0d2551c630986110c1e2c8a9cdc255058e0b04af9804b087a1e8c3ce94a706f1274e026939a9187172c2ea8b9091832ebc5b58b4c8fa323044e987d10e221d1c21c871120521e9c3b087630d8e0d744619471295a02c491580f0a95b10e417e9155083a0b4c9cc95330f2151c621c847b2732107417c823b2969230e21c90290f4e0d743b087630c7651c424f84f726c63d2c1b785ef05f218d420e88c286bb10e41ae48c3a5ce4e62460c9d30fa240a4b14904d118213e421e96110f4e43343b1849e9183274cb1487d10e8a1b1c36687ab209a4eac81490cd093e13dc8a7843d0f4e1d8446085e921f658ac4618331284e079c1dc83bb08b252b2b15c3ed11874edc5d248c18c7617bc31a92e71e3219ac46688c11ede231c46188cb088a4d3e217934eac5310ec4e987d1205218ec10c8f4b0efa14146d096278bde58524cec5cb0baa2672b12c5cb0baa33ca8d8c7110e8d291e31f91b11111274e3e88a47001a001c007962509f2011c025804d0f56274c1bb879d0e8d274e1e0843d09fa16fc07d874727561e741bc832906620cd420192b90bd21de435c8289024e274c30989e593ee577451949d393a6279411389daac4b1f4481487450d8e5894a259622ac4b40a400486391e32588e006800f2c3f10f4751d2b70f4d291e814817b26c51f463e896171d4612a429e8537087a291c3a387110e121e8c3ce870f04c6529c9e6849f06f207cc27f4a478a6e1d1427390932c363f34523536da1c208a47b74e939cee3a4c14b8d408fa3585c0bc8025038a3a8c254853d0a6e1cd421e961f0e8e1c4438487a30f3a1c3c07a94a7279a0de41f6936d21521f42b10c6130c1e278ab0fd61702f2002c75184a9095601ac29b847d0e8a139c849961b040207e41f681c304525864b0ec0f5148f38bc68c8d790266291ab0dc6210a515866006825927160b4c95b91c2a94f0ccca535617895218ec8399615956e38bab08c7090e1e127a96cc5130ce64b62a53c335294d3a8e93d863b20e63a8a7dbc43b282e0dd41b9823b27f93a8e751843b2c221d1c27f8fb70d0a127c2928218ac2312a429e85370e8a5842b09c6230a51584621d92750c4a05cc9b14ea38c7641cc94c817b087658443a384ff1d46084ab08c00b087612a429e85370e8a49d6b07862524ea1e9ab07c6250c155836a0389470a9e2512b05c18905d5582622882eaac0f08ec11e82c29183232c1f288c085231ad41d98290abef08ecafb55f99af21a4c27095f892ef03d47188d791a32137c0998a068d2738c46bc8e350d2638aa494c97701ed243e48795dd12515816443888f0fee212c2358b77169e4d64567560381be008ab00c4032bff30ac59f8e28abfb1a1c8cd51538666454aafdc2fb05f2407c20f8976804f38f468d8e45004e35eaafcce351a32009c71640098012001c0944ba585f6383470e8e331af2346428b8ba4994b155c652539988724e6252ed5f90bbe174c52e55f98bc2296268acd151c512d0e6158ec91d26350426f8b42aabf08040ff817103854f4e0cd955ea3d31fdc10549838bba17544c14cd38bba172c2ea8cd29fff17748f4429d9cbe388414e8e3e9ccb010c9e94d3bab6234ec07b4b6d954e06f472a8e4b1cbe37c47328d2109822db47ff55f7847a0af2afad07302863a8c27c55e78da6579c27f84fd1f3645f41f582c6a72b4c4c1b951c38872470a9c4c14f0b612ace55980f696870a7c5a14ea38d0a4e5274ec03d27a602a2746c33306f1360601e8378979738cc70e8e0d1c5634642688513052e2f2a5a0c143272a13da59fcb4107c60f3c59f4b6f9c6638ac2898b6e8067392c7108e551b0201740194e738892574255bc5e1156d33fe097813119fd39c6032803f014d39be5238e2e914f229c6cd42eb8c560bac1114ab78b962ada699c03f282534b602e907a86c30d849c44a7183f20d940ff48a194e20f3c53942a59a6639bc6968299054a2282737cd33054e0a744504d2d9a5a0a7c7374d339a6639c414a82a1114139c674e82971a9934ce7418e73053634ca69cc17902e210424fdc55d0a9e27ea698ce8d1a620a641528d389a6334c414f8e709d1b3a346b182971d4529d62f085dd14e94e6e21c804700964e6aaf9c3f9056217bc27f55f1883e10641bc47d19c3a38d46bc8d190d3a04cc3e84cb98b96175465c545b9e5a516aaf7c4b90cb615d2a2fd01f05f60be4021945eabdb019c0349424abd70a5470648b1916211aa9e4cf6f27921082523ca47095257a62ea85dd146d4b862f085d514d130ae61592d69a77093c9704c2babba11442278c2a96df2d6c5b78d3b16894c7e071931e9137350426a8eba8fa3014425d84e709c201ec7188e2b0fa20a7c44d55e78da6) (ReplayFast.packedGroup 6 0x18e4019963b174a50f43008625213a451423e825b26ca533c9e747d185421d0c09687410e521c9427f84fd0a6a4b4c31c843913da2e94a1e86210fa14b4e21c89ed0c723a8c93a50c59a8e13046a44fa59db2130c76e49d393a61262793c66b05a652d22a5c4392bf50a9e38884390d5215244f686030a162e92150c0330a8e04b438880330c721524301850b229e1c4421c874713da1aa4a1e41c18c9e12e2096c0330c760a849ce945f03823c9c31d803305424e743a086390a92182496985470f3a04b411e86b700e2431495c854b279d04b60e0863b00660a849ce86390e82428c3a282c5025907060198639294a0a843a090a30c764e742a4850d0a16180c2a387450f3a587421e863921464b4c93d82a71f4a0c849a0845d2592107c0e0807127fa0de2153c2a705b24dec20182c106ca0954a86539d8e8218e485192d30e8a52e4af0939d09fe1d042a390730e82151c956930f0c72152430492d30f3a4f3c95c8231047636ba9cec79d2739578631c87412972428c96985470e8a1e749ce84ff20e607b4745539d887a58448be800d00964e7495c54cf8a9608b28c1c42f0411453e21e87a68a3314647154ec98a1a15126d7c41b082a0dca507c33526c91bbe0bb8200854f3e6c88188a2825b58f401986ef1f3a03d41539319141e04b41f18ee68ddf00cc93d8f9d054e29d455b828b220651b2153cec91d5a350475d82a709b22f42150c6ef00660a84afb8daf0e861cb43948725058a4dbc31c943d174a180484e847d00e2403c86283b3279d36be37782a12bee18e401985490a8e1d1c301850b0d522e9621e95e085430a8439287290e5a1d0c3778639006627943128621213a03d48b18d01140f0a2c4ff49e5887a3d6c3d387630ec250f480788c5851624aa150c639006615242a387470c06142c35486ef0c7200cc21e89e52c461e9c8a78763287a1b6425484e7133a0a846d788c48ddf1bbc31d962d0066281ca2f963b2c61281e01986391d1610f4503850520b21884a6794ec940f58b40198639140e0fe431d843d0dde1c943948f9d01ea579c9d5907311aa4274af04a0780661bbc39487432c5a5864b1d8e8b140e460c8b88ba4ac7710f439287290a0a1884a76961b0996588c8525619887a18e4a5282311d16106c22d9183080607b495581e509fa13fc29a913f174a0de431088948ddf58b40198639214603d431c803304621074377843d0a92151c3a393ab0c061aa446a95e1a87a1e9aa2fc5f5255617b2538cfd108d5279685185490a8e142c28686a92c4603ca019c7ab006525de0a7817e8fa345f48e040338fa200cc3a1897726c222dc1458741087227b42a087250e5214e4751943d26c210e4a76965513c927b611d964a806725dc21c87d10a821c94394853f0a721cb43a1874101f61cd4a6292752c3613e4a3880332bc253749d580fb14e2271c4f64033887218eca629401083a048c117803303da17d2a00c43905f2500417e4033887253149c58f6f287a451412c82ed275600cc46c9452a28b10e4a2f403384b6096412782ed228a4eac0195275887211ec93a94ed06ce592c95b527588f610e48be82f9203e10740259618954318943d349f9851627e24bbc7ab12ed27969d589fe92ef27943e885410e4a1ca429f85390e5a1d0c3a080fb2c8e56e4ab99275154225da93ac43d2c6e583c93a963b0ade5962b23c43d10a6150429f853926f641bc162828b2cb62a845d296572c8d596e21e96372c1e49ac962957f0902053c114892b2975596627c847b092219aa751d60f0c4a120475149e58f562792b2bd17d09f12796b2b87d10a7e1cb43a1874101f610f4a62953512ef536ca3893ab13ca16fc27e8976acaf1f44429853f0e861d0421e94c52a6a4dec8378ba522fa13e45034033938e00ca5d2c0f505822e92b2acba71f99590e0349642a783107c19893c0ac93155c2ae8b1a938f17742f089c69a63184c30889e0853f3464718829f1c3919b6698866ca57740a495d56418902199c32e87770b651f463d587d0ac5f4ff410b4ee78bba2f423e8d62f08721f443888ee70a0a1884a76961b0a5e1d8c24e536d87da117cb204ee7ac5e1c443e880fb2c9249eca388ee726da29c4af0c5bf13d94db621c811f059e4db48aa4a718872368c004806714e2407a773c63b2c9249ecb17871108721f4408e8ee70bda4aa420e82fd26db0be402280f09dcf58bc38887470c761f44b1796491dce1c447e4863925ce049c7a0925d023a10e471789832bc22f2c0fc825926d9594e21c8259281a0d741b856518eee16f2b27c0bd2c9b10a4105564b847e0be2b24c7d10c7617d471789fb2bd139de308860f19610a867568d41054239da336cd211cbe137c33649edac8a29142a789ed2bba28aab23ce291a3238c415389f89dcf0fe4afb863925ce578477381f7034617b28a9c57122a559162ae855719a158be3e8963b2c5d590e92e911f22d928fe308860f147d590621e862508420d643d3562fac5e1f4493d89771f92281e07a93ab1af238ac68c84d5140d283e50585d5141e28fc73989e2ac7f06a4a1255e18c724b9c69c53c5a78a16f24fdc55d0aae175466649f993f657844fc563d9f6a125c3dc868906ed58ee21e86212a6a53b438792a2ac5f58bca9a962f0c761f442fa9630ac7357a4717562f8fa258e494c85050c46))) (q (ReplayFast.packedGroup 6 0x274c5a196410b92226c4c64b438286399417691c293071a4c3a086ef0e5a0fe41f691f3130e1c9439487430066261407d81170226043429f854110a613f4b1d83f726da51c427e83ed08be0fe41e08b431856260c523964100461a3c0a146ef8d261d0c4c286ef26c222dc14584390e8227b4019810d022624b492a8a0ea2a7111421046ef930e1bbc01986930e86261c4c2853f09fa04343a090e3040205e4b1d80f6a1c7050c01950cb8a0a586a507c43d13da1c943948a0e9dcf1fdcb264e6f8c562d325e5c43d125203dc20d868e930f1a4c39287290e861d040198985021a14e42a08bcb07f2581c9b082c704aa10f47518143130e03da5e5c693130a1504019810d0226045c39287290e5a1d045e583f703e60fb40a1926b08be10f473789ed2716107c176943d06f139be3a0843d0e5a117c29c87250e521d0c429868f01ee586c23d93c88d1f10f4007800d008e011495b868f2a25334e072932e97971a4c4c288b70e860a2c29c8033022e1c94394872d0e8210f45e5961b29da11ec49592b6979703ec2df927b28e223024c3d61b0c4211ecb0f4985828200ca2e4c5c9130e17044c249a18022001c07b45c98b92174c4d04b6f847a438a4cecb19180e4d6465b469380661a4c0a1927b028202c40898b6f07da08040ff817103522f2c282870f2c3611ec732899d1c5d2f2e19880330282044c0a180b1087a04ac49482db0e2227b43a392052c6a11f432e90291682453c36c836f052611f423d96251c2a39547258d21101f014c25e880e96df00cc0a1869316de1414387961b01be1d1c34090a51b4258947174b6f806605040898143087a334c31a8a4725ce2dbc38889ed24092dbe66987ab24f61a4c0198143028202c4a388119022e03ec07b8043008e011410083f928ee2dbc3a29441179638ba5b7c4ff1fce3b9c5b74d3fa16e082a669c7ab0d2600cc0a1927b028202c408b811908be044c07d955f078234fc3a28e6f01ee4e2c1768cd3087a27b48a791c30bfe4b9c7324cd38282045c089955f0cfe1e7c1b481f91c5e070c0a985b11682334a737c00b0086508a69fc7470e2230ae09694712c4a18fc6159604948f05c48a946938c7610f4019814324f6050405880fb022e0464089854b28e21a4c19883ed12521c444f68747148e1b2436991df23b617b4169879f0c6a2e92523c3ed087a0cc4b1a840b0bd206a469f86d8881718ec21e83312c6a1c442df85ed09ce1b1c814828d229e1d8487d8f271f7e1114096840b12491a4e3d5927b0066152ca3881410232045c07d8143016216fc21e845f0d261c4498084a501ee4e947b7800f257254845b746938f5600cc0a08117023249ec2a5947101f616fc3a38693148e17a47e48b6e9a7f18d43548d3b8d4e4f125b7cc2b170e346426a8e2a948f0f043a3863b0a9651c42f6812d09ce40a48a787570d7616fc52346938066050c3d5927b028202c408c81130a961d1c69d9471022e16fc34985e92c7a2dba69dc6c91f5a34ea5b7c14101f630ac5b7469380661d1c3d58141022e046431d927b0a9651c407d85ed0da616fcaff454b8a0a1c3cb0d8621219a1d1c8b485050e8e13b427390290a510a6e69f8e9105363aa2096c62b0c522e72019ce6f006618ec3498743025a152c83985f521964abc27c50cba0e6432c2f74d31a0e617d427c917d272a0dc22a5c12d0d2639bc019863b0e4a1ca43a187410a9641cc2fa909d09f2453cb119020940f14ec4fb863f110a3cb44e88fd5145104b693d86930e8204b42a5c5050e4a1ca421e961b0c4258ec23d84930a5e587c00d89ed01dd096e07e8b6a825b39bc01988a7025a17a4b19412d825a1a4c39680330c76229c3a08a3f1cde16fc29d863f110e1fdca0887290e8617b412d83ed26c2152c4ff917d051613e4038828c8a7718ac4fb425b8c7639bc349874128be17b4019812d114e1c94394872d0e8616fc22f8779140e235469883f924ea4e2c8f989ff09f2107c7f3847d0a762e941b3825b0c021d549cc545f8d261cb43a18e6f025a00cc8d583f70b7e229c503cd3126c247cc503540388964cca809c06d208134c669889f7282218ac94f46938d2639bc019863b20e6151a349d01300661a4c1fc83ed0a8e229c92c9163053e27fa6b8c44b1ae11a4e809873528060a4c9b082c704aa49ec3a3870f2c2203d43495411941a27a49ac8a44a807404c019843d0a8e1d1c453879d0e224f3419890a9140d41a607e9410a02739bc019863b279e1aa483384e720d2500c0fb817902e217b480986572bee1b62834ce6f00664f3c27386a921be1d1483494039cde00cc9e784e70c7617d2809c47d26be12d480942a7a36210e43a293cf13da0a9a737c0331cde517c45396389cdf00cc737506987f241a48a742a78e86437c354874508fa0a9ca01961ea8bf13f49e7c7430a8d4e7631a85b49cdf229c737530f8c0a576a969c06f09714516008800701dd1f4612087d093cb17842ee8aac8fa3107c19a94b2854317fc8a7412d85421d0c096863b00661f448a293610e4a1ca43a0863925a642744f252d388721d044f687250e5211f483992d3141f4adc21c89ed23820dd412d8a0ea5a7079c745514588721d044f687250e5218e45d2943d0c021894310909d228a11f4839825b26ca0fb498793ce8fa31f44150812d08721d044f687250e52) (q (ReplayFast.packedGroup 6 0x459a951c45d04614a1e31892e6a4eb18c4305525588fa134425e8e54a47311f423d92391c92131c7265239897a134c72b521f866210e490451df87da58fa8e7c09d09ed459e27b8fdf09e9447623e847b25a1433e3fc886f0af942d628b8e4e9fbf027c36b4791a17e1e42247c579091d0e6e1cd90ce9f17193c32c871c99bb12ec33e8f8295bf058c0af8ade95b72ecc56d816114dd16b603185ac894f205c7f484a704e519c633886c497cb2f9472f84c71ca92f9626d84c51cad0a8e71882a31c5112362468be50d7a2f3a246c6bf0d86337201cc0390919206e03092fa8d2f3f7c7c586970e7642d211cc81b0471333e35a877498ab315464083c918b5206640c8ccea1c7052c0f381be8ac753042898562a15b018c01f82ad014d41f621a8212a02f1a9435882c09f6f05849e194309dc70f3ca874ea38c66115c1174e9b83163f541e395029a9f038c2964d3f80be0292667c6a3202d093601c824c95874fd478f4abbaa9e118a51dcabb1476153c5214abb8aba155c6674aab95762b0c2e98aaa946b156c2b08a349a63018c1464c2b802654ba5e5c45727d12e9e0c5844f05d52e96844822296df1afc1e8879a96db10cc89149878d921d1a2e4c70322dd0e7e21293ae854f18a42e5863e806701a496a4017854e10ec00b80330e8a5312019c2a70876005c0198741298900ce15387ab0c4a00cc21d80170b921d1c3ce90e3073e033c1f5821702820d9408981190582261c7d64b438c5a42b25a0c3f3270d2ace22793a294eb0fcc9b94a5d806a4c32159c67f0565283e21692c6930b047ca69433b86765582487c72f289523ce3129354918b521c8e748c1885648e236ec62325451a3e31a92868cdb10ac90f45778872477a180c0670601102e2398576873f036c06787470e1e10ec31d840325f20cc41bc814102e6046408992af16de0e7c27f8fe714ea38ba1cfd07308150a9e00b83c10b9200cc3d5839f028602f4072866d07d61c44a3882a70e861cb439487250dba050408b853f09fa1a3a36ec43913da039431d85bf20e617d427c847b22fa587c17c909d083a03ec08b88b7118a2302153c033073e10e431d87ab002e1c444f685c90286039405e83c1054e1d1c08b88f30dba1b34b0b8b4091e72d0c2f7466d8c7600cc2e480170f560e7c4c2866d0232045c0a180e5017a0f0420195e70dbb51c4347ce2f25c22a7c22584a514b919b62018711049e17d4369874720de0b022a5cb250b822c8a1cfc033154e0e7a252c4291a7d0e7e1cf80330b921eac0a080fb002e0f04b158a9e873f00cc2e4863b0f56050408681190286005c252833107d61a3c1cf87431c5e41cc2fa85ef0a9640a4363863501ee1b74b11439f941e0fac19880fb0c761cd419f87470e521c9429f8541116e447483e839f073a3f9c33685f50bde13e42de847b0c02587c4798613121d283e21e8367008a53b407b468f887a1c3c3ce92f91565129631d87ab0b92005c20184a50da617ce2fa8e2e894b1eac01985c90282046422f8017080610f40868143094a1d1c394872520de447434782c101ee0d9ca7644a58f56005c2e48403052600cc31d81410232117c21e810d028604ac38786fd0e12129407b93a51ede0d84007804720ca19ac16095210d6e1ad4960863b0be62db2462cfe705da0d8236ec65122ce3c62205c4f90be9005e01986dd2bbe102c3a080330dba17240a180dd118a005c009817f141d231636e840b0e864d84394872d0b920a3414588c500661b7420587430e5a4d84394828d051618ec2e487ab0286039406880dd08721d044f68725125a2f2453d8bd9256e505c1f28e9b1a623b5c2898ee2954f045c0a048c58b7e29d4aa98ab6881700cc36e95df0dba10e42e487110e8e27b4462840b0d92515c8ed824f0ec20dc4a648f2688171b7401987110e8e23142e4814301ca037424f843913da0a9c089840b0b7e2adca208aa6881700cc36e87110e8e18ec3d582a7022604642e4814301ca51c408b843913da03ecb008e2f08162d0e83985f50c6a40a43638f1917492a9e2df86d9154e197435486a70c6a512490281530b65231633f94968dbb00cc36e87410e861ca4392843d1686050429c85411d4608f4afb88c496871b743a0843d0e4a1ca43a185c900662614089810d0a72214c0a18bcb2c36188406f847b2c3e505c00f95f702fe53ea44dc5a325a521a644d80f68ddf11242238c328dbb00cc37786dd08fa050c0a08113021a14dc29e843d10d21894962926b01c6583cb1792af1f6e261c0b9874b0aea195cafb879d28821b643a3486990d21c3c3ce8ba701ed21a623e87470d522d0cb0d80df10d12d0e21e80f712522e9c3b187d08dbb1bbc2e4803316861d143ce86dc96871d1c5a185050a8618d4b0a4b43a052453c33f843d0286151c0868113022e2d045a19363130e1b64afb93fd25ce18d49cd4b4392520cc47d594492735261e32e865f27f9260e6a784d31ac5226e00c817e8ddf1bbc01985c90c761d1438795f50be91bbe01989850226046408b80fb0b7e172431d87470f5641cc2a590290bea17bc8a786d30d8e1b3431a876125aa4b9c78c866b0dde08ec68a890e8ddf1844307898e8d2710bc10545c980661a4c3a087430e5a1ca439289870dde0fdc1f6843d130627b40a081170226043429f854108be13f49c5963b287a) (ReplayFast.packedGroup 6 0x43829c9c00f29754d96007959a9a6b003c69a5321801e4e4a408c00f10214c3600793c6a3ab003c8ea52dd801e4d926b6c00f1ad919260078648a587003ca2952bb801e5162848c00f212110460078410a447003c911411b801e046a95cc00f27bd041e0078106a56f003c9eb48c5801e2312943c00f25b947de00791f68e03003c38048f3801e23ca393c00f0e4d49de00792c2a4ab003c95c46ff801e1bfa91cc00f256d48160079204a3cf003c8f34301801e0c0287cc00f21f1434e00790d2a033003c80c500f801e403a335c00f0cd5008e00780228f6b1354a6040818d46017404087b50ce1482e88f83b90511369600795f71b49482603182b5215d473e7f484a2a36b563442151678d4e1dd28acc03d00c2078c05251118c9e1dd27b0c14f1ec2105410b45998c3e439c2cc822ea0c7003c96292c29feb112c21486131fbf4fd41054fa387ae4eba7adc161040d3aee29793211f5d34de00782fd05f202c47d14adf883e10641b84adb848a0b92539c00f01a6580a537c00f01b63fd24dfcdeb1a36071c6e049b9937229cc1ec8a6e93730f7c1f28bb093632b7c56d49aba60255dc3d345198a3235e2492c00f0d0e4b723c8c00b20c511fe3a4956288fb05dc90443e187da456200ec4252415003e00e800f0f2224948e789b907c211f44d5860f08fe26c42e095dd01f6151a23fc3e108fe368200ed1cf0039266e425899588523b8a4c6c71d0f4d260608a92ac801f003c4c04969a222221a481c11508ba3e8247fc42507ae119a477c45d2369236631b92a2917b135425e8d1e8ccf1454724400f8f5626fc8e789b90aaa199c007930d1335199e33388d88f230f8423e847f0c72150a2a0c4530a81199e8e789b90f56459a331c4551f09197607082f68cab10bca18454187d245b214ac8bd0a820a5469b45278c564a82240c119064111ee21884811cc5003e29388ef001e027423d847d09ee19742f48667086e448c3ba89691c71003e4778527001e0f84331865d0caa11f4333847b0f5626543118435042e3f7c0f884f90dae49843c848ef91de1eac4df48ef801e473c4dc856111de4e5446c48ef801e1cd447f8527132a0f8423e847b11de449c27b48ef88fe473c4dc83e108fa16fc2a18da1217e151c31380fb120623ba3c8c7910a8d23fe23f847b0a5649542964527801e0f8423e92bb001e23fc8e7898d1d76003c2938f5b0c6a17b2893c1370a8d23fe1f0847d08f6449a472c5e10c7d233e21a9122801f473c007801d88fe0f8423e85430c6a4fa44c6400f88fa0f84814800f119e11fc6d088e50f56473c9e2400f919e11f41f0854701f611fc2a186390c4e368447285bf239e26e4007801d01ee23fc477911d813a050a477c63f110a3cb488e88ee919f473c46789b891cb473c4dc88e5119f1eac46748e587c211fc6d091cf1372239471751cf87c24a1a88ec925044226c22a0ce8f05323aba1f0c3e113721ea42a0492d822a440a486c3f11ef123962df91cf11c90f862a083e10f562602240c41b1ee90f862a0927713361d0c2a7898d0aae236488e861108fa11fc23d8481125a48e427a84f90b7e01d404e88ef07c211ac42288490fde21c40f0863f0c4e26acb078161121948e691c898c9b1709146c55277a4ee1502951c1152545512e05e813ea84714542898d84a59b112ca8452558cc61954310871ca3d30feca1e493f817a04f2468c44908d115064df854111a218c430d8f5a91a323442b089b891a3150432e86630e6623442df847d08fe11ec46c8119213a151429586350c6202f407180e5137226c449f890d267210bc30991e9110d25a64b4876d1361218604e8140847308e443045418cc61974966863124aa1ccc2a09423088205043d88ffd051e3de2a11d2cd0c6223442ff863524aa4f142a0800f003a03dc09f53c58cc6195422191d90e3a1e9c9e285eea4ab4b343189254a59b1974331873308fa11fc2a281191eb6187492ac8cf1371425e21792cc9fbf11f423d942291a33f7c468847f08f6188c29580e311b2425c4dc91678ac226fa7efcebb11a2263432e865508fa11ec27b84f51fbe11fc23d89950e36586a4cac47f08f6548c310852a91a3425c4dc925522ce233e46788d10aae2652a1ec43508e1508e27b865d0caa11f423d84f501421b5aa08c44b085211a2467c555119d4ebea018f2f259d28ee21f93ae9207184c3078902946b28ec2aa8a34a35b50c40b091ac9fa33f4423353e98bda3aea74dc1631d3523fe309861111fd4f167a595ce91cb17842e588e4a75f03847b653a38c2e3d563af8f54a4ef188493b539b8e224d229ccd03b1f4b1ffc2bf4ed59daa3e946a6539588fe11ec31180e30a554e1e388933ea6e7188c071821aa6db47b43cd52d388624b4a934c62324d13b7e1c58edea18b10f41ba4ed5a18a133c26c8ed4a6ab38f468d84cf1c814c962618d2295130cac1e4876d15114c3623f847b0e36039429852fb813a0802973d32523b54b4e19883e906e94b4619883e908a60ed2467c561119d398e1bc81f306e538567318e3f068e3852960c1891e39473e23e847b239d49de23f847b24ed495675d898c9bc71d7c6f1518988ae46227fec4551ff93aee75d84c508f6495423e8e489d7711ec75d92c0a58f17fc10b52c188fa395275dc4bd1d754abe1b782faa2cf195432e847d08f6))))) (q (q (q (ReplayFast.packedGroup 6 0x10f411f824104760d1c1f6961d05fd58d6095865f0cae08f40068015047617ac36a9309275558ce214846910861fdca158996ac6304acb17c00d003658ae077894b01e1588e18186650cbe1ea43998e350886467c05e894108ae11144dd897d0ab21cdc4cb937d1e4624eab0fc1ed080558763ce8372ac3310a430c8208ac2f170417556158c3a406a470c3e5079e2382a74c45b29d1254e1ec83cf12a5250e06180c5126924462258447089224448e48942ac0f02f497f556d87d6581aaa6c633045d537e1e78964915b045c456530b8eee38e28cbd1311b0a0b7e16f8d78a2bf119c42287c3047a08ec2f087f12ada1e6a89dc62b1fa944ce315952ea25717443b68796a16f0654a6f508d885237e274bc429216d385642187f711d653644d34df98c56184c23384a5108202f4796822501f604f26fbc18b1b5136ae2e889189b53176c7db4da7847a08fc22e8e149b33030c1024d978bae4ff2482c8f90eda24126c9c4f7057613d2275c6d505810e063128214868b13ac4a9895f07ae2382094c345025224c422a845308ae105432f8657047a005400f8669048208ec3bb8921129e0e040dc83f706e2079c6c98fcb057a1eac36b4381847a0e041fa83f7125623ac135818b1bed0e066cb8d99070237e26ccc38b1d2e3a3a6cbceb71d2e37fa6c9c015003e078c0dc43459262114c4b241299262115c490893108aa114c22b823d002a08ec00d895b127625944a7912b226624ac6cc83fb211a04a446a80fd1b4e36a46d5837f1b2e0d140f18d92a26708f411d826b048a39b2895c93108a62594475818b003e005422b81b91bd1423604d8d989edf197c32b86d69c2b045418e4d9da11a082a6ccc23d04764c2a685c23f048210cc210494b8e3611044f6494588ae24c621b8f6e923b026cafb491b8896248248cc62d031a525a489c913099213546ed49139a1a12f468548e391ea031c47e48df8ad615f2446c42d2a9913ae27583c70786238a275c8df079a25521a3c241047624c42758757068e10f41b9458b884e11241f28462868f256c48984eb126244ec2c5812b001a007c11d801b067e2464050834701de250420a818311190d1e6ba83471af524660958015126208f41208913001a029499384eb1b3a457c0d4891908b244ca48cc23b0eae385409595731b32251407e8919123a170c48d4945928a252c2e189489b3b244c095800d002a029411d893109d608f412093270256410cab98d990ebe252407e891a9b3336741a38d98922744ec49895f689d724c489d858b1c6e465c22d845909d52236006801b01de44ac07944eb825610544898657001a0054334801b0eca13acafb80a502ee03bc6bc44eb847a08ec15e84bb025655cc14986650cbe08f4aa586d309d61ccc70e8d9b1c6a22347164913825655cc00682410476006c1b8926b01de35d46bd8d6b1ade0d1448951979c6e195c11f8669232d250611f824108861082489c91301fa2502498c12b001a006c2c5913b07d60fcc6bc80ef003e560a46dc93111b6057c47a513b925644ecaf5d5eb1c5144ee095837d06f624aa899c3b70cbe19a43ba458b8b1624ea898ce3305bf0b7c706458bab4a030c484440b83421dd41df437b847a387411d8e0d047a3f9c149800d002a0a5c68c913b06f6029c0519133226237a471784bb03de38b471580590b1636fc33d840aabd708f411d95eb1c3955be195956eab430f0cad0561188b20b3c191843f08420cdc19c892501aa039c011560f812a094415e560784ee3efab02c0c7018a2bc2b01c06700de4272943c323250e0c72b00d0a90cc557fe0108a3893fb00844fe55fb8646521c08d55f58022001c07855e78c6a12a482c4f45832a0f243b6844f1e89537e2e294deabc34bb4111554f8022001caa755df86620fb41ba55db8c320314252537f8e364dfaae7c44b27e241a2acdc45d209155fe16b85c8aaef06342e682eaaac3045c745555f88ba0454115554f8c664384087822caa5f17549fe552388aa3ca2a89c5cd0c7d1e2e21a861f233e1e2c10b550d8c524ff2a81c75f0afd53ee2b881ad0b6d3a8e2e693388f173a8ca0b878aa9cb18ac83454d3818653ac95254cf88ae55fa79ed2851e7a4ccaa64c4a92739493e85c857e924b0b3c4924fa1859e3e84492c31d1eda249417b411f859e035408f924ea977176c1f28fb6a96b118429947f183c21fc423354b39e5a3c72a52c6332092003c1175497889651dea8182229f4b3e9410454678852539285bd0b728614e6630b81692731517e0c694669e7b21bc402427380560a5c0288f3d04e50bce17782f30841516635387510cd53a5e1c1837f1d2d0e066ff83811bed514e04b808b00454c168178f94a00b00b426a8051200919ce33984d5260a122aa0bc0b10086003a981c231226b105410c50e9a7664a5244cc61d0c66110c10b919f258a412411780b1001d00e60af83d72766081201ac0351f2e3ecc98180388d8b00d436290e91132058c89a46af8dc61abc33547db826a1f6c10553fd8c1e18fa9fac49301d214aa9f4c19b034a29ca9efc0472602127c79bc6890f4d003e0078f369797003c5e553d7801e58ba793c00f1e4d4f26007961e8fa3003c3e853c7801e505a69cc00f1a714f1600793c89ccb003c7324e9d801e3a729d0c00f27f94ba600792e8a72b003c9d050e1801e) (q (ReplayFast.packedGroup 6 0x42d6a1190b4a70b0f7482d4f1b9e36062c9fd537d8bd63f6a99fc45d2af54c2e129933ea60b073c0e68d20a59309e4ad652c7859e265a95dc6210f4d4ade12c93c6a4470eb41d38420a2af08ec01182d52032455c1464fc79f8e1e0c71c47b3828e01543d947bb80aa02bc3dd5215a58e08ba904c33724c547d6330871ca3ab4ac480051cb80e20aba88ac51329821cdc88a51bd8c2e05a42bf4aa188862a8289ac22d045617fc89a518186ce45728b0c03f22c1454e1d0839702ad42de5078f931d453e8622c92c91f41423e97493409f431164167831d050611047d091f524093e862208459059e3f047d0504388523f4a802c3d91295072e214884110863cb43fb8f1d039608226a7c70f1a9d34d622c8d349fa3188c9fa4fa3889e42da7adc4251f453c9e30b8f5a9cd705a49d1448f806e123a712c24128b1206e01e881a9b1318dca7d4899928222626c3c4f3241116b615885ac849b19ec1264d83883a4ada383c707270935de11e960c8c93039c3244d7588b24f42185c44d061534d6a438d349adf18d48ea4d2788924df2685c1792ca5274e97e89d2958710ec9eb49eda5ba3c9a4ddc41b27810e261e98388936b0f4c9f149a7801a54aa4cbc45d2379264e32f9222871f11341c7499187f250ba4c4c241257525b68c082fa92b718d4a8a49538c1e2f7a4a7c2cf2b15252e7e8863e92930cdc0cd9042928f110438d91ca91eb23d44a1c441128523f6072944e91eb08fc12080812af51ef60068015003e006c25289750c26264a32ec43f0cb9199622c921489d7109c21488f4870b17ac80d43438c4a1e9c32b866912a50c1631984eb0c8902064a48445082a251447086650cbe0d0c6d3845b0e6623f44a780810852119c421894b060a24bcae881170f624d5c4a343059c6a08f470e845b088a0c14a0387bd045237a41c2896492970d0c47084151292116c47e894f0102111411f823b12960bdc05e8988929f25144be48fd928a25f447080811212238433286570cd218948ec931f0e3a25b4714408193220202475c67b20090d0e4a2834312f913ae32f8657047a08ec04d85eb09d50d0e4a488e106862644495434388d621143f78343047a38744a488e10cbe19a447e861d1fb616fc4a784592616116408c814112ca24ac03a809b0716077c47548fd928a1ec21a1c303047638344a48445128a2384332865f047a1ccc22f8e35280e26ec490892b132e23f449d87b107820fac966861d1fb6256c42188450b7e56343e187390685265e4a4892b088a1054470823d047e08ec4a591d905ee265c48480bd026e25d41e082bc93230f0447e498fa16641624c4c4a512ea185c4c749758c3212924b6c7a712a753143b24949847608f41498f6f1fcd251632f8657047a08ec4a282930dae24c42378294928b24c4470846f125623f632f86572a9657dc04f86d491c32354018c03111fa25f2018c8e1006124de1e1832b2b3d00c601889b491c324dc470926b088618943348557132e3c8c38794ed068e537c915908f1c51250e38889ec926f23f401887b0926b10a4225862b08d204bc79848e1806223f43d8812b001a08ec00d88e1122203bc49a83451af124d6470823b122204ac006801b01de3412488c441270d2386095800d003658ac47e8031122234141a388e10aae25d44838021126e258caa18957124f0f0c9a748e191c22642488c23f0476110438882fe91fb23f409484551a1523f64a28921128a253c09595731e75238e2148ac291c324d44b688fd128e19b630987fc84e710b498d40318f52238c018894104e619b422e845911c211142358841108a3cb43f788eb0cd2197c3bb89651242062c602821f135a03ec9ee89890bca236e25493048cdb04ac01889410cda116cab986650cbe1ccc11e9407129d1a862f28fda8cdb00c44a088e308c2117c0189623129d09ce018861d0cbe195c11e823b24d609cc33695b50dae0a54495466d83e6406a139c03124de256c01888db04e6199432f8733025655cc11e940712921d7c71b42738062250422c803124de256c4d388e3006249bc334844311b618743d386f124d63e2405e89ab128211143af842524de254c334865f0eee056411e823b1c8e394c7358e1b1c4a119c0f781e50cf61a844218d271bea0e2c336827291c71eb44be48db8cae19a49378764868b250c4714299887a4dea0e1c449129d05f61f1934e81030f3c49340319212020401887ad2c6208fc11d81c302fa110417f871b132d05f600f800d02fa0d1c1ff83451af6370406188da8387265c21e800d003e090411d92ff0f3a05fc1bc408180621eb4b1887a9038610f448480810ab225e20e1c00d003e05f40e183ff068a24446bd41c3847e08ec1a3844105fe1e7448480c5010235d46c38d6f06962552040c23f0482454ca1f4039885200e2018d6310f5218740e191d1121200c4040902d132d020632b800d0bd642947d889968063197c32b800d002a007c7ed80c50bd6061485286d5097208f411d8d771aea35f46c18d7f006219ec14c84d301012446062890883871eb4b18861d0cbe19a421e961d2c661ddc4888f9d23a2005400f81c3121236244cb5633887a090411d92ff205a1e747314d89847a003411f8015003603146bb8d891ae64f141c58445287e257a488d6310f5a1ea4b1a902d121225f44889632ac3b) (ReplayFast.packedGroup 6 0x25e63af939892c325844d4897388e611e430b8161219e53624b7c5e51016248c48589af1132116c4b5c967122f1de448b449589524e74a24946f0ade15c43a195b7070e125418048638c02532228dc8630a3525963ff943092c71eac4de480b8c3a202a4afc61f0c8921ee04e813a90173f6c2f588ed0bca16fc4d7862d12be21ec405940312c31eb44bf495f88f211d40c685928b0b10c480a45818b0217e42c2495787ca076c8d3879692ab046c119494d866247fc1bc83eb231525161678417066e0be47b680450035250e19890c492831134135830892774714a4f956e9267128445946f9884a057c37c47038e06008a498c4430c4a5652497c3cf07a60f24547492b9c7639042608e3c913f01ac44f49218c3a1e9a48ec7d3221e02ea48dd0b51af924560b787d29213010caac817e920f18cc32f822e9003038c22186250e1e53b46a791fd0a5e4a74304880109c216f2482c6390a0a188c18089019ec2182a47dd4190f6123e621a94ce91ef3b9c44348f5888658da479d5ff18cd1e3620d8f72847318c485e405d80ba08e43c648f19b82238647088f114b205a455248f182be058c58e48e195fa2a440b08c6491bb04dc9d348d5855a4582006c00d211d2336006941691970034aa748c9801a514a463c00d27d11abe00686ae91830034a5248bf801a58423c5c00d0f15222e00690629023003469b47d3801a29ba3dec00d14e5003e006800e8ef700345e54727801a2b0a380c00d13d91bfe00693c88df7003469c46c1801a3992335c00d1d3919a600693a08cbf00349744657801a4e52326c00d21c1192600693928a3300349b244f1801a4c82275c00d10211046006930c881700346b74387801a4b721bdc00d1ad90d1e0068648868b00349614343801a1bea182c00d21210c0600684108237003408d42df801a1c02120c00d11e508fe0068726847b003493b423b801a495211ac00d0dfd070e00692388253003490240ef801a47da040c00d0601014600690d2806300344454023801a19aa00dc00d004500561798262801b005400d800d06fa0dec02880150526197c972823b0cae1b6425d8f6f0e8604ac70681291c6638d427891151c55007e39b873b1da1003600d8031001a00541498402801b003400dd5eb0029003600a829300a2197c9728081003e08ec11f8f25001a006c11a80ef0cae1b6409484f10a5a38cc6bc81c30a320d145044235802a197c32b829300a21b6404e8128810349ec00f4051802a08f411d8fe6806311bc498401f81020054149823d0476007c7b791ef11ea23844a28933013a25e44aa824512d600a63608e78803f00c404087ab1196007c11d8241002a02043d58955128624cc1228dcd047a39b41498031117e071432f8657046a19a48f78d2b25ca1d0c36c8051005239ec73e84bb00f61b7c34e87d30c9a1d9473f424183de04a2040c0810251089e12288c08253005411e823b1c1a387414b8d188103118400a829307fa0df41bd801f802a0a4c32f8657047a08ec04e86d91fcd005600f892b044e08f40068015047623d44a084431f1249ac040844508ba056416f824106862a843d482bf057a1d5c3698743014a04dc0948346848324ac113808105be007c4a0845d1f1223d411e800d0476006c38780f30f520904160809f026e1d042fa8e2f1aee2aa2120c7450101070e11d9196803f089c00f80818102250200fc92b044e0b7c11e801f0476560c0e182bd05821d14b1641c3803e0b7cac1926b02b23e242218129047a003400a824104760c1415f83730da61d5c0528137047a08ec15f8031038623d43d4874306420d1e4be8347070e24bc4a6842707ca457a1c3c23d280d0d1e11e940711b90c167c4894111ea04a411e962d07d61c3c3a0845f20d60c8216fc4430c4a23d432b823d0cd208ec00d927b0eca2a84a7687452692026c16042dd8c3e4742113c227025323d40944227921225f41a38227085238542344227868e24ac16e822705be49fc47042df91ea13ac006801b017a03bc48e809b0782050448480fb05be129423385f710823cb4112892085bf1874182422785ba089c49542dd92560b7447d82df07820fcc1fc895f12aa0cacae1896e85bf247401888ca85bb0b741a3892b0cbe195c11e823b070e0afc48e95b5121208ec01888f52c5e231c16f88cd0e8a36121c3c3c107f20e1c478890711ee18ac2128467109221c4a978900870f0e1c1fc83c10816255c19595c31345102e1e0803111aa184c25280bd24fd0e1e1f983c111f224544b180311192026c84642dd868e24ac32f8657047a19a411d82dd2b6a0fcc4be840b0ef638e41c3890512c6258421486130b96575a205c08125510e1e3b689ac85bb0d1c495897d1212197c334840b0eee38e447a893b085208f411d88cd0f7a383470e8e3308d20b74420884310721fdc1c386930c26258a466c031047602f406691310e1e49fc46647bd8e1e1d143de83c12a95245e3b68e38844f23d40948031119624741f9895f07f22554195809b078218740a091d101f625cc1138917060b1ea4182434791ea0d1c48d844712c9246e094897c868f04a41a381c392fa246c0e18da711a94f7612283528817197c11e86690482116c954840aa7af10ec98f4d7da84635f29e8c3d5269d4f0607186230c72045c98153a38baa4b5a9c3c0e327c1))) (q (ReplayFast.packedGroup 6 0x2adc679860f0af54c863d890b5198a4c84527532788523f7a990cf23166e24d44918b9ca0c73dac488868b08821c3c7b68045059e418c22e915d2af64cf43a6823f261b1c1c0114ff5884e3f4a062c0c51fe942d685a8a4ea5d302f459b8ff51739475e19883ed29024ab40d0845b2c864c9a1a0c821084a112416583412b19305e073801a92e754bc678487d9f3a2e72435c60f0c22338a3f4d26b02ea25cc7c4476f8baa305a002c1970fd2001234dc3d70bb649543af816323ae21ac196832b06a61e6ca3c86950d3621f43b741bf8bb606fa96ec15329ed4b4e3af8163245d1d3e3a781530ae94b0e309861116494a6e38b8705004549fe19b9582a4ef03ac99752558ebe058cacf525386560f24ae1523988ba0b3c21f91a7242a35b408d864d297e08c290ac19902de4852912cf5d2b3d4816216820aa3ff17ac90651f788663dda3a9c60b0ea615d2008c61f234e10fc0778217002229628dec3cf1fdd46ce1ec846aa34f10fcade483d936e3e423dfc7bf1079462e35f83dd0f35458622880fd25ae1754678515f9c3e46cc7205089a0d24224952507d82ea039c83e4f1b88963c6a8aac0ab0549451e248922aa26b111c64f498f88962e723d9c98f26ad0d361a687b28f770d343dd4005869a001241ec34d107922461a688908f7f0d343df47b7869a1eda898c43f120d445635e8798a21f176c8de506388ba1c4c21c82cf26ba45549d280eb20c5237e282922b0c16120c46f50ff890615ea870c633253210442f8890521a712b482c50c58876241a7decfbd1f6142d62ab8ceaa123158467d508f8892313283fc5bb002d418e11f940f2bf5412608d95109fdb1434a5e4f738892223264ecc9d0ef20c9e1938e389b9b0f349cb4935926a3fd2547cc4d2b9e33124d4c5e1174d2666274854692ff1afc92883dd24a5251688d8420920f187c8cf82170086116c48380b120910b7e16f894492e7035452c496b88a60fbca1e49638e3643324aed5d10dea03349ac840f280a54c20dfc1632a0505460a881be92a3115c31c88f911ea08c249ec3e5129506fe03681be92471c4431c8f6b0c423414282961b1fb21a2407583870e02429425590be91db1c6c86548d7859e4dfa43bd4e71c1911e63e995b288e702f4252434d9246258c1a688770c2611cc23c897f085225ac4d4895d12e623b4aea941511ae25443fe84491cfe24f42348999151e3daa69cc42928d1248e69c89229337266c44749639a7221dc491932b11ae15844b14d3992d621dc1a686131b9926be344849692d725ac43b495d90ee257469c89ae8a37146c3fd497390ee0d342eb89729edf02f437890cc9ec30b5432f4ee7817a3412768c3e92a2d3ae621481950c5a578274ec619019a112c2524e7f889250fa1a6c34d10ed39f631185050c6a579c7e8860b021a044c2b8801a9cf705641c04e798c6e1414af3860b1fa215c41804e6d812a29d4044801a9ccb18dc11e82329c2b3d7449b483f8d4e1b5e4d686d688eb110c41f929b08ea0e024dec1a71379369e04589bd9f1226de06b80e9003526b633f867d1541267e25a939c869b26a42ea834c9317011c810496b8baa26a24aec5cb12b9259e93480e30c4656740b7898a92bb17544cf490b81c6341241fc04b228e47ec55046f78c6e399223ad30115410d3623a834d136d11de212875f107e119a1a6c34d0c1e26a21a6c96b121611e423b834d0bfa369c49145fd8c6e462422b8f8924d62334117434d92fe25ac485834d0c4a1bdc1f285fc8def11cc23c89ad0c4e18ac49186f71cca26f446b89670eae26a42bd8873109611aa1a6c96b121638544d6862b12ba248c37b834d1379259e22194ed0aae26621a6c425088649ac95a8f9d02b2259c4a886ef2a1e0cac4208843107220acac682c9069a24f412195509ccb189408b822d26064b14067823c8def11d437b4e1587b225724b5c96b135d373623c84771b4f18ac2b34d858ae206b40b990fe9afb066c0d287d29aef35bc89a498b843210546b7822b2606067c4c5864c9adf043c084801a868b115c1a24d6d88ba046c1154d37a4d63e249628d369a7326a4314860f135934de06b8a589a57043c9534c6788b651f2561c45b204927b63ab8f6a935b11e423b856692d725ac4d4498b8c0e24724b7c4430c4a4f7c1c0804b2626127c3428aa092d7242c23984790c4a110c43b86290c1e25bc4368fec90ef11d44db486b82c6319a41dc86d0b01202e1ef87968fbf056496944758f5a11d44bf45fd9e9623b223ac9ed1332262c405847308f211d423b89ad205a26a42df890b0be210a430b89af12d64724491862d107617f43ef884910d621dc967857b0f0616424b5c96b135d26b64c5890b205a16fc4d485e71359262e4f6899910162b0c4c586bd0e6a187c2398631205a1414305926b258a053c69585f10aea07cc329865b1fb21d3c85286d51db23c0c3c18f049a57166c23984751d8641fc75c483f907e1602633c75f0b012f2e0b18a90963b08f487949ed93da2b0e3d489bc954b1de471c41c18932125c00381c0952301e43f84a8f8eae57ca539c04114df0194052498b9016262a4f6c80b13d929660b786569413058c3f849ed8aa2262a4d6c97311d9268e30e86a092fb0f3474b496fa44a085a4b0c61f087e3e9c46682169017202c49196150b7e17ac4b7896111d9) (q (ReplayFast.packedGroup 6 0x30a2062cce9172e031459949d9a2fa127c38690dd05f653744ec4a2f895218d424a823d023a3b2250dc1811b8e15744704a1788920e7a29ac5350b3527765178a1b2ab227c2267c9dd2076285a260c4cf2b5a130499255ad9cae136468f44cf9c9239342678d1cab2b010402581f8ab1715bc25485b91ef6512212ec25d05f155ce6578c4119a239fc590556f99d22ccc65f8e7f189152966358b2102d23362880c5f5030244029aad355008224aa880d5e91396371a4f1d4a501b2006a4ecd1010a89272e4ec89e31396057c50d556389fa13dc340849eaab3112c1cf421b887e006c60b8175043528861f28a209cf3188c73c555187fe24bc71f554f85fa0bec0249018aa973c8c51a54fba05e16f2983c80d260d069e0d3819d2a55527e3828feda2e62a82629cfed06f524be4978c52951b4ad41ff492f925e2a3293fc1b7035e006a7eec5e90da60284aa94f21849e3c92257c4af09f52a361f283d91519314e4978a9907be314a5dbc3d3176d1e5e7ee94f71fba2934519927f0a7627dc9fe844b111e212c1cf8a1f24f618ec3258fdd146649fc4fb844b149a14ec9fe888f10960e7c50f876111121f0c3ab8f23148a1844312843f13a20f945d382171e421e5c514817306d20dbc60b876729f549fe7ee8a4d1e4629143088a330c761fa44e883e5293e287c93f8425142a11241cf894b108617ec43692d2a93f18ec32587610ec6527c2aa8a52a93f361400b8387293e0c04205552b982e3e22a8ac3c31295544619e865b212953ee0db83bb22da0a1c20e929b1e4953de2ea8a4ca9bf17542f089caa99f0cc41df54a5a94a006aa62c56f0b79039e06a80e6a983155c67754bf860215c42d8939c8bbf177c2eb8cd892ab11744aa54bd879a0f5c62c54a5a03243aa073c0e7047932962ae8ca48177180c05d5479859e51e2a4fc0e7290f00f41c042ff85a60bfaa3fc5b10b7951f6073825105f551e621f947ea4ff0b3c22e864b24fe55ec8c381ad268151be2ea8ce8a61f4c3c9ce546583520f82a29c4252acd50be447884b073d4e8e0d393a2982f035460b527f887e0b3c22c8fc10f621c444888aa10d161d92839c7111ed93f7679190730c5650bca298fdd27c65164aee863f01fa223c425933715163d3c54e83cf08d53f7679193e328b218ac31f888f1096112c1cf8a97174e3f7493f8c58a8b317542f08abca8a73c8c9f1927b28a54f8e30793e2a8a741cca17844b0c563c8ca29863f111e212c1cf855718e5514e79185d50aae33a2a28c3372af53f76225862b087e22144478f2d109653947ea88ff18b230a422c8fdca72b10fc30085711e42085c0738182a0e73c8c83993f4a33301d415e5073a72e4e54a1792b50c6e3c8c31d83ff289e0f942f08e3f0f6241cc388926b1f12560c55091990ae254042de544f8aae2ad2325c64b154150be79194238aae32daa0fc3d70bae252aa0bc41d28f64062a02c63708ba08c411781ad02354fee324841b24c52e26307861117114e56791939527eb155c5c753e98bd2507a9f1c61119d1474e1e891d2a3c3069c8f05245a48a0c147fe53e1921a49247bc8455234e0b3c9358f892af605bc0f281f3247e035400d93c9896a16e29d1c19d00354e8625784f6a73306740b781faa4e717a400d88c924e54e5e6c294650c923fb618081b3047a40647f65395a34e2966954841b2556068c08e865714b2498a23ec43f08f94e4e1e8826b0d7e457a9bfc45101fa4e8a8eecadf23ba0dda941c24f1ec60bec3ce93d4a2cf0ce48b3527da69202cc2109195a62a465455091f58ca647d2848c57b0f561eb4527909119f121de1228876a44f004c0038182a2f300640a69178a2d749f48418aa0868718e48b58342a1a709dc1f995628d3729ac915457b8af61ea434d4f1b87b24d0cae187f7081a4a0a34dc69b19f52a3e1f28897a766536234dc69b198a293c44b857b1e36434c5478b3701863082869c71b25fe02f4547c98f151d3c6e5278cc50d3615ec44b8f1b18422cdc0618a8f1f3a423a78dc5050c6218747b5932f017a22549a0908f151f2cdc67984290c2e3f7a2ecc5d90ebe1e6a34dc57b0c3a293c34d8ac126fa489a34dc57b112e331479190e107ca2e7461092cd108a1f0c3f7884310da20ac4108841104e109c4c785050c62110c527850f0c3a33cc2ed869b18f6529c547922721a602f478d8421210e0b24a9886f126fd3c6e5ce8459193e3c6c0c5813103bd434e94c8631070226140b98669060a434a913c55f19b52a3e7918c21173a15ec318861d0a0a182c2b58a4f189a2a3c07e85f720a61c7c98b8381244e3ec2870c5050c62187469b90e724d64b1448090e103054dfe37f84ab0e6208e29b2c0bd28a14c8622e8898912f33ec9908cea9123224444b533d87b217642428476a643156452752e98dea4a0285fc013097115ee2bd8cf8a16b0f5c2ed816308ed23ee5508741126119b62828fd909d515ee3d88cc5216a15ec336870f0c424ba4866466d8af64c8485a8cc50f62293ca0c8c4d166e19b4610457b998a42d4990857b184223ec096898f2a122124438952f19e515ee5278cc5264242d42bd87b0a0ff1c3c55084430c424334282863924563f643448387135641fc85f457ba11e313461095091082210c796886d29ca2e743878aa10eae188428286391a6e48ac30584830ad6) (ReplayFast.packedGroup 6 0x405c42682c098a74eac2378d9301d62aae2b094c081cf0fd41fd846f0c6a2aac1178c5301ce02649d54aabab72560a50dc0c507f618ec24a85f507ea10cc9d688a7013213a450d8a2f8c6a579c2a2850d2a8d286e9ca89d98c6a151c84e86e9042e40dc91b85bc892b031450d8a2f08de18d4062843307ea0fec24a86d3155612a427e84f5011a02644ec87131b46579a6c9c635045e06b41804a1b945e031423783f507de0fec50d8aab299203141fd83f5145e286c21993ad0952579c84e93df1b252aae2198637231208bc0d68aab2a9746249d580b10ef6011ca2054c99732562cb1854178ae24064ac34aab81320adca0b823d01620bda50dc63b143617842b08aaa945f03141fa83fb272a552cb1786d307ea0fbc1fd84a9299213f404c8a2f206e58c484e9104ac5f3c8cb224c538c6a08bc0d68c52aa9703141fa83fb2c5e552ab18cb99299158be962926b272a40dca6441859f1e061417c55afa0321084ac395af0b6d4b1eacc92c6ac0301a402f82c4a3cb0b3c21991e51f1d374eaae802283a7374c0e981d703aa34226a0c53f2c0134466a081cf1a2151d645393ad2bea52da576c07715d947ce7cd925d23e60a249339474ac5747ec7d756238dd21ccab0ac4b520315846352865b0815583681a8067279157eeadc80090305568617e868705ed501631a94050841561eab48420a8bb15bcab49423a7b6008aa02d5690b6616dc25a8faa97af15842ab8bd6a80317a4a64535d997e3184976d253191148be195815f2b0d1e5e54e8abd2b42298a19ec44b25da5392191c1ad0679031619180c50a664d743cb8f6b0ec2588a3cbc3230a660b3c062879712221c4412794012c1934ce2ea8cbe8647031429980171a66291c1919405245e28caa02c7110a0a34147b5961b01d603644648f3ea45f14cc69983232c2a3292699c323146614cc062961128460c8e6998323018a10e43cb8533122241cc12c94050a7658ac31080d928ba3d3cafd94df245e57a2afdd6212bf558ae21c90731222093c12c8fcd2c1b3d3ca70c72d24b14d9ea8583049a6714ccb0680c51a66141438980171ed641c4b0d51ad8872093c1f5945529c24de2699c0c52c1a14cc3cb83230872005c38891ad0bd207d40f889d326f234cc9b394ab279e28f44ff83e312554d9e25a93669a674aa4955841b1a660dc2b06c533018a58347b587610ec6588e31a87012c3b0e1c25990bcac233dac3b187610c4218d44918505002e0e1c3368da12951419683280f8ac1b583429996112c2b031452387970c6a005c25480971192022c38890190a1a50042a2561186460314af48a4d147a291424289d31c9557ee31f888f109657eab06c7970646031429991ada9be005c4f489d1149a01d421483e52359435e254801721ae28baaffc3ed29d14de621c9378abf727a44ca8a28aadf1acc35384fc93a7125c34489d2a6cf029c738803b26cd38862549448967b178455a4323967a031421c8e210a660c8c3098935122241cc12780bd1e9e2d5c59f84a4a45f291c9394b57888e2dca59ece21064624d421480c5087255bc4688b5d1dc6506c5ab8b3d06620fac12791db06e21d5c0ac8f1f0ff21fdc4378887245e57de2fd952eaadf14cc71083230c2624d442187f72856593405e8d05171d520e1d8845e9c4314cca4183230852388495a86ef08d1388629983230c26031442187f72856593478f80bd12461c44a2a87972ade0c8c95a946b17b2325c62291292c8a175413585e91c4157ce11e9262abd71aa42dc55c38ac233daadac5dd19a144a6674816115690c8eae18323018a18d429987132b6a0b3c396935d296242f48948f2509661b6415c8016ab6b14147b58d050ec61d84899c387262d0c8e3cb95c32266221479695eb095257cc19195b4abe71e5ca6255eb8f2e5922aebcf1920521bfaae1c7972266223c42592b52b6f11ac1e78b0eab6b2b64a728afaa98b15842ab8b28a267531406287972b6a56dc2b08b3322661c4ca5887250e5256f631086fea26744cc56b55b7ab6a1e5c2b08923167556d63cb95b38aae2caaa62c7970aba2c8299fc5d512954c962ea8b32a15b31e4a188a969627184c3078b129d9332fc630903b163127ee20e92a893bb1a0c36a44cf859e4cfa078c6cf0e8d03162998635018a141438980f1099e12a4a5895e70e5a1c9439484411a0a3dac310961b206a26ac01880672989133e29980c50e2611de28292771ed63cfcb0d40f18a66248c062c79728e211dc062853b29ee18fc443888f0fee212c4ee84cf148a27a450f81692c3103163cb853301e212a419180c51d92508a062c79708ee0314a11432388821c4439689111eda151c0c2c0451f9903162ea80c481e332949928797088214cc388863513f63b24167872d12223db40228fcd01e20c8419180190a1a42b422c81850a9a38bc2d190a9055607da992c63b0f2e17d424ad459143511de299879729064c9423b95b3034617a424a55b38302272c95a95ad87fe24bc6e044778f2e11dc516854f145511deaf48a4d148a27a450f8a15147a0f642428169089211da880c63b22014c9629994830f2e591499292b50aae32c45888c5d24a6320a992d5ad1d9351c4ab78ec9264a18fc2ab85fb12f22caaad6c5bf092a068ca2c5325911e212c44387f72ade3b2481d8a1715f53b265848c731cfe)))) (q (q (ReplayFast.packedGroup 6 0x3141cb93530866273c1458295053a07ac83881b91ce21f947eb84711ff23dec22289f7147a38e4175892b070628a250dc29f0116025c0f494172801273e71781f5053d0ea60d491f322c60ea4a5785b88f270e5c2f484a90c6a023481e8793280216cc0d494a08f2718246d043a38d7e1e4a1d0c9cf144e2e9c4fa4397811a031450d9163086618d48f98453256a54ec1d183a1072e16f4304957b27b63f14a4d935e94370234051863b29be27fc71785f51a7613cc50d4d3b814602344ff863b29be38bc2fa829f207a52c445f4a1b9fce56ec02f80612c010bb68818db105d923b651489d129be2e9a42fc6ad2c45023606284332422286c4768d3b018a10cc6ba846f011a217a6bac43308e2106c20e84570e3645042bb949890bf34ec06288ed14363c8c25d8293014611bc1fd83f51aea0024adc8b99296212a478a906f20ee217a6bac0c507ea0fec7918637045e06b418080eb04a2124c0c0804e9437031450d84332421286e4768d3b018a10cc50d805f1ba611c422b871b1b45286e47680c508663e042388457143523b669d95e7018a10cc9088f8111da3e6c69d80c5086611c4a8386b1203a3e3c1278d749f1f45cc7b548ed818a10cc9088f811a76031421986350a0a11c420e956b1f1e23b4044963291db46244764f8f9a763e0431a89dd092a3f5a7c0cd3b1ba7031405183fb07ea3c8c8804d7584ba526a42fc9cb1c7237146dc885f1b7934ee05188be97af3ed49a582f8969726b436a4a79895218d4a108d93205e588a476cfe32c5d22fe529855514891cfe7e093a50801039ea5884a901cd1c6604c849309f10e663b8877307311c1e69d85b88cc74e8ca00427b8dc61a9439f40e78bd2039a12ec2d327cd06161fd82c481470314051825d030a22fc9248455086623b43318707059e559416787192ad609ec6e9830491db0314051825d030a22fc92482cf08661884ab2956b0c6a14e49b342df85060b7c21048bf9ffa492416786350a0a49dc31095652a1609e44f1418581460614062890d04b9061606280a304ba22fc092843324c218d47bc9249059e1154ac3957b27c206143d1860b0a72198c9dc9511033a51fa45fc43324c240ac7fe86b1291a229a426cffd050622fa3bbc2852b15061616784330309097606280a308aa0b3c219863b1ef23e7412e871b1f1e03ac2108751066e0c146ba475188aa1c6c167938b086610843bb958709521d423bbc42127161dda12ec0a3018a3de422a82cf08662134abd8fc11aea0e6c19b83050cc61cc4278929b04b9213606280a32c8a12a47ce8f7908aa0b3cabd87510c1215bcab4938b0e2e13c46cf47518c6a23b40928fab0b7a1d447bd884d0cc51dde2fa877691db18d48158ffd0e6256a485085bc85bf0ce414282de909b3eac82385bc8eef18d4a0295870ea20eac3bb84b30b690d861b082f687330e64a1143a98b724c3c1d486b52721206e2ff90788ef7107c0ab901881cf13f427b86811fe5028e06287ab01ce2134a5580c50ef6206c05148518d4e214240dc05f095218d42199353012e17a480390351b4602e417b91e3235e0fdc7ba85b90836206ca1a40a3909a1dec02f80e7018a10cc46e80a32b76002401e82fb05ee51cc20f879d06f11dee073884d1f020314a5580fb275602c453c877b053e2d2c27688ed15552eb62b08cee96974eaca20954b2c1a1a0445c4a7989524d4c2f4800909fa51049d195808ef74eac2b08bd7175a29e479180eb0bc22b8c3bd861316d62d2a7c0c63524ba4ad47c0484d818a1eac06294ab0952039c42685e92992580403093a7275958062549600a99310cca648d00ac632ad45c78ba7192d5806a609236ab0313b43408e219fe63882a64c4a9205e579c31a94c8a95703143d58a3508ef1c6c23b547388ae4d4c95a840108e13e068b188b700d202e24ecc6531f010bb688194731cc906e6a5593530155039e07387ab0189039e17680c50866039c238845308ae111420e841b0aee2764a4c91410e363e24adc80fb095218d49d5805f014202e40dc90770b7251c42df92d716e62e5c56c925316d15266adc8009016240d493996010da2560cafa94b12b023daa4ecc0c501ce10cc238841d083615dc4ec82ec945f40dc93549d989524eb4453902f145e526405089d885db031407382ed0f560314219847108ae114c50d805f2c62368a176c0c50f560bb431a80c50866039c2388453083a229ca4c962f011228d428296338c42542c4f1562f814a019491b549984a25262176c0c50f56031421980e708e2115cb1780092b72019c17696318e3628d2b17c0c501ce10cc238845308ae229c0308fe3012a06744f18a34ab171dcc1dd4d3b8ade1dda50dc63513ba286c03480672c02125469d86829437277450d80b90d621252a6ec24f23b927767cd89dca993364c2a393df2c461a9427c54c18c6a364c2a3902f0b7a1dccb1152378c6a151c81790770b79364e254909c98a706bc9044a1b9f5a1a0a4eec6830d520b12426c6350a8e1514428850b246d1a0e16289dd0579125616282bd0d0643f2176d0191021039e06287ab143603141fd863b092a17d4237843301ce02360468099056e364c81a900705ed039e06283fb0c7612542fa84a90c6a286c073846f07ea0fbc21993ab18a62e64a6e9035296201a483b85bd0c02561c17882ed2456) (q (ReplayFast.packedGroup 6 0x155c41c808d0a7624f42138a0c944f11242258b6290731e5c40583e50bc212a45b08611107218ac96b82eb127a18fc07d8189084622246c9942114be1f0c3a0876727ee1e9a41cc6110f2e30b45b0880b1b4620e41f285e116c62b645cb91d916aa109c4e3893d108621142fd886d0fde06fc5b4801700ea021c3f88a2702b248243e983809073117c40583e50bc212a431a8b6315b22dcc2218dd916aa109c16589c7108220e4194832b16d2005c03a888b013e1fc42018159284d3766221863b0e22192c53780e105f64ac43ae83810d1651749138fa90b79368ea338b9696c315542a78ce1101615546168b610f2e18442f08af517412d86224844b16c130b63cb85570a9e202c6d18c2d147936c6213894a985b045c37b9103185a2c84a338cd89b47368c3cb8557101636c46ec8e71889228526ecc80b07ca02343088557142a283423584271ce6210c49e89e910da17ec6e98a1f037e29326e9c08d0012005c22d8397220536c608b94210e521c946c991030dee1bbc6d8874116660f9437f83ff03022c2485a81630a2637626d8c3e50c22519c446934f18f2307438886fe9b471e5c2aa8557101622fc08b86f722061bbc67b946716751e5e2a78aad0aae15543088797158e27444058a6d133e368c1f183d914f62a5c04f80169b47112c31594591295267e213842508522a0454b8a6f14c51e5e2a78aad1aee155c4058a8b13a2045c37b91031b2650844cf87250e52110438886ff0f4e2a5c3ab87969aef15545634d758de24f926a0c42712792f963158be49a773e4c6cb493d8bc224f2696c44918892fbe2148613167a24f25f6c61317cb10a44a5480b901632da52fc63529f5202e2ab8a330a9e32bc52f8bed0c222f9455184a90c4a18d49498c3d17022a7c22892d705d618fc07d81891112508481787c30e4a1ca43a085bd15421bfc3b387571016318252fcbed0c222a8c9498c3d17022a7c22892d70c7e03ec44387f714be32fa5f6ccb717ca153c2ab8a33195e045c88186f70c6e12a46c99421205e1ba439487410dfe4d7458c4be5996e2e662aa8cca95eb0bac96b818901f65802537c63b018a038432587111731255e309861115e91efe56f875702b2255a056c7110f7e3164584864b01c21d5c1c0813d05fa0bec0ac80ad083e10744ab47bf94de2b9450d8b0e890f122424387be97334abc1c04aaf8e822a82537c64b0ec61d841c3840a94bf2c64476813e946b12a4a604a27831206bc0ed87d31cf5286e38883311e42093c1f5841d05a647041dc87730385281e308860f155d267e4cf8ab494034d6460349f987a654cc65f49cf884e51a24e4d1c52159271e2249508933f2a047398a6291db02f47934793847a08ba2dcc4271fdd0e8609f8143022602a20bdc6371b0a05ec06d80cf1ade08f4116417b8c6e36140bd8d77047a35bc05d417b887605ec10940bb8462107405d93028433222c5374009811a18d410c84a90ea2267c3c98b990012005c22f805f087a02e439487410e4a214c37f93a50c025942004c219133e1e4c5cc808d11ea51c400495b902fe4ffc25486350b0e0e8402f80b920ee41bc2dc84ef09e623b21d0d3ab29be34646df8de90742071c2aa89c8933f1d4410c84a90c6a1e4c299899f0e861d1436395d6933f023400b906b0952161c86b84ef133e47cc70e8e2d1c6235e46968e2a933f0234835811d095218d42c38099060208f42b885bd264623b24cbcc15165629143e38cb691db38747168e311bd235e4715805920f51e8e33483808f271d4410c84a90a66151c84e87290e821c9437f43978c4a110c31a888b20d60c041c0950b0a1645e2024c267009201141c04219811a14cc1cb8751002e52a421e821928ea271cb108a068433189496282192a4a02921cbc5330c6a0e5c3a88017015610f43c98123014a00fc01e822f08360de43ce87630ec20e1c3d18746911700eca4347d18c6a471a3c9c63504590e5e299863b035a0e5c08e83010ea2005c0559159007e10f444585f50f261e8e3a1874505761b2436787d106e11e4e299879317ca38bcab989c68f2716a429f85b10f461d1a3a8c3ff0d5f24bc7144397836614cc31a808d072e005c05580a522b200fc01d843d0462106c1bc83710f3a1d8c3b082b1232e0e1ca038bed17de154c50043978a6606cc31a808d0d5e0e5c3a193cf0a92437c2d1850d0ea25544a3a89c68ea3110c9a446af9f363eb43948546872f0ffc1cb80ab13f10ea681f86ae872f0afc162803f01490b7e22a82cf133e4e746a08a5e81470b3c16f408d818a1eac062808d072e24341cb808d018a4f84062808d2492028c3c94397818a023416780a30c760ea4a8b83e907ea265c3a88a3f072d0ea6062808d059e028ca6f88ed0a763de41e083a907de559451f863f11121f0c5298a4d143e495c4ff43a991da028c29d94df075123b67ce808c830b028436981848fcb2e9c5144793949a287c4f4925314510ea64e889f7149a287c74d8a2885db4974176408d818a1eac046439791da27da0dcc03f03710a763c28f0e837300f456f94cc811b0e5c04680c5037217a414e843323e6114c1d4429d8372028c3c9808d018a0e5c4ff85e90fca53dc14e47e5886611bc1f883f7143506e61cb808d0146031421995e9146a06e489191f28373028c79196211ed602344ff86db0c6a) (ReplayFast.packedGroup 6 0x117408a88ab03122cf27c3c42708522ba259eca35035e32dc5958b3d07ca10a47db8ce897cb28d40d78cb716562e3c59e844b07ca184c5f248e58c562392768c1190e5a151c86e91cb064128d60d78ab500123e7451a4a4394864a546094a35946a1eac0d78cef0ac206bc5224a3580121eac0d78a3523b217846778ed1035e4f8cb184ed1886a04644b591ab072e3054a738bd918e63ed46c98f87222e4bd251ac1af171e06bc51a80090bc218acb188b2b269a3b446394a7d94aa265453e502b87a610ac19581632a6d40763a086fea02b3e7400441af80123e740d7500787be10ac9ee4ffd83860de27f1c3cd269d3f565788bff183a25f6223897c933f027c0a141af933e06bc5364fa9810e05024cfc99f035e35da771d50b2b05267e0d7899f0aae27424cfc0090f5618ac0d78aa31f52267c2258885111e3cb44258f1d044a4b3c771818901f60f041f18a9d28c629ea414c2c910513e3e39593ec953f09dc16141af8aae06bc45f81af153e155c4fb4a9f835e023430887ab0aae2a7a6d1c45920292a7e3158a33141a112c6a0465d859e19720d7c1af0aaa00245d0854f1f1d25363868b96839f042c088801a835f073c0d78532839f368c00481cf03aa18ac308894d11ca112c3158611110a3cb47ea8d4117fd2536315861111ca11640ea84430c4a112c3158885111e3cb44258f1d044a062407d8a9f0662421c3848321077e1cac3b8823b0dfd1c2622184590662108416a90870c4a0a1414186ff03861e8c334870912992a7e22588ff0c5635045fd4a3b88b210fc16780e114763f04ad09286839f06bc0e741d581c22d6a0e7c0090c222a7c5d38fe31911072e21481d503964b3c3fa81cf2965075678f8429039607549674ff38c2223926d1c1af0c761ec47f981af1b46401c7f98ffd0011401e7f981af200e368e5b98ad91702111c6d150078c563fcc0d7861100122d6c05e8fa9110a221c79687f71faa2c3cb268c889ffb18ac5d68fa89fe73f8c0044a0194022c627f1c1190e5a050409f8fb5251e4a347e2c03b015117f608c941c87b726e41ed905a835f3f8c0d78fc5040615542fe4fe3801211540d7943d0782178493581590c561844004863f11121fbc0f0807521153f160048455035e50f408c872d21be50840a083210b5a44127dac11928413e0608c94e0975b22144438f2d0fee3f546ec41af975a06bc0dbc555174106be5d681af0aaa2cea0d7c62b175a00243088fb5035e17845d3863f110e1fdc6ec41af8c5618442f0863f110e22243fb87c326b23e04612858507d20cc421b82d505ae3f149a386c5036e06bc3b989a700353f161f483310bc211545d483e70d7e57643cd87670eae3efc2a093d52a520a0c0d791569f6b18ac00484550c2210cc1678fab0bc218fc7bd95171ea3503c9c587171ea24e940948111250d3eae08c8fa09f1f3e3c5c34fa98c2218fc4f28f8f82321cb4a104f81a38a4d645fd4f7b910a221c79687f71faa471462c4f15817a0d825d6c009175a115408c872d257a3c3e09f8141007603da5d6c455059e49e25b5d0c70e3917f659d85fd17412ca69ac80cd29d52bd64298f19271d28d63098b2a80132bd40048b29175a2912004caf5188a4f8c004932b15ea2e3c57a8ab50bc22bd45948ba716d6582407d8189192e28d41cb4eb98312535274dcb0f174e298a73dc88b01490dee0da8c5306f52bd600487ab15ea374a6eccb0f26b22ffa6e9c54f0aaa3382696cac70bae33da57acaf516531eac0044af595ea155c45f4af580124cac30885551742314456385e115e92c6e56c8b55212e2e8257ac45115e925a66198ba716c507260e4896891d72ca42ad8b1a8e1b0f9492a46f98ebe443a343c44f1d7111e60058478894f0f5c37c4297852e23aa00ac6870029072e30981ca806b19ec01a4349806e0d2202dc05b094d0ea67fc83a881e31c34078436b885a48ba1adc36b06b530b6022916a97df116486949bd8872483a23ec3f908f925462e0950c8d474cac4a8419d833a26f202ec6a300b91616229858496af112c5ab4b618c3e4df25adc44120e529ce046909094df139484049b189ca29ca46ec05f11b920e616791a28d8b1164ab6448f8cee123a1b0cf79059e115421983608cdf19bc362480b889657822ccc62f0b31129e35184a6868f0bd41a346ad87a644aa34bc42f29a5108e0e289b0815b12f434b4009901602b43568009084620e40198b8f0c561b369f186cc907300cc41c48db88821c443d34009901602b400488db0dee29ba53cc60f1fe929beb228a4491b7236c55a4997885224f2356c0ad00120e5e668855b19dd002640580ad084600240198397171e4f8c31586ad0d9b24f42138425182a29bc63946ad971e18ac5f78b2a872f0024056880b00662e3c3568ce8806711242258b5a8013108c056880b0a6629e44cb896f088618946e9808d095218d4004845b22060e5ca9084f90da61b343a18745080a00cc78c87a708fe008a4cbc80b015a108c53c808d1a5a51c44cb4a798dee236e696883996561e5ea338ce88d5b183c2ea8af4884702b455a40c5a84229e435688da815b153c4058797185a2d8441c8611144e2e1c315893d084e303406285e10c5618fc447884b11121f0c3f7893d0852109421182eb0312577407d8ba70c764dac0564839901630b451387970c22))) (q (ReplayFast.packedGroup 6 0x32da10ad1d9042a3ea26eccdd90fe937ae22d8ca290d3010c4344dd990ea3d4a69ac15f2785273e49783ff1bd5265e3968d34931f0f341c9494d8c52544a48ec3eb2849223622488fe8f7f32f432ec75f2b21046e2ab811a8c0f52f423542ad85aa368a0eaca2711fd046e3df81d50c22002408d82ad0c0e18a42e6863f110a223c796884b280619747ce8b55139e2dca32ec6290b9a18fc447884b0dde21f41e6865c90fb2ffc4e38c328cbb18a42e6863f11121fbc4a5842717fe063ca794607949e44d464f8c21079a109c3038467111a211409687ef24d655840ac8cf30312175c0ed4607a26a327c23388411e5a4cec43e4389884e10945fd42ad8c220ab423091d90af628a431485cd079a18fc4a58885081220c41c442ad888a111c3778b5714520b3c08a80e10e560c7432e82ad0271046e3df81d50c22002408d894d1bb2240c5278c21132e263c08a92a31a56557c2ff860703562474393498f884e18444c7893c9bb3046c3088dd90c52173431f8885111e3cb442594031f6a3fcc50689c714293fce6958fed8c4a3f8e7c480cf0e4d37663088a4f1842423c4cb8d40929b00240ea87bf023618446ec86290b9a18fc4428887111e3cb4415884b2806253450f88ff081a1c34526494d9fc6253410ac115042925365b488ff081a25327f1d5cb1f6b2d544e38b629bb3046c5278c211bb2572c4c74dd9932e109c308893c911b109c308908f1279046e308843f111a18a42e6863f110e223c436884b023647645268a3b26d627fa51dc33107d6093c1b894fd23b5046e44686110c52173431f88851e5a500c447884b1476116416791d913ee55ec19b936b13fe51e408d88389477223430886290b9a18fc447884b23b2287c73888fe911b293c4cb8a3b111a31ec6798d97111e212c6d8936b17c536c607083eb049e3d8c56f82d10cd2021413e92009477423c4c781151475265eae5812c911b23fc42488711b2e33ca3dfc55703aa184400487bf111a265c59b8b0f15e218a42e683cd088e36c24cbc429132e3a8c443888f0fee212ca348dd8932f44d464f8fe31841223600481d50f7e184444689038c52173431f888f10964cda446ca4f166e30840e48e73173a313422d8115111a10f49bd82d51206189c119865f0a9e155466d8cfb0126005a481d3590fee221c7f9488d966e1844abe8c7a8f7f18443df888d0c52173431f8885111e3cb4418884b2806240c4cb89e915b22bec58782cf08ba04541e68447031e0c74a8782692479265e31f88870fee10a4a188997088e326a481c6290b9a18fc44288310892240c204842907122c3a481c4491279223659b9135193e0f3474b8cf28f7f18444468331120618a42e6863f110a221c79687f728061efc7da8ad929022bea7dac331085250c47da948118913ed67a78b628f7f18fc447884b11121f0c3f78331087211249b5899715b22b9422d937b049e0fac3df91da92070cc459b81c9173a240ca408c4c92071124a338cf2911b3ed4308888d0c52173431f88870fee3fb480e88851e5a500c82389030aaa4052823cad9238a2da280eca1f141e27a280ac72d18fe283c59d4fed9852283c57d488d8c22293c4468c4d131e04547d04fb58c22112444686290b9a18fc447884b11fe265c584488d98f6223459b4f61883e10641ba4b119ec24dea0eac1d516223dee2ab8a3293f305644fc4f15a06e55140c14e9b88b60d0a588c1d516210d0e31292c5068649aa5d6c63b2c4d2c462ab8b1097331db45de4b118f5622fa4f0d09112d3245c51441d583aa25a45cc932b001218442aa89e093f31734aa049e1825a10d467d8ba10b9a27840c68ef50c7e0f04a7a888893c32e844728c5092d325a44f085cd26562c6475188890fde572c644818f13f127864b4800913c125a60ea8611001204b451785cd0c7e25a4442888717022c4479687f704422e9c50080fb1f4232224b4c12d1f6a25a448b8b7292d318442e6863f110e1fdcabb88e51d362eb47bd840712d23c541054fb5825a18442e6863f110e1fdc2aa8b3b238a46ac63f4a2f8aaa33ea516cf89258a3ea4067865f2abd085622d8231045617fc10a472b822a4354aaf42159a5606ac3e98f49027200f410a4511a58a28ba0eaca2d1f3a18440048511145a1eac95985e10c7e22147968cc503aa2e04abb8ba70442111464480fb0c4a110c7da83310e12421c190872b20393ed6308863f031a22243f78c6107be53ca516c5110c2200243d592b30bc218fc44487ef145a33148ec926b1f5205644da8c889f533e24067926b0886189422d8d2b0fa61c9c8bc86fd1fd928b6308800914592f9601e8142967b044c7d44b11970230f44728cc48a2314442b3c7ab1631144630880090f564acc2f0863f110e1fdc4368cc5197e15b40b08f270afa14442b34a2d945a1eac51acc3d11ca2e02516c7ab198927869958cc491cb1144abb4009835e002455a48ab88962e3a004d01500111b36213842517e5072e2258dcc801328d431d87b10012072c51a81af171e18ac22586cc839728d40d78cb68013072c45581af11ca278400483e52c9253147ce872d15a2508431580fb2c5123960d781cb001207247ce8b8e839728d4455808d035e00245168c011622184c94a87f7110e3e744728b76839310a4309862b0896072c31f894b03920baa455c00917ca) (q (ReplayFast.packedGroup 6 0x12d475d43418fee0d04102400582ba0012835d1a91c1d1e561ec87949d771ef48664dab87ca36aa73ec0e30a0a39f475d501988420c441df4f5f8e2a56f275ac2cb138e4bac1714e9d87ae3d7c47f4da588c21ec26c8c42720d534d62ed94f28093110c31292330091286eae98b9e93030fb4790824f26f20c94168912a8d0f1ec40be8981102601ec50d84410e2231f42258ca1079e1a1c4ba8cf9017a291c681c2fb05fa09647fb901897b717a427b4a1b99ea286c4094b5fa6c20b4c3b08da4943701ec5ed81a908961c4463e833107da286c6858b5f17ce1d8c1f1849f236a02f469a4bdb8e2231f467c833107da17146858b5f0ec61d8424f8701070e1d1c36486c717ce337c2f683e3090a3b5a5afc44b23b647045f3917d07c63ad24fdd255011e48f20c3cb43030e2aca090c09d0241260619f8b5f2a3201ec0be91d90f62260459c84410e222e7c6508cf52312471c05e8cf913f60bf24c0c425043a260459c4b5f82fa204c5af8425189e2e7c95a83d919f23fbc421886d1cd633d25afc21d084a0f644c0d55716bd204e8ec8b3882fb308c03d881302fa26045ed9200985b07dc2d2820097b701ec9448ca1079e3a724c0cc23185a0cfca8c8d0307fa26046508b9f282a2f6a4c0c21d1301340e616833f2a32026c74e8aa7173d2606ae493d117cd05f603d87b1102630b44c095c918462e7c6818c7d19ea170c0be8be68b870fb41988459168209dc362934719be477c3b381890b8633e2681c98118460334ae4833f07b24f445f3809b16820fcc13b92cb19be0af4367905104ce01146c884d51a0530b659c86250886085c7c48915010604440a04813989e01ec6168813221d4ace1fc8eb6a21f31f4611927b1672328422487209027308c616910f19420334409510f967232843128443042e0f0c67a815920e2443a616cc2d1ce6308a957c109013644ac0fb4c2d80f630b403d9289967249ec63e4c2d98462ce419f86250886085c7c48c2d122a0c947c480bd250f0b2c21283d90b72210c41082e1048a2f9a66ac3ed19a93d1e8f98f468e570b3c395525d8226006a92bc11910c149569969561083a06640cf864d0252480a922c79d279948f6ab081170332067c09cc129027146d630c93269d6b10a475484631d6a210c2bc91b4a45f003c0ff520f8bda07fa8dcc42d2a710c7e21691b90ebe0c7a660ccc10fff46e43ff8e6a8e57557c4c0845d022a06640cf872b025245aa8f1c27714ea20e41f991e2a413020c00d4cd586623352900cf9d173d478e088810b2c1e006a8c4d1891f1a46e28e3c76d2a5a48748c451c58226565a8ddc5ed03f546d63fb9618a31305a48875071905641c28b5c09b0271455e425913587b24d12895c17102f2006a894c3bb21f60b0a887c75f126d440636d8e309ecf0b449014721879e4d3a379c41d08360fe42bb46e1a0763d9c6b845038bd25352166c5030e421bcc16686e08d0f0f3c3434b5fa59e119c2248b5ea1bf15b42e289788f2b0f8c5da458d8f3616343ca4f319e624b3286bce6b0ffe46ea86ac4a920521a82869c1890c9142b6ab081172c06437c859909ca143179427a50819ff215d2835d06b245941c642185b8a0d74bac2dc47938c6e1e4a82bc11325110d5e7bc82cf08aa55ec7c492c524d605341ab9245182d367644f85488f971a9c9cf86d88f8b572c536407b958a1ea403d473d88320b549a442e588920f0c19591b50b7101ee03d8ac481830cc41bc407b8f5a01ec5638aa3156a2a0406082e50dea3e2405e8d2715150b961728aa28a2f0f0c34342e58a2e2ad48509321088649ac7c480bd150229b437a92cd1082210c79688212a620b942a882c9155a268c5608c05153a11646d18815152e1f4c122935b14f5145e0608ab481971864b2640c195022574531407b958e01ec8568ab480f72a8c6ce9081156a18748358a8b00f629ec838901514da1afca0d901b108a268c2df87c315821e643b695cb153901ee5458449097623a45318a7b202a415c73f941b0d7e032c06088411086211c79687f7103a1f14b0c89a3158218b4112822302020d343e5807b05520c1c28b873c9b3b367456350b5822e04fa6cecab521022a8c6ce90ada3d64282839c5e528813676839906b013e298c54586190852112423488430fee3672840cac7156a4204850c55913a1420683589a30c3a420485087170f3a046459e8fa1027e1de492c8129067613c2850c2cf08821e9c17c830d0d16368c3b0811909e24962840c09f211541ee1ae830ca0f3110438b867f0f4d41ce54590719546298c73f89d0a0b7110482d506b8aa22ab282dc7172615415e551897514c5411e2028da308054076167845928a140561f18a7a9d474e144dc4d359d5214546c645c38b86535a591c3c71a6a47124fccfa90bf22e9a48bc91715fe058c591491782be05846364903823600246758917196e4f8c48149178012046c4fc8c97122e33aa4fcc4530012046c4fc8b8f1d460d0c5954ea38236002467585cd0c76184c75188870fee21b48e28c7307d20cc467491290caa4a1460a875723b617bc5ec83e71d5927e621b8ceb202a2cac31293e3129a23944448c450fde3bd488283c113f140563098ea32aee221c20387f7286233a27f9c1bd20ad3d4e9f18f529f53113c3b68fce9ea7002408d8ceb129a223c42587ab266e) (ReplayFast.packedGroup 6 0xb2c5d5830885c705f40a4817b19ea49ec59c86170f563324ae482e319420f3c77384a485c705f421e814902f61c3c67a927b1672185c3d58cc90c4253b43ab833107da0b8c67c8a470352341405e87bd2c9a486c3fb8c4f1086271a171c3ed2b922e7c21385c50ada1d64121898507c62f9c2e18c4f0596271c421882105c5261630b84a51ae202f4421852d10da43fa0bdcc2302f61eac0a4417b82f63322240c26b07a20856ab0946b1d3e07b4752410986624ab40d08d2b07da0424895858a82f712044c781c502f60f944c2417b82fa052410a817b064d26169d989849377210c235498f890201ecae991c68bfb10f44dd8ffc89031204664458b83ee026ca8f4481977201ec2fe93f90902109c5cf8ca1167237dc67a44818bfa4fe403d858b09011d56334926a8903109c3128c4f02924ef40be8467173e32844208dcd031620c4313872d023212049148f81020a09a42858f8f131e0e3437f81c304761d9c19487548b174fe42c58b9f194221140c587ef1a6a33d22fec07b0bfa57246768b3907ca4d3a2fec5fd165305240be8c4f0e121206396848095b70fac13f86c9057e4afc9354abb82fa05245cf83e50b7221047969403157633e22fec5fd00f52aee3128387251a3f8a414c43d287117f61f28427105105f661181490f5605f21c9c42f165105f663e817d15b62ce41c98ca082fb31f40be8adb0bfa332459c8cf5189e0f643af90df065e55d467c8be7065206a41f9934682fb2b6c2fe81c502922aec95681a11e824ad40be870f23fa206c05e813720a233049438b2e99830fcc2d482c709da17b255dcadb1575327631a8c31aa161ef255dcc310856332459c8cf507b22aea5dcc1c502f92cbe65d8cc116292b6e0a487ab0bfa0714936817d999205f467645fd82921eac2fe498596724d6467645fd984631f42fe93f9158a10ac67a8cc9194240acaa188779eba119a2fec1490f5621dc2fe84051fc2308c5f38ac518fa41ac59c48778bfa01242028fe117ce308c7be8c7c8bfb05242fe887692772aa4717481f8302207a43bccc9158a313c611838918fa0f5c414c44908c6210c3fb882124662ce431284431f124c7c05e93df19da4a042898e2a903f2cbc6df4149829233f23c0cf8b22251da608c86351309199604f81408b53026c7a142e9885e496a0a4c14926561ec2166c45d022a18e49a085050b5246a20a4cc23173e0ba40a4866524920b32332c2e902920b341fb86650ed2313c3b5cbe7272632823b4d17b059919960a482e9059a49ec8bd86650136328467a8fa3193a291c0a190570f791d6630b833122420dcc0ac87571f490ba60a482e9059a10dc9308c7d17ce1afcad191a11c610cbe3af816920763e3492842e9859a10dc174832f0c4248d463e8487ab462f9a197c437065e199216cc2d910ca11b2174c2e902920b341fd809b090e1994310850520ae050c06f91932761121e04d804924d63e2415e891500d20502174c149059a0b5e21b91228293308c0a48b9e83b3027c09e4149859a052416b81d9158a32840c583d3090e32841e982e908aa50f4a91962d17ce3e2c35f92e51c6119966278b39212e33b20a4c2cd03b22b146278ca103160f4c0a48487a4620ba659c842f1b5233d20a4c3d3136633b484b8b3924d6052467a42d783b20b3416b8ca118fa0ba49188b390727494c67a42e999da31f42158ac51942062cac7839316724d6430c82e8872731f4650832b158a0f1c22a843724d605648ca8cf508421d7c41442e98ff224ec591882d0f020daa16bc1d92b1e0b346278ca118fa121c165832b085648c47c48ced017a1bd440f41d9859a07641c98ac519ea0ba4676845307d250f459c86550ff6209422983e9287a2ce42178331086e0464ae2858505ae070c7a695bc85d3114c1f4943d167210bc19884370dea4d6406687fb0b0a421c08c88250592571417481c3286d0e4e16681d907d20cc42298437158a313c1658c3107262ce484b8ced0c4219943fa865519e919966278f2d21624ccc07d8cf922722ee475d439387d225ac91885851f122f9c676886507ce546a0ecc2cd07261d6459c8ac518fa0f7c0ec8ced023233d41ef86550bb6437c3af87f919f21f0caf394850f3507660af842f0dea4d6406687fb0ff2046441287ef15b62f9c1f7866504ee518c164818905d2076412191988eb30e4c243cb39158a313c63e815f1862425c67685050c420f7cae08cf90c6a542c75d810d02261ef400d90cd0a561e74249804b19ea17d45548de287270b3421b896b065d0e4671b879d1c650cbe63e887717cd0b366d28cc884db39f49b9414982b204062ed86150316113ca3b81db04da17ec3f587ed0ed21dac79682cd10da087c2be80ff02020524243426d8bb618540c5844f28ee076c2fd87eb0fda1fcc7968831059a21b445a821f07220e4c2be875901fe0404197826d090d261628291390363182c2b784f08357045c31c90a307524162006c115220618e49a085050a9206c40d590590f7a42cc4c28faf09260032835c15f048a41ac6e0523d9d2e3392919d4d919e90b8e1718f6f05c1443e282910ea40339ac8fc91b8a22b173c88a45a98c1616a482c51a98c7246a28e3d5d5064f1de41938ca0a353141408b822b0c164b748174167828e059c3dd5189850a191a887d50b1d7718d489c90590752)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24310850529be239a4e0c6391382248c4e6c90313a127062308449130e0024481857b139a27043148832903f207c52d863b1b4a49ec539862908921c44491947114fa172c1538833111e212cadb4a7da35a475a52dc81f0892296c7918903289d296e5398629011a118431d8a5512062adc419855714b5295649187b0903f207c52a927b28e256cc3fe8e7f1829295640f927b0c72261ca5a49b38bba175466c49878c4210f468294ed002e19b44c1c03b2099207e224881f1206281c00484610af6172c31489031fa6109c540481f903e1184492496da0fe1ec2492d07f0a65207e2248461103e0024481857b0c52172c4198a5b14aa18447fa481f8c76589c95a8925103e2556309893b8c1e2cca492c9c708d60f9453e481fa56a10f4a2c881f15021ff4531481f8ac2210c43686390c421414305856b07ca3f5440f90e90e1e53b4599922b0eae43fa477c6131cfe10a43fe8bf311a22fe442187f71dce593234bc2cb0d2d20de3148fd30b822932419c6132085207e2ae88430fee309467092a51cf22cea226c32b089a5634419470181c604fa2ffcf45106e55c22bbc195285a2aca267c19b2a890e669018365a4ba04ea150c6231cf90a26119898284ff443427c4279882e055a119c4d109b613746a8410980de06ea080ce6709a6393a043c093010e006a019c10919a60424220881f0066040416788ef022a117426793a5124a0c74a0780dd02521ac413c806d2536255483d82a0820300cc995810082f74c44ab0415181ba4e32080c1090066207c3d8871102021d843b18700820305ec0848033020207147f0881f0f6209fc20187110882236c8e085ff04b20a241ba841b083e0ccc17e8d6f01a208cc7328bab02a23a3a144c81f021205ec0e281010f62476413f84030e22470412c817f00260a245d5817b038a3f8470f427f8066207c0bd81c502121104198845b26f64f6c168827f03860d9412c91810cbe45b435a83b486cb207c019845b0212110419893db02f6071413f81c30ec61d849bd82d10e22476417d80dd0cbe0d942bb9121299e0e6486490fb0e8d15de3558b5e86cb0cc41b4817f22da2ca41da427f88824dec168845b06621c448ec88db0c0217fc13f82590cbe08cc087877b06ca0fd690583b484ff0bec8e180dd07e9040640f8109006647640bd81c504fe4fe4080937516722c34664427f849e1104198845b26f60fac9ed91db038609fca7490e521f60afa1fac0f9045d040661c8af9188e4ea474b4033903e0424220803302020b3ca8b84551ea10406084803323b225b440f817b038a0fd408094c3299504063d58ca1173e2ce467e8c4f136633b467a816102010fd68ec8441049e0fd494191dd01ba05f4199817e82fb0fd42bb841d1e5100ce40f803302121ec4388891104b23b42019c93b02fa00cc3d8493b92da05ec0e293f90212207c127817d15aa1ec43888f2128aa0b4c05e898703162cbc8e181c30d9224ec5afc6b10e8d2cbe0e290651bd12b565be8ad5277a3a5c5c94987990a4ef44c3493b8212207c127817b038a0b0404f85f5127525b640f81091e9e46ac4b64b298026447a48ec711123a3c82586ce9719e925b60bd81c50212207c3d8896d16522474019c17b021207147f08711161a2ce405e803305f645f448d491d85a610743889455049e0fac06e937927aa03e40e1827f12392ca60bd881f02121c442208f2105fa02f4586c1c51fc22ce40198cc92b9225d24b6c71101c20e046d8896d0c9500ce65a80332479207e63e817b021247640e2881e8e03045c38083870e8e2aee35485468b1316242c781da9437107420f83f307691c962f493a08bdb42742a388db0e4a1ca40e141fb83f607dc04e85ec93231c445238129022612d4946909d0e4a1ca437f422b85f60bf412c841d05a21934117822b0c0a043c895877a931f1c44790809b07f22d7c9734987961a25d464a4985833616a24b1c635274616f23b5c701070e261a360ca470d82020c09446c181a2291c9d191f3238a04a2343c4410f3a50341b9837505ea05c41b0cf671fee006a18fc09b228505ee4b1817b063e1eac664431f8d0e01ec08487b119fa0c7c92483f71eea313c379876a863f04241b080bd23b22ce46508c7d06560f2418f8cf486c3042467e86c106c20fdc62792830ed51b066508c7d07920cac0848c7d19fa476459c911d19be1af467a91b90bb348742ec4687821201ec0bd8441224633220bdc963021205ec4fd807a88e7193430085ff045e08b420d810f1ade1b040ab417b8212334c4c293bd08c204243d8817b173e33b465086190d0e0f3c2398b5a930b042466984610f6201ec676898f08c21a1c4c2498f821211044888fa116b63d3c22c91e322ee042c09b8be701460a7a4c2ca1b00f5258e3108109102703944b1417da3b204220bdc813021304246114149890648aa084c109029205ec3d58cf519920f940be95431d2e49b459c417d829205ec0be843d19ea0424a768757130a49b495a8b3919f219540b08617294526160a4817b0f5605f421e8cc902120f9467a94ed0ec21d8cae48e9716722aec59441098212308a2e1c08f0c990b8e21e94ed0ec21d8c387823f0eee55fcade4109829205f421e87ab19922b1493d8b3905c60424aa18ca1064e265452392a925562364420841b01f635bc62788271322) (q (ReplayFast.packedGroup 6 0x1f0c4428f2d07ee10c42ca8afb130e448c7ba841b088a05f41118c5118662ebc35f83d122be0e2c3cc49878c5618fc44387f7110a3cb41fb843117e210bc9ac86930412311405e815912a6113c61983310352162a4a9c3f70862088c112818901f607dc2c58083011e107c87593c68ee3204c299819f16c60a1c3b8927b06151dc661e844b0c560a1c31f888f109649ec4a987710e2230cc4c089868ee318ac31f88870fee577407d844b050e1dc457d89872c9a24fe04d893e930f2bec4928bae92a7265457d45958c5602342ca430b8c260c2a002c42f0d2602fc104802f000924961f18bec907706547d448138baa3122375c6351dc509b6311844304d90a1e614819f050e2a2c3758b631206188440992310c56178457d86130c7e221c3fb8bf10caa31223b8c62b0b291bae3d589c88b4f06342f089f88b0b03ec2188453066216142a092d1277e1dc42d39507207e1bac8074287833e29ac49285331076334c5458a27050e254c0e48afa92a72d74a338aca850f10f451394ed0e1e18840719373253a14bc0b9835f06d24afc2848507277e1e8c04395bd08be2b6c3638287054a39bc5d189531a8120ee2998a830bc22d643158987087a334ca768757186e29f49fe93731a9e221c0ac848310752ace2138a858c1e417253ecb59150630dc53e862b1a7529f65418beb186e19545794a6b833e14cc53589031386155c5424a6b8c76589c21e94ed0ec61d8468286350a0a44ca2c7c58f1c7114ae9b48a5a8617183c57b419f833e0c2c295932b187914ae295830b139323bc50a49879506046c61a452b8f5614aa2cacafb142a4a845f8452b8616067c61e430b86164cac2ca430b861614ac4a0ca1f11db158463f45958a6614ae185819f09031eac6304479a06e489c84f447380d24a9a204c18f0eda1652185c19f08e60c2c9958ab32baa1de466285cb19125754662876d022e57342408bc8861711cc0cf8e9506150e3e3b68a28861718ec3d88a3311da14ac5398613054e221444387f7071e2f24185898719110c2e3b6830a871f10e410183f9049e11e43888d0b203d0c2e418882704060c2c8e9838f0e3e102407d820b281657e21c7c831104e0f44185838f128123b62958c07254a1fdc4438613054e15ec53588ed139129ae2ae8fdd195d27266448f471791261e22d92ad07da34a2476c1a308b64ab41f6964323bd14ae74a927b163111ce0cf84730a564cac551890327ae2c62295c473033e14ac22b88ed0686298a476c52b11da27a43d5896d8ac22cea476c8f9120514ae551863b120625b458c44738a56067c47689030c764cac23948eda6562a8a295c52b103f240c32bd44f13a114ae32b852b212214ac55b86132672221c3fb881f085e4a9410489d102c2293240fc52b156e4ce444387f711da15845638cf7103e3092476ca0d13a2293440fc8ed265d14ae31c808d0a0a1884305856b0a561a5e6128561141915f62418fae8a5751642958ac70ac22742295c2cb085e188428286130d2e293432a81610ff61fe4412886f0afa15fc2418757229e4d9429546978c42023428282030d2e1bc42ae856119c24334b0d8a6b2bcd195e10184798c72248c4c342158b9a170455e419f833e0854614419f842a207c0cf8b2f0c262ca20cfc215103e11e453e819e88f308544e4819f92062a5a05dc1170c724cb4ab084150332067c3e984790176195a597d5610332067c2e187d316112ca621484490b8602f47ef45c3a65a1074ab093312406170a53ed3c11611272653e84290c26085454b8c7b129a3e4c4e44a7d903e28b63108637022e141482c950b096a3aec3de8d0491fb0394389931d11f9085640f8215145a249455995d514b71de471c8c330eda3132516c4610c7611ce52d87b0842b085440f422b8122050a10ac4610c761ec45168ab308e629f41158b0f2baa2cdc3b685cb0ef20f3c9598ae504d60852586c5cb0baa2cb2115c4492baa1de471c8ad51ce62c3421c8711045602f48da4b0d98421db45ff4ad599d61db464b4ab388b60cc495683ed0342527469592ae94fb255c516d4b5145a476452d8f5314c6002455b91d91ea61124560862917da0f3c80a891d153928b631d8a5b00123d4c53e8a63158228b42e58779153a17bc3b68ecc94b710f452d4a93884e513253ecab51ce62a0252dc62129da045c31c866c94b3188433694ec85a30b448754957abaa045c31c95610332067c4ab44739e96493406d80cf08e5255e82c87bd214621ec859483792062ad240fc81f185220dc40f8a14906f207c41b8a7314b249ec230863b14aa255c15388870fee2beca158c4494b320dc230863b14aa24964818a8a906f20dc93d8a8b106e49ec481907f11df158462848378c7215842ab8c51130e311240fc837103e287a473c1f1114d20de40f883711ce3c8c3f488ee91cf207c41b84430c4a11844738d3726d249ac7c492c5276a549452c8e8b21c615ec2e58e2e91cf207c47388ef9206155c54948e7903e11844928837889220dc53986290b9620cc584483796121584477481f903e239c52d8461011a49ec2bd9621089229f4214883694fb49ec4f44a5ba96a112431c927b130e283452295d113d12756b1088331fa6109c4ea49c18b9615ea473c81f11ce270431d89cda5220d0a4e0d07f1399239e40f89c10c7618e4948822f2c4e) (ReplayFast.packedGroup 6 0x16d231ec43d0e1e53b43b18761047e55fc19087470d56070a2f6c2cf08724b6a166c00d0599142619f8f9d07d30fa48d585090196161c0cf81bd14da161c31d85ef156e37c40ca8a9c8b4f254455e4595980a06547968885054e17e431e8fa88a13032c1f48771033e173428488e50b4e114c2ca860f0c2618348828b328b4f1424472860f0b4e326a284c7ab12061424569894d15b2221c3fb886d172e1954a6889ed16a9142648192310a110fa63b880cb0a660fa42f6819f14da161c55b876b0c1e2af23b5c4490c52096c31f82eb13a2223c0ca884b153a271ca0d8a8114f636c448e45ed95460fa629980cb0ee2067c481843d29da1c3c3ab87630ec21f7c1f48f230bda23940e4893a8bdb1dac2f643e98fbe11241f488e52666183c49f43e987d2240c3ef85870c7617bc38785cd2c5a0f9471f47df97021b0647286878c1e32fa2f6cad3129a221c44787f710da212c2f6936b159253645a345ed959e53445bc43e98c52161c55b8ad307d218fc443888f0fee212c4098b4f16f21954567459582b21144314858711ca06342fc94771f9e0f043b3916d20263efa1f4ca6714ca29a42248a788197032c3d5811b819603141f4811b14e63dd420e894706c333ec2aa8cea8237046c5398cd306c10fa60628a2f07d1046e287811a87d3067c3b880cb018a2e741f48ceb18421a1c228862b0bda2cd430986c10b2a25ca360c61322c2293a2f6c4510c5617b43098561149e1654b12863e87d3067c3b880cb018a0fa45ce4687a46242421f4c361184217b4309868707d22b044d48c9e8d0f10bc22886130c562b042f0863f05d62e9c4438189193e1fdc2298331076a150410486b50c8e1f7a2f6d09124622cda2c2d21115c9031606587ab018906be25486d309f905e694f935882a318442ab853b2bca18fa062c77102f2032c062850f035e0fdc2188585011a448c7ba841b083a1bcc34381510d820bf22c2c50f035e49ec22883f70b0a155459d85ed26b230922f6c62b0c221fd43fb8f2d110e088c31f81890a9e16fc0ff809d0baa335a2c2c55714a6283484b89e882f3032c0628771033e05e428781af07ee10c458d91231eea1bcc5a68c4b16e505e6062850f24f606ba062c0cb0f56032c2c285ed0ee2290c55883f7149651c45ae83f70b7e56d4143809d02f203125aec45125ae0bac07d81890a060e5a594c5dd1811165644387f7110a3cb42178693041202f42ca4a4b948e05dc92680cf01b61f4c9d1808303ed290e2c285ed0ee249ec5259471011a291431590690ac2200ca6287f71485292e2f685850ee249ec4aa808d0c562d745af8a4b16522cc25afc56114992d765ae937f14a52d762b094f70ac2114496b80fb2bce156c51e4b29a112306a2c2c5ed0b0a032c3d5877128b2002491889c901f627e24e4c45112aa4b5a2c2c0cb0ee21eac2c247e5846a43322c2d4591392183c0048621011a114412d92d705d606242c287e49393570c52647e58fca27422f6c0cb033e27242f64acb811e48224e4c9c9171e0fdc5238431156211c420e8017011e020c00d87bd240528062f48a0095630fdc2828a470c4227e4089810d003644ac04781f70b3e0802500c287013a44740a088cd03fd27263d585088bdb032c0cf87ab0a122e8400486210c6a14144fc950b022604343de801b1f5e124c2ad8b868a132e842b089f68197032c2848771033e17b44e4811b173a49ec59b96250c561124419411b82362b024e4c0cb198917b60658509033e2e2c65985ed164a10a49618ce31323175482e45eda4f60d864818ab0819727242f687710a12002429983611652291c21e80cb16be29ca065c5571402032c4c885dd0baa3ffc7398c08927f3cb442089c71839032e308862b0c7e223c425941b0c56184431f888f1096271c44387f708a24b5c07d8af1175224fc0654a01a9ee2756228862b13a90d864e485ed0ee214242998b290012291c5008361140251c47c38acb2b6a4172565c99100112806315808d1f0e573c52245ed8a121dc44e48533165239dc0048cb7140229cc2f693191323027400b45ed88a24b5c07d871102a210e452389910bda585417e4a019a6618ac31f88870fee28024e4c19f0ee214cc2848acb13910d86388815113220d82565c00916522b2c21e8a4716ba2d7e38889911a052d765948b8f15b239cc5aa4acb97122b2a594d27b0011142659485090a651e8e2ee8cda8a1315ec21e870f29da1d8c3b08d05002e432c1c38a6f224d12c621e94ed0c421c3c897937301c617bc0b9852f253a142428380870f4656f425886c709f92d66311938701c658aa597d5e713652ca629984eb8a0a18d421e870f0c423414b0d94ed002e542c023876109d6017c579c0b100352b6e072911d11f90e2e2f4838a959702345654ad38c26183c5694acb93ee2b643fe8b549507221c3fb944b2c9929f60868544871712a404e95e709ee044c086838a94d7175459849f98c6a188488740e7813a039a4e4c19f1701261e5478b9692a718d492f48138892542423583e514c9059e31581672a5d1dc60be8c288b2b05644a941678c26112c3158885110e3cb43fb81668717124c00d41679e3a089478f81672c9905e60bc810d245d0a1e2f492fa82fb0a1c0cf877116c6204c3d5817d0862448c52d430b8c8e4a5c3d3417da4f60c2c315863f1112))) (q (ReplayFast.packedGroup 6 0x32c2c3819f050a080c19f802f0196161c0be819706be27044ea8a32832f1eac0cb435f8c26270412d42ad8b96096a0cbc61304060cfc01780cb0b0e067c1428533055a065c19f802f02fa11440b983ed0c26032c2c385cb054e0bac44381890fee4b442a091830d6a05643238942855b0cfc017817d0c26032c2c3811104b628320cbc61304060cfc01780cb0b0e067c0cb82859186264c99c41978b2a065a085c3f9066209dc53a94c72b62006c08582d52345065e65185611451059e1fc843b066229d415694c72922006a083c20103ee16fcb0540af9912113c0ca9617197d00be0b9927b1f3a041c5aa8107005e02bc52541118b961dba057c107060602bc49a8c1d1272059a057c107005e0d7c0b9402f820e2bc4083843d022210a431586130c7e223c42592cf0782221c3fb8f1f2c9a00bcaee80af110a3cb478e814702b2062402a8173038a266c0cb858707c22ffa0cbc1970fce24e43db4111820e05cc9248c06820f0e8c2b385071f3a0e8c56985fd050a16fc7ce85fd02e6230c523810716ae1f1caf284eb087a1c3c328862129da18f43b08111047e1ef4abf87470a5e070c3548850850b3e7414284eb020e04b431f88870fee4d645c7410782e610f41f685092bbe1d8419894f908b206a43bb810689d72d5c5b98721171d0a167ce843d02e61c3c32894ed0ec208fcabf81c309d604b431f86c9110e0cc41f694c70a120ab489082850fee25243498fb90f811b263d58b5717da1b2459f45fd8f562e022b3cf9d15b1141ea5a83a31f3a05cc9248b808747141c992850716660e8c2838ab30acd141e0b983a3085e141c2fe897b0fbf24d422589b3149a02746fc83e3079e1f7c5a0871292f7184c315863f2bba221c07d87f726b218f467445fd92f6141a1f0c33108b2577c1f091890769141e1d185070f5632fa283c3a30f5634cc30981730f5618ac21e863f110e1fdc3499183133a299405e81590e1e194431094ed01f614b4364852f0eae1d8496b8483227e141c11f844f076e17f46448cc50ee65192532c63d13390e8e1d18a65159d2c6e59b850316412b3e58d8b3294cb0e8c181833f02e6071453289350c26112c315950911c621044218f2d0fee3c74112869300aa051c06480bf02da040c3ea87e094cb0e8c4bdc5d50c262b3a2bec44b0c56175441943a3874605cc9248b1887470e8c2be497185d6113c64d457d82e6492465f43a38baa0e8c0b9924919950e8e309862b0c7e221c3fb918302b21a4c05e843d02e649241d189711912577c3ab899d198a0edc310857c92e318ac309863f110a3cb4950844f180a25c21d1c1732492184c315863f110e1fdc8c1815911121f0c18181c50b0e2ca44bd844519122994a3295df17921d9c3ab83a292f718ac309863f110e1fdc96b82eb00aa25ec0024b298c2618ac31f88870fee460c0ae869301924a8422792d705d625ec3dd4b1b8c1e2bae2ea8acf884e41724b8c8851e5a18ac11182250c26221c3fb918302ba1a4c064830312e21eea1afd24906bd2b2631a8545095232ba532c27723bd292e2ea8aea940f17545944993910e1fdc56747df8baa2f7a389c5d519351a1e235884910e225445cb45098662531c156912a8963584c40d90c28863051c1a4c48f1f320d221dbc60f12a215b485d435f8baa300a0b9c173067e0fa47a78173067e0fa417181b1059e251c52542e382e60cfc1f48f4f02e629cc48e81b1920605cc21c833f07d20b3c284863b0362473404682cf0e263c9421c94ed1e9e0d9c1b785ef1fe506c60d8890282e705cc0048509025a240c503833f07d22adc5648aa30c7e22144478f2d109629b45608a81089657741758c05084e03ec0c48a9d259e1f7c80a4173a8b205cc5328509067e0fa431d843d0f5653b43288761047e0edc0968aa305c644b4258835f06d24244218944512390b8e171844b1066298a1dbc4eb14c90b8e2848a6c82e717840b9862b14ca0cfc1f483b707ca1a1c21d912d02b22464a4b81890316264c30794ed193633cc1b482e29327577407d863c8d0f0edc1f281730896072431586870e1324ec4a54687884e2bc21dbc1731592299419f83e9132644b4343862b174e18fc443886d02b210eca768651191232fc3ab876106be0da422c8709250a041c1db87731989264e5648b1302e618ac31f88870fee2b246038b190caa32fa0b9cb1b225a05cc94c843b14ca0cfc1f494ed0ca21d8411f957f038641544c94b1b959214244c3cb81130e2b62567cad913ee4a545aa4ac98f562992558c5d720b929e62278a9c94d3141418284b30c6a13c42a64a679e5e4b32532c533235606c44818a4b8012290e48e8ac0945f184c94f82068e7f0464af346518c9e19447af45f38626579a218c62320aa1c9a0d8c63b0f6206c45d643138c6a14149b341b183620c4c21894b113c910c631d94b10be50c4e19f83e90626548ca8b845508621cc439795bd0e2a1cfc27841b1a3560cfc1f4952303620c84854950683630cfc1f48621086228bc95d87150c6a14140d84a2f867e0fa43b1876109e127b65a48886935313247834973807e360249fc321063a1a946c1491d8b0e1de48118e388d9310f438794ed0c421d8c3b0823f2afe1d1c36486fe902710bc30982088fbf0faca3146cb8d961b44011476b8c4a2254550470784aa549c56f45b58e0e) (q (ReplayFast.packedGroup 6 0x24d430987c721d2289c5ab8b690e5a4a3c1ea8b4c8fbf24d40fd802f0fb615845a947db926a184c87483d916d11c86390876f0a9600bc50f844b11c605a452647218ede152c390476f8fb656cc3b747db95e224ec3e0854b0ede18ac21395cf0fb6112c7e98afb12b627023edc96d0edf152c4f4472183f600bc4f586c98a6227c235ac3d9267d1816584824515c915f608283a9205d152e2a58cbf0baa152c589802f03f61dba2a5c6510a9618142be87e70c9300bc5fd457d8c0a15f429886490d921ad46748e7318911b26324853108521ad462489c710863b9c1a046b588521f7a2bec605005e15f463c4649889618ac419463d8c564012302cb330c5654bc30285d3889650ba2a5c6510c7a174ca38854b0c921ad43648c13183640ec3fa87f71e5a221c78e89510a9e062460f94d518151b263ed8555181d1ad631e86510ba651c42a5864908961ad43648ce707b24d3a364c54b28e214c432446b58c9210a422592cd12ba210c47187f70ab605a41058ccd017a21ea324c02f0c922fcc2aa8bf88c9318ac01787210c7e19242ea8c768c934b344ae855b108231b46318f2d0b823c7475c8c6e8a97152c574855515dd152ea3886490d9229ac96685551082152c4758f2d25825352324c02f160e155457f45d38ca218f432485d30d6a1f9e2988c1c8d6b1944324863d0d6a174c3ed84290c26112c315812b259a210442188e31e5a1fdc0b2815b1e3a089410589a50f760c0c4fc96248fb7112c0b488e28eef172c63a45d3805e31e435a844b005e17042e988e3294a579c63d46b58852184c225862b17da0bac31f83c10312221c3fb90db0411192659986510c921ad4212844b0b82174c23488411e5a3c740c48b1a8e43112c447884b2a111ad60178b010b82174c58195e715f919260fd87210c9119460fd86b50bf918f62df81fb005e1ddc2df86510d6a18ac31e85bf0ca21c8435a47c183f62b62328c5bf03f617f431586050c2619423bbcb130edf4a4c31f88870fee3b2231ec6130c7e221c3fb863c8e4324ec364c42520b91ad60fd8ad90d4714c45cb4651950618fa324c02f16022b9c5598acc8c7b512c9024605805e2c222fec02f16d11466a0c819e889b0f243b6911485ab0f243b6844c84f3066422e926b0c4a1464221816f26920b54210918711f646520fdc1fb0bfa18f447a92ab1f12110c3129349016a49ac0b792c5005e18ec31c86a30c921dac10887b10e8204120ccd59d04f20664824864c84f311746b6822f02de485430282788c7b34dc0fd45fd817607ea2b3d0b91ea914c681d87f7110e1754afb89788a0f0f6453843e18ebe0f820fdc5070a62184c2fe93531f3a07ec2b38cbe8bfb14c428381fb19e6307431496252541159e60e87fd189107ee28381fb149914c6599850783f6141c2b3860f005e14c43fd87f7104a221c4a885fd085a3e7431e909126a6440c61e8a33180e03ec16580c30ac21f6c1708ccb0aba01d41228caf2aaa2f2231ec02f0a621fdc44389510bfa42449a992ec8bfb31849a98c7a8acf141c0fd8f9d033e40ec3fb884302d210a42b388d11e362fc22b3ce7111c514c681d8a1f26862fea283d3690a0e14c49a98b188a6318e42838b371632254422b8885045e21d40c482752651141e31c8f411f3a067c5788b0f05ca2bea275c44915f507eeae581fb1f3a13ac995819f12ae32fc60e8c9b19d2111c49344eb9f3a067c0fd903b085a1fdc421888712ae13ac4a8819f0c1e159c847850708ce3d040d083c107aa189c31f85bf0ba614c22b3d2b5033e514c43e45318b5207fc04e8bcc8a0f514c61789c717f907ee9958f9d2baa572c0fd8b3689d74cac27595d5198913ae0178cb7180e435c63042758eda2c3a0fdc1fb2ac206245788b0f16322bec1e185b904ea21021f0c3c92ae10e8e19583c924010c2e1e8903083f73e740cf41978aaa2caa017c33f005e067c0fd819702e649ec56c41fb832e05cc93d893b067e00bc0658587032e05cc93d8b0d03f605f4314863f111e212c18589c716310c2e0cb817324f62bc2142c9c725d62a4a0fdc33f005e05f4228843d032e032c0b9927b0f5607ec908893b067e032c0be845103f6161c58689c901f60bac0c4854125a2224ca4a41fb8b0e2c340fd82eb032a2c3a0fdc5f90c1e20ec5854197867e00bc0658587033e0a144619339111e212c0be830b138e2e0419f802f0196161c0cf828511864ce444387f70c26065c185918302b21a4c05e9359085e05f4165843d1042221443a862902e618ec1fb81fb03122e5c5c792210eda2dcc198845322424844414913f277e14c2185c33f005e067c5aa4285867e00bc06585cb067e05cc18583ed050a184c01780cb2672221c3fb918302b2250c3ab863b0b0e065c0be845105d606240fd8693017a223c42589c7040632fc1d18483076d0e8e4ce835f8c423eba185c33f005e032c2e58285067e00bc0be8451032e184c065858702e618ec99c82eb110e223c0c481950fee212c8c189c702b232240fdc3f703f50a1619f802f02fa114406586290b0e044414287ab06bd0a1619f8173005e032c2c38111050a05f4228861305d6062496b80fb0c520c2c228835f9066301a185c3ed066210f42a092d12422224c35a9163248a0c2a142c33f005e032c0be84510c260bac0ca8bfe832f184c101833f005e) (ReplayFast.packedGroup 6 0x1d7c0a48ae507f628042ad8b208293052490e8b6e82a3084404b812f005e31fc0a88c790c1e18ac5848c73085e18fc44387f7041205640ae8c5907e20a1c2ad8c6a82bb10bc307862b0c7e221c3fb820902ba082c06489590256113c96b82eb01f61eec1a7c30313f1084604b812f03f6194491887210e4a2e3a0dbc53115b105e631a838a825f025c3d5812e82a305e4584412f825e07ec0178151036e08442aa8cfb012e49ac0ac861119ee1d7c1e48f55194621cc4b587c924a22fa2108c55518fd065e5a18c5882a304bc0a88179167605e4287819682f318ac308817882a304bc0fd802f02a208442aa8b9a842307ec1088555172908460fd8555234a1ffc56b41518aaa2d9a097c097025e49ac0ac923103f605441088ceb246233a4918860f0ebe0f247aa88730f92494464b896b17b108469188b8e82a300bc04b923118e504be04b87ab012e10dc017812f02a20844298834f0bff0fc49088ce917be18841ee8245246a383a1a7c6130c5618fc44288310a6233cc7a28c9a842305440978097086e08441f8921116661d7c192c02f16762cac3028ae50c420f7435f92351d063a1474086db09da1e74865421196662cdc1e48b0e82a304bc04b843703f62b640a89211172e2e743af81691cd621cc3e49251169905460fd8b9703f62e741d18b72825f025c21b81fb005e2da43158b090c2618fc44387f7102605640a883f1025d054631d8ef50ee211441758107031202748dd412f805e31ec088c59518b1025e0888c07022234cc08881511ef604bc088815103f62ddc3158cb12a5e221c4368097088618940978111196200bc62e875f1cee49ac7c4934902b205bc05a821082a3054404b8111025e32e4390931882a317fc088812f1cee025c0fd802f009249ac7c48159122a0d3c39081510c5618fc443882b197e153c62d842b0ebe49445df8325190231547ab434f812e49ac7c48915025e17fc0888e7703f600bc1a7863f110e21b459e926b02b2153c62d8ca91eaa329a2ffc097022204bc0fd802f16ee3174658862b08561d7ca978887009249ac7c4882b02b224549288bc1064a3d646414211842215fa2ecc75f07ba1b0c2ec925084ff09fc3a343c98ebe0f242ff45d38ebe564a1a7c6290c562dea0a8c54f16e902be0578cc4829310ac122834e822318f408881510c56052430886cd0ba618fc2ab8a0a8c7b05440a4812f0c79044604b8151089618ac0a4812f0c7a1844366842502221c84503900482231094225862b02224012366c1490c9118f601786cd17e6303c30786b482a305240fd8b548293054436e86110292155c017876f29ee18f23b7c557143d054601781fb0dba05245b491b3109221c40a84149812e1b743088149084e04bc017876f0c56112c39087a307b226cc4a547a38c22109c3d18c650bba41723d1c61115d51dbe04b81490dba04bc0fd87210e4b153c5c34721a4d63e2448a808312de1c9235ac44b0c561ad236ec6dd025e4f8c017872128de18f2390c42718da183c4c846dd825e07ec5c746c99c2a559a1eac62907a90e662e583988c7b109c1ccc44b0c7905261cc812b0af607ec09793f5259a155c424887102910e661cc81fb005e1b244fb43d58b9640121ccc09703f6109c097802f07321b74097886b012e07ec096896f24d63e2448a808307aa16fc3d18f8924d6245404184f700d6218236ec02f025e4f8c0fd8097073204b49358f89122a020c21385cb07ab112c31d95dd05d6252c07d8189078221849074399825a2e24461863f110e21b49358159173a089e5b48f55172d05264a88ce8825f00bc04b8399025e14cc0a4844329da1c3c31185050d0e1b742489612829315ec2e5844329da1d5c3878623197e05241db422587e62a7a097c12f044e07ec1cc8b55089618ac04b84430a661c844208f2d044a03ec52c863507aa15ea390c62b2ab21c82343c5050fa10f564a88c1c844f04bc0fd888f10962d54097844b005e0e7c5fd412f805e025c1cc83d50d0e04bc315844b259a2104796822501f6212443884272b9e2cbc2b093fd19ee256c624412f8af64b34424887110823cb4602862b08960894421882b1042109cae7895101f631e46248c9b088615841ec812f19ee53b4396928f0eae089c5ef468787aa0e640178687149a18aca7b93fc8d9315ec52689510d0f223c425844b073e287a1eac399012e07ec01789f716d2158422185050c462e8438794ed24561a243e8857b07b21a1a1a7c3c5069d08462b5856d042218d42bd4399812e4c7c20c926902de56740719203073223245ac409787aa025c0178c610bfb14c465f454b88a230f21eac09716310b560ca82d487171414a85838a812f1b241ea85fd0c56025c07d844b044a3cb442089350a9600bc1cf8a028d9317f4315809701f6112c79845fd83f62d540fd854b07aa00bc2fe87db0d91152e04b86510c5603ec22582251e5a210408c854b073e3cb4442862b0e4300bca978bf48a97112c4e3839f0ee10f5604b80fb005e1f04315844b044a3cb442092cd073e2b9a04bc54b07aa1dbc04b8a050aae300204bc54b07aa1c843b780f5005e28cc0618d6b194a155c67f8c5d0142025c5e0825f1b151dbe1ea8c0703f60f5494985050e42152c3b792a10aba2b244e0476f8a960f54519472196320f563b78721126a07ec01787df16aa)))) (q (q (ReplayFast.packedGroup 6 0x3463d5801704222a8c00b821101a200245608173152e109455a86110731034600b821114da005c00482112b96290a064d03b19d1005e0649257002d025e00c8604802f032403982130ee2005c04b80cb18f60a0413f8576812f114406886130b964b5c07d8860802f084c0398097035e2db400b8b6916e6046c7ba83f7018a1de4379830b1699084e03980170192084c1408577223a002c07285d906c109fe00585d88427034403981af16da084c29885951935084e03981af16da03449958b7307462e5a0d7c0170a650616216861307a9005e3d58185069e0324039809d08821c4413f801718c203440c280c9013a184c84683e3042606bc96b82eb01f606242818c7a835f16fc2ea8777035e2eca109c0d10c2601cc2e582a725ae0bac443888f01f606243fb884b042509fe0c2834f01a2032404e85fd07b242320c2c7ab00e6032404e8185012e005c5b4418580e60324068853113f62de40398cd313f60344298842d0e22027430983d9144e12941ea80bd05f645f4a218b9081930344064818504fe492417e418581920344039818516da324c9958b870b2a032c17ec2fd18d5061606480d10c26080c6578c410852112423488e3109221c415380cb294903260c2807301920b3c4a383968193061413f807316da0d942ad80d11742328c2ca80cb019231fa1cfc53118910d96995827f8a66061603985ff0f560614068807304fe32bc5c38a270c560bf463580cb131e172c4928bd085fb14c466c427f93f601ca0c2c0730bfe1eac0398711088223f44fd80d10c2617740c2862b069e0bac96b863f031203ec443888f0fee212c109854f196d084e21492cf283659344ca83c1017a0bf48b5813d083e10745de808307e906162a78b8e81c3289c1cf40d180e6038427d8073013a050c0728b2b09f6084c04e80d1002e2c22068c61100e6084c27d809d028603740728861078a1b4c0688b6d030a3e7ca56906f04fd0346039821313f613ec04e886101f617fc0a180dd01a215dc2ec861106ca2c621e2c21309f60274039886101f627ec2ff814301ba03442bb85d906ca2b6458c8b6d15f62cdc5728b0f04d60f121b2c63d15b257741b28b088c7b13ac096842507b2578c56c460587f244ac4de44fb964201cc1098adb0a9e2caa1e2c32b078a13ea2ffc2cf0e5a046493c95cd08b249622f6c28124b917662b8866286cb172c06542138bb201cc070c0e1087e084c0b791a723ce0a041b245d99676155403985c999a62caa2bbd11d167a04a22a5d3a30b6d149e4258a168a130fb428443b78b820eda166c957059913ee22785768813174420443e9883e41ea1cbcdd3072d05e62898178876b185ca68437b88b60dea1c5c9e515510d3e225854a864b03742f640c58b0e031216cc11312a50b563b88c26836307140d842d1867e0fa2065c33f01950a1e06c82d082fb0cfc0be428181a23d9a108c1c51205082e31a947e839f10e4a6e4193888247720bcc02d0ce5025e395819e80e701cc60e80970f5605760ae80730d2d05760398c2502ba025c91880730aaa30520aec0730c9214c40398af0824310b409040d7825e3832039c0970f56035cae1807301ae2932097cc79048a2f7a073c50d26bd035e04b87ab01ce183c03981fb005e035c097926b02b223b40ae8ba10c561754a97888710da3d5484885e91c5d04be06b81fb005e04bc0ae8531167505762b080d6825f15845838b670baa149a06bc07314a600bc04b807301ce04bc0fd89f7143e01240bc815d1f1249ac0b783fb01424b1450a8555148a035c4db927321220b54514845304fa069416183bb14360ed44d68e25112617220aec02f00e604bc9358159143e1d7c2ea815c82f300bc04b8073025e287c2ea843724c249ac0ac875f02bb25fc4ff412f80e604bc29889e8825f00bc50f40e783f60574097809701ce00bc3d5926b02b2183c2ea8b870c5654bc443882b02f21d7c928825b086a2f449308c4082f315846344029848a00a20aec55d025f01cc0978a3c82a312d44b1412f812e01cc3d581078ab6294a073c5d500e6025c08387ab005e039c2988b208243183c0b48148820f157403981fb005e183c29d863f110e1fdc50f903b13d1039e6348561143102fe6c78eca80e7025c3d580bf0b7e025c01780e70422027421a923124d64b147c4896f02de033c3e9810707e20fec0f2846f232a108416c81cf095a13ec03986ab0dad041e935816f1f121f4c4b7809d03fe01bc27b40e7812e02fc0a8815d02f2041c1fd89b319ee1554073812e820f082c0c9815d017e16fc108809d0242041c0d4844f0e2508464d980be820f184c315810703fe05640c48ba51025082e0bc8b32832707ec5cb81798baa02fa0aed625017d054605f802f0b9617542ee8c7518ee31942aa8c6d0c4205e20a4c62b13da18fa05fc0970f5602fa097cce917b20cbc59540bf812e04bc01780bf2462012493581590e4205240a88dd319d233442ec8bd882a33e24935891501060fec15e82c705022d2a0a4d23118e6153c63540bf82a202fc081cb3b019314c467b40bf8aaa04bc1088151012e10dc01781490a6233a42ff842b0c2618ac31f88870fee08240ad820b019202fc29889a5025625c464d8193089e1edc96b87d701f60d3c0814149825e054404b843716661d7c0a48b0f07e2484419241499666) (q (ReplayFast.packedGroup 6 0x41e4f48f731465032e0048211018a4f040288009042203145278e7920fe041c51e405180120844062819f0c5242dc028926d035e2c62028ca33149a112430780508013032c004819514c603140cf8531157906560ca80c500e649dc1a2419580e6031431d8a54832329341ea89e88013032c004818581a2195a004c0d100e629cca388009018a06149b480c501a201cc5398009033e1de41538e39110e09d43fb842d26362b520c2d36912d10326314895501a20024b1287790c7e38e444382750fee10b498d80c882fb18a40688b19197e57e40b485c1145d032e06580c5278234dc4e8907f0263158456340cb81a20024848862927c603140cf80cb084a17fc2248ab71fa5032e06580e188ae0d0a065c5ff154503160658b97018a032c00b82d116d2183c0db80cb018a005c1688b6914da03442bb826d06c22e72065c0c50196005c545877101a2334c5f8842b01c22bec309815f22b60522070c01715161dc4068857704da30f47ad8c4c8197038406580c50262031405f862b002e0b44068846918f64d345604131802e0b44098817d01a2188400b850505b218d44fc950b01f604343de801b13923ebc24989e482fb31ec6798ab7024104c6309801711ca2a5c3318abc81c3032c062801705a22c2453184510c5603444aa92ef1666239496b8051166e03ec58c87ab13f10146212941e8063038c3878d4f08860e04a76922700964ac48b9805100622002065c0c5002e0b4406580d101c604c40be818501c231ea0c2c0c501a2038c31581d5109221c46cb80e119e505f606880e3002e0384560413181a2038c2bb8cc501c30a841c040cb8aee005c070813118f2032c54b4131842a3d6c2128a85157903863608aa28197183c47240c5818a032c5b140c581c2032c06289f715b204c430987ab16aa1ff45c0413194e618a407080cb018a2b6430987ab1702172c513904281c3032c0708a6d04220b445b4891f02fa031439a84430f5653b45c092e10eae3c8c9358f89144e3ed41c483d716aa056405e8841108a3a7483883530fe22a444588d27200e209c3e1832d0cea04c43cd90530d2a19c436f889081c3032c5cb807314e62544447884b00e6032c06287ab1702506c0708b4d0d2e2da20bec0cb13ed05ae0d283f32515032e06280cb02d61eac0be807312aa18aca2c825b0c7e1dc42838c3c82fb25543d5834f14e60234b12825b0ee22bec0c28c3c82d703143d580cb2c4228544f4816b146607244e840cb82fa031406587ab0ce61c3c55087571e4601cc93581592b0656e431081950ca206448484195957a312465f833d18f105f606280cb0c421c3c55086730eae3c8c03995832b7249ac0ac817d149e064631a866c82fb194452640cb903e032c0398a7302fa06443b895b30cc631220c8c07314e651c4156417d80e629cc06580c502fa1dc4508866313ad05f6a38816b88a201cc3888a73149a27a44a885c10cc6223c1758a1f10960654514898113fe506c07fc7ab1465032e40f8625018a01cc3d588db0eae0024848862b27c6589431f888f1096032c12d8566819718ac9f180092c4a18fc447884b21220d3c175819125ae080c1088a4d148a28cc4698a15076e192407080ff09120d343f0816a818b03145d08561019505761398ad8819727dc062c15d02fa032c062852729ca3cb4442895119ed149e52980c582ba15840be8451067e03140658a4d0c1e17041758189032a28a445f802f0c763dac3d8876125a2333c2a0415d82ba23bc293415d8a4e1b340ae860f19ed057612d8cf71a5a05742e08a728d9b1584293ca150a4e287c3668a4f14e618d4282807313a21884526862b1b2e221c436860b0ad64b4a366c4510d9a2744abb860f14991b360398f230d99149e55585268acf1dc40708c3d220a159c62445278a4e0024527862b143e1844366c9e90cc62932308c625220a29342b3c1590acd149e5198a450c2228540048a4f054e223c2938a1e8d2f515c23e46739e4600ba331c5c102411946307864992a215b42e0924e8c7b0ce419b85748c0b03a448245ff8fd201ca2fecf2300e517766e08dc729fe0ffa2eac14f0305159e30785672a5d15562e5862907b2109451f894b089627bc2aa89f4899f0fcc2678c17034a4a2a004c009011a01ca2e6ca7300e515de91880d085c70b8c4e2454f816a2252299c6ab0775146631086392a6a19b2281c275166d13ee8a294b689d74a5481d8c1c867b10941eb833c88d31884682850505b232721fad3a324ca006a1eac56d0b9625e21e2c76d19110e669368210835f06bc0cf842507ae42dc2e6862909d61c221cbc62105990d96072871b08823db2109d32b0a6602fe05f8213036203441cb923118c2034405f821306ca06c45b493ef19a60e221cbc7ab017e084c0d88c61017e084c1b281b1161207245b4436581a2084c28c43618b9a18a431f888f1096075451a430ba16e0d82109c27f0f56084c05f90b706160d8658c8f5b15b10c2ea0c80d085fb18a46cb860f0ebe42e4ac842138f56084c13fd26d01a1084e05f90b7017e18a458c842509d624ec49e40bf8f56005c0b98a97002e2a8c00b81730b0e034431d870f19a62a0410980e3009217bc55b80be8427005c0d78a6d089606145314115822a1c020d7c0172b96247208dd3c101a3034400b883681a3034410880171aed) (ReplayFast.packedGroup 6 0x3fe1668b72819701cc05f8017001229b410988d91581032606886210062032400440bf801a01cc31580170256002418180bf0c2610b40a4863f02be05940ad888711d229e43fb92d705d61eec90240bf801203441b2862b002e00c45318b0f15e20cac1e3913b089e062c21588051012104c405883505922c641c68455242d02be2f78dc6801b02fc03980d10c4200242168613002e02bc0658a0f02be1fdc0a488870c7e003449686a2801b0344006812c8197005c55e8ac1024224b453640bf8062002403980d106ca2bc400b8a63166606bc05f8b19086e1eac59d875f12fe1612064c2cd15b102fe0188b3312aa0024068836515e210ac31086b5001a2b62039c03112aa032421280730196031407f81310fee210ca2980bf153903fe01880091f3a03fa065c4250062255431480cb088e5452039c0c9084a1184018895500e60314539857b256a03fc09887f7110e18fc315853b14da2d541eb90e881ff417456c407381921184018863b00e606040578b3314c6058c18583d70bb902be85b80fe80e700c44aa86290c7e221c3fb80c9015e00240398441059e1c6c0818f2b2409040e039803112aa18a431f888f10960024a5a90632ab22b62064c031015e032408a8a7302ba1eac08d8103020d05760188b191466301c0be92a0822b00c44aa8629019618fc442888711123cb43fb87c3180a3b240e48115086e002403982cf1ed61c6c18683e123ee2e5a064c03112aa02bc00480c902ba1fdc443863f0c5605f43d58103149e56644fb417d80123e74949415d815e03240188ec90f56046c098ca73018a00c44aa8a0f09d6274208dc96d13d1032601889550012161c314863f110e1fdc76481c90192045653180ff87aa2af2064c43700e60b3c7b5871b25620c34985864717de1d92057c03128e20844004818500e6031431481910c7e223c42580c902fa514c06580af16b62444022941b1f9a20e407f40cb80622c3c1ea8c9a815f00c41088185018a0644a3886290c7e221c3fb817d019602bc9f9800881ff00c457283d517bd032e49a896c819300c41088185018a01cc2209123019102be0ae8b8e806302bc1cc811b015e00c40d88b69015e06c401880090422032c4a780ff019602bc01881b109010446282903281ff31e41c4860f1561032e01880af03622502018c009015e084407f80cb088602bc10880ff29da1d5c00480310222424408a8b9c82230844004819528322e5a05fc1b10c0d00c60578211022203fc31580bf07ae1094967884910e2365c7ad81b1038a00c46794111817e02bc004821101fe3d6c065909081ff52d405f40cb8e5a032a05fc0ff0f5603fc05f812b015e0844311800908861c3ca7687570aba32bc282872d245636842418cbf076e424207fc0bf025602bc1088623001215842ae850519c23f442f99091015e0bf467b40bf815e06c410881c5022203fc2bb80bf00623312088c27f015e0844311800914a6156c2828a3d1fa204442f98a4e822302bc17e8a4c815f02bc0888a6d02373e7400441118222188c0578173023604ac00488d7150204c455192cd109221c4282819f0dd642420cfc0af0b4d04c608d80af0f5604c2088c0af289e046a057c0af001201cc91c81111e462e3a088c557023502be2fe811b27c602bc0628595001201cc21f8b5b01aa244431288db0d16028c2ab8c9681470b3c22c8fc1047e028a057d4b5015d028e22c80a31f0902be31280c500e6002405787ab1222236c345819f0b2a3222057c12b015e49ec0628073001231844868110815f01cc04680c500120a9cb12888511123cb43e18c05015e06dc64d875f2316328a0dbc073023e189431d901d0436049442687b0815f01cc00481b7015e2ef422a91e8836f047c312901d033e086c82d8125109a2f220cfc11f0c4a0b3c21f8459203a3f04abd821b09e20a0c092878c823709fc08d82e30886002403980c5059e48e40048a1f13ee368c2ca8a288237046c0cf890b01a1067e08d87ab033d032e31a9139024a032a0cfc9d1149a28cc2ff860f084a1ad44fb411b8c76046c2bb87b08237274403985ff018a3c8c29d85550c2228ca062c073002e29ca004c19f036e084412d811b00120314626805188d201420cfc1b704b6067a0dbc215001203140db812b14e607ec54541b7801207540db4215842a096e062825b042241fc08d425b801203142ff8a8a833f0024062819f216e0bf457b4215801203142c3852b001203140cf8a5707aa2a1a0eac017151506de00485cd1385046e0628009033e314408d839f15f5046e08d85611429032e85e86230a0a542c259860b136e15bc3f240518c72248ca9a950514b1002606587ab00a200240658211018a067c19f81c5025606dc081c5610205072685b82fd166506de22b8623086a3e44882824708f1032e00481c5018a067c19f80cb030236fc0d7c16302be2cca065c0cb0012084483f80c4832b058c32840cb80a20024108812b018a067c065857b1cf2177c2b08ccb19ee3384224842507ae2f2a065c0cb0c1e570a065c94d111e212c446856119950146062805101964cac062819f13d2041e2988a4c81970144004821111f20312028c009042203140cf8051019625540838195141e057c3fc87f710de210c4468cbf198a18842eb863708d206ac46f4195801208440628a2d166d))) (q (ReplayFast.packedGroup 6 0x2e12045c4b501162f6a010c009096a31f400484252ab2573c42185f70bf633b467a855310da15fc66f85bf011613da008c0111f3a0024046926f0042023493780ef002203240b38cd481df0024046926f0876004416792391b460084064c33f022a0522046c08d0f5a03bc008819901922da4092808d01de3c8c0b9862d24d60e2479980fb11ce40b20b9c0c9143d04960648c6081df0494077808d0c3e161c221926b1f1223d49a4816f2a4a02d4318860b2bde1512077c0c9011a287c00880ef248e0232077c0ef0026469c182861f087e239c10b412596c20232064c0c90f5a0232064c08d0f520494064808d00224c840b98b7301ae2e5a0b9ca890c5a0f642128ca310164b3c64d88450ebe2d843e18c930d7a1632092c0c9011a00449908b8119120f2465f40d787c247b4a2940c9811a47240648ba10192049404691c901ae49ac7c4804902b206545aa8b4d02e62e5a06bc01108b2472430f843f059e03bc10b818502b22e5c1ec875f01ae22bc41581a12b3d035e2e2875f23162d32064c12507b210940088459011a161c31680c919ee1d7c221926b02b24b3c4058841108621140c48f2d105621b43e193812b3e3d54a9680fb065218543b38b610c62406467783bf11463f5a064cf89024a065c04680c9183a01240ca80d6819304940cb844b07b210943af85c508ca210c422886d0f861e6c8c586bb0d7a1714046926b009205640b781950b022f4424180c90321065e0088459011a187c21f82cf1e46085c0ac819f032e0686194957a833f29342ac8ce8832f112c1ec84250ebe21dc1a84125997e04942e28f89011a49ac0b78049258a00442c38195032226dc141819703e607bc7498bc8832f1164a6395bf083e0ce486488c483230234935816f0886064400841958022161c53a83f3032a26dc04494c72b7e459c1124195802229d4221819188b2187c2c3873d26923f0405a857524e90496046801101de0a0c22c82cf024a0c720c2c12510710236046815c820f041c935408d811a161c0bec009064d0236467808c82e71d7c2e2897e82cb002467a41358012308a046c011011a48e413c408d801200440468cc9173e1ec461183d92b9201243168a89268a32844208f2d270203ec396928f090d02360048011087e0b3c5cf87b10c961c444888b5b15120c3412980d501463282008c01102ca49bc614816524de00440468a1f0f1649bc4678184811b05cc09a858702ca4724008877924de49ac63c8c590b8a1db41e7808c82e70594008817c826b04d40b2926f002205cc0c2cb692812201443c819718f104d60b2801102e605f409a816524de00445b4838900e504d60b280111f4e02f407781a51e4649bc5b4862d01fa5024b14880707821f7409a807503fe17ac639855318d505f69378c6082e705949378011143d0596008927b02bb002463e415b801200820a4c009149104c60048cba822b0454004802113e63e8c51241158012315c7d18b64806310549da4011806200440048c4f022a00c4008cd37006249ac0b787a91f12110c30f86330b0e004447a934921e602d4305876b025b47d42ba41218dea364208ac115001200c423087b1084a0cfc2c3812d024203fca8c8fef108a1f0c004952d19e9048693581591f12110c212833f08b60684956909f00d223d438794ed08da1d5c958911b0c8e10841dd832907820482096c00924d6056431284610f62109419f858711b61d5c95886c90c8e328400484610f62189446d8757258a3e2406a864d24d605bc60b8159084a0cfc22d8473099e0efc3ca8329024348947f74115822a046e3d580c4822b273401841079f12110c312927c8207173ca2340ff80122162062c009199100c601880c501a3002462740c5818a00c63d480308197002452840738c5a573a018c03101963694935816f0886467c312858718a22d840398c410aa23112065c031018a032c935816f02b2110c8cf8625067e161c5cb8a17108621b4113861500e62e3a065c4250c5a573c5298a4d24d605bc0ac83d9142e1d7c2e28843108a21b43e18f550b021e6c30a84830d761af45228a3d0193369c2f584fe818b00240188b9f0012109431695cf14a102fe3a58574811b3b340f98eb6806300c405f8f910c4644140b785870f5601cc0048cf5119e023205fc0090062188c2c384431992467c935816f0f52002466480738a0a18c43059081262d00c601887ab00121ea46644031806232fc00487ad19e900c60188073119e1eb4046c00919420f245cf407380e62d846578cb70aa2332a039c009196a15646634031801228cc3d68a50805f10541174017823218d416c8505186204fa006c50d278d00260048f9d001a00bc0b98009249218ec00b80c50c52023401886131e9e1ec43bc8b5b2c4a38e405e863f11ee0f12018c00d02e60314017803100122b647a78595161d00360398009001a0e5c068400d801a2da40068073002e02fc065800d001201cc068836517f610bc00b8a970c2605240b08c7880e703243d58072819700340188b08819300c40068009143e2c2463089351f3a2da205fc5e1152d01ce4a0800d80e651640064073801a172c062400d817e003403980d10012188406486130196283c3fc87f7105a210c443863f0c4e03fc591836b28a606243ab8103086e4a8c3d3812d0e2a1da2081d3411701) (q (ReplayFast.packedGroup 6 0x2460842478012306211fc00914ed08ce0048bb4844f00245e2422580122c5210dc009164d08560048b04842700244f3421180122f3a100c00915f107fe0048b9e83f7002467e41ef801233b20f1c009147107560048c3e839310bc6cc41b7880a26e42118dc0836301bc03084f883533974724914b1b89069e6e484c71b89068605881372a8d067e72c8d251c32203c727419d8c3e3d2c05c411f8bca047a0ccc62d031a171ca2f8f3d0f0651da0cbc9010d1e1054123830082ef019425c40898256023400883f908fa05dc8488333249a469c06a8c17274602240fb41959146061629b859a8207187c9b140d78c36406a014c009006600a406b91c9236e18743d48385032a31ea06bc02918f62cdc5ce83d91ae2210c3fb903b19e500a60048033003b00a48db91c9003a040c06b812f8c3a0e12081d1c90f52061200ec029239246dc00e81991612255c2138c59185231cc8de92eb05d100a600e8197033a0f640818029172e39ac9008873081a455a014c3d90e6a109c16d844b0c5a145c9a790df2c52202c07d818919d2326c09785eb19b257345ef82610db600a2097c2db0b5204bc1308e0c82070f6456c844b226a210442288310f863d145878b330b8a1d7c3cd918b02061aec5728b2101360fcc2f5820109fe2614978419d803a2c245b4844b0c5a542442088431e5a1fdc9c080fb18f2185ca258692832f06643d4819683331ea463f4191813a1b6a092c0091671007600480330c3a059c092801d18fe334c9be8c730aa231aa00ec9fb07b2065c00e8cf3166e1b845ce401d80120f64019861d033a066400e937d1f5643640c880bd1ae21ffc5cb401d95b22ccc22585c50ebe0f2458791e315ca00748f6918a833b0024019861d142e210c669937d1fb621b42df819d1666172459086150ba506767358cd90aa233a20cccafb21be31220cbccfb19ee437c59d4195884a061406b8cf3166e327c0b4875f0d91035e0ca8b0f01ae2cca0cac191142e30cc1d18c488323210c422886d0f8639ac64d844d19b1061667d8ca319ee0e8c59d412597f60494610416780121ea40194125983a437c57840318022424495580312551047e317920c822b045414e87851dda1e2478b41158eae21fc3c28f110f1e3bba064d243181902e6008909105ba02ce05980b90022424493581f103c626b40648745024a2a82064c9ad023e059a05cc0b301722a843a287b0817302cc4d692c50172429400890910f3a1d942b78749019204540ce881b0b6d04560089091016626b405c90fd011a3e24221862511ea4d2405a935e819302cc05c92b1135a1d943a486d90f3a4b14852926b02de02340248f89002242440f981e7057a06444db8071096102e600890910bd202cc4d687b10e8a1b1c2368aa1004615bc3a48f94816749ac05981ef03e6061423a815102e502ce0c284751f124b140468049088603243d88735016602e405380652a4a53b44958194816749ac06481f102de4b1404680491f12110c044801b0166045471440c98012061423a808d00920044848819703fe06a4a8c82c7019206620cbc01121220234935816f030a11d496280491f1218940cb80b903323b542cd80b5003601c415280ee833300248308bce832f012416341919f12110c31288f5269202d43474185802242442f4926b030a00448488191014202e4714419581721e740048e431c1e158c71d41919f124b14935816f24e602d42f4862503fe16bc27e418583de554a0b9c00919bd059e5a58f832bd50546144823309be135477e41339a7a04cc6c641258eca15bc3a490c0823f02847104115801202e4a8c82bf075e3f2a064c28904663b8426c8ed6817300243ca8c5f07ba2f12046c02120fa0044848843f011a0b3c22a9261119e561c8f280d527460b7c010808d1ef207cc935408d80421eb40048125022a02e4064802120fa0044848843f0f56069c9358f89293e20fc0b780d500360544a80946d13b248fc550808d04ca2194210846f023d05461f8877303fe56ac3998065261d049608a80b90192008483e8f230022424446789d9093e1eac9358f89107e05bc06a8c17119212ba08ac0b90042004484883fb23c24e64a9540b980421eac0048011212217a405c86db019200849358f8903e604540468aa1119e420c933811f852a1d6c5da411580120084a4f8f8900224244064926b02de305c0f881f30bd202e436d907d0b424ac48ae87330a8e01a41528be68173004484880c90b421674010907d26a647a41fd841b022a0fd406a9141235e02e208ac0c9004225aca8083fb002242442f480130f563e2455087171f060d1a077c00917cd03260089091034e49ac7c4816f182e4f240048011212200847c4926b02de305c9f487ab03e607c40d380c901de1b6c06a907d0c6a12d48f981510c12150c81f8265052a2f9a077c7ab002242447c4926b02de305c06a81a720fa4fa44ee8635246e05440348609092a150a064c0112122114c1dd84cf22c601a452f408d8012123436d8e6881171af47f540218042187c00891d121210086010801121220b3c21f811f0f62192c38889110e5a0c34a3e868b25921d943a683f48043002406280cb24d605bc7c48c1702b23c8c4b7801121221fa49f5864b0eae022c0108c3f05aa310c99e8c468043002404593eb00422d945c68b93267a) (ReplayFast.packedGroup 6 0x1884216815f02220814100824684c30754095942904c21884088856b03460574217815f040a1fe443786f902c9098631081110ad6068c05981d5030209cc1538617268605a43fc886f24a61d7ca81832f04c2160c2df838b047e0dec2418099288108062b581e38ff221bc37c411b823607542ac81fa8237068c0ae811b0166143c03d81d51f3a4ad419c812507ae576a0eac0090195068e00483be82930b54100903b054904c693d80b881674d4caea81490bce4ad495484150f62068c0f181d501660f1ca76813108d6210c3fb82d084d70ff471441e3abaa05242f380ca83ab05242f395d5077d068e0a485e72baa4d4c0d1927b0165068e0a485e92baa14644d792ab0292068c2cb879f0b61068eaea851903c64aa420e841525564ad49a981490bce0f1c2f49415034618dc2de86090ade15c42a183010e520e1c837823b0cfe1a2c17c80cb01ea4eac0fa8095125607520f1d2a9082a4aac95a81490bd2179caea89d92a0216843ae86fb24f614643538283092e07d4260815b03c505260a4863708c907e66488c8b0ab2288a0a4d3532baa07e40598149256a04c20a4d41504d60524068426ba6a657540fc80b302490526224842903f24d4caea83c70712119c42187f704d609d481d814884d71124214846710861fdc3d88e7f04d209ac05e84a50c1a1c3c915426b889239fc214846710861fdc68282698aca185c15641f984d2068c95586fb03f109a69558075148e5754a0a811d0602232404a9353067e0f1c0ad835306a20bf418e941b0d86211c40e82a904d209acaff83268713068caca838885a30494a1581ee8263099411282d124a604c22b2c4292856082413c816905590e26955811d0602176495a83891b11146649185188ac71c5438143c3851209e41e182e282730a0408b932d2ac210740d681b3047a533409c456181ca42d22aec3eb243d156e35f936d2835155e2ab8ef10e763baa2abc7370e723ba22aac54f098e358a2a7c54509b613146ad454589be13744d445418c02453221cc3e5176d030621c80c08a7713b436d41b7830206da298cdf31a4a071c6e5452b8a56386c33b8e108a5719ec33c8e528a4f37b428a8d728a2f17c405484b5251a40bc42f8a5e8a13381c25e8e048a0f454445c44eb8ef238e426ccb9917c5133e2cd95ee89630de41988402895f007467844998d122482045c7790db632b45e38c3b190e0f14045826b1d4d125678087371dfd0bfe220870505fd12368fd84991e7e4aea244c60321e9121e911923a889b179c0f3cb17003a2cd2085c42927dd0076095801d0902122200eccf7021610a400e93ef158d042e00e90df18fe17142b68fa303f6042c21e861d0852328c1f6875903ce30941278be9050b0f8c71441e7848639cc1428eb51ede33ba085c01d21be31fc7d1862d087a10a46518c5107da0cc47a7810b0a12162c5f4818907c6202a00ecba103f6043c319801d19c217ac232401d89762e840fd810f0c66121c2c3801d2ac24cb44ab89fb089a170c856841b082a07b40f3410f83f62e8467b812b158e043c2398189031e37acaa64487891a04ac1018481090d123692381fa891307ec30e8fdb090f07ec2448c7f090e2cea244c587067e12240148a6089130f640fd926d24d601ec4b781f103e617ac6778cf719c20cfc3af84851db6351c958900109be3b62243d26f27ae01ea240c10f167649ac0ac8dab174111a663f81631661043e5298cf703f6572c08741b1887228ea087c633236e07142c38ca3079a2cec628861f23d649b4612896f20e240ac63f8fe3021e43cc03784690a8a151c0d8850b291511f615a893e88a70024aea9561089a07ac55343c5878a33120f3c1e708a511e6556846d951e3362232c61d0c8911368568fda82eb232c319861f122a05d46b79302825f4cac226812f236e2a2c232846d2ac206248db847315f511b623686f7236e3132239c429297511b62c391b72b96296a234c61d0be2406a232d1b71879114e494854f06e904be4ab91b7188a15440978c40889b46dc624443f88964fc49c14245848a0572215cd1525aa41821d4c5050c6222cc1d485488827186c34d92fe87eb451485988b287bb186c91543d5a62a45cc4a241d19c8634940e88dca8797116c32f902487730ee412d43c9a1be04c21e3c0c5077e0f640ae43bf82b6032a1dcc3e501890ede21c8421278a4adc06e83968507291c95592a9185a0c0420d951c8423050482b80970bd9075614181d504224f6416f439fa05e42cc08243998ae2498c3bd841705f10e5e20b8d94871b135496c438993b242921c0c895229d0dae21e937b08b618cc30e83310cc2196437386ed0eea453c30588950aea0ee4a67801307d60a321b0c159020500ce0e282032a910026004803280f7002403d4353801223ca1a8c00913f90d360048562868f002455f434580120f2a1a1c0092b910cf60049542867300249d4432d801241d2195c00920050ca60048a7e864f0024512431d8012284a185c0090ac90bf60048a3085d7002452042e9801215a2171c00919290b7e0048c8e85a3002464242cd80123282156c00919c90a9e0048ab8854b002462342a180122dc214ec00916f90a260048cb485070024655427f80122fda13cc00918e109d60048a1c84e7002454a42658012317a130c0091535096e0048ac484a7))))) (q (q (q (ReplayFast.packedGroup 6 0x86e6ea873b1bad086610c8db5097a36da10cc4d3098e36ca109c2bb0db508062a785450aaa35620fcc0912319078e1639207057906d628484d3098e380a0d9c653222106b61518e0e83531eb4004411d8c3a0022066c25f20be031e01f8142815b186c282927480b7016c17580cd0425016e06380c3043500d634e9098804f151c012c11d004a001c013845b08ae117420a841b0166014411c807b0c6e161c08b822921aa06b48148543042e18242de829113b2125c0d48ff1015a0a4c01a8dc11b7237146e18dbd07fe016c19f8255101a36ec33d824a806b08e403d8ff113b2125c4708255006a0de4728879d0f52393c39b8260815b02ac20189be806b0094149825506f21e743ae86910d4e00d472d8e571c261ce433740358946217401a8e17015a38620d4c117035208e43d48218835308e43d481a8835b01440138415023a010c8cf804b007a4354114811708b6115c22e8445016608e403d86370a8618242de89d903590476013841b036a06cc08e41b580a218dc2a6850d163906ce013845b08ae02cc18081b31b0a1d420d9c637004e08a418085710b7a116c02889d90246117486a82390f7202cc08b80a508ae111403d81ad8f523e0c2608ff1035a32bc1138b211d2e33320d6c9df146e3a5c515411d823a57cc1804027804e02cc0288239256a4cb420c84170f5a10f4221957b0401069e63f815f08d1067e24b92fd1e6d009e8c781b3035a06d401380b300a208e403d86370a8e150c78c8117023a049c1808489271e08cc86a819f03f202ac1768235047613043dc917113a6078c21181a6847711c47f88e28846b02cc201840113a608d20fcc0b300a2009c8c781b5035a06cc31b8f190a8e150c24490d5033e049c9c78239022e0474119830103f208f43d686371e32151c093938f083e014411c854721aa06d405983ff13a606b418082510c6e150c24485bf022e04741198127036608ec3ce837912e609ca11dc07b04760bec26080bd195e1bbc59089751d2e33a211ec251058e45640dc935511e107e612883c108e20b1c0dc892e833f067c3d486da833f16fc3d48547024e4e3c180825105b608e408b811d046608f436a86ab0f5a067c15d87070d5d067e1498fc90d7601ec15e83c107fe09ccaf8819f0eae32bc3cd81f9116a2c844258d3884e7062403d81591212076c9d587ef108a11ac519419fabe21e7410c8a53033e09c639b8e34847b09447e4867f0cfa08f411d95f104e2244c10c89ca84e323846df426199222c7c6568cd7088e3a5a11ec9092a9d08eea5b9148846b01443d792b51f3a02cc03d9473015647cc36d8259098228f45768bd08467187c4b0934882673c2c2698ef8804f0144210823902664354013963d25fa0d6449042278dde576c5904027826610844c480510f52435431b947b045e4cb49bd88990f5a187411c80b30b0e3f6c2d28227004e08640d4ca530aa22912013ce3904660a4c0d48363121242ac0134233ac3e38a20d4c025067e0a4c12a81a906b21e747228e3b1c1e390c39b834c835314ac0d48e111c26386c34f84a31fd236ec4278b82835306a4125869f239e2032113c07b14423fc410cc5530abe33ba0f1c29322a904ce02884210472078c099420181ea060403d892f07fe373c6c689cb2c0a245a099c0510c3a18dc95a822f0f5206b409991870ca619844c641e383c6014444c80b30c6e06043d682390f52463c0da83ab026624bc1ff95870ca616cc2f28bd70daa24ac47841e38c6e196c1178133836a0c8a078c0c508920342028c1e300a203840d180b30c6e1ec4221862512de08042549109026608d407883ff080a116c36984f911160c041bd950b102a142c29c91b1271d04ce02881a301661442078c1d500a203843d88201221212a425d81e312de02cc03d83b90346161c11a812301e2548427c86d3051a3aa475581331a7a3a3c8bb807704e2442c73a822704662064172930681e308d40ea805101c21ec40f1896f0402086488484a90c4a110c09581a3016618dc44584f306022d442b8950b0416142c29c823b2a021d2422d837b0eca03c48bc423b8c4a110c46d804915ea0afc1d79488846b014407087b1040212a40d1910314be5084a808aae843312a4028844303aa04ac059944109ea222c369946116a206cca6a420181660e2c2fa80510c4a110c07087b10772068c1008aa111b61bf43a08ead07fe116cacc9103036a4e3ca248fc1096608ea100c0b3071617d402881e300f603841dc81d50256068c9588201256a540410c81b302e601e473d8d4a843302cc0f1807b00a203841dc81d5025618dc9a085b504323e6c6a58e0100f20b7a100c1a3016601440708a8c83c7014473c850500a203843d8870f08ea586a08dc70b2c3a08d2028c1250236068c0288279256a0b8c92982ac80a3078c100843300a24d0409382cf258e06b40d982872ad6006a028c20103c6115c0d180b30c4201447b5871b256245cc34387330d1652c417d85f501d6036411e94bf1cc9080605992b51f3a078c08d81a3040202f4139826104f109ce05980eb01b21e4c11e818127f5098603d82890672129a100c0b3256a3e7408d81a3040201ec14483c306723a5c1564201a65e078e08d81d5034602cc10080c304fe0ca412986210222091c2b581e32075080608d81a30166098413f832904a6) (q (ReplayFast.packedGroup 6 0x16fc3ce81e70c32081c3fc87ef04f201d40d081e107ce17c41e08665010e26e40a6837284f3056431891eb02560b6c0a081190bda053c0a688150c1616c422f850104f222f4174886703023ecc19f8373049a0e6c709832d1c1509fe9be8fdb03e607c40f181410db617b49c480e882f7572c0bd8aa684fb056417880090c620a048f5811d23a206040bf8c2b06660edca8584450a02002466987a919de0bd405e91eb088209f400487ad023a1a8402d879d090a0dcc5988cbd078225d213ec00919a61ea467786f1017a47ac13c8b3a84e7334c1398717093d09e630c851b040d09d639c8eb284e711040048cd320422482136d0390932126a0ddc007001622b40dd426b810e41ca132ca5f0b7a15c42f64261823a18741df425f8d0a3fea11dc15b02b908d668e84c91c91080622587f0833b0e3c5274133826612f42638f02832f065c1f383e307a22a620cbc439114105ce27e820100b503a627c84c100b5032639a8e9b00a102ce242805a80ef3764a18405b80b6097c657405d8e7238d202dc0b302e6016c620805d0c3a474455683e508d6210c3fb80c919a201dc60691eb164210a4a188cd880ef01dc73986f5164256946c840c980ba05cc059861d23a22ab41f2846b10861fdc1368cd31642303432a8cd8816703a451e805b1882017403b817308c206740598b21170e10a4a0895cf04c2210c2fb87f710425934064960681d32ab407483e508d6210c41081730c3a1414064852908ea11b459040e9947a098403b40c98de228f402d8c4102e61c6c6068427245a02f40618fb108ea2c8203bc23502e5016e11d844b00b6109c16d817300ba18bc30e80e919a201dc67080c923a22ab4ae892cd1642210c221926b12be20840ac8f89032e02f466c82e710460b246d18c6a81d333641328a3d02e6187402e862f0476112c02d9509108614143fb950b26862c8423a860b24563ec42b7871501d229a42b1426582e6187402e823b0896016c8e88aad2a12210c3fb8cd90caa49b45904251a69e103c1c9423b82e62e1c9908b2100ba1174954847880b7303402d823b164205cc79187a904c908ee0b9805d0c5e016c23c85e70f523384906826080b73e740b98a3d181a2e1c8f582cf08962c843d4836519c2334411d8c6b1e9e324c1e78975017a3d8c02d8bd0847705cc8f58b212ab2210c3fb903b19b1072e20990cd07ea4d5a075c71b088203ac86641978476324c66c819718d61d7c0b181ca832f324c1e9846b19260f4c2df81c508c205cc1288197170e062c42287ef06c2076a0cbc43b02e6187c02e8d85042e4b140ac846b108a1fbc86981da8157439c318861f015614140cb90e0815714142cc90e080bb02ac556805d1642097c2368cae815702ac12fc7ad02e508d63d48ce0815702ac51e8cdb02e60174590823523922e1c3168caf089610a4a1f8f332822334407d88430fee4d5c45990b300ca336468086172c9d02ae657817319b60174590823523922e1c214802906620fb421e8cd90b8a15b430b87590156093c1428bd08157112c2148c0d259a21044218f2d0fee4dc4104818902b2162a03bc7a902e501be2f8864480bb08d412f8caf119e05cc30f910501c20df40d4896b147a336c5568b87031a05645e880ab07ce01dcae08d0f08a24104037806d1a3e017468b425f99b605cc2218907170e097c12a8aac84cb3384130c55919a1097e0b9825f17a2118430f8cdb002200847a583f301363e24935804918d633646be891507b21d7c13e91291c8d097e23081730c3e336c2218907170e0954556801100423d2c936926b181a31ac66c8cd102b21d7c30a8f5523f2494212ad4f11b55094e1298ddf097a3772129c4c709a6376a07ac44b079e3a2479c4021a3d649bc01040258c6218749cb80f51dc64e542d88539004903ae91580eb091909466498aad195e2c844be8cd8849718748e8423d9f3a3eb211dc447192508d65528cdb0eda324a116c22d00122db410a422d801249ec0464215824a0b34065815b02ba494c0b241ef8c3e3dc410b94b700be412a02dc6bf0e6a0a4c880405180a2016c12d41e983d20994214821483d31094216822480b7016c0fd87ab03aa056c1a2826a80b707540fd805b03de50640f4870f0c4204ac491863901661414682922b0a3254d482c90a3228a011c8a790b31f36464c27141ef83f6016c0ea8d050c421c3c915804702561eac0ad80b902fa3f7479f90a511b61b3ca9a90dd03fe08ec6cd41e982561eac098405b83aa04ac0fd822d07f20fec05c81e90e5a4b2402d8b5b2ab608f20f4c1d5045a0fec09583f90172016c11681d503f61c4411a81d5025611040f7822d07f6117c1fc80b902fa18d4afa955b206a229c1fc81f503d20254ad7423d8e2211043968911059e0aac4088320846b0bec15b93aa845b07540fd87ab02560f1c71441ef83aa04ac11680b30af6004411a8125045a0cf409583c72bb607ba11ac0c5045b10dc7bb405180a207520e5c9371eba23fa028c2350396014207ac6370a2208b2028c1c500a20a7415083cd02b63d92028c05102f9016e07a8d792c0a016c129423b819603f406841cb846a002416683c7018a032c0ad815d084a113c0e58467019617dc2fd884302b621b40ae81bf837e059211ac7ab03f508ce028857a844f1094113422987be31fa113c0c30681) (ReplayFast.packedGroup 6 0x1a8409980e920f2018435290a71ff21ccc3b2824f04b90186669807b0012110449087ad23d61ea409582db027233bc0308e2b067e0ba44338fb30a2609340e883671c3104e61388e328267334c08e800926fa01ec3508fdb0f5a47ac3d484ab09ce14dc29f93770dfe018400fc01f1c65022e004811d00c63f6c09b827301160404094c1850be10406094805a8117002408e8063026e17b408980550882000c49080bd04e61ea48e8808b04224ac425c900101d1022e089811d001247440e2805b1fb6046408b844112421eb466991eb0f5204ac36d80e922c616c429f84b90ae6403495881f707820d9c1f6810119de11340458a2712e9040635e84951d9e47bc0bc8d4280c70154004844100062484140811d1fb60504031937d23a209ac565809b03d60fa41cf815680c70504004811d1fb601542208003124209cc66991eb0f52018c099830d059e0b4c08084e92b8e151a080c07b00b61b6c080413380c6334c03d814100aa0024001827323d61ea404f805b026604060808e30826700243d4811d20f20a0a080c6bb02021cec0d384d31b85021e2698e2a80c7334c03d8141001204747ed80550882000c49080bd04e618c414087a90ec21d8c03186a1081609f402d84f1010e415c12781cf00360f0429a839904a606240a08075001204747ed85bf0f5a47ac3d481df1c621fbc422846b1632058435e8cbc810f41b428b406380121104490835d028204747ed87ad050217c4043809f09d240bc0ab80632b96587c07cc1971c51018e08e80091fb6050422089210be213a481786310a8e1ba41ae8281010e055c0c487610ec6403c279809f0976334c03d8009088224843b087630a8e13c408e8c8d06ba3f6c2df81410f5a334c8f5812b1c72018c1b380f91cce39347118e570a260caa07cc7871c51018e03a8fe706e20f04031820715ca05845e1897517a501be0d78b0880c7101c1a78a2716f236a458c4061841a33ba02ac009023a1104001892100aa018403191eb1fb605040bd81f1233a06042f8836906de3c9404f84f3052a1074a1284ea80c7002408e84410006248413982810f52044c2f68137029e16c4074806326fa44ac8ea406380aa002408e8441000624841398137022617b40a785b101d243ec318860b0a163f6c466811900c247ac0c085f10ec20da41b786cb077610ac275406180121104001892104e618c48f587a9023a018408985ed026e053c30585b10a1603a483c82af0d5609fc0e1818080c30154004811d0882000c49091eb1fb605040bd81f100c646740c085f111020da41b78f25013e1074167920a80ab002408e8441000624848f591d11102018402a811d00124744220892123d6050435088d503024cd43b087632572102a030c11d0012474400182730c6247ac2f688cd026e053ca8585b10416142c0c080e90d4e1bfa02ac009050247ac3d4811d001247440a086a1030230ac33583690ec60dbc13e82be800702f413980090f5a0a0466991eb0f520474095844105b61c5c17a82f100c209e403d806f0f3a064c0d08fdb046a1a840c080f902fe30ac02d8283067e0ccc1db866b02720dcc14983eb0b5a117c18183210a6a04cc7438219036a19e402a8237101a205c3ea800303161af41378e22846b002408e8fdb088247ac66982810f5a17c40bd85bf00ea056403d8087013e13a4279814d0a8e06041b983c1051e081e0f08fe70fda2b9411a87f70c32081a0c9c79d001201bc05e82f500c209e417882730f5a0a048f5811d08820b6c0c98249095a006c0a782878b620502124caa702562cf40a0801b030204640a6881506e6117c1cd852b1c1a38b468c82491c3908d65ea8bc11b562d120c9c05b028217b40a785b1025322f411a406f817a0bd40308279050211043ce806f06f23a349e385ed032501be00487a904e61c5c66980bd05ea018413c807b0f5a01bc8f585ed02522cf41418141010a018c142c405052a06da141d0fd15761b52037c00919a61eb43ce82f105ea1c1431891eb023a11040098283050a4a6c037800919a601ec3d691eb023a12ac7ed82871f560a2407486cb080a10ac0db428980f6383404f84f3080a0a8c0db428780f60ffc4978dc1050e068404f84f329721a6414a8422850f2a9c0de89be850701ec62983ff125e1a8402d8dc10aa2245a13cc71704e600243d6828119a647ac3d4811d08824df48e8827f04d61e7400d8e8d0052318458c805b197e1ffc2a88cb280c30bd405e80090f5a0a048f587a9023a110413c806123a23f6c226879d04d6006c746802918fe330c3ff8cbc84d7020c42d4061850604a42f68cd300f609e400487a919de0bd405e87ad23d601840c9820d98fe069c10641938f3a00243d6844101820de40c9833508064a6c04284b7202e151a030c009050604a42f68cd300f609e417882f50e2e09cc31887ad050247ac3d4811d088209ac94684b500b643f40748253010a01840d38fdb0a2e411c0c9428399a601ec13c80090f5233bc17a80bd0f5a47ac08e84410f3a3a3463f81a705061a84106c1e70c3210b410687f9105a21bc14384a707ae10348dc8cf6850f1efc66142858676557489283b10ef10a0e318806f00f6314c0d395ac84fb5844800427999a6002408e87a904e61c5c17a86f104fe01ec13e815919de0bc405e87ad050247ac2208fdb02f6))) (q (ReplayFast.packedGroup 6 0x4484842759aae06ac6b042738356357a138d39f1f05022616282c711460222137c15b012d0996220879d061909761de825c84c31db465140358dbe00d434e83070e45097645183ba84b339340768e5e84a71094504424f870a114a126c61b082648ac27088b2849312a4850423782324d5c97f871f2a7d08d621393ae844318b40c68f2d10ea08842c980fb126508ae0e9819f1c9508664318fda8427364c7ed42118c6229f2106c12b042901f625d807c841712ec245405b89ae016a103c55300b507862f1805a83bf157c02d41d789aa016a0e9c4d300b5074626e805a839f133402d41b98992016a0dbc4c700b506d6262805a835f130c02d41ad897e016a0d5c4bd00b5068626f805a833f136c02d41938d7a016a0c5c36b034505fe1f1855a82f73e740d5411b8c6a046a016c02d071905d60e283da82d305bc0ba4057826e260a01ac0570069025e09580b88027004c04b41578b561d3a097c12f00110546130914e800b185c002413d88b2406208ac61f1ee200f47a440ed89a2016a05bcf2300f502268b880e880f33ac439d8eae809f1cd4028404d859e10cc22a8420803701e402d40018002022434685bb00360504065401b8d1a01348b88631204e1384322400180021a3402680890632006c187917d22de1adc0118305023215cc05680ca8003000400dd301230a45c44cf918522e202248be804f0a7a138432280ca80031a3402691cb230a45c4155808922fa006c027850f09c212ec14985bb000214f4322404f8c36148c0b440018a7e1d1c0fd855701da013c000401b9f3645f42878089009a45c427084bb230a0aac149868d0b76472c09e81570036054c29f8151015a14843a381fb01da074c000c30b0f9e000200dc04d1f3604f41d383b322fa02248b884e1230a0aac03891cb003602dc911817b20a20db408a417b81620bcc868861b02d3267c0654157809a1a340a5800f016e488c1ad919104cd05460a985b081131a342dd8089275504f618a83ad1f3503b66a187391a89022609e812b230a013435b80710d1a0544058801b0112148c07693bb0b6215cc29f930c81db01348c2813d02a202242918071016203b43939050811304ac03d877d01123f320a8c68d0b76229a09ed185055638a434685bb114e45c4270813d03ae38ba09ec13d0d1a16ec9d5413da2e213848c282ab0d1a16ec0e99305119a343a099c6a9023b061425c40dd8122021400d40c797862b740b48bb0809f34440eb81cd1bf5012e0a884ff00b5000e00180dd0456047402783c119a6002400180dd243201ec3d68441018e013402582f715be0f6a08ec04f19a6002400180dd243201ec3d683db0006001c220813325aa013c1e0800901ba48643d687a904b20bdc1cb81970a0e4392063c00301ba031c09e804f0782334c004921900f61eb408e80e907b609640bd839705fe12ac4d340c7809e0f040018cd30012037490c807b0f5a06e41ed40bf8b62061405f404f800603745f2800301ba013c0208142809f0024220800301ba1ea43d69219018e0bec1cb804f0126055c202879d12e5031e06e80c682af016c36d815682f711040cf805b000e002c074815102f316c40c295ee82af38ec2698e40826703741928f6d059e4bcc97140158aa2016a001c003002a04fa082c2751c81022e2be84f10209021e5bf818d1985018e1e2801d19f501762578cbc802b17b40048003216a09cc31887ad0502334c8f587a9023a3f6c0a185bf00ea018c3ce801502b2003c0a7814d03e2182c2d8807b0a72022c0ab83c103c21fb43f987f7116a05e402e81330d42099402d8767010e1e6202ec05d1c6105e6279821282af050c7148fdb03e201ec1f3815707ca2f220abc09f23b6016c043892f1c6233741dd408b8006050c004811d1fb600546c381f100c61bc408991eb0302022c15888a51c7238c43bf8390826733bc0f386192c3208245bf8cc3080e5702045c0030286002408e8fdb002a361c08c9283291e38e471487871c61005600480630f3a1c140018143023a3f6c2f68119022642d413986310f5a0a0466991eb0f521104045807b02ae314c2f8809f09e613a400a949b0a86182487b9153090e0eb409982ef036e0f6c0d64015801204747ed8003028617b4031808b0c6209cc3ce844123d6334c14087ad216a044c08c815718a617c427484f3013e0cdc03d8179235e150c30490f7074a520c0998015050905e6004811d1fb6000c0a185ed00c6022c3d4863104e61c5c3ce844123d6334c14087ad216a044c08c815718a617c427484f309761c14095833b25361ae429c860b201a150c449900f1c7205e4293817b0cce35fa0bdc88310ba3e5c71b8dbf170638aa0bcce27065638b20abc45f02ae100c1ff83552be23d8a0abc07b026624bc6bd8e3b1b82145448b408b80121e740a1811d1fb6046408990b50f5a0a048f587a908824df48e8809b03d607d436d81570116117ca3584eb1fce0bbc1db831e82af07d40f5937d077a16c40ca8e3902aa0eec1e28375005104ce7b093c48117002431887a90882577c19b90f7063e4f4c30482f72536150c20e86b12425018e0048003028604747ed827319a61ea417d806300c20ae436d4063828613cc030c91b19de0156719873b1c61000e13980090f52047422080bd0006248402a8063023204dc04584bb26fa) (q (ReplayFast.packedGroup 6 0x7a4039815d078e03c4092846310861fdca158269029240ec1138923048d01ce9f98031877e00c40f48125078e03141a1846310861fdc0ae903b02c900c606280cb012e49ac1e395850062001418195fb02ba0d0c2128467108621b40ff95cf0bee17ec0df80728063110c312870f273500be7b480b321f9008601080c91399008601080e1005e00c489780b8806303840188907080603e2018c021209618143198415045e10ec01087d902963ef2017c0e3263e259c9348143082a415401e88c08043038409a80bb004218cc30f803102d23dc410b80db019e193401740bb826a038413780bb019504d609a81a3026a431411f80e101f108fe09a90c5047d04d603d80e1080a38a4070817481df04d412280ee847f0384201405180a2049211dc61b21a1018609b853f0a5a1d1c03042078a4630c20fdc1fb03a606ac78441fb9dfe06dc77b41cf83be081c67741ad9236305202dc1ad00b6073c72441958a6a17c203fc00300fe2482099c3f9005102ce33e867f0d9e1b44327823b03f608fc677820714a60964076851303ae06ac72c80b305763594321814120ae04ca059c1fb040e294c076851303563964059819501360ad402c82651de63c4c1e99067077a0eec64c419583ae03b46b286830c8606540a04265810a39847e38e4284c3026c12742598d0238aa127cd1d03723922120c1d71a4908fe34086cf047608fc0fd42358e6e08d211fc67d07b908ee36881df03aa1b4433e86810c3a3f6c7198e2b0e6e075c0d58e351a3238b429a90ee846f08c439b8ec103ae351211acec103563b1a118c231035606e46a942319dee075c6ae412183520482100d05124e204be2d880e8824333149368ceb025e187c77292470b7e3e24935822b017a056403d83e51842048421386f50402364403a908b189908ae9358f8904d62452097c16719f504860b3861f1dca33ec6108b9d025e3e741278059045631ec86293d71efe327c67580bd079a0482115c16719f6187c7728c2107ae16e442188211f1249b405e8c4d25d233aa10fcaf1112e3072104c4b1080907960f28d1d03a6348a0f2c1a103ae39320ecc3e50469070ea2d940282f705ec77c81b91aa905ee0eb8272803b00745f0416f8ef238e48f784d882bf098467d413ba2fe44f40a141278456096207fc0ff1c9a06ac72b40ff83a603560db8e4880a3057c11d404d82b21572002c04d01a203543d580c503fe068c39a80510196025c93592c508b2189409a815d000a3d6c39689970af624c40a7811081ab1ec4051c0d1009a068c0ae8aa101aa04d405181a30092110cad180ff242208fa07fc1a300922a8406a81352b4603bc1ef83ef024e50ea06acaa1014611540d18aa12a02189493581072b0614440a7811101fe0d1c6ff40a388aa068c4678011287a49aca80810703e607940b793c9107901365508443009a1cd40288f8901aa0344488868b014501363d880d11542110c48782cf0346115402682650e9a4c2c27893510045049ea9e845504ee11fc97b82bd0cfe11f4a1e805681eb01ac09940b78c3605040a180670f7a18c4282957880b309e455180b714da016422d825b1132298c2148073024e04ec54588d110861fdc07a4059953a096c03d82791546111c05b8a6d01560f3c531813b00b2129209dc13b13a2096c03d80bd01864bfc38d8a8081330cc43628277162254a404c90fb1e6901ce12d8073016e29b412d86332b3643cc03d8735214602b48168ff9201904ee05b8a6d04f22a8c12d8f9d151605ec09d8a7b0412087c54e840321e648ec9ec417b843e096c05b8a6d0c6609e4551823108b60f3c54e413b84f22a8c0ec8a81084e02dc536825b1f3a2a2c7f7821f04122a7442287c3108620840e18ac702f6064c04f89a3157a2b041f09571152e1d5c0a88d750275087e05b811714d905ee13c80b714da096c03d81c31546076454084271f3a2a2c7f788450f86186c80d85bf0f361d5c55e875f152e05ec0a84209816e1f120ecc0b714da158403d40b7800a2a0413c8aa300f6096c38d80b714c6504442187f7043d02de00280b71501070e3d4825a800b096c00280738f522b1a002c279154601ec282825b0c620014545844b0c3601cc4e881c305b2542c39f87bd032608dc9e5950883870014545825b00f61414318807313a204642a4872f0e62070c13c8aa30fee210c96641c380f6096c9368a63157a185c282863104f22a8c21382db0c3640ecb268209152e02f40ac81c3087a529c1bc8faf227e07648b8407384f22a8c03d850504b618c40028a8b084e112c09595091082210c79688750fee01cc2bd843f0c5a4dc460280fb03122a742a49059094209fc5318443015a2af42b585c50b221d9c31e813c80e7096c03d86310c3601cc398872f0482298c13fd34315790906282824103863f643e88563099501cea5881de800b09e455184270896087412d807b060600144e880fd0c621414a8495cf00e621042fb857b104e1ff48298a630e3e4c5ca5884751f61001612d87a904f22a8c03d825b24da298c181844b2a12210c3fb800501f60ea410fd2ff017a03d6b2680598c2e2af2002c2791546112c03d926d14c6109ca8488430fee21044138f2d059623a421f80f5043e0c2402c8005157909f67d790f11ff6050a13cc7ad04b506b668f81ad1a3908961e482248023) (ReplayFast.packedGroup 6 0x37a40e38dbe8103086c0a08143035e06b402c81810086038c1208081039a38a471b80550566262c09a4081835e06040b281bf010238cc39b8dfd038307540e04241835e060407191d9041e08e6152823884370a4c0d78241035a38cc706821b18fe0d2c6df421b8056050409581390a7e38b4029807d0f9a3e5c7d98a5d04361ed42768dd084831d5c550818084633a8c68d41c18a72036a0cfc1192079052e0cf814b055608c20cfc14b033e35740db8d66833f06840dc8f08829709040cf82b1038250cc8658047054e43b40a542a7855a432a0e0ce4f03820ac40cf84b3056a226c3dc82a71f9237940e38e08856b3f240a542b1833e354c6b382ab8d02125c340849d2865067e0d08d530556067c6b242ab8556168c15687b90a620a9a156c2ab0b2e02b2155c1c1055350cc0568047214a194c32790bf0ae90a9e03d81d103810a8e277913c824b01940924275836e37820b3c1b703423582093c27503ae06e477d4073836a01cc113813a80e7049c039816704531aa404541958d4a022a0bcc143028202c400180ed027603a4035819524d603dc0058178832b01ac0588003008603dc48a82a70be100d606780ed262604dc0f8807b02ce0a4415482ab052602147f682ad032a007c6778229054616b41578e911d7e3b0401a8dac855f144c0e98ece855b4c4c07f42aba62642bc03280fe8553022c36d92b1010a1d52153c0ed03090a960d781bf00f60604ac280ed011a1e841019349025604842408cca80330064067811481ab035475e42a39c82074c71d4291835a0a4208ece8b09660472148d2fd05210a5e822822e85230a5c00a829101fd0a862a3802f01fd0a5e14b815d00290a5e14e816901161e7400a8297023a05041de8e391c62074c3bf8e52823b01ac08e429d81da034214bc04920710a463a2815d01150a263a28f82815743bc44f814080e701cc055428583a2052209ac1351c56144c71940af85f602ba02dc4f700b500260da80088157392c0d58e54806302ac018423b847600c203fc07f00610486090803084930924018404f809e00c210cc2190061088611080308427084c0184211842200c2126c24d006102de05b8030850744c4018411f823e00c208ac115006109b613680308397072c0184025804a00c2140c2dd006109fe8058030815b02b401841ef83de00c213dc413006109e62a0803084ef1224018427388ca00c2137c3a9006109a622680308207040c01840d781ae00c2132d0d50061096e839803084b34df4018424ba64200c2123d1ff006109164838030847f268c0184239924200c2119c239006108b64598030844f483401842258d4200c2111d1bf0061085e9ab8030842b22ec018420da1ce00c20ffd027006107a6317803083ab190401841d18bce00c20dfc5e5006106d63188030835f17ac01841ad8f5200c20d1c633006106463d7803082fb191401841698c8600c20b2c61f006103b630e8030813b186c018400980620024906809d01da395409d81ab1c9503b60188009241a027409d8073836a03b4724400980620274047809b02ca43bc35480090a8201cc3a186d911762764086854a80e701cc0b2c031241a027409d812682bb000c7c5415b9d461014082414b83a23c320a4d02d006104d60958e0d1c56346414b8e1c820f049403280f8819300c428280c9020d0496018902d01e23ec407c81370249005e01886310c36046400b87b2824b42cc9ab41078062186c350882f0a5e01248fd40fd89de13a407cc0310c363ebc09b88b281e300c430d8a6f116604dc13e40ef81de075c0e98d6881df3c140d08d5681cf00c430d8715228d038602480e881b7175430540d19fb600c2065d1f10061028e50f8f5b146500560e78015148902363d6803081171b6c05986d480e7026c0c8405b80b6348472a81af1c9501a614a9143051500c601881d480a343b4024c04100e500c602487ab009204ac018404980921ec402882d70419014602c81c500920144024815b29dd01263d880058256012400287ad034602341ab4005811604ac3128435276a4b1407087ad00920c0c002831301e101263d681a3014604ac07080d100923834077808b086a49ac7c49211206a032c02f806908de0af2051c7ad02560384051808a81a31eb4070812b011610d431287a701460384095808b0c4a10d47c493b5206a1414292806b00be03a413d8d9f01e1028e93581a3011a57ea045c12b0f5a1eac070808b01463cec0ff40cb886a0f52045c7ad03461eac312812b01a20044116808b0196036a045c715022215bc04540db886a3e2c9a4810701ce115482740d18f5a03840ff80db1b3603f43d6835701a1036e3d681a30256096c07880db01f21eb40d187ab019638a4237810681f30f7c0ae40f18f5a032c0be40db8a0a1eb40d186250dd5032e0d1862510ae420c221921101de3832064c61b0a0a18c416c8c30802b00540e78a528013092c00440afa32e06b2004c2d7001202ba05dc6db07e602cc05d40c58db2441c29940bb817614cc36a40bb8db602cc7c140b980821232057c0310f61025e2258a67044501ce0238142809f17ac02c4031877e0574039825b02ca013c03983bf0062058c04b8181256a15ec2e380ae812f03240184073877e032c04b8215077e032c04b803102ba01cc112823280e700c41df80cb012e)))) (q (q (ReplayFast.packedGroup 6 0x26847dd4067808e068c0a080b100ce23346b78fed02a6426c07b90212385023e3c8808e80db050c0e285f10f22026c074965700da0394131409b838a04240a98169050d01b601b81bf005a01b4023808f816e127a036c64f04ae4dbc16083eb00da08f40de40378be2168c074803722fd02260d78148810f00cc017823281070a04008405d80be141404e852f039603647369034806700cc0dc81a11cad001e04e82a9072a47ec02e800b000e133a040c56d02c23c9c30b90ce80fb14140da8d9d046501e607c94b706bd01ae0d381df1395018e22b81bc805300a40dc81a11db901860da854280bb147497e4051808e4294329900d015a45fa01bc51f03d2050403382068067348c0db8d1e805335240db8d4c803f050409f80651f89007629680ae802f06bc0e8801f006e017400b8051003a1eac014809b0f9638e41e284d907c63aa2014c1af03a2018c00b401d835e074400b80ab00a2007c13086da802f017401b81d1035e007404181f10136023c019917102763cfc53791fb1ff649a41bb864f273e00a400b9095052a018463f8bbb17c22f741d18ae280c349a43d580c7078a09d46f34033803a020c0e881af0066018409290b3010d01860d780fe8067007c0d780d5035e074400e803300c206bc0e8801d010604fc03580ff216606d42a480b5000608ac787406b83a206bc0834033806605740bb80fe8067049407f401d80ba00dc00f81af03a2022403c81af03a2007c01b805d00fa02240a180bd028245c409d80491e7e47ec03580e30066193c9db828b0102007463f847b178d01f604481410ef201e402491fb0e8e14fc837828b09b2059c76940798ef203a407788a305361362035c049214901760d6805c80c702ac02880c880bb00dc0d7805d0db602ec059809b034a066c0f1814302820114579405d835200dc0d7806322e204ec0248f3f23f601ac0a18141006602f407180d3118e01740fb8daf2bda44aa035c1af00f1018e01b81d1035e018c0f5825d01fd018e0e881af0286050407488a300d612e435983bb118e05e201bc1af03ea07b401b80c500c602ec0bc4063818a01f40d78037027607d40a081d101be1b6c074806b09720574359803300c603ba06fc1af006e07d41fc8179018a01f40d78037027607d40e880ab04e2022c093815d002e018a062c1af03ea00dc09d81d1018a02ac064c01f049d03160a080e90a7e021e148874680fb00dc0fa83fb07ee0fc40c881af027605040e886db01d201ac25c815d0d66005c0af80ee806f02340fa814301be03940d7803722e2432c92583f9210500de0fa814303e649a404e80bd028207b400f81af03a200dc804807d010e03a403585b12bde05543ce87a51cc601740c98ebc810f050c80480ab0db602ec1388133078a049a03ec70f006f07d40a180df03e649a405e81af219643b40198037035a01760e8802900ba09a463f87ff198500de0d781f50286037c852864f21da05040e883f907da4edc0b7401f890600dc86581af03a200dc00f81d30356395c04381af035600dc0e8801f00fa07ac6f781f503e20714062867f1b8a39742188e3c818b06bc0fa809b03d61b6488380c50d56325c064838306fe3a82064cedf1d31021e0d781d1006e007c0d585131cb1007e24180ab04d6432c8598747003e0abc6774037835e074c0eb81d1019200dc0558d42806f03240a180870a1e06bc0eb81ab090607143ce817b01e2343401b848f0af221543f1810f03da344c0a3816d067e0d2c8418d2e821f34340a081430a1e07140fb8d4900ce0d240a287bc81e306bc06484830f3a05ec0eb81ab03e6352424180e90cfa0a243c181268193021c0d7848303a2041a043c1af052101f60eb8d1e8067052c39d801f1a8606e48428ec2802f00cc03e801f028214fc074802d00fa007c0198735028204ec02490a5207e044c00b407d805a00cc39a819501161aa40288236806701f4019802d010e07ec00f8065216605a429a408780fa00cc39a802d01161aa476281ab1d7d00ce019807d805a01e689e80c901e1015606485f080a7019429a90b280671cd40168033032a022c354823480671cec00f802d006603b475e81ab0a6a3b0a019c735005a17c4041809b0db6007c85980fe805b06bc015809f09e600b404684051d4601e2016c1ad0b7e06bc0df802b00ea027c027808d00431014751805d004200b430a861719de49b40f3402180ba008401981e6805b31fc02e8163005a330c04381dd29263d52016cc7f02c600b448c812100662cd2016c10f173500ae0d781ad1c66050c015802d0302083c8ec80e30472023455084051d464ac439d8fc31d5d00b6029802b035e06b402c8e330256015493581a7005a01f2040cae317ba1ffc5f0407d8256374427084ed15c238b46ea889d1c1901560158141035a38cc39d8139033e38c2029c02b035e06b402c8e3300fa01540408223028204e40cf805281031014118407d8282050c0d781ad1c660604021816504821cdc0e08d44805700ac68c4055a4d6069c68340539a12350c39d81a6805706bc01581f900a605040a1926b0162000c13380e701ed014e0a081810306053c0b291d9040100ae14981af035a01647198e0d010200ac93581a71b7d00ae33a802b028204ac09c853f1c5a014c03e87cd1f2e3ecc7f286f5041601542768e2a838f) (q (ReplayFast.packedGroup 6 0xc4fb4017843e301a006c1bf004d002e316818d0ba2058430b8199080e018c7db878300ed000e0d68003002e06fc25482650432084c13c8277007a44dc1088119012649fc83b4003805606d400b8009011a09cc001800d00320a4c005802d080a03343c0906080170a4c0a0810d0286000c076802b002e2cf47f6843d003a03dc9ef8151001601143b180bf01c24b7c09a4019801a050408c810d0286023400181b504e60024015807b002e2cf400c8fed10d203dc0dd805c803b00ac00b81b50286000c59e8fed0282043407b800b01da1e740248537007619f40704019800606d400b802d1f161e94841904f10ca006400e867d09ce2daa00ec009058e0b041cd83fe803300243c0815b17d100360468003002e027c0068be9001200ac03d8033175200645e4400d802e06d413984ef09e613a4049809f000603b40158b3d001a1e743d0802d1fda1d8c8cd80210a1a03dc00e4021802e2cf47f68093013e00240da860b294e01844bb9427051e3f9a006c1b504e6005c00681510059003600b81b5011a09cc27984e90126027c2df800301da00ac59e8f8b2bfa1e94863871d0366008401b800d294d00de00b8b3d1fda00ac7c5800906f221a486c828d1fcd008600b8093013e01d4004802b00f62cf40ba84050042015c0828d31212a0c5c18888b721b23c54911827f205e02d487c402b802e06d459e809d044e09f43de802b09c212ac9158563006b15cc056402b836a005c113809d04fa2cf43de8037028204642828061009e00d42768033005649b400480ad00860172027c09d245613e43ce91af0dc6445c19d86ca806f03f400b403381da005c0048225154e5584ae58117265a027c01980371c510126096860a8033005c0248165044a023c0ec804905b63e24067844324d64b1400b8165044a1cd4004804f02ba4c040da8b3d0cd21f4c82080db029e0534372871d0cfa06cc00c8137025d006600b8b3d08c2002400c8665209e2d3409e869900ad013e0b280d1002e00b459e8fec8093005c02480ed044a22ac02781d9171d013e592946719c5012637a801701da0894024804f03b20f941288b2c809f005c07682250092112ca33805e8093257456c403f831a025a01ec03d02e6016c340803f009207fa01fc04f007e089400b403f802e00fc00487912ac5013e0ab80ac807f016c00b80d70092558a01ec279226d00de0cb9119037900ae00b9301005606fc01b868d00d900ee001958902a100d60278016803f002402c40198282005c4cc8214802f00d400f803b01ba00240398051015a05a400b8129027e024400c800301ed006601a801924d500ee01a807302d2005c01e810d0a1a014c2a44035802e05040398009006a02740944035806a05e40394035802e050403c8072802f0154038808b002e05740ca801f0076151c01f82b9026e007200bc055002e01c200cc0730012006400f808502d21c9c9368f89006a0a4403f4055807603fc01f8095007e007c15c87450076007201fc03b0201007e02a86db003e01f401f8095826e4f3a01fc0550db601f43a2800900760e8401f801c80fb00ec080801f80e60154004801f00f305a407a4071807603fa02ac07302d2005401d800901fe061400f403b807604ea023c44b28cd00f600481e9008d00ee039800900a900be005803b0229009e0b28069000e00f423a80e9005e009a034c5a30239018e4b283b48083010403c405f966e076456c4029832e100c014405d838e346202bc293080a01a2019c39d00c6100a00ac0070be100060da80570002027400a84e102f9005600a80570a0a06d404e817d0b3617c2000c057036a02741498faf0002019401d805d09d205f2000c05f00020a4c01991ee80bf0a4c04e90cb00ae06d4354867d22ca05f202bc2930466005402b90cb222e004202bc2930466052402b87430a75015e0a4822d0526005402b8001053d015e04e88dd04be4332008c22d013a3ebc46e80e8800302740da817d0526015c00091630a0a0274270859b00210006046829300ae1adc8658563052602740da805700e2017c0be8007219602b42028411008600042828fd90f4a082202fc29300ae017c849829300be015c35b90cb0cfa45940a4405f85260004830809d00ae01c402f8faf007600240a484e90151017e272804100bb0024054400180ae00040194057845a22dc1194033a1964be41af4017832a08ca00ac0070291002614e8007835e001c0d68195045208cc7e480090135001e0d781ad0012074400b80150066001c0f2400983d60022008c8a3045a0c6411940098012023409881af03a2004403e805705460104537825f22e208b4119941300ba017c837930880fb06bc0e881ad005e01f400a4057835e03fc0d781d1001206b403290b300ae025400a808d026205a40ea82171f5e02bc826405780ca06bc00481ad014e00ec1af80148013005c0044011aac23a2c0d1822f082a02ac1428247002202c402b80b906bd02c605581a3015f091c23b40ab835a005407682588137040411481e4800f06d4003408f82424242033d56f0c8d010e0a789772022010c1af403d83de00f48ac8d3f1d1501462b885f0808f17c40394037806e06bc0284037808e06fc8b48036808f4c040234037837e00da023c067008e17c404786890922026c4668140813706f408180c101ee) (ReplayFast.packedGroup 6 0x40e280190016004400d81e101da3484034802c8003002c004811f0022001c0008ae4802300242818aa4800f047c21e80ed08b62b0c14c800711521414054818b0e364e3a007c7ef108a11aa005c00500160f94221800f048a11ac42287ef172e176c07681c501964b140ac8099169a004428280ba80230fac714400f801e03b4013400f800a00c40e280a30ef206f45b9818f0eda37fa005c031000a2e02004c015003e0f9423588430fee02040048a8f19d10026005801f07ca11ac42188210fee210443a8a8f0022028c00a8013001e17441018021002e016c0048095016631e42fb85f902b210f42048c9b06620a64164953105c21bc4121815106e21d5c1f5817f17bd00861f2846b108a1f0c42187f7151e17447b587570d5a05fc64d8bdf004202f401c8205009a31e2010c71b0a5a08ec24983ca803f005400880a3003e00847b5875700c632fa010c00b005232da00fc0150026004405185d1197e058486f943100c61fec3fc8757104a1fbc04c89b5180e31845e48c89087a05441f5845b06623d3200ac429002a007c38d932f017a432c00880a30906017465f401f885e10a46034015801600a42148cb6802700145cb8005151e2e02008c00b047e02aa007c0ab0017012454780428013016c01c400780da4d02002c00b000e00440098015000a49ac023905502ca14147e8818d0ba2161c10e8159001202b405d856b029e013c9208411044237d471c84ad0fd61e0c2c48dee8013410400784ad0459001600a80090052001465b401582ca08940474013800e011c02c4007800e007c009808d00a2002458c4013847e0046055800b800e002c02c8047006d002e0038037000a05940058225011e0954024400b838a002c017807301620194116844304da0a82005c47500bd00261f281c2800f0024101800b0172001c00a81490171001e0a48505013a001c008859b010d004604e80af219a097c1af400b847e0024008808d01da028c005825900f5002e0058cbf03b23072008c08d0406004c0a4808909de13cc274835f045a004438c80788027004c10e82030042029c04180908043004c3d280e701da00840a48505037e139c116823310a60c6c278803500e21082010c01301ce00841198217296212ac05285630c5a00d418284930096001c02c800b031a32fc04b8c1c804313c401a802109f214fc042402189261494182808a8027080c05a81488013004c05c80ed0012034400381bf00f6023465f800b01450026004844b00f60f9404987968027023404e80eb0026016411f80a50016042c65f4013813a1c6c86680d91ed6000400980fb050a001c052862d004602840108067007500863168020807732fc0c390df191231840b5912b0ab9008e5e4802188523cca009c09d0e36433406c90cb092614140738f6b088208b410b95e7004212ac2568a6f00fe008c4f1806105a601f40b88013278a014c8c09334803300ec04d8018807708b409180410161006601d835e8007000c0d6806a800b001400c40bb836a036a05cc1ad039e006205bc1ad02bd02d6001824c8167072400c40b1800634fa057c00309f502ae0ef80188037006c00c40a9836a0e02053c1ad04dd029600190908147000c2bd409f836a240204dc00313610266a718018812b43a400c4093abb60062048d3ab0031022e6808018810b229c00c40838006536a040d31b003101fe0d68ff880fb06d444a407980064132039c0030149016e0618018809306b46654043835a33da01fc00301e500f60d68ba0806f06b459d402b835a2b5a014c5590031009e11285050056052200cc08d00060064519401d8b7e034200cc003149a0024013801900061184013803d003a01ec1f28a450c2a00dc0148a4f01464ebca01945f13fe109c401819d141a21b40d84029835a000c00e807b0052176c1f28a53007e1d5c4b7846b108a1f0c3cd86bb0492064a01fc02902ca00745508225052100de0d68003003a01ec2ed8a5305264dac35f88410006118479694030af638bc71881bf009100a6013801d006e01ea013c027003a01ec7ce80031ce2519c4f440278006009c5068283004a2782013c027035a000c00e8a4514a61bd403d83e51f12092c05e8d911429009e0d6800314a60074522895d13d1007600e8148804306d4282809d21463f64278400d8006003200ec021000606d40d68505000e027401f8015003a009c02d859f0b361a3c0218233032a4ad4075906f04f603fc8b8825f0051007601f80150a0a027400e802b80b6166c347856f000600540038475258a34fc015401d803a00dc03b403f800e016400181bf149e01cc00c862d003a15b42df803f044228343fa94d91e4627a2039c07300ef001c02c407380063e7401881bf149e00740398189031e2b0c377946713b501ce0018031003a11cc4f4401d811a0072038c1b50ea501b61f5809880c303b44d5405f835a026a02ec5c70101016e04e811080af011c2884055808e560a029c00703f901460478b36809f1d2c8ba4049835a1b6a023c003010500963f48024808b0f5c129403d800600642258a328077000c03294b6806f000c4fb89e9008e2932019c015029100b60a481bf010d00ae0df823301d21a940154029ab4e06fc003879d256a0a5c161802880571414b0d80e90236022a010c003149900760018a328033))) (q (ReplayFast.packedGroup 3 0xe00280010012000c0038ad1005200aa003c00500062da4002800707ca00044b78003172e002c206870d105626ea005c005084a0f942ed804508ce01d400d884304b621b4051865d0c2a2e3a003c0051702000e00080ed038a000c221824501963e24962805700aa561401f8e8b013e14dc01280a30ef224bc1ff89cf0b1e38f2001c0ed00260074001800f044a028a000c0090016001c00080151632000e0f081c503020f9400780a3256a0ffc0018dc0801f00242c3800f18ce004200ac009023e052400885bf15860624007801380122c62007c3e5001e01bc0ed4007800a002c4c340018002001c95a8032800f) (q (ReplayFast.packedGroup 1 0x1dc0468001000610f40038005048a002400687791c7202dc0148ad48013001c1068005800a000401e800500522e3a003c009006e000400480291655) (ReplayFast.packedGroup 0 0x53a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39982 : (runProg 6 (evenMask 217) (s39982,get4 s39982 0) p39982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h80 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u40 := (R (R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s39982 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z617 u80 80),Z4799,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1463 u124 124),Z5455,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2314 109),Z7346,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z167,Z3739,Z167,Z167⟩,⟨Z972,(R (R Z4965 u63 63) u127 127),Z972,Z972⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5653,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z7515,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z317,(R Z4162 u106 106),Z317,Z317⟩,⟨(R Z1147 u88 88),(R Z5120 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1871,(R (R Z6719 u24 24) u88 88),Z1871,Z1871⟩,⟨Z2764,Z7755,Z2764,Z2764⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4552 u63 63) u127 127),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1369,(R (R Z5267 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2160,(R (R Z6939 u16 16) u80 80),Z2160,Z2160⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3528,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z4838,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5498 u63 63) u127 127),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7416 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z187,Z3813,Z187,Z187⟩,⟨Z1003,Z5007,Z1003,Z1003⟩,⟨Z1765,(R (R Z5701 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z7603,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z343,(R (R Z4250 u63 63) u127 127),Z343,Z343⟩,⟨(R Z1197 u88 88),(R (R Z5156 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1967,(R (R Z6786 u16 16) u80 80),Z1967,Z1967⟩,Z2791⟩,⟨⟨Z544,(R Z4652 u106 106),Z544,Z544⟩,⟨Z1394,(R (R Z5309 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2223,(R (R Z7075 u16 16) u80 80),Z2223,Z2223⟩,(R u128 (R u126 Z3197 126) 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4871,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5550 u63 63) u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u128 Z2467 128),(R (R Z7438 u16 16) u80 80),(R u128 Z2467 128),(R u128 Z2467 128)⟩⟩,⟨⟨Z256,Z3974,Z256,Z256⟩,⟨(R Z1038 u88 88),(R (R Z5046 u63 63) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1821,Z5738,Z1821,Z1821⟩,⟨Z2647,(R (R Z7648 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4370,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1315,Z5197,Z1315,Z1315⟩,⟨(R u103 Z2023 103),(R (R Z6822 u24 24) u88 88),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u128 Z2868 128)⟩,⟨⟨Z563,Z4733,Z563,Z563⟩,⟨Z1413,Z5364,Z1413,Z1413⟩,⟨Z2243,(R (R Z7191 u16 16) u80 80),Z2243,Z2243⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z931,Z4917,Z931,Z931⟩,⟨Z1606,(R (R Z5607 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2515 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z287,Z4074,Z287,Z287⟩,⟨(R Z1116 u24 24),Z5083,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1846,(R (R Z5785 u63 63) u127 127),Z1846,Z1846⟩,⟨(R Z2705 u61 61),Z7712,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z472,Z4490,Z472,Z472⟩,⟨Z1344,Z5231,Z1344,Z1344⟩,⟨(R u40 Z2050 40),Z6854,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u126 Z2979 126)⟩,⟨⟨(R Z591 u16 16),Z4759,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1430,Z5404,Z1430,Z1430⟩,⟨(R u60 Z2261 60),Z7263,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z694 u13 13) u16 16),Z4804,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1469 29),(R Z5466 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),Z7383,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z175,Z3760,Z175,Z175⟩,⟨Z983,Z4974,Z983,Z983⟩,⟨Z1730,(R (R Z5662 u63 63) u127 127),Z1730,Z1730⟩,⟨(R u113 Z2556 113),Z7525,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z328,(R (R Z4186 u63 63) u127 127),Z328,Z328⟩,⟨(R Z1169 u24 24),(R (R Z5126 u63 63) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z1906 109),(R (R Z6752 u24 24) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u126 Z2771 126),Z7782,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z512,(R (R Z4586 u63 63) u127 127),Z512,Z512⟩,⟨Z1376,(R Z5278 u106 106),Z1376,Z1376⟩,⟨Z2197,(R (R Z6944 u16 16) u80 80),Z2197,Z2197⟩,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3563,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z767,(R (R Z4848 u63 63) u127 127),Z767,Z767⟩,⟨(R u29 Z1503 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2383 45),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z191,Z3830,Z191,Z191⟩,⟨(R Z1014 u24 24),Z5016,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u103 Z1796 103),Z5711,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2604 113),(R (R Z7633 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z347,Z4270,Z347,Z347⟩,⟨Z1254,Z5161,Z1254,Z1254⟩,⟨(R Z1971 u104 104),Z6793,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u103 Z2819 103)⟩,⟨⟨Z548,(R (R (R Z4671 u63 63) u106 106) u127 127),Z548,Z548⟩,⟨Z1401,(R (R Z5326 u63 63) u127 127),Z1401,Z1401⟩,⟨Z2230,(R (R Z7095 u24 24) u88 88),Z2230,Z2230⟩,(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z906,(R Z4884 u106 106),Z906,Z906⟩,⟨(R u29 Z1555 29),(R (R (R Z5571 u63 63) u106 106) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2491 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z264,Z4002,Z264,Z264⟩,⟨Z1042,Z5057,Z1042,Z1042⟩,⟨(R u40 Z1825 40),(R (R Z5746 u63 63) u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2661,(R (R Z7667 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R Z429 u13 13),(R Z4394 u106 106),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1323,Z5203,Z1323,Z1323⟩,⟨(R (R u103 Z2027 103) u104 104),Z6830,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u113 Z2921 113)⟩,⟨⟨Z568,Z4742,Z568,Z568⟩,⟨(R u60 Z1417 60),(R (R Z5372 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2247,(R (R Z7196 u16 16) u80 80),Z2247,Z2247⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z936,(R Z4930 u106 106),Z936,Z936⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5613,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z291,(R (R Z4117 u63 63) u127 127),Z291,Z291⟩,⟨Z1120,Z5093,Z1120,Z1120⟩,⟨Z1853,(R (R (R Z5801 u63 63) u106 106) u127 127),Z1853,Z1853⟩,⟨(R u113 Z2719 113),Z7718,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z478,(R (R Z4512 u63 63) u127 127),Z478,Z478⟩,⟨Z1349,(R (R Z5246 u63 63) u127 127),Z1349,Z1349⟩,⟨(R u40 (R Z2055 u39 39) 40),Z6872,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,(R u60 Z3003 60)⟩,⟨⟨Z599,(R (R Z4767 u63 63) u127 127),Z599,Z599⟩,⟨Z1440,(R (R Z5414 u63 63) u127 127),Z1440,Z1440⟩,⟨Z2277,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z2277,Z2277⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z715,(R Z4819 u106 106),Z715,Z715⟩,⟨(R u29 Z1477 29),Z5476,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z179,Z3765,Z179,Z179⟩,⟨Z988,Z4981,Z988,Z988⟩,⟨Z1750,Z5668,Z1750,Z1750⟩,⟨Z2575,(R (R Z7568 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z332,Z4198,Z332,Z332⟩,⟨Z1187,Z5139,Z1187,Z1187⟩,⟨Z1931,(R (R Z6767 u24 24) u88 88),Z1931,Z1931⟩,⟨(R u126 Z2775 126),Z7821,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z525,Z4602,Z525,Z525⟩,⟨Z1383,(R Z5292 u106 106),Z1383,Z1383⟩,⟨Z2210,Z6982,Z2210,Z2210⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z774 u77 77) u80 80),Z4854,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1527 93),Z5527,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1023,Z5023,Z1023,Z1023⟩,⟨Z1801,(R Z5718 u106 106),Z1801,Z1801⟩,⟨(R u113 Z2614 113),(R (R Z7638 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u40 Z360 40),Z4318,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u93 Z1281 93),(R Z5174 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,Z6799,Z1975,Z1975⟩,(R u103 Z2832 103)⟩,⟨⟨Z555,(R (R Z4692 u63 63) u127 127),Z555,Z555⟩,⟨Z1405,Z5341,Z1405,Z1405⟩,⟨Z2235,(R (R Z7112 u24 24) u88 88),Z2235,Z2235⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z921,(R (R Z4897 u63 63) u127 127),Z921,Z921⟩,⟨(R u29 Z1567 29),(R (R Z5583 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,Z4036,Z276,Z276⟩,⟨(R u93 Z1076 93),Z5064,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1829 40),(R (R Z5760 u63 63) u127 127),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2670,(R (R Z7674 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4419 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,Z5217,Z1330,Z1330⟩,⟨(R u40 Z2042 40),Z6842,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u113 Z2934 113)⟩,⟨⟨Z579,(R (R Z4750 u63 63) u127 127),Z579,Z579⟩,⟨(R u60 Z1422 60),(R (R Z5381 u63 63) u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2252 60),(R (R Z7228 u24 24) u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z959,Z4940,Z959,Z959⟩,⟨(R (R Z1653 u80 80) u88 88),Z5620,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),Z7494,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z295,Z4122,Z295,Z295⟩,⟨Z1131,(R (R Z5101 u63 63) u127 127),Z1131,Z1131⟩,⟨Z1860,(R Z5839 u106 106),Z1860,Z1860⟩,⟨Z2734,Z7723,Z2734,Z2734⟩⟩,⟨⟨Z488,Z4529,Z488,Z488⟩,⟨Z1354,Z5253,Z1354,Z1354⟩,⟨(R u109 Z2122 109),Z6907,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3041⟩,⟨⟨Z606,(R Z4777 u106 106),Z606,Z606⟩,⟨Z1445,(R (R Z5430 u63 63) u127 127),Z1445,Z1445⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7300 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3505,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z721 u77 77) u80 80),Z4828,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1486 93),(R Z5489 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z183,Z3794,Z183,Z183⟩,⟨Z993,Z4991,Z993,Z993⟩,⟨(R Z1760 u106 106),(R Z5689 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2579 49),Z7579,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z336 103),Z4214,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1193,(R (R Z5147 u63 63) u127 127),Z1193,Z1193⟩,⟨Z1943,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z1943,Z1943⟩,Z2779⟩,⟨⟨Z539,(R (R Z4619 u63 63) u127 127),Z539,Z539⟩,⟨Z1390,Z5298,Z1390,Z1390⟩,⟨Z2219,(R (R Z7068 u16 16) u80 80),Z2219,Z2219⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4863,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),Z5537,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1031,(R Z5037 u106 106),Z1031,Z1031⟩,⟨Z1815,(R Z5732 u106 106),Z1815,Z1815⟩,⟨Z2626,(R (R Z7643 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4365 u63 63) u127 127),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1293 93),(R (R Z5186 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2019 103),Z6811,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u40 Z2846 40)⟩,⟨⟨Z559,(R (R Z4708 u63 63) u127 127),Z559,Z559⟩,⟨Z1409,Z5358,Z1409,Z1409⟩,⟨Z2239,(R (R Z7173 u16 16) u80 80),Z2239,Z2239⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3641,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z926,Z4911,Z926,Z926⟩,⟨(R u93 Z1590 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z283,(R (R Z4048 u63 63) u127 127),Z283,Z283⟩,⟨Z1091,(R (R Z5072 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1834,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1834,Z1834⟩,⟨(R Z2678 u124 124),Z7691,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z459,(R (R Z4465 u63 63) u127 127),Z459,Z459⟩,⟨Z1337,Z5224,Z1337,Z1337⟩,⟨(R u40 Z2046 40),Z6849,(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u60 Z2949 60)⟩,⟨⟨(R Z586 u16 16),Z4755,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1426 60),(R (R Z5389 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2256 60),Z7243,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3385⟩⟩,⟨⟨⟨Z159,Z3719,Z159,Z159⟩,⟨Z968,Z4948,Z968,Z968⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5637 u63 63) u106 106) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z299,Z4142,Z299,Z299⟩,⟨(R Z1143 u88 88),Z5110,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1867 u104 104),(R (R Z5856 u63 63) u127 127),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2758 u62 62),Z7738,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z499,Z4538,Z499,Z499⟩,⟨Z1358,(R Z5261 u106 106),Z1358,Z1358⟩,⟨Z2156,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z2156,Z2156⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R Z613 u80 80),Z4789,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1453,Z5439,Z1453,Z1453⟩,⟨(R u45 Z2298 45),(R (R Z7332 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3462,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z671,Z4800,Z671,Z671⟩,⟨(R Z1464 u124 124),(R Z5457 u106 106),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2315 109),Z7353,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z172,Z3756,Z172,Z172⟩,⟨Z979,Z4968,Z979,Z979⟩,⟨Z1712,Z5654,Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z7516,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4164 u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1148,Z5121,Z1148,Z1148⟩,⟨(R u45 Z1879 45),Z6720,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u126 Z2768 126),Z7756,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4562 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1370,Z5271,Z1370,Z1370⟩,⟨Z2161,(R (R Z6940 u16 16) u80 80),Z2161,Z2161⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3530,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z4839,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1500,(R (R Z5502 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2364 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z188,Z3823,Z188,Z188⟩,⟨Z1004,(R (R Z5011 u63 63) u127 127),Z1004,Z1004⟩,⟨(R Z1786 u39 39),(R (R Z5704 u63 63) u127 127),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2591 49),Z7612,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4251 u63 63) u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1198 u88 88),(R Z5158 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1968,(R (R Z6787 u16 16) u80 80),Z1968,Z1968⟩,(R Z2810 u39 39)⟩,⟨⟨Z545,(R Z4654 u106 106),Z545,Z545⟩,⟨Z1395,Z5313,Z1395,Z1395⟩,⟨Z2224,(R (R Z7076 u16 16) u80 80),Z2224,Z2224⟩,(R u128 (R u126 Z3198 126) 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,Z4872,Z883,Z883⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5554,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u128 Z2473 128),(R (R Z7439 u16 16) u80 80),(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨Z261,Z3978,Z261,Z261⟩,⟨Z1039,Z5047,Z1039,Z1039⟩,⟨Z1822,Z5739,Z1822,Z1822⟩,⟨(R u60 Z2648 60),(R (R Z7654 u24 24) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4374,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1316,Z5198,Z1316,Z1316⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6823 u24 24) u88 88),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u128 Z2871 128)⟩,⟨⟨Z564,Z4737,Z564,Z564⟩,⟨Z1414,(R Z5366 u106 106),Z1414,Z1414⟩,⟨Z2244,(R (R Z7192 u16 16) u80 80),Z2244,Z2244⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z932,(R (R Z4920 u63 63) u127 127),Z932,Z932⟩,⟨(R (R Z1627 u16 16) u24 24),Z5608,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2516 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z288,Z4078,Z288,Z288⟩,⟨(R Z1117 u24 24),Z5084,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1847,(R Z5796 u106 106),Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z7713,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z475,Z4494,Z475,Z475⟩,⟨Z1345,(R (R Z5234 u63 63) u127 127),Z1345,Z1345⟩,⟨(R u40 (R Z2051 u39 39) 40),Z6863,(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,(R u126 Z2990 126)⟩,⟨⟨Z593,(R Z4761 u106 106),Z593,Z593⟩,⟨(R u60 Z1431 60),(R (R Z5407 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2262 60),Z7275,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z695 u13 13) u16 16),(R Z4806 u106 106),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1470 29),Z5469,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7398 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨Z176,Z3762,Z176,Z176⟩,⟨Z984,(R (R Z4978 u63 63) u127 127),Z984,Z984⟩,⟨Z1735,Z5663,Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z7533,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z329,(R (R Z4187 u63 63) u127 127),Z329,Z329⟩,⟨(R Z1170 u24 24),(R Z5131 u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6754,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2772,Z7784,Z2772,Z2772⟩⟩,⟨⟨Z518,(R (R Z4587 u63 63) u127 127),Z518,Z518⟩,⟨Z1380,Z5279,Z1380,Z1380⟩,⟨Z2198,(R (R Z6947 u24 24) u88 88),Z2198,Z2198⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z771 u77 77) u80 80),Z4849,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1505 29),Z5521,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z192,Z3854,Z192,Z192⟩,⟨Z1017,Z5017,Z1017,Z1017⟩,⟨(R u103 Z1797 103),Z5712,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2605 113),(R (R Z7634 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z353,(R (R Z4310 u63 63) u127 127),Z353,Z353⟩,⟨(R u29 Z1255 29),(R (R Z5164 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1972 u104 104),(R (R Z6794 u24 24) u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2820⟩,⟨⟨Z550,(R (R (R Z4672 u63 63) u106 106) u127 127),Z550,Z550⟩,⟨Z1402,Z5335,Z1402,Z1402⟩,⟨Z2231,(R (R Z7107 u24 24) u88 88),Z2231,Z2231⟩,(R u128 (R u126 Z3305 126) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z907,(R Z4885 u106 106),Z907,Z907⟩,⟨(R u29 Z1556 29),Z5572,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2495 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z265,Z4006,Z265,Z265⟩,⟨(R u29 Z1044 29),Z5059,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,(R (R Z5749 u63 63) u127 127),Z1826,Z1826⟩,⟨Z2664,(R (R Z7668 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z434 65),Z4398,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,Z5204,Z1327,Z1327⟩,⟨(R (R u103 Z2028 103) u104 104),Z6832,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u113 Z2927 113)⟩,⟨⟨Z569,(R Z4744 u106 106),Z569,Z569⟩,⟨Z1418,Z5373,Z1418,Z1418⟩,⟨(R u60 Z2248 60),(R (R Z7197 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z941,Z4932,Z941,Z941⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5616 u63 63) u127 127),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z292,(R (R Z4118 u63 63) u127 127),Z292,Z292⟩,⟨(R Z1121 u24 24),(R Z5095 u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1854,(R (R Z5806 u63 63) u127 127),Z1854,Z1854⟩,⟨(R u113 Z2720 113),Z7719,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z480,Z4514,Z480,Z480⟩,⟨Z1350,Z5247,Z1350,Z1350⟩,⟨Z2083,(R (R Z6886 u16 16) u80 80),Z2083,Z2083⟩,(R u60 Z3008 60)⟩,⟨⟨Z600,Z4771,Z600,Z600⟩,⟨Z1441,Z5420,Z1441,Z1441⟩,⟨Z2286,(R (R Z7296 u16 16) u80 80),Z2286,Z2286⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z718 u77 77) u80 80),Z4821,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5477,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2333 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z180,Z3773,Z180,Z180⟩,⟨Z989,Z4982,Z989,Z989⟩,⟨Z1751,(R (R Z5671 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u49 Z2576 49),(R (R Z7571 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4202,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1190,(R Z5141 u106 106),Z1190,Z1190⟩,⟨(R u40 Z1936 40),Z6770,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2776,Z7824,Z2776,Z2776⟩⟩,⟨⟨Z529,Z4604,Z529,Z529⟩,⟨Z1384,(R Z5293 u106 106),Z1384,Z1384⟩,⟨Z2211,(R (R Z7041 u24 24) u88 88),Z2211,Z2211⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z776 u77 77),(R (R Z4858 u63 63) u127 127),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1528 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1024,Z5024,Z1024,Z1024⟩,⟨(R u103 Z1808 103),Z5719,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u40 Z366 40),Z4326,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u93 Z1286 93),(R (R (R Z5177 u63 63) u106 106) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1976 u104 104),Z6800,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z2835 u127 127)⟩,⟨⟨Z556,(R (R Z4705 u63 63) u127 127),Z556,Z556⟩,⟨Z1406,(R Z5345 u106 106),Z1406,Z1406⟩,⟨Z2236,Z7128,Z2236,Z2236⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z922,(R (R Z4900 u63 63) u127 127),Z922,Z922⟩,⟨(R u93 Z1580 93),Z5587,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z277,(R (R Z4045 u63 63) u127 127),Z277,Z277⟩,⟨(R u93 Z1077 93),(R Z5066 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1830 40),(R Z5768 u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2673,(R (R Z7676 u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z447 65),Z4422,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1333,Z5218,Z1333,Z1333⟩,⟨(R u40 Z2043 40),Z6843,(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R u113 Z2939 113)⟩,⟨⟨Z580,Z4751,Z580,Z580⟩,⟨(R u60 Z1423 60),(R Z5383 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2253,(R (R Z7231 u24 24) u88 88),Z2253,Z2253⟩,Z3359⟩⟩,⟨⟨⟨Z139,Z3715,Z139,Z139⟩,⟨Z960,Z4941,Z960,Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5624 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),Z7495,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z296,Z4126,Z296,Z296⟩,⟨Z1139,Z5104,Z1139,Z1139⟩,⟨Z1864,(R (R (R Z5842 u63 63) u106 106) u127 127),Z1864,Z1864⟩,⟨Z2737,Z7724,Z2737,Z2737⟩⟩,⟨⟨Z491,Z4530,Z491,Z491⟩,⟨Z1355,(R (R Z5257 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u109 Z2128 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3045⟩,⟨⟨Z607,Z4779,Z607,Z607⟩,⟨Z1447,Z5434,Z1447,Z1447⟩,⟨(R Z2293 u124 124),(R (R Z7302 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3506,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z722 u77 77),(R Z4831 u106 106),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1489 93),(R Z5490 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z184,Z3799,Z184,Z184⟩,⟨Z997,Z4997,Z997,Z997⟩,⟨Z1761,(R (R (R Z5692 u63 63) u106 106) u127 127),Z1761,Z1761⟩,⟨(R u49 Z2587 49),Z7581,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z340,(R Z4226 u106 106),Z340,Z340⟩,⟨Z1194,Z5148,Z1194,Z1194⟩,⟨Z1949,(R (R Z6782 u16 16) u80 80),Z1949,Z1949⟩,(R u126 Z2780 126)⟩,⟨⟨Z541,(R (R Z4620 u63 63) u127 127),Z541,Z541⟩,⟨Z1391,Z5299,Z1391,Z1391⟩,⟨Z2220,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z2220,Z2220⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4864,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),Z5538,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,(R (R Z7434 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R Z244 u77 77),Z3875,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1035,(R Z5038 u106 106),Z1035,Z1035⟩,⟨Z1818,(R Z5733 u106 106),Z1818,Z1818⟩,⟨Z2628,(R (R Z7645 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4366 u63 63) u127 127),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1299 93),(R (R Z5189 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2020 103),Z6812,(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u40 Z2852 40)⟩,⟨⟨Z560,(R (R Z4718 u63 63) u127 127),Z560,Z560⟩,⟨Z1410,Z5359,Z1410,Z1410⟩,⟨Z2240,(R (R Z7188 u16 16) u80 80),Z2240,Z2240⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z927,Z4912,Z927,Z927⟩,⟨(R u93 Z1591 93),Z5598,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z284,Z4062,Z284,Z284⟩,⟨Z1095,Z5075,Z1095,Z1095⟩,⟨(R u40 Z1835 40),(R (R Z5778 u63 63) u127 127),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2679 u124 124),Z7694,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z465,(R (R Z4466 u63 63) u127 127),Z465,Z465⟩,⟨Z1341,Z5226,Z1341,Z1341⟩,⟨(R u40 Z2047 40),Z6850,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u60 Z2950 60)⟩,⟨⟨(R Z588 u16 16),Z4756,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1427,(R Z5398 u106 106),Z1427,Z1427⟩,⟨(R u60 Z2258 60),Z7248,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3393⟩⟩,⟨⟨⟨Z163,Z3724,Z163,Z163⟩,⟨Z969,(R (R Z4951 u63 63) u127 127),Z969,Z969⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5642 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7507 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z4146,Z300,Z300⟩,⟨(R Z1144 u88 88),(R (R Z5114 u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1868,(R (R Z5859 u63 63) u127 127),Z1868,Z1868⟩,⟨(R Z2760 u62 62),Z7739,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z502,(R (R Z4549 u63 63) u127 127),Z502,Z502⟩,⟨Z1359,Z5262,Z1359,Z1359⟩,⟨Z2157,(R (R Z6935 u16 16) u80 80),Z2157,Z2157⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z614 u80 80),Z4790,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1456,(R (R Z5442 u63 63) u127 127),Z1456,Z1456⟩,⟨(R u45 Z2302 45),(R (R Z7336 u24 24) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z692 u13 13) u16 16),Z4802,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R Z1465 u124 124),Z5459,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2318 109),Z7356,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z173,Z3758,Z173,Z173⟩,⟨Z980,Z4970,Z980,Z980⟩,⟨Z1723,Z5658,Z1723,Z1723⟩,⟨(R u113 Z2554 113),Z7519,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z324 u39 39),Z4166,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1161,Z5122,Z1161,Z1161⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6736 u24 24) u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u126 Z2769 126),Z7757,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4564 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1374,Z5272,Z1374,Z1374⟩,⟨Z2162,(R (R Z6941 u16 16) u80 80),Z2162,Z2162⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨Z35,Z3531,Z35,Z35⟩,⟨(R (R Z748 u13 13) u16 16),Z4844,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7420 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z189,Z3825,Z189,Z189⟩,⟨Z1005,(R Z5014 u106 106),Z1005,Z1005⟩,⟨(R Z1788 u39 39),Z5708,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2602 113),Z7616,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4252 u63 63) u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1199 u88 88),Z5159,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1969,(R (R Z6788 u16 16) u80 80),Z1969,Z1969⟩,(R u103 Z2816 103)⟩,⟨⟨Z546,(R (R (R Z4669 u63 63) u106 106) u127 127),Z546,Z546⟩,⟨Z1396,Z5318,Z1396,Z1396⟩,⟨Z2225,(R (R Z7080 u16 16) u80 80),Z2225,Z2225⟩,(R u128 (R u126 Z3199 126) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z894,(R (R Z4875 u63 63) u127 127),Z894,Z894⟩,⟨Z1553,(R (R Z5558 u63 63) u127 127),Z1553,Z1553⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7440 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z262,Z3986,Z262,Z262⟩,⟨(R Z1040 u88 88),(R (R Z5050 u63 63) u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u40 Z1823 40),(R (R Z5742 u63 63) u127 127),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2651,(R (R Z7655 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨Z406,Z4382,Z406,Z406⟩,⟨Z1321,Z5199,Z1321,Z1321⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6825 u24 24) u88 88),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u128 Z2877 128)⟩,⟨⟨Z565,Z4738,Z565,Z565⟩,⟨Z1415,Z5368,Z1415,Z1415⟩,⟨(R u60 Z2245 60),(R (R Z7193 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z933,Z4922,Z933,Z933⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5610 u106 106),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z289,Z4100,Z289,Z289⟩,⟨(R Z1118 u24 24),(R (R Z5087 u63 63) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1848,(R Z5797 u106 106),Z1848,Z1848⟩,⟨(R u113 Z2713 113),Z7715,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z476,(R (R Z4510 u63 63) u127 127),Z476,Z476⟩,⟨Z1347,Z5242,Z1347,Z1347⟩,⟨(R u40 (R Z2052 u39 39) 40),Z6864,(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z594,Z4762,Z594,Z594⟩,⟨(R u60 Z1432 60),Z5408,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2273,Z7278,Z2273,Z2273⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z696 u13 13),(R (R Z4812 u63 63) u127 127),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1473 29),(R (R Z5472 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z2329,Z2329⟩⟩,⟨⟨Z177,Z3763,Z177,Z177⟩,⟨Z985,Z4979,Z985,Z985⟩,⟨Z1736,Z5666,Z1736,Z1736⟩,⟨(R u113 Z2558 113),Z7546,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4188 u63 63) u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1172 u24 24),Z5133,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6755,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2773,Z7818,Z2773,Z2773⟩⟩,⟨⟨Z519,(R (R Z4588 u63 63) u127 127),Z519,Z519⟩,⟨Z1381,Z5280,Z1381,Z1381⟩,⟨Z2199,(R (R Z6971 u24 24) u88 88),Z2199,Z2199⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z772 u77 77) u80 80),Z4850,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1506 29),Z5522,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2395 45),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z193,Z3855,Z193,Z193⟩,⟨Z1018,(R (R Z5020 u63 63) u127 127),Z1018,Z1018⟩,⟨(R u103 Z1798 103),Z5713,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2612 113),(R (R Z7636 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z354,(R (R Z4312 u63 63) u127 127),Z354,Z354⟩,⟨(R u29 Z1261 29),(R Z5172 u106 106),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z1973 u104 104),Z6795,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u103 Z2823 103)⟩,⟨⟨Z551,(R (R Z4690 u63 63) u127 127),Z551,Z551⟩,⟨Z1403,Z5336,Z1403,Z1403⟩,⟨Z2232,(R (R Z7108 u24 24) u88 88),Z2232,Z2232⟩,(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z908,(R (R (R Z4888 u63 63) u106 106) u127 127),Z908,Z908⟩,⟨(R u29 Z1564 29),(R (R Z5576 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z267,Z4014,Z267,Z267⟩,⟨(R u29 Z1057 29),Z5060,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1827,(R Z5754 u106 106),Z1827,Z1827⟩,⟨Z2666,(R (R Z7671 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z440 65),Z4402,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1328,(R (R Z5207 u63 63) u127 127),Z1328,Z1328⟩,⟨(R u103 Z2029 103),Z6833,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u113 Z2928 113)⟩,⟨⟨Z573,Z4745,Z573,Z573⟩,⟨Z1419,Z5376,Z1419,Z1419⟩,⟨Z2249,(R (R Z7203 u24 24) u88 88),Z2249,Z2249⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z954,(R (R Z4936 u63 63) u127 127),Z954,Z954⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5618 u106 106),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z293,(R (R Z4119 u63 63) u127 127),Z293,Z293⟩,⟨Z1127,Z5097,Z1127,Z1127⟩,⟨Z1858,(R (R Z5810 u63 63) u127 127),Z1858,Z1858⟩,⟨(R u113 Z2726 113),Z7720,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z483,Z4518,Z483,Z483⟩,⟨Z1351,Z5248,Z1351,Z1351⟩,⟨(R u45 Z2084 45),(R (R Z6889 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3009 60)⟩,⟨⟨Z601,Z4774,Z601,Z601⟩,⟨Z1442,Z5421,Z1442,Z1442⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7297 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z719 u77 77) u80 80),(R (R Z4825 u63 63) u127 127),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),(R (R Z7404 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z181,Z3774,Z181,Z181⟩,⟨Z991,Z4986,Z991,Z991⟩,⟨Z1754,Z5675,Z1754,Z1754⟩,⟨(R u49 Z2577 49),(R (R Z7572 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z334,Z4206,Z334,Z334⟩,⟨Z1191,Z5143,Z1191,Z1191⟩,⟨(R u40 Z1937 40),(R (R Z6779 u16 16) u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 Z2777 126),Z7830,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z531,Z4608,Z531,Z531⟩,⟨Z1385,(R Z5294 u106 106),Z1385,Z1385⟩,⟨Z2212,(R (R Z7053 u16 16) u80 80),Z2212,Z2212⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z830,Z4859,Z830,Z830⟩,⟨(R u93 Z1529 93),Z5533,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1025,(R (R Z5028 u63 63) u127 127),Z1025,Z1025⟩,⟨(R u103 Z1809 103),Z5720,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),(R (R Z7640 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4334,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),Z5179,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2015 103),(R (R Z6806 u24 24) u88 88),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2840⟩,⟨⟨Z557,(R (R Z4706 u63 63) u127 127),Z557,Z557⟩,⟨Z1407,Z5347,Z1407,Z1407⟩,⟨Z2237,Z7131,Z2237,Z2237⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3637,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z923,Z4906,Z923,Z923⟩,⟨(R u93 Z1581 93),Z5588,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z281,(R (R Z4046 u63 63) u127 127),Z281,Z281⟩,⟨(R u93 Z1082 93),Z5068,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1831 40),(R Z5769 u106 106),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2675 u124 124),Z7688,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4426,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1335,(R (R Z5221 u63 63) u127 127),Z1335,Z1335⟩,⟨(R u40 Z2044 40),Z6845,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R Z2942 u125 125)⟩,⟨⟨Z581,Z4753,Z581,Z581⟩,⟨Z1424,Z5384,Z1424,Z1424⟩,⟨(R u60 Z2254 60),(R (R Z7232 u24 24) u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3382⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨Z962,Z4942,Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5632 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7501 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z297,Z4130,Z297,Z297⟩,⟨Z1140,Z5106,Z1140,Z1140⟩,⟨(R Z1865 u104 104),(R (R (R Z5846 u63 63) u106 106) u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2750,Z7730,Z2750,Z2750⟩⟩,⟨⟨Z496,Z4534,Z496,Z496⟩,⟨Z1356,Z5258,Z1356,Z1356⟩,⟨(R Z2133 u106 106),(R (R Z6932 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z611,Z4780,Z611,Z611⟩,⟨Z1450,(R Z5436 u106 106),Z1450,Z1450⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7304 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3512,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z724,Z4833,Z724,Z724⟩,⟨(R u93 Z1490 93),(R (R (R Z5493 u63 63) u106 106) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z185,Z3800,Z185,Z185⟩,⟨Z998,(R (R Z5001 u63 63) u127 127),Z998,Z998⟩,⟨(R Z1762 u106 106),Z5693,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2588 49),Z7582,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4230,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1195 u88 88),(R Z5150 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1956,(R (R Z6783 u16 16) u80 80),Z1956,Z1956⟩,Z2783⟩,⟨⟨Z542,(R Z4650 u106 106),Z542,Z542⟩,⟨Z1392,(R (R Z5302 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2221,(R (R Z7071 u16 16) u80 80),Z2221,Z2221⟩,(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4867 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5541 u63 63) u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u40 Z2446 40),(R (R Z7435 u16 16) u80 80),(R u40 Z2446 40),(R u40 Z2446 40)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R Z1036 u88 88),(R (R (R Z5041 u63 63) u106 106) u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u40 Z1819 40),(R Z5734 u106 106),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u60 Z2645 60),(R (R Z7646 u24 24) u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4367 u63 63) u127 127),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1304,Z5194,Z1304,Z1304⟩,⟨(R u103 Z2021 103),(R (R Z6818 u24 24) u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z561,(R (R Z4719 u63 63) u127 127),Z561,Z561⟩,⟨Z1411,(R (R Z5362 u63 63) u127 127),Z1411,Z1411⟩,⟨Z2241,(R (R Z7189 u16 16) u80 80),Z2241,Z2241⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z928,(R Z4914 u106 106),Z928,Z928⟩,⟨(R u93 Z1593 93),Z5599,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z285,Z4066,Z285,Z285⟩,⟨Z1102,Z5077,Z1102,Z1102⟩,⟨(R u40 Z1836 40),Z5779,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2680 u124 124),Z7699,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z466,(R (R Z4467 u63 63) u127 127),Z466,Z466⟩,⟨Z1342,(R Z5228 u106 106),Z1342,Z1342⟩,⟨(R u40 Z2048 40),Z6851,(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u60 Z2961 60)⟩,⟨⟨Z589,Z4757,Z589,Z589⟩,⟨(R u60 Z1428 60),(R Z5399 u106 106),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2259 60),Z7251,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3395⟩⟩,⟨⟨⟨Z164,Z3733,Z164,Z164⟩,⟨Z970,Z4954,Z970,Z970⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5646 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z308,Z4154,Z308,Z308⟩,⟨(R Z1145 u88 88),Z5117,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1869 u104 104),(R (R Z5865 u63 63) u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u126 Z2762 126),Z7748,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z506,(R (R Z4550 u63 63) u127 127),Z506,Z506⟩,⟨Z1360,Z5263,Z1360,Z1360⟩,⟨Z2158,(R (R Z6936 u16 16) u80 80),Z2158,Z2158⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z615,Z4794,Z615,Z615⟩,⟨(R Z1461 u124 124),Z5448,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7339 u24 24) u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3464,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z693 u13 13) u16 16),Z4803,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z7364,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z174,Z3759,Z174,Z174⟩,⟨Z982,(R Z4972 u106 106),Z982,Z982⟩,⟨Z1729,Z5659,Z1729,Z1729⟩,⟨(R u113 Z2555 113),Z7522,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4170,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1167,Z5123,Z1167,Z1167⟩,⟨(R u109 Z1905 109),(R (R Z6749 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,Z7776,Z2770,Z2770⟩⟩,⟨⟨(R Z511 u106 106),Z4568,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1375,(R (R Z5276 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2189,(R (R Z6943 u16 16) u80 80),Z2189,Z2189⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z750 u13 13),Z4845,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1502 29),Z5516,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,(R (R Z7421 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z190,Z3829,Z190,Z190⟩,⟨Z1009,Z5015,Z1009,Z1009⟩,⟨Z1789,(R Z5710 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2603 113),Z7621,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4266,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1200,Z5160,Z1200,Z1200⟩,⟨Z1970,(R (R Z6790 u16 16) u80 80),Z1970,Z1970⟩,Z2817⟩,⟨⟨Z547,(R (R (R Z4670 u63 63) u106 106) u127 127),Z547,Z547⟩,⟨Z1400,Z5322,Z1400,Z1400⟩,⟨Z2229,(R (R Z7083 u24 24) u88 88),Z2229,Z2229⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z905,(R Z4883 u106 106),Z905,Z905⟩,⟨(R u29 Z1554 29),(R Z5567 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),(R (R Z7441 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z263,Z3990,Z263,Z263⟩,⟨(R Z1041 u88 88),(R (R Z5053 u63 63) u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u40 Z1824 40),Z5743,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2660,(R (R Z7656 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z408 1),Z4386,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,(R Z5201 u106 106),Z1322,Z1322⟩,⟨(R (R u103 Z2026 103) u104 104),Z6829,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z567,Z4741,Z567,Z567⟩,⟨Z1416,Z5369,Z1416,Z1416⟩,⟨Z2246,(R (R Z7195 u16 16) u80 80),Z2246,Z2246⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3690,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z934,Z4926,Z934,Z934⟩,⟨(R (R Z1629 u16 16) u64 64),Z5612,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z290,Z4104,Z290,Z290⟩,⟨(R Z1119 u24 24),Z5089,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1852,(R Z5798 u106 106),Z1852,Z1852⟩,⟨(R u113 Z2714 113),Z7716,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z477,(R (R Z4511 u63 63) u127 127),Z477,Z477⟩,⟨Z1348,Z5243,Z1348,Z1348⟩,⟨(R u40 (R Z2053 u39 39) 40),Z6869,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,Z2999⟩,⟨⟨Z595,Z4763,Z595,Z595⟩,⟨(R u60 Z1433 60),(R (R Z5411 u63 63) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2275,Z7281,Z2275,Z2275⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z714,Z4816,Z714,Z714⟩,⟨(R u29 Z1474 29),(R Z5474 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z178,Z3764,Z178,Z178⟩,⟨Z986,Z4980,Z986,Z986⟩,⟨Z1737,Z5667,Z1737,Z1737⟩,⟨Z2574,(R (R Z7567 u24 24) u88 88),Z2574,Z2574⟩⟩,⟨⟨Z331,Z4190,Z331,Z331⟩,⟨Z1186,(R (R Z5137 u63 63) u127 127),Z1186,Z1186⟩,⟨Z1924,(R (R Z6764 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u126 Z2774 126),Z7820,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z522,(R Z4594 u106 106),Z522,Z522⟩,⟨Z1382,(R (R Z5284 u63 63) u127 127),Z1382,Z1382⟩,⟨Z2209,(R (R Z6975 u24 24) u88 88),Z2209,Z2209⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3570,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z773 u77 77) u80 80),(R Z4852 u106 106),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1508 29),Z5526,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3859,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1019,(R Z5022 u106 106),Z1019,Z1019⟩,⟨Z1800,(R (R Z5716 u63 63) u127 127),Z1800,Z1800⟩,⟨(R u113 Z2613 113),(R (R Z7637 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u40 Z357 40),Z4314,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u29 Z1266 29),(R Z5173 u106 106),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z1974 u104 104),Z6797,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u103 Z2829 103)⟩,⟨⟨Z554,(R (R Z4691 u63 63) u127 127),Z554,Z554⟩,⟨Z1404,(R (R Z5339 u63 63) u127 127),Z1404,Z1404⟩,⟨Z2233,(R (R Z7111 u24 24) u88 88),Z2233,Z2233⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨Z87,Z3632,Z87,Z87⟩,⟨Z920,(R (R Z4893 u63 63) u127 127),Z920,Z920⟩,⟨(R u29 Z1565 29),(R (R Z5580 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z275,Z4016,Z275,Z275⟩,⟨(R u93 Z1070 93),Z5062,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,Z5757,Z1828,Z1828⟩,⟨Z2667,(R (R Z7673 u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4418 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,Z5211,Z1329,Z1329⟩,⟨(R u40 Z2041 40),Z6841,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u113 Z2933 113)⟩,⟨⟨Z575,Z4747,Z575,Z575⟩,⟨(R u60 Z1420 60),Z5377,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2250 60),(R (R Z7227 u24 24) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z957,Z4939,Z957,Z957⟩,⟨(R u128 Z1639 128),Z5619,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u49 Z2525 49),Z7490,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z294,(R (R Z4120 u63 63) u127 127),Z294,Z294⟩,⟨Z1128,Z5098,Z1128,Z1128⟩,⟨Z1859,(R (R Z5813 u63 63) u127 127),Z1859,Z1859⟩,⟨(R Z2731 u125 125),Z7721,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z486,(R Z4526 u106 106),Z486,Z486⟩,⟨Z1353,Z5249,Z1353,Z1353⟩,⟨(R u109 Z2121 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3025 u63 63)⟩,⟨⟨Z605,Z4775,Z605,Z605⟩,⟨Z1444,Z5422,Z1444,Z1444⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7298 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z720 u77 77) u80 80),Z4827,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1485 93),(R Z5488 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),(R (R Z7405 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z182,Z3793,Z182,Z182⟩,⟨Z992,(R (R Z4990 u63 63) u127 127),Z992,Z992⟩,⟨(R Z1759 u106 106),(R (R Z5679 u63 63) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2578 49),(R (R Z7576 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4210,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1192,Z5144,Z1192,Z1192⟩,⟨(R u40 Z1940 40),(R (R Z6780 u16 16) u80 80),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u126 Z2778 126),Z7840,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z536,(R (R Z4618 u63 63) u127 127),Z536,Z536⟩,⟨Z1388,(R (R (R Z5297 u63 63) u106 106) u127 127),Z1388,Z1388⟩,⟨Z2217,(R (R Z7056 u24 24) u88 88),Z2217,Z2217⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4861 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5535 u106 106),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2421 109),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1029,(R Z5036 u106 106),Z1029,Z1029⟩,⟨(R u103 Z1810 103),(R (R Z5724 u63 63) u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2617 113),(R (R Z7641 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z380,Z4350,Z380,Z380⟩,⟨(R u93 Z1292 93),(R (R Z5182 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2016 103),Z6807,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u40 Z2843 40)⟩,⟨⟨Z558,(R (R Z4707 u63 63) u127 127),Z558,Z558⟩,⟨Z1408,Z5352,Z1408,Z1408⟩,⟨Z2238,Z7139,Z2238,Z2238⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z924,Z4907,Z924,Z924⟩,⟨(R u93 Z1582 93),Z5593,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z282,(R (R Z4047 u63 63) u127 127),Z282,Z282⟩,⟨(R u93 Z1083 93),Z5069,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,(R Z5770 u106 106),Z1833,Z1833⟩,⟨(R Z2676 u124 124),Z7690,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z455 u77 77),Z4450,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1336,Z5223,Z1336,Z1336⟩,⟨(R u40 Z2045 40),Z6846,(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z2946⟩,⟨⟨Z585,Z4754,Z585,Z585⟩,⟨Z1425,Z5386,Z1425,Z1425⟩,⟨Z2255,(R (R Z7233 u24 24) u88 88),Z2255,Z2255⟩,Z3384⟩⟩,⟨⟨⟨Z158,Z3718,Z158,Z158⟩,⟨Z967,Z4947,Z967,Z967⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5634 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z7505 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z298,Z4138,Z298,Z298⟩,⟨(R Z1142 u88 88),(R Z5108 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1866 u104 104),(R (R (R Z5849 u63 63) u106 106) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2756 u62 62),Z7736,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z497,Z4536,Z497,Z497⟩,⟨Z1357,Z5259,Z1357,Z1357⟩,⟨Z2151,(R (R Z6933 u16 16) u80 80),Z2151,Z2151⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z612 u80 80),(R (R Z4783 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1451,Z5438,Z1451,Z1451⟩,⟨(R u45 Z2297 45),(R (R Z7320 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3527,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z745 u13 13) u16 16),(R (R Z4837 u63 63) u127 127),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1493 93),Z5495,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z186,Z3801,Z186,Z186⟩,⟨Z999,(R Z5005 u106 106),Z999,Z999⟩,⟨(R Z1763 u106 106),(R (R Z5697 u63 63) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2589 49),Z7586,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4249 u63 63) u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1196 u88 88),Z5153,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1957,(R (R Z6784 u16 16) u80 80),Z1957,Z1957⟩,Z2787⟩,⟨⟨Z543,(R Z4651 u106 106),Z543,Z543⟩,⟨Z1393,(R (R Z5306 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2222,(R (R Z7073 u16 16) u80 80),Z2222,Z2222⟩,(R u128 (R u126 Z3196 126) 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4869 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),Z5546,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7437 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z255,Z3931,Z255,Z255⟩,⟨(R Z1037 u88 88),Z5042,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1820,(R (R (R Z5737 u63 63) u106 106) u127 127),Z1820,Z1820⟩,⟨(R u60 Z2646 60),(R (R Z7647 u24 24) u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4368 u63 63) u127 127),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1307,Z5196,Z1307,Z1307⟩,⟨(R u103 Z2022 103),(R (R Z6819 u24 24) u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2867⟩,⟨⟨Z562,(R (R Z4720 u63 63) u127 127),Z562,Z562⟩,⟨Z1412,Z5363,Z1412,Z1412⟩,⟨Z2242,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z2242,Z2242⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z930,Z4916,Z930,Z930⟩,⟨(R Z1604 u127 127),Z5603,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2514 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z286,Z4070,Z286,Z286⟩,⟨Z1114,(R Z5081 u106 106),Z1114,Z1114⟩,⟨(R u40 Z1837 40),(R (R Z5782 u63 63) u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2682 49),Z7703,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z471,Z4470,Z471,Z471⟩,⟨Z1343,Z5230,Z1343,Z1343⟩,⟨(R u40 Z2049 40),Z6853,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z590 u16 16),Z4758,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1429 60),(R (R (R Z5402 u63 63) u106 106) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2260,Z7259,Z2260,Z2260⟩,Z3403⟩⟩,⟨⟨⟨Z166,Z3735,Z166,Z166⟩,⟨Z971,Z4961,Z971,Z971⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5649 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z314,Z4156,Z314,Z314⟩,⟨Z1146,Z5118,Z1146,Z1146⟩,⟨(R Z1870 u104 104),(R (R Z6716 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2763,Z7754,Z2763,Z2763⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4551 u63 63) u127 127),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1368,Z5264,Z1368,Z1368⟩,⟨Z2159,(R (R Z6937 u16 16) u80 80),Z2159,Z2159⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z616 u80 80),(R (R Z4798 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1462 u124 124),(R (R Z5453 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2313 109),(R (R Z7341 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39982 ok39982)
