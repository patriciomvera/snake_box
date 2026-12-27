import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s21171 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001475) (lf 57349) (lf 57349)) (node (lf 88859811120682653817520134) (lf 963886874261880904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 972867685371478052) (lf 1613893) (lf 1613893)) (lf 16577880243)) (node (node (lf 9740205152083657170950) (lf 7895981168451274506268) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1062952877763674252) (lf 698140415546802196) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 102762974726248130400632852) (lf 3522845)) (node (node (lf 99516071190675) (lf 963857187447865374) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 1044942876092203076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1810643) (lf 3539285)) (node (node (lf 101715094446217) (lf 810743596881182766) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558540946620442) (lf 129751902421006) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16443547845) (lf 89620801650718))) (node (node (node (lf 7158066364012550996100) (lf 92369177608216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 14227865684) (lf 57727112241189) (lf 57727112241189)) (node (lf 126458200121538) (lf 9002983976757023670310) (lf 126458200121538) (lf 126458200121538)) (lf 135805995245751)) (node (node (lf 13624270987) (lf 7822284264148849655836) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 1071941933532561430) (lf 131403384938639) (lf 131403384938639)) (lf 103367511432038939215151126) (lf 3326247)) (node (node (lf 7822122132367603810436) (lf 95668786282536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925142) (lf 90169080578056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832803997) (lf 3490145)) (node (node (lf 1269899) (lf 819754093462863924) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 1153040261929697302) (lf 4094074925) (lf 4094074925)) (lf 15638257831) (lf 107213927055404))) (node (node (node (lf 10000375941) (lf 7822284261949826400280) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999369) (lf 1062934733338279944) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527523827993837576) (lf 9002893914660080746552) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 140753998954686)) (node (node (lf 25840603750411) (lf 6715371534432717832222) (lf 25840603750411) (lf 25840603750411)) (node (lf 12148170899) (lf 2097275) (lf 12148170899) (lf 12148170899)) (lf 5973401685) (lf 3473719)) (node (node (lf 118208171548823) (lf 117659019165736) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639465) (lf 882780298319101960) (lf 3825639465) (lf 3825639465)) (lf 193520556818520) (lf 3285391)) (node (node (lf 855771350710796430) (lf 963869282746941492) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228243487) (lf 15838576688) (lf 4228243487) (lf 4228243487)) (lf 16040943819) (lf 13087653934))) (node (node (node (lf 9597689991) (lf 6198817663272125448220) (lf 9597689991) (lf 9597689991)) (node (lf 11611234443) (lf 1071941932861472780) (lf 11611234443) (lf 11611234443)) (node (lf 14430150867) (lf 9002983994349209714758) (lf 14430150867) (lf 14430150867)) (lf 3227913)) (node (node (lf 9530605704) (lf 810734799580200990) (lf 9530605704) (lf 9530605704)) (node (lf 101716973625493) (lf 1071947981182058534) (lf 101716973625493) (lf 101716973625493)) (lf 119311441764505) (lf 3227973)) (node (node (lf 13745439023113) (lf 105564659515436) (lf 13745439023113) (lf 13745439023113)) (node (lf 7084382990303170461848) (lf 8560262102494514708488) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 8929278100447367282850) (lf 107212584878104)) (node (node (lf 99517413531813) (lf 954868679756546112) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187619047669808) (lf 134153707094086) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16040960233) (lf 10939531340)))) (node (node (node (node (lf 1204357) (lf 1597536) (lf 1204357) (lf 1204357)) (node (lf 100616656707719) (lf 14362001480) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 8560262117887677497380) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 134706483601589)) (node (node (lf 92919001325703) (lf 783712101901647900) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941189349391) (lf 828747553519894548) (lf 26941189349391) (lf 26941189349391)) (lf 9003002018649834406084) (lf 3473695)) (node (node (lf 117110136283283) (lf 7896161313535881281566) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957911) (lf 1044943975603830854) (lf 101717107957911) (lf 101717107957911)) (lf 1827019) (lf 3473751)) (node (node (lf 972861642219094152) (lf 7896071250339426730030) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548443) (lf 8560262105793049591822) (lf 1548443) (lf 1548443)) (lf 1892455) (lf 878296496611885096))) (node (node (node (lf 2483101701) (lf 7895981166252251250712) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174537) (lf 129752774959212) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 1062950674377408560) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1112522164304265398)) (node (node (lf 42334217805837) (lf 85767142047772) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664260750) (lf 1269808) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 135804250415255) (lf 3457327)) (node (node (lf 30238650343447) (lf 819747497601056808) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813353) (lf 107761266884616) (lf 31339772813353) (lf 31339772813353)) (lf 6510338127) (lf 3178857)) (node (node (lf 10478164998020038606860) (lf 7896071253637961613364) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 101166076067876) (lf 12953559213) (lf 12953559213)) (lf 16577781959) (lf 11543085091))) (node (node (node (lf 13221666949) (lf 83569326751768) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335497) (lf 698140415009931276) (lf 101716168335497) (lf 101716168335497)) (node (lf 42336231399437) (lf 1153055657374416952) (lf 42336231399437) (lf 42336231399437)) (lf 3162371)) (node (node (lf 9961593105863866925062) (lf 6641602572536254922782) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16308920467) (lf 882795697320525860) (lf 16308920467) (lf 16308920467)) (lf 53332287348761) (lf 3391803)) (node (node (lf 100615985488019) (lf 783720898263105580) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543129) (lf 1098953083654111240) (lf 4362543129) (lf 4362543129)) (lf 1892581) (lf 3375481)) (node (node (lf 8191210140077751713934) (lf 864791189114060854) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581247) (lf 127555697705016) (lf 1581247) (lf 1581247)) (lf 15906726061) (lf 13087703092))) (node (node (node (lf 10134610055) (lf 7084261378811794538524) (lf 10134610055) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 698140415144149006) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134419) (lf 8781695132953935151192) (lf 14430134419) (lf 14430134419)) (lf 3244301)) (node (node (lf 14161207443) (lf 7084369466302363254814) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 127553751547952) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14564376728) (lf 3227975)) (node (node (lf 48932092846103) (lf 94563235102764) (lf 48932092846103) (lf 48932092846103)) (node (lf 864792845495894168) (lf 1153055654153191432) (lf 864792845495894168) (lf 864792845495894168)) (lf 7047258149) (lf 10201096216)) (node (node (lf 125905424130181) (lf 963875879145537600) (lf 125905424130181) (lf 125905424130181)) (node (lf 1153027620231151800) (lf 17181638744) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1958121) (lf 622659)))) (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 14227767372) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125357547602052) (lf 1153049058962374692) (lf 125357547602052) (lf 125357547602052)) (lf 134706416484532)) (node (node (lf 11342651529) (lf 95667980976156) (lf 11342651529) (lf 11342651529)) (node (lf 25841409253391) (lf 1044920335634071572) (lf 25841409253391) (lf 25841409253391)) (lf 9003002017000365523092) (lf 3195173)) (node (node (lf 99516071190661) (lf 10603986974) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669479) (lf 1071984265065775208) (lf 135802102669479) (lf 135802102669479)) (lf 999920077649821850) (lf 3440987)) (node (node (lf 972878684850651272) (lf 963865983540903982) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466539) (lf 118757188632596) (lf 1466539) (lf 1466539)) (lf 7986864231) (lf 783720904101576748))) (node (node (node (lf 4630618117) (lf 6715425574329711493144) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 10402988040) (lf 26940786647049) (lf 26940786647049)) (node (lf 57730333745223) (lf 972886377069330480) (lf 57730333745223) (lf 57730333745223)) (lf 13872483031964266987576)) (node (node (lf 11610988683) (lf 963856087936237596) (lf 11610988683) (lf 11610988683)) (node (lf 35737416622121) (lf 13288824902) (lf 35737416622121) (lf 35737416622121)) (lf 8191327264458147414166) (lf 3244337)) (node (node (lf 47832446984211) (lf 92365419773992) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737953558553) (lf 17180983304) (lf 35737953558553) (lf 35737953558553)) (lf 6375989279) (lf 3178861)) (node (node (lf 990895282651873428) (lf 12080185396) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992669) (lf 11140464678) (lf 12684992669) (lf 12684992669)) (lf 1908841) (lf 810743601377476654))) (node (node (node (lf 1006706695) (lf 963853888912998424) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160329) (lf 747682759690207244) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124504285601153036) (lf 1153030369411907652) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3260675)) (node (node (lf 11745222791) (lf 7895981169550786134046) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864357) (lf 1071946881670430756) (lf 64325255864357) (lf 64325255864357)) (lf 53332287332425) (lf 3375425)) (node (node (lf 118209782210711) (lf 810742496027377708) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107974297) (lf 7969876220142187741192) (lf 101717107974297) (lf 101717107974297)) (lf 1925351) (lf 3506553)) (node (node (lf 1368227) (lf 12214403126) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 17181376568) (lf 12819226783) (lf 12819226783)) (lf 1648378493627318318) (lf 12886237248))) (node (node (node (lf 13355901063) (lf 7895918118056491204636) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416781) (lf 85221681004558) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327135158341) (lf 1153052360986968152) (lf 64327135158341) (lf 64327135158341)) (lf 3178773)) (node (node (lf 29139004465171) (lf 864777994706092062) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 134148673929264) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 761931) (lf 3391821)) (node (node (lf 48932092846089) (lf 11543363628) (lf 48932092846089) (lf 48932092846089)) (node (lf 499755) (lf 118756651761676) (lf 499755) (lf 499755)) (lf 7852564517) (lf 107212853280796)) (node (node (lf 6641602578041397330052) (lf 7896161332227578953792) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 17181802604) (lf 565315) (lf 565315)) (lf 2105581) (lf 1335374)))) (node (node (node (node (lf 1335435) (lf 86871619387416) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 14362001486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687948871) (lf 1098969576328527910) (lf 56630687948871) (lf 56630687948871)) (lf 2023543)) (node (node (lf 80396297311661228071944203) (lf 819740899189112860) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 91277957943850287122169870) (lf 85222217875478) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 47834326425623) (lf 3162407)) (node (node (lf 117108525670533) (lf 774711500119310376) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 1108015261108060268) (lf 135802505322663) (lf 135802505322663)) (lf 6510321693) (lf 3375457)) (node (node (lf 221195) (lf 11677728814) (lf 221195) (lf 221195)) (node (lf 1548349) (lf 17181081620) (lf 1548349) (lf 1548349)) (lf 6912794663) (lf 878307491996762156))) (node (node (node (lf 9463472261) (lf 819738699897421848) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 828747552714588168) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 1098997064119550000) (lf 48933166948361) (lf 48933166948361)) (lf 17249001695)) (node (node (lf 11611119757) (lf 116558702215196) (lf 11611119757) (lf 11611119757)) (node (lf 1369129474381430824) (lf 15838699628) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 9076798001593970114710) (lf 3424565)) (node (node (lf 100615582834835) (lf 11274928168) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655833) (lf 1153011673687425032) (lf 3825655833) (lf 3825655833)) (lf 1585320401457348696) (lf 3342701)) (node (node (lf 10551816850382935736334) (lf 963869282075787316) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 129753513033766) (lf 4362592303) (lf 4362592303)) (lf 15638241449) (lf 95668451000366))) (node (node (node (lf 1543626759) (lf 116558433779736) (lf 1543626759) (lf 1543626759)) (node (lf 1044936279962468488) (lf 891797947766325260) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644899552838074382) (lf 1153049061109858372) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3482023)) (node (node (lf 9597722761) (lf 95668115193886) (lf 9597722761) (lf 9597722761)) (node (lf 93091568025198314593337364) (lf 882796796832153638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 5973385241) (lf 3506497)) (node (node (lf 7896026202252887867526) (lf 819749695282135084) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288703145) (lf 7969885227341442498568) (lf 106115288703145) (lf 106115288703145)) (lf 1990891) (lf 3416479)) (node (node (lf 29140078370853) (lf 116560447045686) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806208975238779568176) (lf 134153572876356) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1958119) (lf 116561319460936))) (node (node (node (lf 9740061028098481635332) (lf 756690504540028956) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130303739076749) (lf 972862741193359374) (lf 130303739076749) (lf 130303739076749)) (lf 64327403610133) (lf 3424537)) (node (node (lf 46732801155093) (lf 105563719991326) (lf 46732801155093) (lf 46732801155093)) (node (lf 30239992635415) (lf 1062950677531951160) (lf 30239992635415) (lf 30239992635415)) (lf 680011) (lf 3457359)) (node (node (lf 10330573028832560971784) (lf 11543511084) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516139) (lf 972854491231944716) (lf 516139) (lf 516139)) (lf 15638241445) (lf 13087506460)) (node (node (lf 8412526040113556504708) (lf 12885688384) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 7969741127546529169444) (lf 1614019) (lf 1614019)) (lf 16577896691) (lf 14228414548))))) (node (node (node (node (node (lf 90117) (lf 14362894422) (lf 90117) (lf 90117)) (node (lf 100617059377319) (lf 116554675683400) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412161093) (lf 1098968476816900132) (lf 46734412161093) (lf 46734412161093)) (lf 1108019665060905138)) (node (node (lf 9740205152083657170948) (lf 94568469331996) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1062952877763625100) (lf 738675560972320788) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 102762974708232082422267924) (lf 3359007)) (node (node (lf 117108257235091) (lf 10603823134) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104703966975552176150) (lf 1062957274601717828) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1810635) (lf 3359063)) (node (node (lf 119309428007061) (lf 98967723868206) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564861) (lf 828740400520232974) (lf 1564861) (lf 1564861)) (lf 16443547813) (lf 10603749406))) (node (node (node (lf 1089541) (lf 6420241640352802766872) (lf 1089541) (lf 1089541)) (node (lf 31339370061863) (lf 14362083414) (lf 31339370061863) (lf 31339370061863)) (node (lf 117661100425350) (lf 1153040263003439142) (lf 117661100425350) (lf 117661100425350)) (lf 16577781975)) (node (node (lf 7453250302387237781643) (lf 7896071240443822080028) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 11007123492) (lf 855780147877691534) (lf 855780147877691534)) (lf 103367511432038939215052822) (lf 3440941)) (node (node (lf 7822230218758660702340) (lf 6715425583125804515368) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 91268592222216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832795804) (lf 3514795)) (node (node (lf 1286173) (lf 100067638165556) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 1153052356557783062) (lf 4094074909) (lf 4094074909)) (lf 16577847527) (lf 94568939372588))) (node (node (node (lf 11074117765) (lf 7896071238244798824472) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335525) (lf 1071941932593037320) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302231115) (lf 8560262128882793775160) (lf 5302231115) (lf 5302231115)) (lf 140753462083774)) (node (node (lf 43432789794827) (lf 7084306415907579953182) (lf 43432789794827) (lf 43432789794827)) (node (lf 16308936883) (lf 747687708499165220) (lf 16308936883) (lf 16308936883)) (lf 48934106603545) (lf 3506487)) (node (node (lf 100615582834823) (lf 11275075624) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825639449) (lf 891787497708060680) (lf 3825639449) (lf 3825639449)) (lf 193520556802136) (lf 3342703)) (node (node (lf 999886538786652302) (lf 117659824472116) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 2097200) (lf 12953575607) (lf 12953575607)) (lf 1071986469458493610) (lf 107214463893556))) (node (node (node (lf 10134560903) (lf 6346391615862070296604) (lf 10134560903) (lf 10134560903)) (node (lf 15772000427) (lf 1098963530625744908) (lf 15772000427) (lf 15772000427)) (node (lf 16309199059) (lf 1153040265150922822) (lf 16309199059) (lf 16309199059)) (lf 3293449)) (node (node (lf 1543675923) (lf 7896017198347805163550) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 101165472088112) (lf 134702591025317) (lf 134702591025317)) (lf 14564376788) (lf 3293509)) (node (node (lf 31337759301653) (lf 94563100852268) (lf 31337759301653) (lf 31337759301653)) (node (lf 864792845495992488) (lf 9002983960264349253640) (lf 864792845495992488) (lf 864792845495992488)) (lf 7315726437) (lf 107212584894488)) (node (node (lf 95119098552453) (lf 963875879145504832) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187618913452080) (lf 17181491270) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 17248936173) (lf 13087014988)))) (node (node (node (node (lf 1335429) (lf 6420169582758764707864) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 786504) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943859833552900) (lf 8707836070477622345764) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 134705544077493)) (node (node (lf 10268778629) (lf 783712102170083356) (lf 10268778629) (lf 10268778629)) (node (lf 26941189316623) (lf 882790749048438804) (lf 26941189316623) (lf 26941189316623)) (lf 8117540287063797563540) (lf 3490079)) (node (node (lf 86321931657349) (lf 116558836432926) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669491) (lf 1062958374113345606) (lf 135802102669491) (lf 135802102669491)) (lf 1826971) (lf 3490135)) (node (node (lf 972878684850667668) (lf 105564793733166) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564851) (lf 91269397528596) (lf 1564851) (lf 1564851)) (lf 7449944167) (lf 11275624488))) (node (node (node (lf 4630585349) (lf 94568200896536) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999399) (lf 130852286586990) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964805) (lf 140749836845104) (lf 48933166964805) (lf 48933166964805)) (lf 7986913369)) (node (node (lf 9887652997285959254020) (lf 963856087936204828) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664227982) (lf 12349038648) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 135804116164759) (lf 3506479)) (node (node (lf 47830836387863) (lf 100066832859176) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772813337) (lf 108860778528776) (lf 31339772813337) (lf 31339772813337)) (lf 6510338079) (lf 3211625)) (node (node (lf 85837127663780156267462668) (lf 864790090944610356) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 127554355527716) (lf 12953559197) (lf 12953559197)) (lf 16577781927) (lf 11544059948))) (node (node (node (lf 13221798021) (lf 83568118824984) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160359) (lf 10403020812) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551661581) (lf 7969885260326791331908) (lf 59928551661581) (lf 59928551661581)) (lf 3187075)) (node (node (lf 10671480971) (lf 6715389548831227346974) (lf 10671480971) (lf 10671480971)) (node (lf 8929043885775664726162) (lf 891802896575283236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 5973401673) (lf 3440955)) (node (node (lf 118208171532435) (lf 95669054717996) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825541145) (lf 140746615554056) (lf 3825541145) (lf 3825541145)) (lf 1990885) (lf 3408249)) (node (node (lf 303139) (lf 7896071254737473241142) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 129754720993336) (lf 12819292335) (lf 12819292335)) (lf 15906676909) (lf 107214598160438))) (node (node (node (lf 11208351879) (lf 711654507863588892) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 10403037198) (lf 1417261) (lf 1417261)) (node (lf 16309182611) (lf 9003056061838852423768) (lf 16309182611) (lf 16309182611)) (lf 3293453)) (node (node (lf 7748434236364146507923) (lf 819741998700740638) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 129752774836272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14564360344) (lf 3293511)) (node (node (lf 31337759285257) (lf 954857684640301100) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845361676440) (lf 90169349013516) (lf 864792845361676440) (lf 864792845361676440)) (lf 7315693637) (lf 13087473688)) (node (node (lf 99517413499013) (lf 12885524544) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922748) (lf 134155988795496) (lf 140750441922748) (lf 140750441922748)) (lf 2105583) (lf 1597516)))) (node (node (node (node (lf 1335431) (lf 6641539518842936737816) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447522) (lf 14362001484) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1026937276495052932) (lf 1153055656032239652) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1103514964915290292)) (node (node (lf 756688309476966532) (lf 810733701276532764) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026049777679) (lf 1062934734143586324) (lf 61026049777679) (lf 61026049777679)) (lf 9003002018649834291348) (lf 3227941)) (node (node (lf 117108257235077) (lf 6420241649148895789096) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669463) (lf 1108013062084804712) (lf 135802102669463) (lf 135802102669463)) (lf 1810525) (lf 3473755)) (node (node (lf 1269787) (lf 11677581358) (lf 1269787) (lf 1269787)) (node (lf 1466523) (lf 129752305074196) (lf 1466523) (lf 1466523)) (lf 7449927751) (lf 878297596391964716))) (node (node (node (lf 2483200005) (lf 7084360455804573614104) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128485) (lf 738675560167014408) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933166964745) (lf 1044943972181000240) (lf 48933166964745) (lf 48933166964745)) (lf 1693418338057388088)) (node (node (lf 95118293049483) (lf 10469605404) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416605737) (lf 13288562758) (lf 35737416605737) (lf 35737416605737)) (lf 9076798002144061571222) (lf 3309873)) (node (node (lf 47832447049751) (lf 11274879016) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543159) (lf 6789140484234552836104) (lf 4362543159) (lf 4362543159)) (lf 1827031) (lf 3195245)) (node (node (lf 990895282651873420) (lf 963869282075770932) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864795044384964764) (lf 101166210285606) (lf 864795044384964764) (lf 864795044384964764)) (lf 7047028777) (lf 878300895061114926))) (node (node (node (lf 1543577607) (lf 10201186328) (lf 1543577607) (lf 1543577607)) (node (lf 828755251310133384) (lf 85221546786828) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 61028197523471) (lf 8560262135479863541828) (lf 61028197523471) (lf 61028197523471)) (lf 3293443)) (node (node (lf 11745353871) (lf 94568603549726) (lf 11745353871) (lf 11745353871)) (node (lf 64324987297813) (lf 1107975678689460260) (lf 64324987297813) (lf 64324987297813)) (lf 6510288981) (lf 3408193)) (node (node (lf 6715326495144419672198) (lf 7896017206044386557996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719529) (lf 8560172030501967134728) (lf 106115288719529) (lf 106115288719529)) (lf 1990887) (lf 3539321)) (node (node (lf 1400995) (lf 963870381587398710) (lf 1400995) (lf 1400995)) (node (lf 1564847) (lf 108864805060676) (lf 1564847) (lf 1564847)) (lf 13503516619794991923246) (lf 12885450816))) (node (node (node (lf 13356032135) (lf 86871887822876) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 78073580355598) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734814781461) (lf 1153055659521900632) (lf 46734814781461) (lf 46734814781461)) (lf 3277077)) (node (node (lf 15944596496389) (lf 864777994974527518) (lf 15944596496389) (lf 15944596496389)) (node (lf 1499191) (lf 882806692436803640) (lf 1499191) (lf 1499191)) (lf 1007709) (lf 3457357)) (node (node (lf 10330428896601853558792) (lf 7896161321232462676012) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499739) (lf 129751768203276) (lf 499739) (lf 499739)) (lf 6778560549) (lf 107212853313564)) (node (node (lf 8412526040113757855906) (lf 116561118134336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 17181818990) (lf 581699) (lf 581699)) (lf 2105577) (lf 639043)))) (node (node (node (node (lf 1597579) (lf 756688305114120216) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 786510) (lf 1384489) (lf 1384489)) (node (lf 47834057990151) (lf 140748628820006) (lf 47834057990151) (lf 47834057990151)) (lf 7986667575)) (node (node (lf 9597722763) (lf 100066027552796) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 882790749182656534) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 65426780905495) (lf 3211559)) (node (node (lf 117110136348821) (lf 774711501327269928) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 140753327317100) (lf 135801968320663) (lf 135801968320663)) (lf 6241820749) (lf 3408225)) (node (node (lf 1286299) (lf 7084369478396991160372) (lf 1286299) (lf 1286299)) (node (lf 4362575925) (lf 1153012774138593302) (lf 4362575925) (lf 4362575925)) (lf 16040927463) (lf 107213927022636))) (node (node (node (lf 10000343173) (lf 819738701508034584) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061833) (lf 882790748243132424) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259970569) (lf 140751984590896) (lf 57729259970569) (lf 57729259970569)) (lf 17248936159)) (node (node (lf 95118293049477) (lf 117658213859356) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 15973179502) (lf 1466419) (lf 1466419)) (lf 1777753) (lf 3359031)) (node (node (lf 118207768879251) (lf 954855486422417448) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953542185) (lf 7969741112153366380552) (lf 35737953542185) (lf 35737953542185)) (lf 1585320401457348696) (lf 3162479)) (node (node (lf 10551960965571011592206) (lf 98962489589812) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 17181229094) (lf 4362592287) (lf 4362592287)) (lf 128108541542568) (lf 95668451147822))) (node (node (node (lf 2617368583) (lf 963853889584152600) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962452104) (lf 972862741059141644) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1728595) (lf 1153055658179723332) (lf 1728595) (lf 1728595)) (lf 3547567)) (node (node (lf 1171597) (lf 6715425577628246376478) (lf 1171597) (lf 1171597)) (node (lf 101716973740197) (lf 891803996086911014) (lf 101716973740197) (lf 101716973740197)) (lf 6510288969) (lf 3522881)) (node (node (lf 7896026205551489900678) (lf 7896026213243641315372) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288703129) (lf 8560181037701221892104) (lf 106115288703129) (lf 106115288703129)) (lf 1925283) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 963870382258569270) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806208975238779568176) (lf 17181474884) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16040911023) (lf 589891))) (node (node (node (lf 9740205143286557491204) (lf 92369446043676) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 846771849111306380) (lf 1044920335231418382) (lf 846771849111306380) (lf 846771849111306380)) (lf 64327135043605) (lf 3375389)) (node (node (lf 46732801187861) (lf 10603790366) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633159703) (lf 1071957876786708536) (lf 65424633159703) (lf 65424633159703)) (lf 1007691) (lf 3539279)) (node (node (lf 84122774184073) (lf 6715425586424339398702) (lf 84122774184073) (lf 84122774184073)) (node (lf 516123) (lf 8707691942095406694412) (lf 516123) (lf 516123)) (lf 16443613413) (lf 774708756708950046)) (node (node (lf 1368103) (lf 5235114056) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 9002758795676143108132) (lf 1630403) (lf 1630403)) (lf 16443662547) (lf 14227767363))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1335392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 14227767368) (lf 96218610196615) (lf 96218610196615)) (node (lf 42336097181701) (lf 140748494602276) (lf 42336097181701) (lf 42336097181701)) (lf 2007157)) (node (node (lf 10268778631) (lf 6715398554930970476572) (lf 10268778631) (lf 10268778631)) (node (lf 1433647) (lf 747682760227078164) (lf 1433647) (lf 1433647)) (lf 102762974726248130400518164) (lf 3408159)) (node (node (lf 99516339626131) (lf 963857187447881758) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407757334) (lf 1071964473856475204) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1810587) (lf 3408215)) (node (node (lf 119309428007049) (lf 7822239238048180518958) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548467) (lf 7231952417295469838350) (lf 1548467) (lf 1548467)) (lf 15369543845) (lf 13087522846))) (node (node (node (lf 872488965) (lf 774702703892070424) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 85221278965768) (lf 26940786663433) (lf 26940786663433)) (node (lf 126457193447558) (lf 1153049059096592422) (lf 126457193447558) (lf 126457193447558)) (lf 16577781943)) (node (node (lf 1155085) (lf 105563585773596) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260774) (lf 11006861348) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 135804250415303) (lf 3457325)) (node (node (lf 7822230220957683957892) (lf 810740298346299432) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 9127198728) (lf 1515577) (lf 1515577)) (lf 1826911) (lf 3539297)) (node (node (lf 10478164980977407000588) (lf 864790089333997620) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094009373) (lf 91270471270436) (lf 4094009373) (lf 4094009373)) (lf 16040911047) (lf 107213927071788))) (node (node (node (lf 13221601413) (lf 105563317338136) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 698136016963354636) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302214667) (lf 9002983986652628320312) (lf 5302214667) (lf 5302214667)) (lf 135255903944894)) (node (node (lf 25840603750407) (lf 7822176178857304195102) (lf 25840603750407) (lf 25840603750407)) (node (lf 12282388627) (lf 90170355744804) (lf 12282388627) (lf 12282388627)) (lf 53332287348809) (lf 3522871)) (node (node (lf 118207768879239) (lf 6641611587432091074604) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953443865) (lf 972852292208689160) (lf 35737953443865) (lf 35737953443865)) (lf 843811) (lf 3482023)) (node (node (lf 999903581552459926) (lf 12080382004) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 107764488110136) (lf 12953575599) (lf 12953575599)) (lf 1941613) (lf 12080930868))) (node (node (node (lf 11208302727) (lf 6420178592157042720796) (lf 11208302727) (lf 11208302727)) (node (lf 11745452171) (lf 1107970729880502284) (lf 11745452171) (lf 11745452171)) (node (lf 14295916691) (lf 1153049061244076102) (lf 14295916691) (lf 14295916691)) (lf 3326217)) (node (node (lf 10134659219) (lf 810734800788160542) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 107762541953072) (lf 134702591025301) (lf 134702591025301)) (lf 119311374647448) (lf 3342661)) (node (node (lf 48929945346069) (lf 94563235069996) (lf 48929945346069) (lf 48929945346069)) (node (lf 864792845495992472) (lf 1153040260990173192) (lf 864792845495992472) (lf 864792845495992472)) (lf 7852597349) (lf 963877532842246168)) (node (node (lf 125905692598437) (lf 12885491776) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728441) (lf 127557845188696) (lf 141300197728441) (lf 141300197728441)) (lf 1958125) (lf 622627)))) (node (node (node (node (lf 1597573) (lf 702645109585575960) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 117653516173388) (lf 100617059360903) (lf 100617059360903)) (node (lf 125358554259650) (lf 9002983975657512042532) (lf 125358554259650) (lf 125358554259650)) (lf 134706416615636)) (node (node (lf 11342520453) (lf 783712102304301084) (lf 11342520453) (lf 11342520453)) (node (lf 61026184060967) (lf 891797948303196180) (lf 61026184060967) (lf 61026184060967)) (lf 9003002018649834406036) (lf 3522847)) (node (node (lf 99516339658901) (lf 963857188119035934) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802505339063) (lf 1071965573368102982) (lf 135802505339063) (lf 135802505339063)) (lf 1728667) (lf 3359067)) (node (node (lf 7969822186296669536392) (lf 11677532206) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564843) (lf 9932505108) (lf 1564843) (lf 1564843)) (lf 7047274567) (lf 11274838056))) (node (node (node (lf 1409392645) (lf 783709902878392344) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 698134917183275016) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 891820483057057840) (lf 57729259987013) (lf 57729259987013)) (lf 7986815033)) (node (node (lf 9887797121270128132100) (lf 10469572636) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 26941189365801) (lf 13154607172) (lf 26941189365801) (lf 26941189365801)) (lf 135804116066455) (lf 3178801)) (node (node (lf 47832447000599) (lf 864783493874843688) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655861) (lf 127552476479496) (lf 3825655861) (lf 3825655861)) (lf 6376054863) (lf 3309929)) (node (node (lf 846763051944411276) (lf 105565196386356) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 129753378816036) (lf 12685058221) (lf 12685058221)) (lf 15503777959) (lf 11543273516))) (node (node (node (lf 7231862348606289805445) (lf 954846689524023320) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402121) (lf 9396248588) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249124504285601153092) (lf 8560181070686570725444) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 3195139)) (node (node (lf 11745222795) (lf 7084324430306089467934) (lf 11745222795) (lf 11745222795)) (node (lf 1482805) (lf 1044925283906158628) (lf 1482805) (lf 1482805)) (lf 48934106505241) (lf 3506491)) (node (node (lf 100615985488007) (lf 6715425585324827770924) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719541) (lf 1153022668803866632) (lf 106115288719541) (lf 106115288719541)) (lf 1876163) (lf 3424633)) (node (node (lf 319523) (lf 864791190456238134) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 130854232637496) (lf 12819292319) (lf 12819292319)) (lf 130307833233580) (lf 12214362166))) (node (node (node (lf 13355835527) (lf 711654508132024348) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 738675560569667598) (lf 26941055082509) (lf 26941055082509)) (node (lf 8929188018558074372242) (lf 1153049062452035672) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3211535)) (node (node (lf 1220629) (lf 819742000042917918) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 130852286480432) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 778333) (lf 3342663)) (node (node (lf 48929945329673) (lf 963864884029259820) (lf 48929945329673) (lf 48929945329673)) (node (lf 516157) (lf 91268860657676) (lf 516157) (lf 516157)) (lf 7315693605) (lf 878297595318222876)) (node (node (lf 125906229502117) (lf 963875879145553984) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922744) (lf 17181769832) (lf 140750441922744) (lf 140750441922744)) (lf 17248919785) (lf 117660831105102)))) (node (node (node (node (lf 1597575) (lf 711652308840333336) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 786508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 828753594659766310) (lf 1630279) (lf 1630279)) (lf 1103514964915290292)) (node (node (lf 1006739467) (lf 98966515908636) (lf 1006739467) (lf 1006739467)) (node (lf 91276186993368266130636814) (lf 1071941933398343700) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1761367) (lf 3309861)) (node (node (lf 117110136316053) (lf 6715389554328785485864) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968418983) (lf 1071986464089030764) (lf 135801968418983) (lf 135801968418983)) (lf 6510321749) (lf 3490139)) (node (node (lf 237595) (lf 116559910174766) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 130851816718356) (lf 1400987) (lf 1400987)) (lf 7449927719) (lf 810742501865848876))) (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (node (lf 31338833158153) (lf 747682759421771784) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259986953) (lf 1044953867785797680) (lf 57729259986953) (lf 57729259986953)) (lf 1693417238545760312)) (node (node (lf 10537246853) (lf 963856087936253980) (lf 10537246853) (lf 10537246853)) (node (lf 1369121227842879528) (lf 15570526312) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 9076770979996205891734) (lf 3326257)) (node (node (lf 84023517546404981246148614) (lf 11274911784) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772715033) (lf 7969732104954111623176) (lf 31339772715033) (lf 31339772715033)) (lf 14967038111) (lf 3244397)) (node (node (lf 8117414155484147122316) (lf 98962489573428) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 107763280150566) (lf 1564735) (lf 1564735)) (lf 13282128667113555558440) (lf 107214061240366))) (node (node (node (lf 2617319431) (lf 7896161310237346398232) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468516) (lf 828747552983023628) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12322848423038629232654) (lf 9002983993249698086980) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 3350935)) (node (node (lf 96217938911371) (lf 783713201681711134) (lf 96217938911371) (lf 96217938911371)) (node (lf 93089501971846011145191444) (lf 91269867372582) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 53332287332377) (lf 3440961)) (node (node (lf 7895918115861830975622) (lf 98967589650476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719513) (lf 9002893888271801679880) (lf 106115288719513) (lf 106115288719513)) (lf 1892547) (lf 3187075)) (node (node (lf 1466531) (lf 12214435894) (lf 1466531) (lf 1466531)) (node (lf 1564831) (lf 118760409858116) (lf 1564831) (lf 1564831)) (lf 1958123) (lf 13087801408))) (node (node (node (lf 1122313) (lf 6346436651858344083484) (lf 1122313) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 882790748645785614) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 64327403610181) (lf 3162391)) (node (node (lf 29139004497941) (lf 864777995108745246) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772796967) (lf 891813891691561016) (lf 31339772796967) (lf 31339772796967)) (lf 778323) (lf 3359055)) (node (node (lf 10330573028832560988180) (lf 116559775957036) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1007677) (lf 6789140486433576091660) (lf 1007677) (lf 1007677)) (lf 16443580645) (lf 10940022812)) (node (node (lf 8412490009117514285188) (lf 963875879816708160) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 614467) (lf 17181868148) (lf 614467) (lf 614467)) (lf 140753462198504) (lf 1597518)))) (node (node (node (node (lf 1335443) (lf 7895963151853741735960) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 963886874932985940) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217785703672605851654) (lf 1153022670817132582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577880279)) (node (node (lf 13624254603) (lf 864776895194464284) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 891797948437413910) (lf 96218744414351) (lf 96218744414351)) (lf 103367511432038939215151174) (lf 3227943)) (node (node (lf 117110136283269) (lf 94569274638376) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 6789041405042750504968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6241820701) (lf 3440993)) (node (node (lf 1302683) (lf 819754093060210740) (lf 1302683) (lf 1302683)) (node (lf 4362575917) (lf 1098960780235505686) (lf 4362575917) (lf 4362575917)) (lf 16577798375) (lf 94563100622883))) (node (node (node (lf 11074084997) (lf 100065759117336) (lf 11074084997) (lf 11074084997)) (node (lf 57728186064937) (lf 891797947497889800) (lf 57728186064937) (lf 57728186064937)) (node (lf 57730333745161) (lf 140753058463792) (lf 57730333745161) (lf 57730333745161)) (lf 140753999085790)) (node (node (lf 774704907278172292) (lf 10469769244) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3691421747) (lf 2097179) (lf 3691421747) (lf 3691421747)) (lf 53332287348821) (lf 3408183)) (node (node (lf 87421443301511) (lf 116559507521576) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542169) (lf 9002758780282980319240) (lf 35737953542169) (lf 35737953542169)) (lf 1585320401457348696) (lf 3211631)) (node (node (lf 10551960982613777399830) (lf 12080234548) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 12348489776) (lf 4228309039) (lf 4228309039)) (lf 7449976939) (lf 11677319203))) (node (node (node (lf 4764852231) (lf 117657945423896) (lf 4764852231) (lf 4764852231)) (node (lf 3154485291) (lf 1044920335097200652) (lf 3154485291) (lf 3154485291)) (node (lf 5839167571) (lf 8560262136579375169606) (lf 5839167571) (lf 5839167571)) (lf 3178761)) (node (node (lf 1171593) (lf 7084360459103108497438) (lf 1171593) (lf 1171593)) (node (lf 134702322573477) (lf 1044926383417786406) (lf 134702322573477) (lf 134702322573477)) (lf 6510288921) (lf 3547567)) (node (node (lf 7896026205551422750854) (lf 100067101294636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973658265) (lf 9002902895471056437256) (lf 101716973658265) (lf 101716973658265)) (lf 1990851) (lf 783715955561054232)) (node (node (lf 88255274414891845003001860) (lf 117659958689846) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 118760544075846) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1958063) (lf 1597512))) (node (node (node (lf 9740205152082650513412) (lf 774704902915325980) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062952877763674276) (lf 1062934733740933134) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 102762974726248130400632900) (lf 3391773)) (node (node (lf 83418980840614172431630340) (lf 86866653708318) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93694038668630720082395158) (lf 891820488761327684) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 104576584825608356753915930) (lf 3391829)) (node (node (lf 101715094462601) (lf 810743595539005486) (lf 101715094462601) (lf 101715094462601)) (node (lf 1007679) (lf 7969885229540465754124) (lf 1007679) (lf 1007679)) (lf 15906676933) (lf 878296495940796446)) (node (node (lf 30239724216359) (lf 622664) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 1153012775078117412) (lf 1663171) (lf 1663171)) (lf 16443662515) (lf 14228676692))))) (node (node (node (node (node (lf 1106053) (lf 786499) (lf 1106053) (lf 1106053)) (node (lf 127005338443943) (lf 117654187327560) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 8707691955289546227748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7852433461)) (node (node (lf 11342520455) (lf 7084333436405832597532) (lf 11342520455) (lf 11342520455)) (node (lf 26941189349415) (lf 85222083657748) (lf 26941189349415) (lf 26941189349415)) (lf 134704470204565) (lf 3440927)) (node (node (lf 117108525670547) (lf 10603839518) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 140750642962500) (lf 101717107957927) (lf 101717107957927)) (lf 1827027) (lf 3424599)) (node (node (lf 828746454143238280) (lf 100067235512366) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 7305739393590442262542) (lf 1548459) (lf 1548459)) (lf 9003074085041038983332) (lf 774711505823563816))) (node (node (node (lf 1409359877) (lf 774702704026288152) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128487) (lf 108862054031430) (lf 57727649128487) (lf 57727649128487)) (node (lf 1035945575395639430) (lf 1153055656166457382) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577650871)) (node (node (lf 24740957888523) (lf 85767007830044) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071952929991475342) (lf 11141341222) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 119311441649815) (lf 3359023)) (node (node (lf 1237015) (lf 98967321215016) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 101164197019656) (lf 35737953558581) (lf 35737953558581)) (lf 6510338135) (lf 3162467)) (node (node (lf 10478164998020038606868) (lf 7822284277342989189172) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 11006246948) (lf 12953559221) (lf 12953559221)) (lf 16040911015) (lf 94568939520044))) (node (node (node (lf 11074183301) (lf 954846689523990552) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 698139315498287116) (lf 128104447402149) (lf 128104447402149)) (node (lf 128656485138570) (lf 9003056044246666379320) (lf 128656485138570) (lf 128656485138570)) (lf 2105537)) (node (node (lf 43433863667727) (lf 92369580261406) (lf 43433863667727) (lf 43433863667727)) (node (lf 16308953267) (lf 828752501791981604) (lf 16308953267) (lf 16308953267)) (lf 6510288983) (lf 3359035)) (node (node (lf 118209782161559) (lf 783720897994670124) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543145) (lf 1044909887320358920) (lf 4362543145) (lf 4362543145)) (lf 106994141370981130044981282) (lf 3252619)) (node (node (lf 999903581552459918) (lf 864791188845625398) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 108863999754296) (lf 12953575583) (lf 12953575583)) (lf 13429720636300764741676) (lf 12080144436))) (node (node (node (lf 13355786375) (lf 6715326497336932417564) (lf 13355786375) (lf 13355786375)) (node (lf 15772016811) (lf 140747891376140) (lf 15772016811) (lf 15772016811)) (node (lf 16309215443) (lf 8707908156658962727000) (lf 16309215443) (lf 16309215443)) (lf 3457291)) (node (node (lf 12013723795) (lf 98966650126366) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 108862053597232) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 119311374647448) (lf 3162439)) (node (node (lf 31337759301641) (lf 11543314476) (lf 31337759301641) (lf 31337759301641)) (node (lf 833265998702641304) (lf 1153049057083326472) (lf 833265998702641304) (lf 833265998702641304)) (lf 7047258181) (lf 10939990040)) (node (node (lf 99517145063557) (lf 954868679756578880) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115624304824) (lf 134154915053656) (lf 106115624304824) (lf 106115624304824)) (lf 17248936169) (lf 1335372)))) (node (node (node (node (lf 1138823) (lf 702645109988229144) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 639052) (lf 127005875364007) (lf 127005875364007)) (node (lf 116561454579844) (lf 1153040262869221412) (lf 116561454579844) (lf 116561454579844)) (lf 134706416615604)) (node (node (lf 92919001325701) (lf 7895990175650529263644) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026184060943) (lf 972862741596012564) (lf 61026184060943) (lf 61026184060943)) (lf 9002984002601856041108) (lf 3178789)) (node (node (lf 117108525703317) (lf 117658348077086) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107859607) (lf 1062977065811017832) (lf 101717107859607) (lf 101717107859607)) (lf 1663131) (lf 3391835)) (node (node (lf 972878684850667656) (lf 11677564974) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564827) (lf 107762072190996) (lf 1564827) (lf 1564827)) (lf 7047274535) (lf 13087604776))) (node (node (node (lf 2483134469) (lf 95667712540696) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061861) (lf 698139315229851656) (lf 31339370061861) (lf 31339370061861)) (node (lf 40136939708425) (lf 972885277557686320) (lf 40136939708425) (lf 40136939708425)) (lf 1693418338862694456)) (node (node (lf 10537246859) (lf 85767142080540) (lf 10537246859) (lf 10537246859)) (node (lf 35737416622125) (lf 13154345028) (lf 35737416622125) (lf 35737416622125)) (lf 9076798002144061571270) (lf 3211569)) (node (node (lf 47830836371475) (lf 105564391079976) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558569) (lf 134149546344456) (lf 35737953558569) (lf 35737953558569)) (lf 6376054815) (lf 3342697)) (node (node (lf 990878240020267148) (lf 954862082686779444) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058205) (lf 17181212708) (lf 12685058205) (lf 12685058205)) (lf 9076870068535266164902) (lf 13087637548))) (node (node (node (lf 1105927) (lf 10201169944) (lf 1105927) (lf 1105927)) (node (lf 128104447385737) (lf 738675560435449868) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249052438445024641036) (lf 9002902928456405270596) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3219847)) (node (node (lf 10671480967) (lf 774706002426953758) (lf 10671480967) (lf 10671480967)) (node (lf 31339638464533) (lf 1062939682415673380) (lf 31339638464533) (lf 31339638464533)) (lf 5973401625) (lf 3350935)) (node (node (lf 118208171532423) (lf 7084360466799689891884) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107974313) (lf 7305793433487435923464) (lf 101717107974313) (lf 101717107974313)) (lf 1876131) (lf 3449251)) (node (node (lf 1351843) (lf 105565330604086) (lf 1351843) (lf 1351843)) (node (lf 1564855) (lf 134152767569976) (lf 1564855) (lf 1564855)) (lf 1957999) (lf 13087719478))) (node (node (node (lf 11208417415) (lf 711654508266242076) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 747682759824424974) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 1153051261475323992) (lf 1744981) (lf 1744981)) (lf 3244303)) (node (node (lf 15944596496403) (lf 100066161770526) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857884217955877012) (lf 134148203610139) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 761939) (lf 3457353)) (node (node (lf 48932092846101) (lf 11543347244) (lf 48932092846101) (lf 48932092846101)) (node (lf 499763) (lf 9395634188) (lf 499763) (lf 499763)) (lf 7852564549) (lf 810737553593761820)) (node (node (lf 125906229436549) (lf 12885540928) (lf 125906229436549) (lf 125906229436549)) (node (lf 140750441906360) (lf 134156257230956) (lf 140750441906360) (lf 140750441906360)) (lf 1941737) (lf 10939531342)))) (node (node (node (node (lf 1204363) (lf 711652310450946072) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 14227767374) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47834058006599) (lf 972868784883105830) (lf 47834058006599) (lf 47834058006599)) (lf 134705476960436)) (node (node (lf 5033271307) (lf 7084369465202851627036) (lf 5033271307) (lf 5033271307)) (node (lf 91277957880799342247591950) (lf 738675561106538518) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 65426915254343) (lf 3326245)) (node (node (lf 99516339626117) (lf 774711499985092648) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418967) (lf 1099008061853302892) (lf 135801968418967) (lf 135801968418967)) (lf 6510321741) (lf 3318163)) (node (node (lf 253979) (lf 117659421818926) (lf 253979) (lf 253979)) (node (lf 855787295240175770) (lf 134150351650836) (lf 855787295240175770) (lf 855787295240175770)) (lf 7986798663) (lf 810742495423397932))) (node (node (node (lf 4630814725) (lf 7084369463003828371480) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999397) (lf 85221278351368) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745221) (lf 1062968266563715120) (lf 57730333745221) (lf 57730333745221)) (lf 17249001711)) (node (node (lf 11610988677) (lf 10469621788) (lf 11610988677) (lf 11610988677)) (node (lf 1369129474381430828) (lf 15838961772) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 9076798002144061472918) (lf 3391797)) (node (node (lf 87421443301523) (lf 92365419823144) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655849) (lf 9002749773083725561864) (lf 3825655849) (lf 3825655849)) (lf 1826975) (lf 3309933)) (node (node (lf 1302559) (lf 12080218164) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 127554489745446) (lf 4362592311) (lf 4362592311)) (lf 15638257833) (lf 107214061273134))) (node (node (node (lf 4764803079) (lf 954846690329395224) (lf 4764803079) (lf 4764803079)) (node (lf 1044928033423917192) (lf 882790748511567884) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12322920488879339945998) (lf 1153040265016705092) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3449251)) (node (node (lf 783713206178758790) (lf 783713203023888414) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337380) (lf 91267719888934) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 5973385289) (lf 3473729)) (node (node (lf 7896026205551489900690) (lf 7084369473998944649260) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107875993) (lf 1153029265873731592) (lf 101717107875993) (lf 101717107875993)) (lf 1892515) (lf 3219847)) (node (node (lf 1351717) (lf 12214452278) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 127556503011396) (lf 1581121) (lf 1581121)) (lf 16040943791) (lf 13086851144))) (node (node (node (lf 40134926082057) (lf 6420223628153316507676) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119232770189) (lf 891797947900542990) (lf 95119232770189) (lf 95119232770189)) (lf 48933972254741) (lf 3375385)) (node (node (lf 46731190542357) (lf 7896071241543333707806) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772698647) (lf 1044936279022436408) (lf 31339772698647) (lf 31339772698647)) (lf 1007711) (lf 3408207)) (node (node (lf 10330573028832560988168) (lf 117659287601196) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516147) (lf 7969732107153134878732) (lf 516147) (lf 516147)) (lf 15638241477) (lf 10469531676)) (node (node (lf 8412526037914533249156) (lf 117660629778496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 680003) (lf 6789149506826970382372) (lf 680003) (lf 680003)) (lf 1990771) (lf 963886881576763476)))) (node (node (node (node (lf 1597587) (lf 756688306724732952) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 117661971955796) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 8560262118987189125158) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577880247)) (node (node (lf 11476787339) (lf 864776895597117468) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 1044920335768289302) (lf 131403384971407) (lf 131403384971407)) (lf 103366625961301253300994070) (lf 3309863)) (node (node (lf 6641530511650192507012) (lf 783718698971414568) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925158) (lf 81372987424776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241755165) (lf 3473761)) (node (node (lf 1269907) (lf 819754093328646196) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 7969822184643240591382) (lf 4362575901) (lf 4362575901)) (lf 15638257863) (lf 94568939356204))) (node (node (node (lf 13221568645) (lf 864774696439644184) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128457) (lf 1044920334828765192) (lf 57727649128457) (lf 57727649128457)) (node (lf 12101532535098123534404) (lf 140753863868464) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 140753999085758)) (node (node (lf 1171471) (lf 6346436652957855711262) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 2097307) (lf 12282405043) (lf 12282405043)) (lf 48934106603593) (lf 3424567)) (node (node (lf 100615985504407) (lf 963862685677174824) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543157) (lf 1153012773199069192) (lf 4362543157) (lf 4362543157)) (lf 193520556818524) (lf 3244399)) (node (node (lf 10551960982613777399822) (lf 116560312827956) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 15570108464) (lf 4228309023) (lf 4228309023)) (lf 16040960235) (lf 11678277678))) (node (node (node (lf 4765048839) (lf 10201333784) (lf 4765048839) (lf 4765048839)) (node (lf 11745468587) (lf 1062934733606715404) (lf 11745468587) (lf 11745468587)) (node (lf 5839151123) (lf 8707836089169320017990) (lf 5839151123) (lf 5839151123)) (lf 3211529)) (node (node (lf 1155209) (lf 810734799445983262) (lf 1155209) (lf 1155209)) (node (lf 103916265447589) (lf 1062940781927301158) (lf 103916265447589) (lf 103916265447589)) (lf 5973286937) (lf 3195205)) (node (node (lf 1253401) (lf 864785692898099244) (lf 1253401) (lf 1253401)) (node (lf 106115288604825) (lf 1153030365385375752) (lf 106115288604825) (lf 106115288604825)) (lf 1990819) (lf 878297595049787416)) (node (node (lf 88255274414894044026257412) (lf 12214599734) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702576) (lf 127556637229126) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16040911023) (lf 116553870311491))) (node (node (node (lf 79791760605869319544422404) (lf 774704903049543708) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062944631225090188) (lf 1071941932995690510) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 102762089264516544363790356) (lf 3440925)) (node (node (lf 86321931657363) (lf 954849988058906654) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855654) (lf 972885282054144068) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1827037) (lf 3424597)) (node (node (lf 119309428007063) (lf 7896017207143898185774) (lf 119309428007063) (lf 119309428007063)) (node (lf 417835) (lf 8707836057283482812428) (lf 417835) (lf 417835)) (lf 15906676901) (lf 107212987547678)) (node (node (lf 88859811084653856798556166) (lf 639048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 828752495148138532) (lf 1728707) (lf 1728707)) (lf 16577880275) (lf 14362632278))))))
set_option maxRecDepth 524288 in
private def p21171 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x70a0e4c19d039107060ce81c088230fe4208440d87f2103265dc06f197533960378ce499fb0f3c67e4ca980e632a266ac3f919a935b61c8838d063d35ae23084ae9acf04dc01042838196008213fc27f070e0a0a38ac4fd0702359c38a4d3d806a34f2688c2271a2135a62d28ccc9a8315f46a04c89879632226b3c7230d99359611e85b49a2307341468d108e531ca42da4cbb83a20c6c65d4d6383a20c442d582129a9707446a54ba98b522ea237ec7590df934f61f885671a79358664a83d888130fc42044201839a08026afc5670b6934060e68d5305263402690c06f03a20c6c6904ca383a2328a25bc1cd096d328e1878ca29abb163c6a34d5b813a14426acc06d1959355e2b3858b0b69020e2fc85810105352e2d58d4a9a4b349433240938302024a3abcd1300f110961fd806708491d1e2de85d28e671d5c399473f8e8e1cfa6aac2710ad6112c69d47438d320ad215cc1cd0571024e01d80928d43174c35086cf0e851b1e3ad86c70701348e1e48d229a8f07341128d469aa7164c229841c9aa30f2463d449383a2328a247c48f0a02124a209c3f90825353e064866f0dd1343e29081ae857307fc15c86999a1e1a626a6c64707d919d63aa86749a830fe402284109a7716f42e3461381c604d224bc5550aae0082243c3f305f634ec68a8d410dd5109e1fd859d084d0c662998642862b015c24b42e5862a0c641cb421783a2085a041c48705ca184a040c3d3072d000604080010105352e18882169a9319f43424d15839a16641004ce58b42339217bc3d50a6e19020b3c1cd02ce0bdc68a80809a8f0a2c0ff4d45850a035a680c6eb1a8207fa2cbc0411a01125e1f98597092e107a6a1c3d50a6e0712397c6650d9e1cbc2da4d418e2e1a7a25bc28d03fd12d625a8507096d34fe0398cbc8967138423084b29a7b11dc2044d3b8b2e126c20f46638e2e198a69cc5750b7500ce0e580328cdf1d1c3374d378012001c0a9442187f61082178c06d08490bb6178838505d9328e0398ca29a6b050429a84b29a67043c290848c975312942104b99935a2c861cd839d12a9056e27f83cf0c81055e0ad801102ad08d65908b99175608d45e44b99847209045d44b21965a2c9c11b8b2085a72fd45d782d317312c7e58f8b2f05a62c82698c1cf008607c2697c3bb0a5633ca30bc0e5023d184630b854b0c211a963a286a49a5b181c4f94d2b84ba0a62186c58503f10c2e186830b072d08661e683d1043134a61e5831c9a4f03940aa4d258d9e1cba0edc1cb005e09cc0ed412381ca048a691c64707d532460ce8c910a2134862d582189a3f0ea41e483ea8d7f1d3c35f41b3833606ca231c4630c0534760e982610041343602b8d0c9a3731ec1af811e883b0fcc20e4d19857e0e5a68bc1d10b4e158268ac2011a271b6c32e469180fa1a443ab865e8d631d1c3584d118b6a07fc394c6db0e51343e3aa86ac9a1b0fcc20e8d0b80fa1b9e37387550cb91bfe3a786fe9a130ee41ed4d0787720f723a6c39f07b9195e32b874c880f0fc42034d058eaa1b9a5d2cd05174a2edc10e8baa974b08cc1138ba49a0b2e9c5df82211761340e0e581da80670b3c2b4803303b93406072812099ff14dc1ea864299030f346404cf399e614f267ec5330c4e190267dc63f06220aaa67cc197077e04a40de4cf7832e0f0406381be99eb14fc679c3df19e31c8439186d8838b06740e24cef8792190a676c4a107df1c1c34343ed87de0e0c1f6464f8092103a326c0050c9e1932675c5c1088d10a603884288cf31d3c33c442987f612b42d4842899d30f4c3224ce78aee1032672c1d1061e092c10b4ce38ad2076a34bc3fb0d2d33861e7863e884f12942134cdf8bf20c4c3144cdd858e0e5a66dc2bf063d108e1fd842299b30fe40e7804b00411cee3aa873a99af29fc2884cd58b0a012c20846e38e2e1b8a669c7570d2133462fc86288847129c2114697894e109a32ac6550d2d028e0d080a2999f0fec2114ccd87f61092665c5ad054932f61fd8cbc9993078c010465b8d1a14fc32d8724998f0e1c1544cb5802e0572341ccb50d05331622a8cc38cb21a22660c2190b4e32fe2d58644997b16b42124cbb8b56085a65cc1d1043132de1d881b0996b1d6c38c4cb38232041c0104cb18206044c0104caf84be0aa20d8c521036132b61fd842899570fec2d68428995307442d68218994f0eac1f547418c8e27e2370c6e10cd31d1c33446f58eb61bd2339c7410ce51cd63a38734994b17e430646df8eae1b7a651c5ad042d328638c87038eb61c0a37cc67d0e35196632c86f88e171c8c38547078cae1c1a33fc6b90e9e19fa64fc25f054932761ad8c789937074c0ea83969933097c1404c97876e320a64ac6d30cfb1d6433e4c9383c20eb413d4967873a259a648c0e903891ade3ac86b6991f0ff41ff8510991b0af416c4c8b88ba1282644c2bf190f097c1d68396990b0ebc08683e099070af41804c81833a04fc0e247278d1e1b6e3aa86988c97196c36d45478c961c9c2a346a98e8a1aa2353c75b0d4d071e0ce81c698ff1b4463ec75b0d051a2e391868a98f70d6463cc3a707cd31de1d6827c8363066c08781b087c715642a8819d038a050409f862887c3066c0d8436d87c60db41f04543832a14641cf81a68a83065c29583bb037913b62a184ed0a8131d62e183950a21) (ReplayFast.packedGroup 6 0x293c2b581f50436090c122824714aa28b452e802b0876015c2c685b50e561cb436f8663081201fc237815f02d604845234e5b87120e541408a5f14a6298472d8e5f94c2297c2b18389072a0a04529819f071e068452882a5051a1e441378a4f039e33640108a5707f6296402f842d0e891e460cf81a10f261e440104e5b8ac6067c0d081d100420fe452b847b1cb639761378a4e88f707440cf81a108f6086c11f8a2d007a00842a681f488f706840cf8cd914ae162c0e8803500420fec2a68a5903ea10b412285b5145a1cb401580570cc601f201ac1a1033e336452b803d008e28b4523843b006a16d423d872d14c6198c2c1800102d629541218e549cb70fec52c8e59885a1e6a72bc12b0375395617181f29ca702a40d44e5184060d5c12c4e4f822a0d740c644898afa15ec2444e4d876e0bf41ee8e4b8d7e1b52724c52101421442723c5191b8d39160a5814f0041390e13282a89c830f3429a8151038938fe1e6813f038138f629a814103851c2622a86590e1138ee29a8141038938e61e6814d038138de37c853c9c6b06fc719c6830a7938a62708e289c63080c1534e2f88ba130c2404e2d86ae082412942ab8a661902153c2ab071a0a9a715c10f1a1d38561d78e149c4717747114e198c4e38624cec33f06662672714c10f0915389e1018e259ada0a926ebc33f1bad388e1e986429c43181c5024e1f86aa3532109c5ab042538761af8d4c9c3701ac1084e19828e0c8270bc6b905ad385608681ac9c230f1464e42999c220a62709c6510d7a0bf2708c68b0d55383e1d58d229c1b080c1524e0b857a0cb416b4e098a2a134c29c4e0788ba13042504e05841a34a2701c5cb0b921582700c33b1a1123c66e588f09bff0f241f34dfd876202e40d680ff021602140488d1d1bc137e605b8df89bf707841734df9816200826fbc1e104a537d630d870c8c6316c43184df383f60bfa6f8c6bf0d0d37be2c084109bdb169c1094deb8bba0f4c1528de980d60aa26f3c3d305451c0623280ea8d031a043804de587b6378e32587529bc302e40d6828104f6042c2bf81f69bbf0ea41f54ddd821a0baa6edc1e105d1376623084b09baf181c3174dd583fa0bfa6e9c0b90359374622184569b9f01ac0104dcd8d521b026e5c3a91a45330e66184569b93131c2764dc781ea069a6e2c11b07c1370e1e283ea9b83105c2514dbf825a0c026dec35f07d936ee2d484249b73160c0f94db7817206ca6dac0490eb531e61e1834d18f136ce02381f09b63080c1514daf8af207ca6d6c1f303e215240038214805f15cc0174dab807a07d26d4c05100f1369e2cc81fe9b4b1a4401746cd80da35a22b7c47b0add111636f8055039a00ac2b3864d0812101c222851b08ae1964366475580d61d526bec027087235f26d1c04303e9368629a81c69b3f01bc18782168b0b011420744138b0a104a1fec3c31939027604e83fc9b3b163421a80291b3715a43794d998b1a16d26cbc02500a201f26cac4a71955104e02584129b2700942c586f38e5e01f2228c409080e146c22e84510de61b3225bc595096d364617081f69b1f15cc2034d8d8b3e0bc26c5c2bf0641362603e8d879a2607fa6c2c59f0b751bfe2d68214805f00bc1368d0289fb1bfc27e4d83857e0f2c1904d81827603aa6bfc2270516247a6bec477081135de6bb870e9af716140fa4d79807a07c26bbccd30e5616d26a7c58f045a07fa693c6bd06010a0e07282831a4d1d56150875499ef14f4364871a80bb017467b828f1a9d35d615f82e69ae7099c2b04d71878e0faa370c56b012a00c413880ad0dc2101a6b7c3cf072d359633e85429abb0e1c0d94309861205626a9c5a51959351e1ea8d3d8a6e071a2b7c56f0811344614581fe9a0316742dd4cfb858203aa671c5370385330656585108ca7194c34f40359abe159c01a872b0dbe102264bc38707c1016e02d828b0b1e07fa3adc57d08211d6605780208eab169c10a41678452059a3a7c3cf19f51d162c78d108e47158c6b247218b26340238bc1d119811c4e0288d5c8e2301546a3448780be121a387c1cb19c5069e0ca81a68373065c0dc41bf832e06fa0efc1cb03bd07760e581dc835306540d441ab832a06aa0d2c1950349102e1f8840a8e1b0c9c64b41bd832e06f20ddc1970375107e1f9841e83ff07340ff46dd886e34f2362c6dd0d891a3636e868c8d031b7434046cf8e461c8235ac6cf0d69199636786648ca71c5c32946eb8e2e1baa335c7170cd502663a280988de71d1437946ef8e8a1bba35cc74f0d711b263ac86c88ca31d6432846f18eb21bc2365c75b0d951aee3ad86ba8c931d5432444fd8e2213f2366c71309f91b2e38684fc8d931c3c27e43818d9a0e02333c6cb0701194636483808133199c04c40058ca20012324c6490009194e32980049a1f066c6874d158b4a108267bc05d1aa533ae02f8d14862b10cc18a42f187f60bc210cc1d104310c360e7830c83b715b40ed43fd87fa33aa11bc53119ed00ce11b80328c9f0fe4327442380e2108a673c3f919cd1a5e038869681d7067c075426983a609a210ac1d10429084e0e88212888f0ff422341ad833606b20d7c19b035d06d60cd81b483f3073c0fc41f7839e07da0f9c1cf03e507d60e781f484230744108440f87f2103a165c1d5059511b61ff846c83e3073c0f841c3833a)) (q (ReplayFast.packedGroup 6 0x1fe03f8031059e086c37b8231046608542d08a3e859f0b3c0188abb0efa076c34986b1094a06840ce80d714d50b3e03f8389072a0a04017803115761df4282850b0a1e143463a8023149e28b42b682311a061a3c36d8423059e294402a84b6859f16f4527856d004608c46818cd30e561a54331868f0cea072c005800d0b8e29742d0824b197229541678a5707e2109c2a385f70b721582213c5910b26299452c84271b1a296c52281711b510b3e52a8a4f0396002c0068389072601242bb8a4705ce158416785f70f2e151c2c8861f14c9171e2c585b5087610d421e8a5714b2296c0248d95195632a45238a49092a0bcc02981610c25108e1c48395050206840ce8787122501fe525802f007e0e241ca828100622aec3be807f0846076c34987350d62355425280dd14e9129614782b4884700fc56481218896023448b407f807e086c03f8ac9089625241468423158501fe10d803f0466087403f844b160200d456c407f843a15b410d803b0b7a008c0cd887d0b8e1ce432a808b0846077c41280f5150900c60188aba806b168410a40318342067c66c802f008e00f40118389072a0a042de807f0242295c5168a470ad600c452882150b12168452e823f006900c61128030824306840ce82710242112c4a4842301ae1dea211c50b071e32fc10a412184e228ec0908ad9042a16b42d08afd1602015c21a8563047e364a090c28d044a244a03fc047007a06840cf8cd90046086c0f3807f04e2048451d8a8b08462b64146859500aa0ad434c81fe8847086c0d0819f19b2090c1238af3160205ac2c584230e4634940004423871e0e4c21a843d15fa2bfc6548cab0b5a1a5c2528320824309c40cd844b0ad635544a4887d12a21cdc14686e3080e102c07d8a85145e091c21d8a9080ff086c2de8047007a06840cf8cd90046295c5168a470ad600c4528824714ba162c01a403183420674146859500aa07fc34d869d0d3e1b7c39f86631afa174c52d80d7148a114c6d48a5902c2108c524402f87120e54140819f071e06840178637039e075c66c81210d1a00841fd8789006209c403f8a6114ae29645288e5f054a0a3452e824f145a10bc3da403187f60e540cd838f14be2c545818b0b00620a9456f828d0f6e02a43b640318b2600c410d8245048e2904587842f00ae01f46928d5e8f132adc1c48395050206840cf8637039e008434681d7005e0e3c03f82a50f3118de0178389072a0a040cf838f034218dc3be87930f120aa415281d100421e443d08e5b14ba17cc53347a187f2112c55647918efa297c5678d77161e0374583823114811e263be819f03421e443c48799162a2b3c1468adf03a200842aa8d77042a2c3c10d8b068f331e440d0819d01ae067c0d0877b03a200841fc8a288f131e440d0819d14c21e1e14780d714891df63be8e5d14bd1df61368271159d1dee3bd828f05162b823bdc50f0a1614142868a6f051a335a37dc1a1033a035a31bc389072a0a04575863714a500be1c48395050200bc5758a530d1a18de5628273033e06843c9844b0c6e2b92346ca5315d60e241ca8281033e06840e78cd90242008457283fb08962b9c3eb842d085e2ba41278a368243067c0d086fa805f00bc1c48395050204840cf81a10d1a09bc1388a4f039e00842a681f5043609c41fd8a590342067c1378a4f19b2295c528877b00be166406e8a2d005610bc375477b94a20e541c782a3148a0a2c3e046eb8342067406b82851b111a360178389072a0a04090819f03421bac3bd868d01ba086c37b86fb83ea073c2a680208d1b0e241ca8281024200bc375877b0f2602fc2e7819f071e06840ce80dd0f0e073c010854d0f4a1df43c481f90a62110c63d84570f321bec1dd868d037d1e1e0cf81a10f0e00843d087888f0f1e1c3d0c5e904ad1e7e1dd83dc8f27067c0d0879f0f4200823bdc395033e0e3c0d0819d05461e4451480210f461dec3c9879e945306743d287a10efa1e4e0638a750896291237bc6f7043a08c451a46f79586089451946eb8342067c31bc3f90042153c208402f87120e541408121033e068431b80210a9e00bc2088b02805f2b7c0e78acf043a297c2ab802f0d1e1b6c3758ccd16151bae0d0819d0b32017c375463787120e54140812115be297c2e781a1033a0fe41fd8b03161600c42cc805f0c6e2b3c1368573043a340c37b868e8c6f2b7c1fd8b0b00be16641fc8b03006215340d0819d03ea07e410d8637161e093c520842f00fa197437bc6db0dd734440ff8d4514f918de10d8adf07f62c2c02f859907f22c0c0188a29072a064c0cd838f085a159c31b8a930dc61bac2048407083a107c28d844908ba14b436486f708ae02fc14582a30eda02a43c94a938d3e016c06e8a7c8c6f0fe458183fb161610b42d8821b15be017c0188a4104b20b84171807d15262c5c32f86df0add04860cf81a103a200842a6812114be369456781f50486091c57c8b0f0c5a2c6c31b8b189b4b09b46bb85e9161d2c1e1fc8b030ae609b401883fb16161e241268a41085e2c1a6bbc3fb16160fe472c8b0282430fe41fd807f04de15b43d0812114ae296401b85e914ba163421682331aed04862258120960f015c6d2412187f217ac583407f8a9a0fec1fc807f04e21e842258ac915fa07d4122824714762c0421a879a80ff067c0cd8a5714b2) (q (ReplayFast.packedGroup 6 0x8c456640978c2628c204ac5bf00b6086c1c9850d0bee169c2b18d9f00f608fc1188b0914f62a7c56683f300ae15fc357802f14ba00540038025012a345c0fb82e105c62a4430180e31ac60a14064866d0cde193437485450d4a3354580407b80b6158c10d866b15322b9c57480ad04721634562841d0afe1abc376802f14a61994003802500f6025c0b08a868ac7158c120823f15c5158e2b18ae88d5f010c35746b3872a0e3c6b18de91a951ac60a3818a8d5f15fc13c81f48937126c4c8461381be00bc03285ef0c251a96217841c8d3b067c0d081d100e6008234dc573006e1a463488d028d33087c03e40498092333234ac2370d2731fc1ee468d805e001c55a843b086a1d6c57e466b95d210d45734669887610f457f466180e61bfa32ac6a50dad18de1c7850b0c85184e5548ab5044e2a9a2fbc5f715aa08fc56e45f7844a08b457445c7851a1d0c25b444988921b2a017c02f0b4317c455f45918afa00fc20840ab81562ab22c4cac3051629b22bbc35d04a505c65478171151115be03e8d13096d15b602a8757096d158e11d8af68a8f167432244a7804a00ac52b44978e4e12da18ac0571a160c52205cd69092e10ec21a840a892f28f42168a3a880f101c43b447b872a0e3c0d0819d01ae332c178447394fe2a54550871301c60584570813505e632e2211c05100a629e434b8a68881735a457e4407997a095a167c4e119590ade0aa8a9a85432bf41218ac8848f15642e6424380ae36720efc05f0e890176229805c83b7015c20f41cb8b7e345a0aac19f033a129c0aa40ef83d609ea056c05700aa014c5738ad519462a6204bc21b048208e45718d911589016e285838f0bda17843214049833e068424b403b8aa21732017caa9005e2ada018c05302c201e2017c389072a0a040178031009228c402d803f155a00ec138856b0896025c2258d6912c62a3421685e9152102ae558842d1569025e046809712c600f40cd887d0046245c045882501ea03dc20586e50caa16cc0ef8acc812f00fc01e803b0156166c04b8d388157066c43e83890a0a0e4c28682ef0922254407d896a812f066c43e803b007a0e241c9808f04a2209417380f512a1016e0118a2d007e00f452b877d149e016c2f48a5c80b715ac119870f19a61cac6b48a59085a3662024ca4b006200bc0118389072a0a04056805b00ae012404b8a7b0df60a141508add044a16640ff86eb0d3610bc6698b0103b6012c566409780ae158c11f84350b1a1bca024c05707e609c401180950486025c580804b00922b3454881cb0462076c34786930d2a19243348663015603bc03c4097885e025a121c563047e10d42c6872f1b2d016e0118d6904e22c2411f82430cbe1a6c35782b5050a091c0248a8d0df629dc02d8da915b605840b585a719722a741878af4848f2bf4225843b12c5090e2b1850f033e142c282850d03421b7c66981db1982336457e844b0876101a090c1a1033a0a8406b40ad8bd200c204bc44b0dc100c6017800b001a0e241ca82810a1e142c1c785050726143463a8031054a048410d80ad046208fc11d8247012e2b44588824315f5091e1c9850d149e297452a82438af216846a582b6812f1414287802f0a16143463a8395071e00c41528121043602b4118823f0476090c1548023001600341c48281048e2ad404b844b1b1a2bf204bc5a1012e2b2457e85791b09025e138819d119e066c43e81930ad6355439b87390cd61b8c35a840b012e33345134247848e2c042b58d55089610bc39b86e3080d091e2c983f304e216f42d08247158e2bcc2bc856b1aaa112c2b087310f3a17dc2a342478b420e4c2868ce51a96091c2bc82b78ac2395430142478a16105428684b915922a5c569844b093625b2121c00b001a0e4c286804b159a091c56340ad8242086c1ca838f00620a94282850b0a1e143463a802f001600341c98243015a10041678233045e28fc51c82478b4215dc6a585611a72180a056c243145a09c45128389072a0a04017838f00620aa455d80230326066c0ce8a3b0ad6355422587370e7221f4467866b0dc61ad420580978a3a02fc14280ad056e25a404b83bb073e14c40df86850cfa1b2423981a684870e541c7803101ba0aa2090c39500620a1401783890502090c0118121084628b401f803d14ae1df4527856b048d108e13882b50d5e1ccc6698d5503b60b3e167804b007e28ca167ca3b007a2b22090ca61148609c401f81211609090e1ca838f00620a941548285005e008c121877d059e15b4123cd030d261ac415a4243872a0e3c01882a5055200bc1c48281008e06840cf8cd9050a008c0ce84230486091c23d8271056a1abc35987330cc6355403c8a8b02be05840b58a9b15e612961878d3688f7295c2178588848f06840cf8cd900fa197c33086df0d620ad41388a57148e15ac2b78a6308f6297412385a11a71090e5308b0504e2112c48b81e70406090c4a88959065a2bea211c1a1033e336402b8589094a108c586458988462962252c271056a1abc3998d5515fa108e2d682f0859f008c287850b0a0a14343be8a4f15a20b3c15a86af0d661ccc3318d5515920124541807f00f2015c211407f833e06740af816b02c22b1c54b830f02a500c6018807f1545109e2958e3488470bc466042cf8b1216b42d08acb159a015c2b184350de5) (ReplayFast.packedGroup 6 0xd241ee4219875e0862205c1330a5e06f2204c3ad03c201e41774407868a0db2200c1e104b50e3e1d681ed04be09f21c0c5d70bb615821bbc1311bf905ee0b8817a862b066c724430d88660c52041c52701050c261e78e18860b0224716430388c238a217ac52f1cad0ade1d78ddc85430e8c6e34293875a376a0ccc0e7061102660cc809882db0e940b6427980be369a121c3b11b6d08662908dc484030fec5d441ff88a6164c147874683bf0eac0d8404b809635ea0c9c04b061905ee29b8cff05ee32042d1862882e30f1c71d416d8a3e394a0b5c51f1ac2394a0b3c51f07ba325472941618a320e8c26e853d0df2391a0aac3e10366026c6594153823206d209ac2031a5104c605c8e14824314ac2638133094215042778e3281e3191c67740c982521502056c5270a3214f2055cced0379025e1d781b0812b14bc09581bc810712f4645407f879636c203dc13f079a0c7203cc391070a078413e4073854a0aa404d8dce80bb0f4c2ee863e80b70edc157825d07b20e0417a829480a70c141bb830280a308640e2404f8a5a1174384849e8093018c072817b02b100e626f84dd099e281a001c19f0342000a019c72903fd00ae1af8252800300cc000806700720122000c0011462013c0158ab7072a0e3c2c880df005e019403082a300a60144554405380c229aa028c06501562a9c0438d7e809f00ac55a4039800e00e40174033800228c2018c0370ae6340a015c05b156d000655b805b00ea01ec55b839503360e3c04180011a820a4c55a8435087619a457e802b000e008c020804308162a2c5648b0508f60aa42b48a7500a20a3c203803100f215b432f865d15b2334c33a85ad195632a40ee8697092a0bcc0788135153500c60af8161056d00ae1fd807b156e066c0d0869d017a2b6406d826b04f2163c53a8ac90e2200a4393870e8007073c021802080032ad40418075156e000c1fd8001004600ac01480270d3a350402e4001956e1794041800300020fec03d80330d3a01140208043006100ce041800100f62adc6a08ad901b6015403e8ae50ef6014a000c003010601ec55b819b034210040008033000e013c03685e5017a09ac13c807d0d362b142c4805280672adc2f280010ace100400183fb010601d403d8395071e0a940198ad515da0154039804304ae11ec064891e80e701ec0cf819b0342008405e81cf04d61a6c562403381b61dec019805100fa014e32e86630db61cb46a780ac806729bc03f80550e890006041800307f61a7402180410ace01ec55b80530002355c2f28a94800301ec00183fb0d3a020c02080430ace014c000865f0cba1b7c66986db0cea102436e841d00e60fec34e80430ace00cc0208075072a066c1c7809505521984654825b06ae0c3c04b8ac503ba03ec40640978b5a108c0398d5708e612546554095817e0252000c3fb0d3a0104021856700a616b4039807d000201440b68423024202566ab807f8a1e142c282850d01b6335a029c007033a1cac39686df19a6198c204807d0002014c0af8033150212940aa81708067025403f4031833a2b245458569160a162c2da872b0e5a334c3318033000200c4579815f094a2a6a04ac0f903b901765648a8b0afe1abc13c81f905c20962001c41d010601ec0cf819b033a02540e8809700060174586858b0262355c2b3872b0e5a1b7c331840900fa0004237804f00a6057c54e8153061e2bd40b58597151904c603d8ab7033e068457e83f9008a0084100804f1b35017603d8ab70336068402b858d1a1a01f432f865d0cc61b7c6698d050e5a107c02e813103be1c3c13580bc826328ac29680a5032601140218b0515a2159c6c7844308a1017603d8ab708a6355c121805d008a010c150405d81b6059a001c1d100f62adc0cf819b0342008c001802b0052077c100805d02ce01ac01083f902620a82100c50f0336142c282850d034204c466041df833606840988ad082cf066c0d0813114d9025e041807b156e066c0d080db0936008c0b34095810601ec04a8055012e2b9c576872101b629c20b3c029158a04c613c80bc812f02540418abb00aa01ec0cd81a1096e171c34f826b0cc601f401180bc812b020c03d8ab70336068456d8243158609e402180bc810701ec55b802f000e013c04b809500d61074346808314a2009403e86630e5a1d6c056408380f600bc04a806b083a2adc04b868d0a8a01a4027858f0262129c012802714a62964524848714c2291c0ef81670aca29540418a628263163c017804f000e01ec55b807d0cba198c36d872d1a9e04c4146875b1abe2b92098c02f009e01ec2c7807d0cba1b6c1008d050cbe01a405f8007156e064c5868aa114560fcc686841f0a5a1264098875b088a2c122a2c02f009e2ba452e8add162200942b7448794ba29245288a65086a121a24dc66b15ce29c45748aed0b16114c686441d8bca2ada1c9c62709710a4e574843b15c903261498a70815b2b745708d5715b1025e017806d012b01d4070407b956e086c02d80970bee02b4357802f00e6086c02d8097015a1abc01785630bee01ac03783950a160e3c286807b047e2c2454f8a7b0192025435982a9162212e4589828f0935032658484530bca2c4203dc05b012e17dc10d80ad0d5e00bc035806f15ce29c403d84530bca2bb2056c0ad15d208e456240ad847e)))) (q (q (ReplayFast.packedGroup 6 0x22aa020c0410b1929be0e8825294db15f420648e991d20d1c19988c0863f0f3c30f831e94d70e7c1ce888285bf137416f46838d0606f242ac52b1c6606f22ebc3bb0bad0b7e26384d310a90b6e16f82da94d30afc6b74a678a1a329240dc4dd09b6206a532c4a90389298e26384d313e12986034806b0639297e28b890285c73354171848e94bb145c4f54a5b88ba25d252ccc7d19f1295e1d7819b0adf326c2b7839694ab131c4a04a538aa615243064a5189a6242a2bbc1e10aed293e5bc82731801292e29583bb0ab314fc34181be8a1f0ebc0cd8559013e143a524c3b705fd291e34981be948b0f0421348e991860cdc47449e189b6134c4f04a43877a3752520c5170a2a284251fc50101d520a62638828947b14ac1dd8e348bf30bac2fc86138b06184a51dc4dd0c6528e6293849c802f003c00b4a378aba15543144a358a42090a148c3c1032e0a42519c16d192a1dea037c06f096128c61aa83ec8cff181c33f46c7899e04ac3ad8094852331f435d86c703720a4417e45919a6236cc0d6420b841609622b9c5910ae51bfe1df86fe929325244e243038a420c0a3d0c0e7072d16463d0859091db23b44e24a2f817628b608581ac862f0c4c1b240e7862e039a515c57917d9039e0738a2694530d740f3808f04a5289e30082ca8f6f0efc3db4a2583b224b236bc1390dad281e1168c1a82a714841d880bb02a505ce0b981bc85b30e6c16c4a03968a2d1c2188b4293b70a1c17e46ff8d0e1afc37f499184ba0e84328496d875635c237fc2bd06561bfa4b5c7e11c96014a4b4c0fb172d1bb62dc86ec8cff0e8c33f87e292c7186c260862e92b33524150495186560c024a4c607144116b626785ac8bfb17f430749298c4e12ca18fc2c7063d0b5e15e82d688d711ac3014917857a245a48fc46b01d5245e1938e4c921b0cac16a48ed864e277a46bc33d0e620a82467c1e3011e096a12ac1cf03a2095233fc0fb0cfd21f616283208e1b049c30c870c8ca70fcc32948778bba0a92333ce170ccd1bae1e786ea90af13046eb4151879a0542329c05f0ca609e2424c07f072204d241dc33f07b91b5e1628134853f0a7c36b4825854a0e1c1f3481f8c3237ca1bcc6470d350a6e10682a2852f0a6c1bc8296902f1864259480d9c960f623f1c3a30a3a03ec0d347e1876e0f72205c3bf08151ede099852f060237c40de43c5878a0fa22bac5750c1d19fe33f82d88f6b010c02082e68f4b0bac02382e88d6b079c35a4743875e1d0a3d1c793007a0b9a3a1c10d0e86385226cc7a309be136450147a390ae135c42447a1825a04a448647538ab2154431446c58d8a1d4a0f7c1ef05d91e762d586288f33074c0e882a48f2f0ebc228811b0e851e4e173858303e905360a6814900411e463c8806f05451e4615482a30b4e085a3c4c3a71a451e1e26c8a1c8efb186c6df46df875e045c36f477b873a0f7a3adc6870cf205d23abc60501da38ba3a3c7e10fc600823a1c5831b460b9a2c1c2e70b060baa20fc2bf083d1c9e29784c30e4d05ce343867902e509d612e8274894314b437a870308ae13e4250473f8792327239cc62908e5054629a815103911cde15f83088b7f07f42df422b84562c9c5d9822d17911cd629b8c8e8a8f166c2a34731992a0f72396c61b08ba02ae29780aa869714743964345868a0d2c496472f8a3a0e7c396c0f7034d1cae0a18e0485bb0e4416e827c8e531aec17e434b866e0d2c41d472788ba02aa391cb3f1696089c5b3431d857e0c72390c34f0b691c4e0e28069038d1c461d68117017606b2376c5b70ac108861108b3e8483167431f422b848208ac1148b2c84832edc1208b2280f704fc03d83210b560852031c6ed00c605622dfc3370b7d1c3e6f682130c7d01960328216871f172c1c747098986322a37fc12906011146290845084432ce41108b668df70edc19883dc829f053c0e146f7852a0dfc17e43458dee0d1419889288def20ec197881e8b6b14dc1ea85b48ddb0b0407282e68d671acc4ef46eb8c4e1912374c11505d91b960f0827e8d630d4435845df8bbe33a2371c38d0c890be617c84f7037d1b861a38bbc8dbf079c17346dd87a6177c15285ab08e51b5e2ea809e8d6b044417346b3928607f44cc46af8b9e186423946a582fe071234fc4e303211a760ea856e8d37177467f4697841e327a346c513190919d6131839685f3065c63e86a705f21b1a337c13d1acd19b61ea80bf1a7919ae09b87008cd313842308d328ccb067c1608c868cc707ac08882ec8b7f2e0c70d8c14842b01ec09f85bf0429198629b8c808c9b148c28846138c1a0baa2fbc105022e00822edc347066624a22ebcc7f037d171e1dc83bb11ad16fe0358ce28b6b1c5c0358d3c8b5b04b40ba459787220e1c1ca85688b23216c09988168b1b04040104589838a32440ac45739076276c09588ec8adf0b040104299846e0f0414c42f9852a0be40dc44458c4a11122b6c2a50ace0aa22b4cc9b1ae60e5a2b3c06b042d158e0f082568a8b0f4c657450f85860e5a286c54b0a9218a2285c3971936098c2b044a780de1c5a252c1ed04fd126e3498cf8893331fc1ec4017802e056204fc09f04d1121e0f5827e85b70b6c1cb447b8b9e11ce29b83d50c89114608d81b4888b187c2b041558a420552211c52f037d107e1e6839680f3078403c82e6883b) (q (ReplayFast.packedGroup 6 0x2940068779073e2afc028801b002a1ebc3e787f5005e024c3e4833f0f3e19843c240938aaa0eb415f835119120b9c3e081e1046e08543c240518ef231f438c86d10036003428c839f153e2afc00f40318a5214fa00fc3fb07fe200c3e78533028e0e4a00dc00d003e141400d401f801a1de43b5834909ba0e7c28c87f50a5214f4392864b0f3e1e140ce873480371f74289803104921c6c392867d0036192c3bc839f03521dac3f58abf01520d243e787af07ba322453b401b8cfa1de42a1876b01ea1f22006c0950a9a15743078051036e1f541e48647194e005400683f900360fb46ef80bd003e28c46de87630bba035c0708185012600c424787d90ee21f0c07d8474803f1f5469183890792191c653800d0036377c05e801f0a661a042748031045e2dc200fc051036e02543ea83c90c8e329c35080f11c46323c2e7801f0a45014604a87d50792191c2a68015001a15741f68ddf03f21e1429b869b19fe0bdc0bd875f00a2351c2f48367023f037412b40958f121f5200fc7610a9a007c006855d07f2047c307848f097614ec38c871b18fa19f43c287330eda33e41e082370f96025467e87ec8edb1db423587b28ee70e1c6ff47658a2e1faa3b1c647079203c431f8533146d1d86294852b0efd1be629d86f908d51d7e1e78537038a0bdc18983ec8e7b03d40ba47338a561d843af8763046e110c0638cc28d43146428b87728d1f0f241cb468189ba131c3b245d383b20acc5ff44818fc61a04240456b89d600c225bc25d0533031c14c447588ea2e4221bc5dd055110c61ea8e3a880b2f1c593843517910a3e2178b2c849f0af4196861b0f6d09366018bfb044a2cda124c4bb09d9091637c84ec845f1dc43eb80a90f3507fe07b8ab080bf093c0fb4037878e3682018c03103fe10c401b805f07f217cc5eb41ff87f200dc1fd8bd2806f00c4215843707f600dc5ef405f80620fec1fc8be308562f6a018c22f15a229fc0ff824f181e2b4c124805f048a08bc56881ff15b2086c1fc8c5718de00c434786db096e17a46384249845e29fc56881ff049a308a122cc3b045f17cc0ff403184de00c20ffcad915a62b4410d8a7f07f21ccc5668c531712319c2b58ad50bd631a461a85930b7a114c14781ff0d42174c39e8c1f080a334c1248245188608bc6044acd95a610b41fc8bd48e67037453f45d398ce16f410d86a10ba6307c39e82450e662b3469d46a18b261a8256cc5ef0be22b566368ad3085a0fe462b4ad387f62f72568c3fb17ba15542a685bb07f22f942168bd4959b30241378c66959309b45bf4ab7985e10bc6184a7f87f20fec53f89f10be62ada4f8c9f1086610f421c8c4c94ff2b242f98a7f07f60fe45668acf885610c45a94a7f87f60fe453f4acd969e2b2e21b8b5a95930fec1fc8ab68d0714ac1df86828e7315542ae81410e71125e2ee8785046e1f02128c3d1038d00de1fd80370be62f8a01bcac9085e17cc598854d0aaa2f0c2dd85ef04360944127824d0bd22fc45e88baf17762fcc2b5803700be125c1174ac987f217cc5ed46a180be0a3435084b6958f0afc1d68dfa863b0d4418e49c78692341a3fbc3d50c8e1a461d383ea88f3131c3fb44778bde09fa02bc05700521a4223ac477171e11d45cb447788f211dc5ec422f84de08bc6814033845a015401949a5844a01546c3807c8ca7328429d41cd839a194a4cec99d138e0cb44d24ac584de2dda2d3c3ab0359166e2cd85a704ad00ce2c7803285230eec1cd82bd07b20a443684ac3877614ac67a4abf86661f8255dc12919f20cac3ad4ab7956e2d7c628843918c52ade55b8b65085e315a55bc42b08662d5a34cc0290d3101f602a822500f92ad65a0842b16852ac671b81a4955b13742764aa982520efc42a4aa787ba33c42764aa3864e0f6a550c3d30c7d1d4638587508b3f167c210483b873620ea54fc5271537131c29e4799873e2a6a36bc3570dad19ae081866a8d570ea46b8446b8746391a164c2c908d50e561ca80010b8a0e24140405b8d56016a039c79900e50a0e1d88de080d301a414141218c3604820b5c3a502d52a5e1cf8a968a9729f42a5482989ba20a254ec3a503512a6e1d289609533003c00380bc92af05b44ab4a978e6206a2160c10105812a561dd80948e9b0eec3a646838d0614fa549c9f114fd2a461cf8cf494ff2d4453f8b60951f0e940d34a8d821a0642545c4ed151333c41b64a83839e2a0a543c517126911461d784508cc72c945df822d1761118e1618462883f067420f4167874a059a15cc28d05710b761d681eb0cc60b741734a85873e06a24f8c9f118a610bc62e4a8383a609f253fc42d16b127c621a843b1895279e28b851513cd0b0623482c0863b051c18e45958b6e32e215cc5950571210e53f840e9083210c42084c913e1210e26a84bd1085242626384d312110b761d682dc95030e94159816a94ff0ebc08b80450359152e6008c17043e2d12123c54b048d29f653e8b3b043a2cd253ec231044a2fe253dca6b0f3d12be69084ae94f3049c42a40518b5634840284a6f839e29ba0ddc52b0cb606ea53bc3b90f8129d63da80bc93c7136c4f148cd89b62822171c8cd02da21a2160c2c11b0100ee2a4803a85c30b841714a718a32145c45944638c12118a244c4890b99142e1d6850a923f04e448f48ab8a32145445c458d898e) (ReplayFast.packedGroup 6 0x15e401e45bf843616fa2c4c7130b11016e36c805a85bb044416e47c58736245a3bec3390ef916b619c85ac8f5f086442146b586ba1ad23a3c5330e4e1902347c2c70c05006e00d853c803b0b1409c8d288033155c0e8855f039e1f04048835704ae14dc31485e70c89004e3d5801307522a0c2e2800103a6075434740138c2a1eac0e981cf00322a0c13f8c7707621f4405287750f7e0ee41588013064a1e2c3e087ae803318543d587d1003a0e0c1da81d3039e09ec05281d3039e0e243f387750f9e0c943df82b10f161f0400c401d83a6073c1c487e70eea147c3df81d3039e0e243ba839f03a20ee4158801d0f160eb43e288d70ece02442f78256803b17140008c9a80330d243b340138016004c00e8019152e1f3c28c874687130ec41c447cf8a3e2a5a2d0c5a100551f2e19382bd05b11f263c082370fdd18560e881d30c291f0e0bf83688f370e7c28f81a68c2b0f4c43b44c5898a02b2092c7c5003a002c09287750f36153c2af861512d21fe23b8c34f0ee11ed626388548f6714a43f847b18f6a2dcc3d98b6b04de2dba3d3c4cf0c3618ba396c1330e591e563d382af0f751dbe26e85e18a5214f22bac52b0a320f741f2c6d90d9e14fa1d5c4cf0dd90b4625484e885730f746f1863280570f240158647039e1eac5e1826f175d093612687c31832087c5a4402b800200ac64d4255980e30a41368b7a80570e9c01581d103a6073c5d282550f2a0ae45d68ba70bc20ab415287b085731e540e781d1174a002c0e9801d0572087413682ad17722db43d885e100e50ae60e781d1174a2f042f68bc284ab073c0e88ba503a61eac0ec8bad174e178415682a50f7d00ae015878b074e0ae40e881d30abe073c12a83ed0f9215d42f680d917822f2c5d68bb917de0a8c5c082d105161ec215cc3ab074e002c00e83e51a361f142a7855f0c1e073c169402b87560e9c2a781d1001600742af81cf0f16094c12b802b07ca346c30782b9039e1dba15cc3d70ece1f140e881cf163e03d45c68b8b172601542f082b9172900ae0e881cf00551f261f685ed0abe073c5b98bcb175a1ed42ba879505a22fba2d0c1d303aa0ea454185a1072d1f0e118821d16791f060488a6e8ddb14bc09586ec8edf0b4c3b745d78bae0db23dac7b3175a09b45e047b384e609c45d347af8ece1f1419e87d08f371f1430387f88f1f0af44a84785888a33823bfc08f03c6094a3bcc5dd0c891dc61018cda8edb1b3c361476b959e2d3a3b2c133065a186c1df8c828e5b130439646938d2606f23b1c2bf06a20baa3b0c3b9055e28ca3adc12b099221523acc3d101a6070239cc4d70806146c242473586921e7a399c2af1a111cc6264853c8a17149c28547278c46187402f402f84be32bc1518c99005e09ea37ccc7d0a811bb61dd875b03791b9e63e823689030e7c1a48731069503ee28e80fb09011666095872683b71674300805e80fb16640ed86e700f91a860e381b3870606ca34ec06d199d142e28a853c801b00342854699801a1a722b7c00d0add1a060068a568083003402045f7801a17da0a6c00d029919be006866e8ad300342b44597801a165a222c00d08890556006815480e70034039466d801a380a1c0c00d0701198e0068e448c770034658460d801a32ca2b5c00d1bf10dde006837680d300340344561801a347202fc00d0ac100860068020807b00f402f455d801a29bc376455580aa1a62012c025134909f619e801e834b03dc0d2409b801a0a0413e809b19910a6e00683cb04be0afc644866503420e543da802114c20a6a2a6c391070e0b9a0e5c00d016a1d62017c00d0afe072a001c00d000600ba282c6630a0a2cb41128bb68a0b08fc1138b2289ab0cec24cc2b306d9125e1cf8abe88f3034c71f44758c32020a238cd650e3510de06983d1195d0ffe1cd833d07b90fee29a817a87f31b3c54d439389ba08521c4c0b904f50d9e0948682856f1b3c55642398442087c11c8c2484a30f2431f424989ba14f2122cbf717fe0894599422f89322a5210ac24508d507fe26a81fe82432d5c0908b5e82f7034c128400d801a2022090c42d16cd035e0698d468063146437c401f952a31fc3cf40158a320e7c561400d8fd61d9400a80d7003e14843fa819b191e149429f8719001a31f424b401f802a066c0188c8f0a4a15342ae860d003e1fd422183f915822f6c55e8bf50a7e1c643fe84710d9500c62a6855d0c1a005401887f481af1d9400f8cff0b9e1fd429484430a7e1c6437a866d08ad007e00f87f4812b097c049c3d3086d007e00a819b003e323c31d800d8336323c29987350a52003429f87190e4a31f4381864b0f0a200c1dd8a4b046e048405f87c10f9e0a9c2a282030f5e1e3c028c2b30ef5007e00a854d0aba1484306801f0063148427f8529001a14fc38c8c7d00620fec1ff876b0f0a0eec54a80c9037a200c3e78127072500c6294853f0e4a192c38e86570e3231f400687fd0f0a134c1dd81bf046e02fc3e083d30bba33a421b85450c320e443d78dd7073a1f243cf8325056d007e00a85210886007c2b587dc803f351c05f83d509fe07142908529190238ec39c85cf08ae196438f85391c1211e200dccf107b900563f5800d0ef20e7c28c801b002a007c55f86d90d9e00c43fa4015801a1de41cf8519153e1c6c392867d0c96150c0d4816d01da))) (q (ReplayFast.packedGroup 6 0xfde37f8cf887eb09b45d743f3869217da1f8c64712d90fbe0f88db900950bb635d86a7076e0ac40fe86f6847b072c516404f900e1cdc027418d8b5210a2027c18d047a013c4038519032a0fdc1fa82ed19ee14f41be83750e321f4c3f9801b08f60fbc40042ed8c7a201a0e4c3b5039106360c68782847b06343c1823d100e05c43b3823d1a86049c0b8804f100e14640ca880109fa149c242423d900e1da426e88070c7a013c4038519032a0fdc1fa84fd19ed063602788070a321e542548797009e201c28c879509520dd4295853d0e3619f40d3837d10aa1c7c37783f107e619bc67981630ed21f6c0c680750122110411e878c831b013c40385190f2a12a417683750a5614f438d867d034e03b41be8855024e19bc0b18769064a1f6c38f86ef07e20fcc0c684e11002194c316843e85db013c40385190f2a14ac29e871b0cfa0bb43d6816d0fd10bb602788070a321e5425483750a5614f438d867d034e03b43fd878b0f8e1bf41fb83f108fa18143d5866f064a0bb41a58769075a07843b1878d065e1f323d5c04f100e14643ca84a90f2f13f43e947958e6e201a329c8070a4e013c403851907ee0fcc3298a38885332b4214806d80da338a3c5c04f07ee03ea23dc52d07ee0fcc1fa86f50e06127c0938ce3093a02fc30c847b08b11e161cf81330a5e1a4a3c0c0f506863232027c04f100d1dde3238cfc811f0ec405c81b48113023c36b808900411dd61cd8abe809f1cdc0274767898e200239bc4db0fb507060d88e2b070a0e0c05a80af038119b608682c11c2a072c0a280850311004e0098e3d021603fc3ae466b8a6a1184290819b03861a846ad81d0863b0ec46e94013828238ec71e801307160e0c06783e1147e072a027c8070cda013a0e4c53308c20f540e8847303921b3425c404f863a013a1f7c32506660cfc1a487cd0f8e1cdc3b4431d87de1f4c1f9866b0f0614ac254866f15660ccc19f83490f9a1f1c3b48d3f079e0c72335c3ef0fa610c43b483490c7a19ba1f7c3f309fa12a41f787828c7b14a43f944fd8c8e2b02027c04f100112b6313859689530fdc1fa81970a5633da234c4690296041467d43ef9a86191c17b84a9095a318a027c7770c7a013c0ef810f036238ac1c28383016a02bc0e083ef0fd2145c40343ef900e1e0c29387d307de1f3427e814301be061a0a1c1390286072a27ec3250cdd0706335875d07020702027c63d09fa013c08580ff0d961e0a0d9c75d03651b2e3ae8d46809f1fec3c1804f016a02bc3a3404f87e60fd40d781ad002613fc1c18127038e02fc02787f289fb18f440387750a5e065c1f886cb0f5a0ec405c81ad0ff603b4085876709f91dd628a85170fbd1b2e403852f0d961c6429e46cb8a5e065c1fb83f50d961dd41f88aaf149a104c5528a6d04e62ae23bac3f1016a1d9e2078aae8ebb033c065802087df0fdc1f983ee89fb0fc41fb83f50a2a13f23a3c3811a8518f631e87688e4f1c141e685210382071c0a485090396123c3314705819e38e2337c3f707ea14f4382871906ea0dcc365463d8cde04ac31e87828e0b0fdc1fa801b06f60df467b466f900e0fcc1fb8527093e1c1c38e853d0cdb145c3f44663824a343a31ec1271a8518ee0fe8052890b0fdc1f984848907181c24143ef8266102c1f7849e8c2b10846678549000e1042307c4b105e316a417844fd89fa11fa07dc60701f515ae1b7877c86130afc1a88308890b15ac382849e8907120c277848483cb07942dc825a8c1b1824015427788a2046c1d7879704ee0b9a2fbc4dd151516862d08c59085e31922d0c43b086a31422b5c3f507ee1b222afc3cb1c4d156e1d880b91931155e1998339065a20ca2a7cbc5179210b45e3448f839635740514229969608a460d419f81a60a9a005c00b033d11160058746883b002c3c243b580161c9a14dc00b0535026e005809a8397002c0e54041801601021cac00b0bed0536005814c8703002c337430f801611120aac00b02a90ade005866c83a7002c1c041d18016198a0e7c00b0c750496005860c80d3002c2b5405f801601a2015c00b00bd00860058020802706b40d7838309fe0712005c00b0436155c2a781d1039e16ec5d2400b83a6002c0e783890ab6153c2e6878b0016074c0e7838903a21eac015801301be095a009c5f3002500ae0e787b08027073c5f88bc3175e09bc00940198c961072005c02b0eea1f44187800b073e00643b388050a321ecc15b4019873e004c13582af0c2a1e543ae851909ba0d2400d85290f71002e3e88019061e1e2c3e08775064a002c3c0839f03a2074c1ee86d118fa1f243f787bb0a6206fc05f8de680170e7c1ae83250a9e002c2af851907ba1b4c36c867d0d9e150c54f80ed0c1e04943ff84e10822123a00cc78b0aae157c1ea85370862320431480190c810c3e1ca830f0fa10e561da85a0861f0ee430a87be8057372c01542b789ba33ca11cc2b70db1088611c822117fa08b4608404b8096011c24742139bda084c31e41b38386070427f81b282b300240038158860f0c3c18380ea833f067c2b58394805f337401747cf873e33ca396c33f0035076e29981da82cb0e7c36886d318fa19f42a08165034d0a0e09882828a3b0efc396427d873609f20d2c51d03491de62198ace83b7051c49441d583aa076a2cbc3d30ef115e61c68596807b) (q (ReplayFast.packedGroup 6 0x142a13bc39104ed1f1e1cd87c68fb3097c03f477187961dc2148c327052116fe14285be80b70e7402d469387761a4a3d3c3390f4d0a6e1d6829a8f1b0ee41dd88d48e5f031c2134721873e22ca38fc39f00311bae28c839f003514ee198853a8a9f23e455489ce84ff146428b888a837b1c94325854e82a31e340a8852b037a1f2429f871918fa20bc0648533130e33f42f586ea837b1e340a8827f109e0eec0de8a7114821f64157872f12de0e6c05c8451136d09fe28b81bd8f1a05441dd852b0a7e1c6463e81bd024e1c943258a4b018e09fc20387df0c4e0f3c38f872112711f7e295853f0e3231f40648a4b018e275a13fc78d02a2292c0e4c0c710a505460a888d90f1a054440c83b904fe0724469427f877209fc15883f284ff14cc463872f07360e7c473887303c202e413f83890b9617241c683b50c8a178c320478d8f1a262a3eec52b14ba14fc38c8c7d108a1f5e67c89ce8ce720fc67c89c8800b19cc002478d94ba05443c6853f0e3231f447c823713dd1efe43482a111b91e36294852b11e91d8e1e087be8c07145c28a884c847305b4150894e82f3255c44b415182a2263c0a88179047225bc1578602847305440bc884f0fba0ee43b18529047222ba3b1ca71077214fc392864b080e0ffc0ff89b70ec624d20e4c39d0e5d05463ef8179039220bc4c985170a5214fc38c87250dea192c0a8894b130e0e7437d41c98fbe05e40e487e70f1a25c415787d68f1b1e342348b208fcf214c28b85290a7e1c9432587c110551f7e0bc87dd039108e61cf872e8393072411c89930a2e14a429f871b0cfa22443cac16d129508e653583b90e5e08e23c6c3b90a2e14a400cc0190a7d08e61dc8a6b0a2e1e542948cf5055e20aa0e4c1c91326214c11c88b68e5f13741a48aa684730e7c11c89c68393145c294853f0e321bd40a887250c961c6c33e878d105e224415081ff0e5e125c0e4897a8f1b145c294853f0e321bd40a887250c961e343ef44078562101a3c6c3b907fe07fc1a4855307ba0e7c3c6887b0ec71d8c37247df8a2e14a429f87190dea0544392864b0ec60ee40ff883b0aa61e3437288208f830ee43e047db904605b440547c1855e1dea00cc0190e491e564078761104d1cce1ce8abe8e5f125c39789848a770e7c3f0417993de05e44f5431588d21e520bcc17914ba211429484dd0a761c6437a8151139e0ce418a846906ca1f020bcc9ef13d621140bc84dd0a522974140c53b0e3619f4452816d12c105e642284dd108a2974294853b0e321c6c37a867d02a205e445282a1135905e60ff81c902f107fe05b80b10f7107261d687630d420a040f581ed04c2098c0e441518a6a1bac0a885cf0fb505e642285b513e6297445283ad0a761c7433c876307aa03dc0ff89cf014a0ce435082810dca05e40f68263125e0da403a8769088919ae1ce8732862b14d4230866b062a033c06d86628fbb350c0a5853507aa1c4c0e583b1035a1d8c2e046a18ec609fa335c5210a6a19ac05a86a088d314d423487dd016a02bc3ae81d103851f7629a8469022e06cc0e8875d038d1f6e05f87d0822f0ebc08b81ac8fb3145c30147d787e6214a301c3f3109d071e0e3838d0c061a823eac587005508ee53587c7173100fe0f48587007e095a114cb210035088e1118c2b183a08945a64223845208ec11141bb817e049c0dd44af995212ba3e9c23f044a30923e8c5291ba11f362dc802a859700240f182ca8e2f14cc37544b98a0212e22cdc54d1925026e2b0809a84b3095c2cd8cb880df14cc38b8ca900dd0186035806104b109ee28b884e8447088c59f40b3850215fc13d40a3804202cc05147c98a2e263a3e3c3a311491f063088767179d1efe06385588f7714cc7114079875a01e227ac4f51c111ee60e88d428f670ccc44d47b189b622b23d6c529088611523d5c4d3003512b629984ac8f3b136c4f247978a3222920a0c1411a8d183e209827e8283050429a860f1a691e5672083650aae2f423c6c895092e268a2a7c3b910750a3e2a7878d085a0a3a3c6cbdf08762caa2a7cbd317ae10d45944405880a00fc2a7408184be02023c5c3bb10751da62f9822a8eab031c51e45c1850209fc02385608ab314ac2ac40a18b82028422345578eaa155c3b447878bd633f23aac5570ea91e0e0f08c768eab0d2419f883086471d541914769906e0d0c4cd47679a5a26b23b1c3d50b92172c1da84450bc611ca2a9c34705620db2165c2cb0aa6085a334c66906051cde2e1802a8e430d3c6c546699bde19a2191c2bf0645168626884ec8243168409046038a06028a233c4670c051c7e41d89bc8def1c94325883a8177051437b40b3816602ea033c1450962019c0c446ff8a2a145c47f46f782760082377c5291c1118d616f878710b517fe26b86070c6911b62698972817702ec01040e98bfe03a423646dd85be139c61d42d98c0e03e416c46a787963832300c2e50c021e72337c403089d02262dc80891ca1194e1d88a2e8c93191c711447b8a5611ea027c0eb0041001602780048c7b013c324462984be0f440ce85370b2e177436e8397193e180417286288c5b0ef43c7456388021c842b145f78a5222d22d4c529143113f615e8a42895318445f3449b8a522142242c331093511ee294890488831a1434386510d7e276a21fc21303fa0cbc214c2b11829) (ReplayFast.packedGroup 6 0x15ba0d2c517042a0692084c75308e501be01880231b9604240f6851700de13242a741ed82120694037c0b90762350c51a815900dd069628b8366823b177421b410988d60e4a018c0310212322412f8deb0015042601880230616042408e85170412085208ec517131202e4104845111ee21040d24109861600c401189f70a2e1324293853d0e361bf438c82bf075a0d2c08e81eb05d20b9c006860501da042471788a083d707840f5411d8a2e1324293853d0e361c641a781eb001a2294084c6fd0cfa03dc4f9400d875a107c13083cf057e067433a810905de1824305800d061e17642394109823a04240a6875d19c507ae1d6841f04c20f3c15f819d0cea07b40f5830f029a11cc1918ce2861731e4018c0310aae00c4011830b0726145c26485270a7a1c6c33e871918fa025405f80d305ea1efa185c03104be0ea42ee86471bfe2a8431b830a87d7098c1874031804600c470789f7099228d43b384e709510d2e28b821591f204644c541a5948a031c4f64031804600c42b08031042a11aa07bc19508ba0d2c0d280f707d511ae28b8527099214f438d867d135a11ac4524561842a0e4e45183931351085632386aa806300c410a84c90fd9085628b8119099208544484031806211ec1f440318e321c6c63e867d0062238c2358870806314ac28b84dd006208dc45a82a113710ad613282b485270afc1a781e105ce1d5c149420981720ec438881ad0e0a04142b0841e810f02e41a781e1192615341308395010e08246fb45bd8a4e164e1dc801889cb0e441c382ea88ff256c29d8880889318643b843eb88fe0dd4224436791ee0d9c4e5403192fe00c4447404983860124070435981a61e443ac4249879a1c140e281490b8217c42728be8836b1c6c32483ea82330f043ad40238232008c42741658a2a006a064c265070e14840da816901a20492011c02307f604640b286a10492008c29983590692165c30e862302de11c40644359876e0eec47540c987ba1b4463e89d50192240a0b2c359023227aa0b1c39f0a3214ac1dd81650a7a006c0b188548493008c1fd8023023229c4256859304921dbc47e42498a5609222c9c35902321c9432585bd0e4a192c38c8c7d06b2046429585930ce516f6479886d092e23aa2c9c7210e69162e4cf846b1131086e43682a111bd00de29480370fbd05e6198896a8233046429a817b004504660bc821b1031041e08c810702d1156e674881f054d086e01184ad02a214ac0bc821b0a2e14fc1c7c8450e4a192c415839d157e20f210dc0230a66165c311861d0bba12b40a883d304be0adc2b6878306ca086a15ac3cb1a3105e615a8179071d02ce1d8825f017202ca1c4c25f071105e62ad86a1056a05e401187250c9614cc2cb861d0c4605bc2b3c8ef06921f841ce88d28ab70d6415a88f88aaf0f2c0cd83b104be02e464c80b319ba0adc0e986968a8b0464083c10705c703340688020805f0f2c0cd83b104be02e401742b5856a14ac28b8023095a09242ee83bb0a56145c38c8c7d19f206fc05f854500320e744ae42b58a560d6401184ad0fe21c6463e87d682df0adc2ad416987960a9c721820d024905961cf816f02ca1e7c33d81690df105be2a1839f02ca05bc3cf41798d420d6415a817905c60e3e1f48529120d0b8e38d82e30cfa1a0a0bcc52b056a1a841ac87f10e321c6c63e867d09ba33e40bc83490d990ad63f586a106b2086e011825f04d60a1429983d30bba165c04982a50c3a188c2b382b704360e3c2ab8bcb177a2f342de82b50d5a1cec2e885930b162f1c6c68bc88fe314ac3ef47eb80461a841ac836906ca0c941c787eb05c61fbe3f4890685c71c6c392867d0c960b8c53587e110ce05b446547eb864a1374366c52b0a2e2aa429e871b0e4a19f43258a7b02f10e3e12f838f0f06172429983b50b2d1a8625680228d070d2417146498e321c6c63e867d19f20a840b6894c8c830a84257c16d12a90fae33e83ea82c3058447343eb854205b446443e98a2e09221acc02302a314cc324412389b614e203ec3350c75008e011898f02a2008c323812306b20f1c4b6807d07d6213c4598529074e05844db43598046283c48183c1018e109c26e884e85c325f4150888a836f16e412b407d8a6a0f1c42584dd00f9048e7078a7080fb191c350864080df048c0d640378e321bd43e8402382a212543f987f509761f9c3f5846119fa01bc3f883c70a6a00dc0e2814b178612bc3ae80dd1776008c598828d17e61b345f1843300f901be0a885170fe61fd43f58cfd0fce118425d81b707821a0c2ac8127018e14cc1e48cef00de19046ec8dbb0bd21fbc1d383e906b20b84110881a8feb1fcc0a887f50f12383c4488d1f0fb51fd63f981510f121fd2252c5cb09491fd63fa85330792383c32086a10fd91fd63c484ed0e3231f411b87ef9c1e1fba3f9c64702a11fc626d84dd10291fbe45b8853072626f210ac82f042a260a3edc4ed0e3619f40b687db042a2512341c4db09ba2054341883883df182c08e81ee8fdb2064473821510e51fae26e84db10591cf61a1873c8fd314a43ef47e789ba136c26988468d4329945f44471873a25ba0b1c16308e107fe0ff86a08147158405142cb800e0b2a16cc34905b10bb619782ec8f0b0efc3c2423d801208f20b2c51902c91f7e28b853e8f030e8c3c0450b897a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d720b4c1250066017c0aac02309ce006426e861117ce284430389b68167152405941258032240c00c8155004604940198a13043229043ad83bb13d5055600c8023024a284c08c8a5f14ba053613e89b6824b383c019411b8a522832059c5d9083900ce00c88b3023629c401180190166284c018871d0cae19e4264852713d60d2437583b90066263a08dca71004600640598a13023300c438c8c7d12062a544f540b381661fdc082ca710046006450980310e3619f445982a1136d02ce0118019142602cc1a683a714e2240c32383c50232263a059ca710046006450980310e3619f438c8c7d0436046417a82e1017e191c2ee80b281570efc30d80aa81ef0cf41cd83d881cb31fc33540d5855a09d2059c0930e9e1dca037cdc307da0e1c18882a480bf1c1439380cb02aa198c0928385016a072c0a6870080930ec405c8209022e06b4121810509fe1d7402440378662014a018c5270e61006606a80310a2e008c01b805f003214dc0378527099214f438c87250dea192c3e0853702f6351c4c980bf0f5a020620b898c80df0e7428b817b1432265c294859280330e7428b806f0a4e132429e87190e361c9463e864b152a1f042b3890711b20f3c221801907e60dec1be82b30d92231c22e85dd040638c448582a50a8a148464b406f873a145c23d80190776243a02fc03701aa00c4011882900be25dc037853702f6252a037c5170a4e14f41dc871b06920064114897106ea0dcc10c844314b61b2202fc51712ee149c29e871918fa2a544694037806e017c06a8023099201bc031c3b10172018a037c537076202e451a8249035900de02f80310a2e035401184c90a4e14f438c8c7d152a0ec40cd80370102236201bc4c90a4e14f438c8c7d152a1c94325871b0dfa1aec1dc840707fe00641b788c711ce00dc3be88ee806f0ec41a7803680bf03541d88031004602e405983d50a6e350c6a38713035a017c072806f02b102ce28b83b1033603dc4cb808184be0f4c1c480b30aae002c04085dd1bd60a9404982cb03ee17f43008207019a0084164816e81ef137448787551431035607b803114d6145c011811b02d2149c264853d0e3a1c9433c86570c961bec0f682230692224444d80338a6e165c30c818d0c5e28ec6a38d430b62159406a812706360c4c0a68177176610140194223806203dc011811b02d207b453585170992149c29e87250c961bec11185170a4e14f438d867d02da2574118c5370b2e1774069819f0636338a111c5170992149c29e871b0cfa1e520f6ca6b0a2e16f20b4c537143214a43ef871b0e4a19f432581ed132e034c671816908fe17742cb82a71c6232ea0f6ca6b0a2e164a08dc0f70062145c011811b0a4e132429e87190e3631f433e8a9510e607560b688d282c70edc2b58abe82c30ee41ff40f7804600c40b180f7023a145c29384c90a7a1c6463e8a9510e6002c0b040f78a2e008c01881630a4e132429e87250c961c6c37e867d0e3207540f6889101ee0a8424b8995130600344c341ed8a2e149c264853d0e4a192c38c86bb07720ffc0f688b7112a110c00c837506de0dcc67b877d08ba226c00688b883db145c293871e83ab145c29384c90a7a1c6463e8a9510e623641a4839f0772006a0b1c11b0a2e04742d481630e3e22ea0b1c3b9132d046e4878163117503be096862c806f078415f829305ce046c48540318062008c01b80ef03da27dc0ea8215875e14dc1ea8d470e26032c1ca80db0359075628b81d483db03bc01b8031004607b401189f70992085428b854e842b145c29384c90a7a1c6463e83af033629a44f7844311f2065c3ad811905ea0df44c580bf19ee1774132845b08ba0a9c718820d072a27cc2288277060e072a0f6c51713ee075629384c9050103be01b87f701dd04ae14f810881df00dc07780230c8e132463c815703aa04b409588ee83ab13a45d040ef806e00c40118e0f01dd05a60b688ba81df31e423d87df0e321c6c63e867d01de33e44ee40ef90e205b44684037804600dc70780ef13ee145c29384c90a7a1c6437a89ef1a8e02fc3d6841713c903be07780371c1e27bc47c87dd0886132429388f9032e145c3ad837d19ee117429e871918fa0bd405f821513e617742908169192e024a077c0371c1e008c4fb40378062008c07781d50a2e008c01b8527099214f438c871b0dea19f46a380bf0a6e03c42e787d103d900de6a380bf0a6e03c450c85cf006d03be018802301de075628b89f70a4e132429e871b0cfa08e445240ef8062008c07741b58462303a077c0ef0a2e149c264853d03aa06d444d8aa910e5075632385170a4e132429e871b0cfa1c643818c7d03aa177402e861903da1fb409582f5094602fc22982a706362e8a0f6c5170c8222da0eac51709921fb408c87db112103be23d851707d21c6c33e8641117500360f5800c80df17042e585c90be2179420e40639a86351c0ac805f035900c6018806f1b9603bc011851713ee149c264853d0e3a19e41d686290b6a273c09681ed03c2350c031832502ee05d4111807501da0bdc67f85630ea614342d181d519be0bba031c06304a5088e1d686290a6e0f540bb817500ea03b42b185470bda179c2048cd108e507b64e78369125e0cd40bb8075034b1da411140ef80460694005c3d30cca097c1d680931bd60334005806901de) (q (ReplayFast.packedGroup 6 0x12447c43738a560f0451e801b018e0e744b84321822a1384358431d89b627fa16dc4d312e90a7e063897084ff1e5c1e08427018e27ba13bc51910e507ae392864b0f82234a0dcc07b1305020615f83af021a38540a182e680f7045c39f807b09b6263203dc04900f623644c58997022e02042898519190a2242040c3bb0f7a14ac08b815f0a7a28f442a87190e36049c02c812f02661c0c33e8987057e0d441e783211326030c040845d132a025c4488543150a0016016800481031864040849c80f7045c02488d90a56262c1dd807b11221bac1998309130d01ee1dd852b0582043404b8e15026201ec05780b50396252c05d8085073a061c192801a815704cc0554165873a05920d2c5290dd501ee28a8994809306946a18d4701960e0404586610b6a10c403d8049135a372c32382f71b7a14340f98d010442249a0d2c07b0031003e0078007010a033c1b3407b809206e43fb807a816f06346a9847280f7350c6a380cb070202dc1ea807b0b6a350c6a380cb070214dc045809f1c76067451481a50d4a0b6c051892f0b6a152a04fcd470a6e0f5404f829f07c611ca0d2cd431a8e032c1c08a290116069449741b980921fdc09fc0311089048e1ea86908147131c4f1409b8a52048a024c09b0092260a04dc0490146026c4de85291a8604dc0938d47017e14dc1ea8713086222540e58e2b1482270c26389b70a721c6437a87030fa2173c23986191c0e26fa04dc0a30cc210c41dc80490a320e7c09f852903722a4429f82b10e4a192c24b83dd12460c9404d41b9877207ac26381b90dd60abc199894c83d726cc3b08952827f26e44d08527098e0ccc37540a380920062029c31d0486194c07f8503014500664db801910690126024813f022e010403d827f111622141db83330862351c6a1888f111a02fc0938527098e186c29c87190e3a1c9437a86bb0e06128432b864b0f5a014c18082c90c5e18cc20d836f0aca1d141ed413f822e10c403d8519027e125c4c3413f8db21b3c54f8996822f00c44174049809210c402086611a8e350c2da80cb070202dc08b8a7114d622dc45d8883113614a426382af066614e4092ccf11a11045e6a18d4701960e0405b86610862045a05bc373016d045e1dc81170a52049426381b90dd60abc158833314522452092c9770ec2284a08bca0f0ec225c2024c13f004600c408b80491021045e6a380cb0a6e0f5438980311022045c1ca853707aa1c4c6a181590d32351c1d782190a1e0494309413f877214641cf802300620a2c09f801b0a7a0c94199871b0cfa150c0768277075a20f40f58d7484ef00c41ba413f8062131c42e407b879a0afc71f8351027e01ec382827686eb213c3b0882a86e717c42f28cfe8517149c24d4275873a0abc13a4041990a385405a80af00810a261ce882a837314643e74199832e04a422081b905160a247094125833a06640928396845f0eec11742f9833a0f5467f82f71a8e0be46a14367817a03821a6c2bd077a2644693434b8eca1b144b1427d9c56043c13e43398af20a9219ac38706b10cbe323875e8647191c2ee8aa107a60fb469183871bd6352c15243139c5606c405a8143070e0b14039430f81160604027430b980a36bc6bc8dad187a281c3914307827221f2004c009000e057217cc29f0f410bd64a48c48816f02dc2434263871a098c22242e982b2185a14bc15f052d082e271818a805700ac2ae820a838b022c0c840418702140427f81c503860e2c067875d008203aa173c18701221e8a170c0cd1c850b1616281030e010b2e6988d7901c10b262658dc0852f133c31a4293876e12120b7c33f02dd0a0e1a483aa84c30c14130810084ef032c0488101030d039607282368223097c088828284730d4411c41b384be09da051c0b90eba06cc09e80a282230ec432980b9035a044407f82e28503042c0d7427d8286061a114c2b1045109de3ac847907a2034c09b813d06b201a40884269864e0b5a068c2030dae1f641ab80d084530a5c6e6863a8137351c6a186610b6a033c065813704510186030809a849302140104239857e1d0a068c0d1019a08a63bf802082230244070410182020444010422398fa0be20b4c2b102d1086e1ab8848840f081c3868dd8841307841ae859a840f13846b541f7820200820f6c3330f0905be1a38924800b001407e4169868e0f6a0b1c51b088619ba037c3c30c8e1774037805c829b0ee4158814c82ab14342dd414d865e0f62082c105084104ae36883330cd5012623480488237147c54241058d3a041208cca9313e21daa082c5a51a7e0a9a03ec3310562203403e403392b208da018c1050066006401180310236284c4ea811907aa14dc0318d431a8e035c389801702b21a04092c12b04d1046609684c9023213bc0558a5e8237383c018c0330032008c092811b029a29c401887250c961c6435d816313d5053600c803313a9046e4e988b113d2137419c83b702361baa092c1050fee29c401180190066041409284c913aa2aa4481412593a6137455487f7120104160198023024a04146a180171a8e14dc1ea8033004605542908589014204260848446824b049401180191426240c0a68e0f13d504960198019004629c450984c900621c6c33e821b1552162a019c033024a045c0b441498f8225ba08bcd430e0a351c0a481cb022e) (ReplayFast.packedGroup 6 0x69424a813500f60f0428c829f084d00b61ad820a802b00540fe804f01ae025c43981fd009e038c190807f00b21464016801501ae03f648788c7153e0acc1a38a8881c70164016801501ae23bc1db833302ce240a02cc015072900b60fe801501ae0b6a00ac04f071a0054016805903fa01fc1a8809710f60acc370405983fa013c04b8015014e0e3401681fd009e025c00a805909c21184295887b0f660acc1c785d7024e177429980bf0962124c153405983fa013c04b8015071a00b402c80a79136072445d4059873a07f404b852b09c20ebc09387b30d2500b600a81fd009e025c441401583fa016403f804f02ca08041c6802d14aa0acc00a402d88de0b340fe815f005901660b2838d009e0f1416681fd0a3214ac237815f005a12ec102402d8a320eec295853d147a215438d80590cfa150c542816d01c600b405380fd0ce21f9431e416584020e340fe804f012e059403f837282cb08040b2897684030e340fe804f064208041e183c58a320eec29583e50ef60acc24b892a878707f427085190a5608161d781270cb61502100c1fd009e13841c6852b012e08042a08127075e08143ef896e875f0244727420198fa1b4410043a9882e1eb21c6c1fd009e025c70888a503fa38444b081fd0a32384429583c30f3a14f21bdc9f70392273a1b9c3a5040a2a7c4bb42058e4a192c53d8347123901fe1ae82bf04061b5c3958a2900420334132807e8403220c24b895c82cb07244ae404f8402013c06b81fd06e60f5c37f8081047e23a41028909071a14f40b287250c960db415988d2840b080406b837307ae07f40278081047e23a433684bb09da1c94325890706da14a40b2820505660edc4ae41a186ba0ebc15f86d703421cac36f802086e7080406b81fd05b7384447c42b58322061c25d8a78840307f40278081190a144c295823f04020eec10282b513ba2a7c392864b12ba1dec159892a856b0eec0fe8c850a2614ac1b9820503fa3214289853f0e4a192c3998976840b07f464285131c2a029433680bb09760c9429e801b0e360e7423889670de225d40b18970840307f40278081190a144c708852b0402298c4fb853d0e3231f4102420183fa013c64284ff1c2a384433680bb030a16143dd85970be6080414789e4847f04341ae809101761a7a102c40b139d02061a88080826b131c236404f809e0e5402781fd1c2225841dd88830f3214ac45582db147a215400d8347017e049c1928333123a21244ae404f81ae013c439804f047e22ac06b890b03fa384447c89070a5214f438c87250e06192c0fe849711de0c241a8890f026a231c1a38498809f08fc455804f0a5614f4392864b0e3231f40fe8e11114a0e746978a3d0a820acc05f812710f60dec55f889a809f22ac11f83c50a5614f438d867d151e03b438c8c7d077628f43758541017e0c9409383d30bba0ea404982e1054e0e441c384e50a9a0ad410286130bf6079c02743c583fa3844295853d07871c6c1d5c67d02da27aa1d4c1fd06a20afc42a8427024e02fc6c18093070e17e211fc4d309b6281209ac2bf0ee208fc09a43a58a32220a1cac0d711a50e3e535869282cb230c46288bf11820edc0b2433982661a4a16fc03b0be90ad63c982df05d506860d082b485bf294c0038216851328f4439423383a60ce2112cc3f16d2089461341fd83fa0b34005813e83fb00c4144803103fa09ec011828b0a7a1c6c33e821904650a2626383948467213c415816d102107f60118031059a04fc2ee860303fa0b7c1c98233071e211451e80bf1c620e541dd8859105620841598288872b008c42e438f8466008c018828b0c060b7c1c74233804600c416f8232872700c440c423383fa0b3409f828b1032139c1d38d5118f237fc32386dd064a017430c850d0c0614f438e86570e3231f441e8633081608cc40e438f871e14f211fc12708e908ce119823f181e36ac5b2438d8a4e11ea032c065054d0466549811913e21de456541b5836a30ea1c4c7230fa6281c61e41b5836a2d921bec3a50a32069a1bdc34f109101c603880b683fb0b3406b813f827e31e40fe43758a3220420fec1a5006204fc1e486471aa21c3c024849502ae06e440c883d081604cc63e8b9b0e3207f45438a9e86e704cc3da41c9881631f438c8dc8827f01240dc81a5006204fc1b98819098e072428c821910210dce40c849505be216428a81c9839228f2144c5270a2a12f41448cf2863b00c442e42c19c6e05b205dc2c1021a385405780b5039602ec042818684930ab425b41eb811609220d2c789029206e402481a5121e145c3b18a18834b284c0a4c1a503d606e4011814906e6145c3b183090a2e0c74295853d0e4a192c45b849713ad0dce01181310a2e008c08682c10cda385425d81cb06ea0dca0a4c1a503d606e41bd83890292008c1e08721072631f41c6837c8727045436883df07ba0ac4192893503c201e4048840103ca1ba42e485b70c190e3611b84db13f505260dc814918fa08dc50741498da205221c4c1b906fa134c508437d94e20f0421380c7141d0dee0118131012e008c08683c10a560b042388a410cda385425d81cb00360dd60428145064a061a0f5ca5d034a06e43b189ee834b01240dc8375004607ac43981a509b623ea0d2c3b9061223bc4838333034907ae011809714a204c40f584ec86eb))) (q (ReplayFast.packedGroup 6 0x39c00280eb01fa145c1ce852b067e0f943cf40fd8a2e0eec295839d0216249c09d80fd137e134c51e8d2f003602fc1578325066606e442489a28277049c0a386930666268a085c52b073a0acc1a38d2f0d26134c09380fd137d03ae07380c500e6012c00288e7073a0cfc075810b01fa242c3088607179e0d5c47788fb157e33c42d0410b827605140e58e2b121618445288607179e05fc5f340fd821e138423081b11a1e062c0c48385015e021418740eb918e135436c86cf0fdd031603980e7015a00140258903073a29044db80c5142102b608783031a1e01143344073873a012c00280ad0a2e01cc487852b0776270c19f88cd003501ce05680fd01ce00140398517073a0eec07580fb8a4e06d2075c39d040206c41c185dd03920c4c4d140d987722362039c0ad009600144738073098e0cfc28b88d90cd61b6436785e1120d01ce002804b015a039c07e81b107060e1c0878d0f11ce02d41c285dd062601cc152846501d607ec09384c7067e145c48388ef0bc20edc15e87290e3102b650980fd073a039c02580050a4e03643c68903136e03ec4ea812f021e0e7468780a50286072c042827d03120c941ab84bb00361f2454381d901590366002804b01ce03f448183bb07a6149c087839d0362343c1c28387016a1774189809300e602fc06c846501d606fc09386870d261c1c19282b50322267427784bb093e105c50740fd800a03f45208205138606a40854205948203f410284c7021508161dd839d000a131c1028a3d1a5e215405f82b3024e04cc493821b134508161ce8201898e06e41578d2e82170e7408540fd8096243c002804b12121bfc293853d0e3a1c9432b864b0f82239c48588d90eea215c07e83d311de18641ab82030bba38920eac3b7154506d6263872c8353134c26d8a00834f239c0ec88c682db012c469416586520b5a0a0c5f3175504be09c82c4818b0eec29580c481cf04bc07389ef02821c6c1d5896082831fa44f5413d8a3204d64f78763131504be07388a4822b145c3b140e7800a08ec538811500960494097852b01ce14fa097c52b000a26dc29f80050e3619f425741259206241c3f4871b0cfa075208aca71009621cc06087b10215043619d85d282170eec295872c81f70c9c19c40e787761bda053c00512a901660258872809b01346d7828e809701640e080a71a86351c0658381011603ec00280d70cc2027c1ea8537094e039c1d9864701e20fb417b8dbd0bb205fc2868cd1009616ec110894081cf350c1ea819d01cd03ee6a18d4701960e0404586610a6e0164053810b098e03ec32380f107da0bdc6de85d902fe334402581b51255042e02c81c10cc229c405380d71a8e032c6a183810116149c1ea85370092129c09382bd01f6191c07883ed05ee36f42ec832502fe18642868cd1009616ec1108921077a0c041fc86c281f7016406b80050382350c04f83d5033a0ecc073c2f9072e039c05ec5eb08e5029e27084610281016602c8431143e029c6a180fb009201640938661148202f202cc0d70092029c6a1813707aa14dc3898d4708621d740e5810b047a169c1cc8059132e27dc50c8977067e1bbc157812480b3029c33080d707aa14dc3898d43026e072c6a3875d0216169c086823d0732012402c897113ae27bc15783bd01020cb46f24059814e198406b83d50a6e1c4c6a181370396351c3ae810b0b4e043425e85270092145409380bf01060162086c5270a2a350c0938d47017e263c041899280b3145429c872512de27ac4ea864b00b103ee0bd875901a613fc284813d026e072c24782810041038e3f1867d0e36134c27a80fa8103181c04040c1800a2252053c0a70862287c0718519014e035c06040e39172029e06b80490862029c3f1867d0e36142c50c87e91425029e21888bb0a2a10c405340c5867e1eaa060c0491a86049c33080bd8a4e27644ca82bd077a131c196861b0a721db418040a7809e350c0938d47017e22cc45b8083897a110c29c87190dea1c0c22b86af01050206196896280b30c9c335404f8a4e17da016c009153232d405e4015888e1932002c02d009e020416680150092001413b81a500f62a7c392864b00b1020616680150092234c002c2cd002a06942638004809f025c0fe400583fa00b404b80050a32013c166801500f61e5c1d287c10da231f411b88b6800b00b40fe8097059a00540d285270a7a1c94325871b0cfa01ec1e08855025e109c06280c1018e013c016846f01020b340fe815f10fe1e640d381a90f520012040c7c104fd013e1668015034a131c16681fd005a077c00a81a5092a013c28c83fd014d013e16681fd06b60e9c016801500f60f0408a8855024e0b9c1c583e6805b0b3400a81a50a4e1254024807b005a242437f80e30a7900b61668015034a07f409a84c7005a0b3400a807b0782013c0d2852703fa14f442a87250266192c0868081139e1f044ae410d91061f04452402d859a00540d284c7059a07f409a801500f60f0402781a5092a21540938133005a04341fe889a826b1a3445540ad8f82195413a404f859a00540d28495009201ec0278909015a038e392864b11a601663e088f90e7e07f2027c2cd002a0694263804f059a005403d83c10a32069424a81fd084e02b442a80c70e361c94093867d0c962a3c3e080ed005a27ba027c2cd002a) (q (ReplayFast.packedGroup 6 0x338c0cf8845024e07ec3e2883c809f0014018801b000a045c0118031051603f429f81bd1089012e002802300622174002802300620a2c085884f1a86049c6a380bf000a214c0418858809300c441540178a42350c02f8d470a6e0f5400b80cf0b12198c04e8108803703040248812800b006c002804b0366097c0278dcb0016024c05f88fb13620e8c4f2852b07760252025c0051b96012c027801b00e6016403d8149136101ee4f28a0903da274202cc04f0036012c0028dcb00e62634027801b000a372c1e082cd133a01644f2407380e601ec18489b080f706e428c83c11412131c39789fe80e714641d180e3131a0f044f280fb140a076c504404b800a372c002801b00e6012c47d40738036001416688fb1a8e350c218866100d2022c06780cb07020d8c25d84c70352073c0e2401b800a372c00d8073009e146426d852b0a7a1c6437a8c7d000a097c04980bf147a06fc1df825f012602fc4f789cf095a27dc1d489ea8037001403981b304be013c28c8dcb0016024c05f801b11ba238404d87190e4a1bd4325849711b612b447183a911bd006e02783a3000a01cc12f8093017e372c26d81b30a3223e4483833f0a52026c00d8719076e1bd447784ad121e0ea44814073800a372c039402b83ca00aa039c4db01160014027851901b201ec03984c50e361c9433e864b022a1d8c09a839f0a862a140a080ed014a082449c41158a3223e41cf8543150a050407680a50412231a06cc4db0116036408a813d009d0456027851909b614ac29e87250c960e7c3cf833f03721d8c4de40d991f2136c27688e70e4a192c06c883a81170014027804b1a8e350c3308069059a0e8c0658e1b07020d8c04584ed0e4a192c08a8497065a24bc3b48bd0822b273c4c381411255013e002804f06ee02e41218513022a044407080bf0ab20f044c681150a560474002804f01720ec40d680ed0486144c65b81311b961d9c4f085390e361bf44f5813f0e72269a09fc9f309a2100c2414115823a0014027805311e2001402780b9076206b40768cb70262014c08a411d800a013c1d88cb7017206b41bb80e1017e03b412185130262014c52588fb022b239c481890714a2242c09f86070e361bf439c4095867e291a027c095114e00146e58095113a0454034804e822b145c43581691496097c05f8092809f145c0028dcb113a10c42c6804e812b22cc002816500d2372c0a884db000a0594034851710e614ac1dd8a4b0a7202fc392864b107622dc08a8095037101a6048811d1a8e350c29b83d50cc2033c06581370702129c03481e308ee095a0b2c00502ca05b20a8c19304be024c05f8150832721a444f8887018e05420b6cdcb1149059626d8517000a013c0b2825f012602fc144416589b6145c0b6852b077614e4392864b107606e42a9816482db145c430886f10ca026c392864b0aa5013e002804b023a10c402785390e4a192c448816d10f5062e1a8829a82db0e6c1588e0082d32224454886b022a229a0b2c8790ec621820a8ca71114a292c43941458a5a0b220a1c3bb07b105061dc816880c7014c031413f8a2e178209dc39b04d104961cd81d4821f1f9c26c410b8c06217a07ec03106e902ce2a880b281e309ec42f40eb83722602060c2cd027d01ee16681a480e70b3403d403182be00c202cc39f0ae9013617985be809706cc0244005818201cc02c81df074a012c07586471b7a0c8c00289650ec6251a002c0730c8e28c41e48dbd06461c3c5dd8bc30182012c02c81df01d614ac1d28005009a14fc5d78719043a31f448c8237122503ae0928862818303c403980c101d60d7c04880fc81d703ac03980051362042c3238baf03b224ca085c0eb01e2030402c800507de27f425d80a281d7030402c8005009a03c403985190a56136c29e871b0cfa2a7432383f5178503060398e1d00e601640ef80050182191c191887b1122076407540c180e601640ef80c081fb1464295853f0e3619f41be8a9d01da02940c381bb01c101366988db3032607c40f98d7907de01340038549059d03c6039804b000a191c6de832301f9016602c897509a601cc02c80050c22383c039800512aa181c07183c90c8e0fb45188dbd18e621d419181850e1e0892073c0e7149e09c456240e798162b2461b405981ce01cc002861100b203c426d8e210c8e2fd2078c4db135d039e2698059800a01cc02c86110a66012c07381510c8e03c46de85cf01fa2fd4303893d132a092450b40fd918e069c46c80eb855a0c2a073c8e7137e14540a881b9137a0f0439740a38a56145c160405980e6383c039804b000a028c02c80e3143e242c1278e1f13b1016645c88bb000a012c03980a300b2387c062889a8147270c47381c91c3e268a039c07312c201cc07380eb01fa043c68780b50cd2028a07ec0eb00e62782075c0e701d6043c68780b50cd20014025807301ce03ac0878d0f11f226b41bd812f0396021413e835713ca24bc69885b303b205045d740eb80e6012c00289e701fa042c47c852b0a7a1c6c35b86f10dfa279407589f2821701cc00287670c22138c5f340fd80e627aa075c9ad074211bc20186070c2211f427c844f089a09cc70589cf01d617ac38b40eb98b6064c60940c58c0e0cb41a540a7874207640b24073818a01cc4b785170a560f943c580a6818b05b4039c0c500e6) (ReplayFast.packedGroup 6 0x2d43dc4055809214d40e1814b0396071c070808d03a100de012808b009200dc0a58d42809314d4067814e806f009404586cb004a022c013804f01fa0e7c01483fb011206cc1db8cff05ee350c2ea8619024e0ed403e8159011a16e40f482588053009404580290c3202f2014c025011600a40138d430296049c6a380cb07aa14dc38981b3009e0edc01b8469039601cc33182bd0f1e06a402486bc806f00a4012808b004e351c0658d4303a2049c1fd81b3009e0edc07e839f0a7605e436886d3038a1aec33e878f00e6079c0ff81bb02de02a408d4029804e009404581b3009e0cc41db8069046204b430d84cf005203f437d817905721b4436a858f0e0619e432b85ad02ee1e9c0798055045a1594379802f828a0502014c1b300d2186c09685370662018c0bd814102de0224296866b0da21aec3818df50e1201cc10c81a8804f191c012808b03661aac0b7812300e60cac1f880fd074603d40ca837919fe0bdc6a38d430112173c30c80bf024e0ef41a6878f09e61af4360867d0d6e1aa40d581f704da34aa012c057004a06cc3c4807306560af409483bf032e383c07e814101ea0e8c2988abb02e633e41fb86850d121a1c30c867d0d6e196435f805d04a20a843c081f705fa04542e784f109e600a422c402580ae06640d98129009e0cc41db80e5050a002c71187bb00ba00bc0b7852500d218640a082b319f2133c36380ab0f6e1a2434384f908be0dfc33c86bf0e0e05dc01b84a3028a009c20c81cd004a030c04c40e5809e06cc198808903da1b44335817502de0e7c07e80b908a212940d4851d00d2098c0a08c9302b20ac407241758402013a03ac7490cee0cc401b81fb01a6137c0ba817701da01d417782570c0a18c20f6cc7d03d9080604481b306620edc1214199809e06cc19883b700ae057c03982bd07360d9412780690f7602241008aab0331015e0d98647009e0cc41198089046a015c0b74235809e06cc119808906620edc11a82438d2a050211ac1b3046602240948331076e0dbc1cf839b01fa01cc05c8451035214740348533046a1b0c34581ec846b06cc18082fd0c3207143728c930bc61b8a119c23307360e74039800b02dd08ce149822f8a6205020a1c3d3046503de0ed823480070afc1e58d7505d6160c2fc80030c1215a2017c3bb1c461eec02e84ff00d21864117859906de0e7c1ce81a90f6e03f40b7802f036503961dd8089018e08dc072868918fa05bc35486d101ee050c039837107320e7c14c829501fa173c0e2819b0172338453484a507d508ee5be8c5f0896312a11cc5b70f9908d6275810f1889077607681dc84630e7c1ce80fd00c605ba112c3430d8d08862018c54843f03746a3421b84362ad45a2421b956e10e42198c2c8417280c1058c31087a30ca105c433086a30d2104c127017e0bb2102ca6d0c1d03e626180f8840304a409282910da213dc52c40f9867a03e437641f7857a03d44864115818e0222075c13d034a031c07540b1822a07840858ac701620c140fb40838aae020a0fec18d0692013a0f9c51f0152013c0d983b7152d06d619b81b483e305f418741ed846e05020eec79b0375015e0728140805310cc014821f0aaa15c418680570cbe197466986db03ba09e41a68cea800b00142e341e3800a15ca0edc005129107560028344839300142ed41c5800a1aca0dec0050e8106ee0028a148373001450e41b5800a27320d9c00513bd06a60028a20834f00144fa41a5800a23920d0c0051369067e00289c0832700144d5418d800a217a0b7c00512f105b6002895e82d3001449f4167800a246a0b2c00512590566002894282a700144494151800a24ea0a4c005126105060028a1a827f001449b413d800a26ea09ac0df031104763088466822f188c2ef411583c20eb464982611ae9042e1d6835d119e0b7435a85b705860ada084c25504de09c45ba409f809e0136026826b076604240ce80d70cc20f546a1809f05f204dc1cb8a27017904260028073067e03f448880050776059c50a40fd800a22f2026c04d00d30014511404d800a25e407e8911036601a46a386611332250c1b180bf009a277a07ec0050a5e0eec50a8a0b1436110c20b80fd1332097c04980bf198a108a07ec52f046e110c20b80c719890136158804c81f72d8c635843b18a9028e38b86270bb2028a078cb2f17d610d45f040e3800a08d449840d98a660f4c2cb82a504ce0ed2069c00514150306002861105e9028e21284b4814300144af8a2513550276002816f13560d04496409b800a23b204ac61102a619a2045c0051221022600289988107068411c4081882e12fc631407b8102378c0924073800a271202cc5dd07a6080c1ab855f063e0a943128265011215e2027c00513f1012e30d8e070ea20202024c6b705b100be0478545005d00c619484fc804734c46d981ae8037028428840199b7a0c8a00bc18d05ed0016002801b000a00c442780191b96383c00280170062012440884c7014500660028031108a001401181fd0031008e1cd8005006203c400b83bb01f6006e011831c802f0014018881901ae005c1f88017000a00c400d81fd0046372c323832f1a8633fc17b815905d2176466882d30a1a07e200bc0050726013c0028023002e012a027c04f0062001440c404f800a07f4027801901a600c400285dd0462)))) (q (q (ReplayFast.packedGroup 6 0xa7400e8191060e33a427182e30a1207bc2318736805317ac01782e105520e1c53a80e0804b0064001820d04060f2c2ee82e10052040415f8351004a00be06e8cc70f4500962ee802901060d441e582e10006083408080190406083c0828025057e0f2c17082a9070e160c2dd80e106ce010c022812101c500a6037809f000608341e582e1004a0aa41c381b1047a138c01080ff027204d40d640258c7e0076188831b0049006603781110316027a001c06f0796000c12f8c9f01a204440c582a30bd617a402680dd07120592001c0190052000a00cc06f012201fc1ab8e51013e094c2dc827d03f2011c34f4003879621dc0378105070e000c1a8809f0b2206c40ed861109c600641268149027e05a404081508033037c0c081ac800709941c3839100de1cac00e8d6d03d6008411e8003013a0564026822b014236bc122400387221cac1338265070e0f2c08087a50b06000c2fc860903a60062014c5eb0be6016415380dd004f14140ac402581ba061c0c781cf09c500662d5859d193e17342fa4017828e188416384b30239004e3e38193073e054a007c017031a06cc007804f076e0ccc00981590032009407e8029004e05ba014c39f076e002c0a0808905620f6c3688c7d046e022c6a382091a85009e54081ba804b0edc0988e15012e05bc0dd80a50352014436986f101a6058c0a0401980260564007804f03660ccc00b818d00e60d8c01280fd003201a401381a900f60314159808b00a605ba013c07302b232dc715816f1a62043200cc0ad037606a430881db01a616cc2018c4719ce3102009c00f009e06cc0098017031a0064039802501fa00a403485eb004d00a6127808b0382350c0d48141024e14b40254027836601cc15e839b01220ccc1db8533015a034c0d4861103b6135c01383db005205bc15780890b2e18646eb87490e961aec35b8a49027607ec0eb81b701b100a604883b10172194c10281ad01c217cc2f880fb01fe060c030402789ae14cc15e8333076e1b4436986d50d761adc32b87cb027617fc31780ed03ae16c430c82570b2e19140fd8ca907060bf41f081270971009603982bd009e0ccc1db81a3009a10c42998025011602243a685dd0da231f435d855b017e08bc0df40198122013c0d9833306ba006407e802f04a6096c01385ed01161d34369867d005205bc0ee8078805f07840b7804f03660ccc00c80fd005307cc0dd402781ae16d200cc35d012200a2009c00f002e0634009801903661eec034861b01ae022c099840b0d0e1c1c0134029812e00ba00cc019012e08fc014402f8176138c54640298032025c0d48c8509fe06ec0e2821301a61ebc2018bb48033013c07e801901160e7c04481b3076e00a40ac8091005e02fc018816f04ba0abc111812a80630d742bb840100d61652017c1b3011200a40ac835d012206540a08237018e1a2c017816f0aee042c0f28ca901a60ccc2088b87163a10bc5c2402f855e29cc02d4029873e05340f686d08033022402781b31a8e350c67f82f70b6a02fc06581270b9e18643a38a29039205640e282288027003c02781b3002e0634039809b003201a400987bb011210c4012c0fd057a013c1db808b0cfe06a42998141046e009434386bf05fa0bfc0938816804b13840ca82bd07360edc11b80c70a621a14344868718fa196435f86d1024a0a1c146865109f6116420a82068027013c04d81b30a661eec0448025015a004c65480c10026024405681db0c22034c12580f080270244009808b032e01cc1cd83b7005200bc0b7825d055e01cc15e80d3015a06a430881db09ae2bc460c8c390ca2199c0bf874b03ae2e7412b82fb0c6100be1d88a35017202540dd81a903b606b410280d309ae060c1104029815a0302012c089009e06cc0ac8363087d00660d9800f009e005c0c68495009a01cc15e839b076e093c0458053038205bc0d4861103b605040dd851b08ba14b422180d701120abc12e8aef15e21c52007c1b3002e06346e5816f0e7e01cc00c80690c36191c6de8159004a1af436186b70e16029c0ed81df001e022c0998027805e034a007c0fd032a36f40ac81b3057a372c0b783c71ae2003c1c383590112071410883bd13220ab456b402582b206cc30d87650062022c04483c7066a35c200cc017031a1cfc6a6835f004a1a8c32380190c320f24155401980e606cc6e5816f02b207641d080270d7a1adc05381db037600640ef80a901f900660ac8dcb02de035400c402782b206cc018801980320222012c017031a06cc39f80731b9605bc6a6835f02b207640b8808b077e0cb415e83a10d721afc05382d50c0a076c07684e108c20fbc24684ff00ce191c013803105fe0c04012808903f6049c1538d691bb1009e3158c0e804b0d7c0ac832d057a00c41808089024e370c0668189070a07c200bc027009e00940458029006e005c07e839f036601a40968331076e0bdc34d81410c32022403e815900aa03bc18080730576018c0b7804903c20eb4381807480c706cc1db8331055e015e0b581ba80ab04b4361870b00930514069401780d2057c031816f0092034c2668141082e0bdc00b8d4305a230c2024c04f055e035c04440378366009c0278331004a022c0af803708d20fec044804900aa05640e2821106c210a202ac04908d20154065836500ae198c30880f680af) (q (ReplayFast.packedGroup 5 0x4c007401b821205b200ac01b002a063200dc01b004a057c6a1801f05ee006c18a81fd042a139c14b81db0c220c5c622401f9a8e036c00f4025800a003a00fc21f1a8e350c00a80d700a60bc42f885f3021e13ac69080210062103402484130b02103c53e803f01ce059a00ac53707aa06743308e3b1a86351c0308137019607ac02980430ea6143453380150082076c271840d003d006e1f886470a6e0674291801a803f007c0128b5500a22d72012c05b00ee313a00fcc5518c201545b140138f0e1c5a002c0fd0016013c330800d0026007c0a08005073e0f7c3688c7d046e022200fc00b0cc2022a009c04f001a03f40dd801301121d840b74013801a013c009801781120ac40ac40138016012c00583570122013c02387170a66005c2ea802a801b12b4001800b801a035c00581fd095a004c01281bd003e0632012c5dd016601745e8861f06d61a9c1018e3104ce15e411c85f50afe047a005c1fd001a12b40058025031a035c07e81bd03fa1e6400fc08b003e01a2012c0b300ba2f445e1861f06220d3c0a18bbb02b208741138a2b175d00360fe80fd001a019c0278089031a01cc6a18e41024e01a401286790daa0582033c04f001a001400980670111015e017823a801b03f4006804f02de022415783b900ad0036027808901fa0e7c1dc818d001a019e121808a801b0ee4006848103510186038806d016d014e05e82f680530d4c1018028809b01345948b2d00a62caa026c04d17ae01545ef404d80c201d45e940198782006201ec1c902ca07240da401b9a8633fc17b8d470086006a01ac159001e05f40c280a300ce003c1a88085030a0134035861103b631ac01e8079000600d2035c00f06a202141aa8181025e027c0e58d0e80cf003c1aa8351030201ac033812f034e07ac02380af1a1d01ae0358067037101e66068c21043a30e203bc43901a501d621d80d280d7135c06940678996034a031c4bf01a5018621a80d280b710cc0694055885e034a029c42d01a5014621580d2809b16cc069404b86ae02c2024c5850409011e1eb804c808712ac07440378a66045a018c0d30436339c105402f882e034a014c3cb10490096267873c804701dc06940218232034a00ec40301a5006607a8224800701bc1e58003041e080c1068019004a17c42f585f305c200a404f819b003a0aa41658391070e06c4308823d0042103c07f891f0b0e15a200ec06f003200a404f83cb004a17ac17085f30be2000c1068203041e036c14e801d1c5633a4308850709fe142434781af0046170c32787d480530f2c01285eb05c217c400c8003041a080c1078101057e0d44041802f0052) (ReplayFast.packedGroup 4 0x17cc01340038022001c001402587a6177417081cf0206044c001c085002d00062ee83d30026007c01d82470be20c64321863f0a0e13fc00c85790af615f424880010006143200cc3d30bba0b8400980931bd615b406d86630031000600f803b0bba0f4c0098001070e024c2b68545003301bc00640019b6a0f4c2ee85f10c8613fc283801f0632006431f85ef00020a9c06e804c80031714000803b0bba0f4c01282e50ad90096009826709d21222005c005034204f407581a508860f0429881bf0d12196422a800b0eee00bc0cf401f9b96009451a8012803b13a401c8b9e800b0cbc009805f000900662108d150b3e0b7a00bc5dd07a60b841718366802b024401a401380260054007801d0032022c0d4806907ae00142ab80b9003e130400b837701c205040dd85f10d3a01242718056802f0f5c0c681fd01f22a540398c7d010e1b4400b836c803f003c0a080b3003a0054009801907ae001405c80690352022c260801f031a04c41bb81db0c2203846ac84e3005e318200fc3bb05061664076861902b6023a00ec013002a05bc04581a900d2006400f81bb0282018c017801d09c630bc30a8c30803301a4045800f009e06f463c806f1462383c0398089031a006407e401f8776003c15782b30112056402c818d01f2166422480728027))) (q (ReplayFast.packedGroup 3 0x177400082a50032083c00740018bba004c1c38d2300020034290810707c100062ee83d3002200042f982408003007c06b83871a46004401b83d3003a004c2ee82e100020e442a4803d0362009400d8015020a000c0048701002e17d400386390b5e0a7407080450099001e32285ab000d00262a4800902ba1f0c20884650042122c27f8546803706c400f8023001200b43c981f5177a011c00d4023830e1c040f5401d807a06340f1815706d20072008c5dd0022009c1c38d230045009e06e8064804707540c68369164e008c0ac4011870e00042ee83d30026007c0d88003042e0a9c06e80070bea0c640aa863e800f) (q (ReplayFast.packedGroup 1 0x1b44373808a8007383c007806f000a022c0dd80fd0a3e31e470f8089031a0504019800a8003004c2ee8001001e00a471886a7001a036c064400187a6) (ReplayFast.packedGroup 0 0x1f000600040a0816f009e022400787c1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21171 : (runProg 6 (evenMask 217) (s21171,get4 s21171 0) p21171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 57] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h60 h62 h64 h72 h80 h88 h103 h104 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u72 Z2072 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2075 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2076 72) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s21171 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4687 u62 62) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z960,(R Z5768 u100 100),Z960,Z960⟩,⟨Z1712,(R Z7505 u88 88),Z1712,Z1712⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z166 u8 8),Z5096,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1145 u88 88),Z6170,(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2159,Z3458⟩,⟨⟨Z488,(R Z5279 u102 102),Z488,Z488⟩,⟨Z1383,Z6546,Z1383,Z1383⟩,(R u109 Z2314 109),Z3715⟩,⟨⟨Z605,(R Z5516 u112 112),Z605,Z605⟩,⟨(R u29 Z1483 29),(R (R Z7077 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2556 113),(R Z4234 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4950 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z993,(R (R (R Z5845 u62 62) u112 112) u126 126),Z993,Z993⟩,⟨(R (R Z1812 u100 100) u103 103),Z7615,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,Z3041⟩,⟨⟨(R u65 Z233 65),Z5141,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1193,Z6278,Z1193,Z1193⟩,Z2212,Z3506⟩,⟨⟨Z507,(R (R Z5338 u62 62) u126 126),Z507,Z507⟩,⟨Z1409,(R (R Z6779 u16 16) u80 80),Z1409,Z1409⟩,(R u109 Z2362 109),Z3762⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5590 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),(R Z7382 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2605 113),(R Z4336 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5005,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1009,Z6010,Z1009,Z1009⟩,⟨Z1842,Z7694,Z1842,Z1842⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z314,Z5196,Z314,Z314⟩,⟨(R u93 Z1286 93),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u60 Z2245 60),Z3577⟩,⟨⟨Z545,(R (R Z5406 u62 62) u126 126),Z545,Z545⟩,⟨(R u60 Z1428 60),(R Z6819 u88 88),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3823⟩,⟨⟨(R Z771 u80 80),(R Z5638 u112 112),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1567 29),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2719 113),(R (R Z4416 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5057,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),Z6086,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2110 109),Z7779,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3353⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z5239 u103 103),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1347,Z6434,Z1347,Z1347⟩,Z2272,Z3635⟩,⟨⟨Z567,(R (R Z5462 u62 62) u126 126),Z567,Z567⟩,⟨Z1460,Z6863,Z1460,Z1460⟩,(R u113 Z2521 113),(R Z4088 u102 102)⟩,⟨⟨Z920,(R Z5710 u100 100),Z920,Z920⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z7458 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u120 Z2867 120),(R (R Z4602 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4704 u62 62) u112 112) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R (R (R Z5777 u62 62) u100 100) u126 126),Z970,Z970⟩,⟨Z1736,Z7546,Z1736,Z1736⟩,Z2982⟩,⟨⟨Z175,(R Z5105 u100 100),Z175,Z175⟩,⟨Z1151,Z6190,Z1151,Z1151⟩,Z2183,Z3464⟩,⟨⟨Z495,Z5292,Z495,Z495⟩,⟨Z1389,Z6578,Z1389,Z1389⟩,(R u109 Z2319 109),Z3721⟩,⟨⟨(R Z613 u80 80),Z5536,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1487 93),Z7152,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2575,Z4256⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4960,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z997,Z5935,Z997,Z997⟩,⟨(R Z1817 u103 103),(R Z7638 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z3049 u124 124)⟩,⟨⟨Z267,(R (R Z5149 u100 100) u103 103),Z267,Z267⟩,⟨(R Z1198 u88 88),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2225,Z3540⟩,⟨⟨Z518,(R Z5358 u112 112),Z518,Z518⟩,⟨Z1415,(R (R Z6783 u16 16) u80 80),Z1415,Z1415⟩,(R u45 Z2384 45),Z3793⟩,⟨⟨(R Z695 u16 16),Z5602,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z7400 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2615 113),(R (R Z4361 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5016 u100 100) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z6038,Z1023,Z1023⟩,⟨Z1931,(R Z7731 u64 64),Z1931,Z1931⟩,Z3317⟩,⟨⟨(R Z323 u8 8),Z5209,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1299 93),Z6362,(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2249,Z3591⟩,⟨⟨Z550,(R Z5422 u102 102),Z550,Z550⟩,⟨(R u60 Z1432 60),(R Z6826 u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2506 113),Z3858⟩,⟨⟨Z776,(R Z5654 u102 102),Z776,Z776⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z7438 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u120 Z2764 120),(R (R Z4464 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5062,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1091,Z6106,Z1091,Z1091⟩,⟨(R u109 Z2122 109),Z7819,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3375⟩,⟨⟨(R u65 Z447 65),Z5247,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,(R Z6470 u88 88),Z1355,Z1355⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),Z3645⟩,⟨⟨Z575,(R (R Z5473 u102 102) u103 103),Z575,Z575⟩,⟨(R Z1464 u124 124),(R Z6882 u64 64),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u49 Z2526 49),(R (R Z4115 u62 62) u126 126)⟩,⟨⟨Z925,(R Z5719 u102 102),Z925,Z925⟩,⟨(R Z1654 u88 88),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u120 (R u104 Z2872 104) 120),(R (R (R Z4615 u62 62) u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4919 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,(R (R (R Z5800 u62 62) u102 102) u126 126),Z983,Z983⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z7556 u64 64),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u72 Z184 72),(R (R Z5113 u62 62) u126 126),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1160,Z6210,Z1160,Z1160⟩,Z2187,Z3489⟩,⟨⟨Z499,(R (R (R Z5305 u62 62) u112 112) u126 126),Z499,Z499⟩,⟨Z1395,Z6658,Z1395,Z1395⟩,(R (R u109 Z2328 109) u125 125),Z3737⟩,⟨⟨(R Z617 u80 80),(R Z5560 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z7195 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2586 49),Z4314⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4979,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1001,(R (R Z5970 u16 16) u80 80),Z1001,Z1001⟩,⟨Z1826,(R Z7653 u88 88),Z1826,Z1826⟩,(R u60 Z3076 60)⟩,⟨⟨(R u72 Z276 72),(R Z5159 u102 102),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1206,(R (R Z6314 u16 16) u80 80),Z1206,Z1206⟩,Z2237,Z3547⟩,⟨⟨Z528,(R (R Z5377 u100 100) u112 112),Z528,Z528⟩,⟨Z1419,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1419,Z1419⟩,(R u45 Z2397 45),Z3810⟩,⟨⟨(R Z720 u80 80),(R (R (R Z5615 u62 62) u100 100) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2628,Z4370⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5030 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1035,Z6050,Z1035,Z1035⟩,⟨(R Z1948 u40 40),(R Z7740 u64 64),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3323⟩,⟨⟨(R u72 Z332 72),Z5216,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1322,Z6386,Z1322,Z1322⟩,Z2253,Z3614⟩,⟨⟨Z557,(R Z5434 u102 102),Z557,Z557⟩,⟨Z1442,Z6841,Z1442,Z1442⟩,(R u113 Z2511 113),Z3863⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5670 u62 62) u100 100) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R Z2809 u56 56) u63 63),(R (R Z4546 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5067,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1111,(R Z6122 u88 88),Z1111,Z1111⟩,⟨Z2144,(R Z7829 u64 64),Z2144,Z2144⟩,Z3412⟩,⟨⟨Z465,(R Z5258 u100 100),Z465,Z465⟩,⟨Z1359,(R Z6483 u88 88),Z1359,Z1359⟩,(R u45 Z2299 45),Z3672⟩,⟨⟨Z585,(R (R (R Z5486 u62 62) u103 103) u126 126),Z585,Z585⟩,⟨(R u29 Z1470 29),(R (R Z6939 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2531 49),(R Z4152 u100 100)⟩,⟨⟨Z930,Z5732,Z930,Z930⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u120 (R u104 Z2880 104) 120),(R (R (R Z4642 u62 62) u103 103) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4935 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z988,(R (R (R Z5826 u62 62) u103 103) u126 126),Z988,Z988⟩,⟨Z1782,(R Z7575 u88 88),Z1782,Z1782⟩,Z2999⟩,⟨⟨Z218,(R Z5129 u102 102),Z218,Z218⟩,⟨Z1172,(R Z6246 u88 88),Z1172,Z1172⟩,Z2204,Z3498⟩,⟨⟨Z503,(R Z5319 u103 103),Z503,Z503⟩,⟨Z1404,Z6682,Z1404,Z1404⟩,(R u45 Z2333 45),Z3758⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z5579 u62 62) u112 112) u126 126),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1500,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1500,Z1500⟩,(R u49 Z2591 49),Z4328⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4992 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,Z5986,Z1005,Z1005⟩,⟨Z1833,(R Z7670 u88 88),Z1833,Z1833⟩,(R u127 Z3243 127)⟩,⟨⟨(R u72 Z287 72),(R (R Z5176 u62 62) u126 126),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z6331 u16 16) u80 80),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2241,Z3566⟩,⟨⟨Z541,(R (R (R Z5395 u62 62) u103 103) u126 126),Z541,Z541⟩,⟨(R u60 Z1423 60),(R Z6805 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R (R Z2456 u40 40) u64 64),Z3817⟩,⟨⟨(R Z745 u16 16),(R Z5626 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z7418 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u120 Z2667 120),(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5040 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1040 u88 88),Z6066,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2003,(R Z7758 u64 64),Z2003,Z2003⟩,Z3335⟩,⟨⟨(R u72 Z380 72),(R (R Z5233 u62 62) u126 126),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1330,Z6410,Z1330,Z1330⟩,(R u60 Z2258 60),Z3618⟩,⟨⟨Z562,(R Z5445 u102 102),Z562,Z562⟩,⟨Z1450,Z6849,Z1450,Z1450⟩,(R u113 Z2515 113),Z3875⟩,⟨⟨Z894,(R (R Z5691 u62 62) u126 126),Z894,Z894⟩,⟨(R Z1627 u16 16),(R (R Z7450 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u127 (R u120 Z2818 120) 127),(R Z4564 u100 100)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5080 u103 103),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1140,Z6142,Z1140,Z1140⟩,Z2152,Z3434⟩,⟨⟨Z475,(R (R Z5266 u62 62) u126 126),Z475,Z475⟩,⟨Z1374,Z6514,Z1374,Z1374⟩,(R u45 Z2306 45),Z3684⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5501 u62 62) u112 112) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1474 29),(R Z6975 u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2552 113),(R (R Z4184 u62 62) u126 126)⟩,⟨⟨Z934,(R (R (R Z5745 u62 62) u112 112) u126 126),Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7494,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2921 113),(R (R Z4666 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4688 u62 62) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z967,(R (R Z5769 u100 100) u112 112),Z967,Z967⟩,⟨Z1723,(R Z7509 u88 88),Z1723,Z1723⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z167 u8 8),(R (R Z5100 u62 62) u126 126),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1147 u88 88),Z6178,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2160,Z3460⟩,⟨⟨Z489,(R (R (R Z5283 u62 62) u102 102) u126 126),Z489,Z489⟩,⟨Z1384,Z6550,Z1384,Z1384⟩,(R u109 Z2315 109),Z3716⟩,⟨⟨Z607,(R (R Z5519 u62 62) u126 126),Z607,Z607⟩,⟨(R u93 Z1484 93),(R Z7107 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2557 113),(R (R Z4247 u62 62) u126 126)⟩⟩,⟨⟨⟨Z35,Z4952,Z35,Z35⟩,⟨Z994,(R (R (R Z5855 u62 62) u112 112) u126 126),Z994,Z994⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z7617 u64 64),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u127 Z3042 127)⟩,⟨⟨Z244,Z5142,Z244,Z244⟩,⟨(R Z1195 u88 88),(R (R Z6294 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2214,Z3530⟩,⟨⟨Z509,Z5340,Z509,Z509⟩,⟨Z1412,(R (R Z6780 u16 16) u80 80),Z1412,Z1412⟩,(R (R (R Z2381 u102 102) u112 112) u126 126),Z3763⟩,⟨⟨Z671,(R (R Z5596 u62 62) u126 126),Z671,Z671⟩,⟨(R u29 Z1506 29),(R Z7394 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2612 113),(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5006,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1017,Z6014,Z1017,Z1017⟩,⟨(R u45 Z1873 45),Z7712,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z315,Z5197,Z315,Z315⟩,⟨(R u93 Z1287 93),Z6350,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2246,Z3578⟩,⟨⟨Z546,(R (R (R Z5410 u62 62) u112 112) u126 126),Z546,Z546⟩,⟨(R u60 Z1429 60),(R Z6820 u88 88),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3825⟩,⟨⟨(R Z772 u80 80),(R (R Z5641 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2731 u125 125),(R Z4432 u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5058,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),Z6090,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2115 109),(R Z7781 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3357⟩,⟨⟨(R u1 Z408 1),Z5241,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,(R Z6450 u88 88),Z1348,Z1348⟩,(R (R (R Z2289 u100 100) u112 112) u124 124),Z3639⟩,⟨⟨Z568,(R (R Z5464 u100 100) u102 102),Z568,Z568⟩,⟨(R Z1461 u124 124),Z6866,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u49 Z2523 49),(R Z4092 u103 103)⟩,⟨⟨Z921,(R Z5711 u100 100),Z921,Z921⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u120 Z2868 120),(R (R Z4604 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4907,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,(R (R (R (R Z5781 u62 62) u100 100) u112 112) u126 126),Z971,Z971⟩,⟨Z1737,Z7547,Z1737,Z1737⟩,Z2992⟩,⟨⟨(R u72 Z178 72),(R Z5106 u102 102),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1154,Z6194,Z1154,Z1154⟩,Z2184,Z3465⟩,⟨⟨Z496,(R (R Z5296 u62 62) u126 126),Z496,Z496⟩,⟨Z1390,Z6582,Z1390,Z1390⟩,(R u109 Z2321 109),Z3722⟩,⟨⟨(R Z614 u80 80),(R (R Z5540 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z7189 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2576 49),(R (R Z4306 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4964 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z998,Z5939,Z998,Z998⟩,⟨Z1820,(R (R Z7642 u64 64) u88 88),Z1820,Z1820⟩,(R u60 Z3055 60)⟩,⟨⟨(R Z268 u8 8),(R Z5151 u100 100),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1199 u88 88),(R (R Z6307 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2231,Z3542⟩,⟨⟨Z519,(R (R Z5361 u62 62) u126 126),Z519,Z519⟩,⟨Z1416,(R (R Z6784 u16 16) u80 80),Z1416,Z1416⟩,(R u45 Z2386 45),Z3794⟩,⟨⟨Z696,(R Z5603 u112 112),Z696,Z696⟩,⟨(R u93 Z1529 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2616 113),(R (R Z4362 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5021 u102 102) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1024,(R (R Z6042 u16 16) u80 80),Z1024,Z1024⟩,⟨Z1943,Z7734,Z1943,Z1943⟩,Z3318⟩,⟨⟨(R u72 Z328 72),Z5210,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1304,Z6366,Z1304,Z1304⟩,(R u60 Z2250 60),Z3593⟩,⟨⟨Z551,(R (R Z5429 u62 62) u126 126),Z551,Z551⟩,⟨(R u60 Z1433 60),(R (R Z6828 u64 64) u88 88),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u113 Z2508 113),Z3859⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5657,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z7439 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u120 Z2773 120),(R Z4484 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5063 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,(R (R Z6110 u16 16) u80 80),Z1095,Z1095⟩,⟨(R u109 Z2128 109),Z7820,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3378⟩,⟨⟨Z455,(R Z5249 u102 102),Z455,Z455⟩,⟨Z1356,(R Z6474 u88 88),Z1356,Z1356⟩,(R (R (R Z2294 u100 100) u112 112) u124 124),Z3649⟩,⟨⟨Z579,(R Z5474 u102 102),Z579,Z579⟩,⟨(R Z1465 u124 124),(R (R Z6932 u16 16) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u49 Z2528 49),(R (R Z4116 u62 62) u126 126)⟩,⟨⟨Z926,(R (R (R Z5723 u62 62) u102 102) u126 126),Z926,Z926⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7476 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u120 (R u104 Z2874 104) 120),(R (R (R Z4616 u62 62) u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4924,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,(R (R (R Z5805 u62 62) u102 102) u126 126),Z984,Z984⟩,⟨(R Z1762 u100 100),(R Z7565 u64 64),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z191 u100 100),(R Z5122 u112 112),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1167,Z6214,Z1167,Z1167⟩,Z2188,Z3491⟩,⟨⟨Z500,Z5313,Z500,Z500⟩,⟨Z1396,Z6666,Z1396,Z1396⟩,Z2329,Z3738⟩,⟨⟨Z618,(R (R (R Z5564 u62 62) u103 103) u126 126),Z618,Z618⟩,⟨(R u93 Z1494 93),(R (R Z7197 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2587 49),Z4316⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4980,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1002,Z5974,Z1002,Z1002⟩,⟨Z1827,(R Z7654 u88 88),Z1827,Z1827⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z281,(R (R (R Z5163 u62 62) u102 102) u126 126),Z281,Z281⟩,⟨Z1212,(R (R Z6315 u16 16) u80 80),Z1212,Z1212⟩,Z2238,Z3550⟩,⟨⟨Z531,(R (R (R Z5380 u62 62) u100 100) u126 126),Z531,Z531⟩,⟨(R u60 Z1420 60),Z6795,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u127 (R u109 Z2420 109) 127),Z3811⟩,⟨⟨(R Z721 u80 80),(R Z5619 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z7412 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u60 Z2648 60),Z4372⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5034 u62 62) u103 103) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1036 u88 88),(R Z6054 u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1996,Z7748,Z1996,Z1996⟩,Z3325⟩,⟨⟨(R u72 Z334 72),(R (R Z5220 u62 62) u126 126),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1327,Z6394,Z1327,Z1327⟩,(R u60 Z2254 60),Z3615⟩,⟨⟨Z559,Z5437,Z559,Z559⟩,⟨Z1444,Z6842,Z1444,Z1444⟩,(R u113 Z2512 113),Z3864⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5674 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z7444 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R Z2810 u56 56),(R (R Z4547 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5071 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,(R Z6123 u88 88),Z1114,Z1114⟩,⟨Z2145,(R Z7831 u64 64),Z2145,Z2145⟩,Z3417⟩,⟨⟨Z470,(R Z5259 u102 102),Z470,Z470⟩,⟨Z1360,Z6494,Z1360,Z1360⟩,(R u45 Z2300 45),Z3675⟩,⟨⟨(R Z586 u16 16),Z5488,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1471 29),(R (R Z6941 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u49 Z2532 49),(R Z4156 u102 102)⟩,⟨⟨Z931,(R (R Z5736 u62 62) u126 126),Z931,Z931⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u120 (R u104 Z2883 104) 120),(R (R (R Z4643 u62 62) u103 103) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4942 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,(R (R (R (R Z5830 u62 62) u103 103) u112 112) u126 126),Z989,Z989⟩,⟨Z1783,(R (R Z7577 u64 64) u88 88),Z1783,Z1783⟩,(R u60 Z3009 60)⟩,⟨⟨(R u65 Z221 65),(R (R Z5136 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1173,Z6254,Z1173,Z1173⟩,Z2209,Z3500⟩,⟨⟨Z504,(R Z5322 u112 112),Z504,Z504⟩,⟨Z1406,(R Z6686 u64 64),Z1406,Z1406⟩,(R u45 Z2334 45),Z3759⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5587,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),(R Z7331 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2602 113),(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4997 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1006,Z5990,Z1006,Z1006⟩,⟨Z1834,(R (R Z7672 u64 64) u88 88),Z1834,Z1834⟩,(R u127 Z3245 127)⟩,⟨⟨Z290,(R (R Z5181 u62 62) u126 126),Z290,Z290⟩,⟨Z1254,(R (R Z6334 u16 16) u80 80),Z1254,Z1254⟩,Z2242,Z3572⟩,⟨⟨Z542,(R Z5398 u112 112),Z542,Z542⟩,⟨Z1424,Z6811,Z1424,Z1424⟩,(R (R Z2457 u16 16) u40 40),Z3818⟩,⟨⟨(R Z746 u16 16),(R (R Z5627 u103 103) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2678 u100 100) u124 124),(R Z4402 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5042 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1041 u88 88),Z6074,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2083,(R Z7767 u64 64),Z2083,Z2083⟩,Z3339⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z5235,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1335,Z6414,Z1335,Z1335⟩,(R u60 Z2259 60),Z3619⟩,⟨⟨Z563,Z5448,Z563,Z563⟩,⟨Z1451,Z6850,Z1451,Z1451⟩,(R u113 Z2517 113),Z3881⟩,⟨⟨Z906,(R Z5693 u112 112),Z906,Z906⟩,⟨(R Z1628 u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u120 Z2820 120),(R (R (R Z4583 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5086 u62 62) u126 126),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1142 u88 88),Z6146,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2156,Z3451⟩,⟨⟨Z478,(R (R (R Z5275 u62 62) u100 100) u126 126),Z478,Z478⟩,⟨Z1380,Z6518,Z1380,Z1380⟩,(R u45 Z2309 45),Z3688⟩,⟨⟨Z593,Z5509,Z593,Z593⟩,⟨(R u29 Z1475 29),Z6987,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2553 113),Z4194⟩,⟨⟨Z936,(R (R (R Z5753 u100 100) u102 102) u103 103),Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7498,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2927 113),(R (R Z4667 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4702 u62 62) u112 112) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z968,(R (R (R Z5772 u62 62) u100 100) u126 126),Z968,Z968⟩,⟨Z1725,(R (R Z7511 u64 64) u88 88),Z1725,Z1725⟩,Z2946⟩,⟨⟨(R u72 Z172 72),Z5103,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1148,Z6182,Z1148,Z1148⟩,Z2162,Z3462⟩,⟨⟨Z491,(R Z5286 u103 103),Z491,Z491⟩,⟨Z1385,Z6554,Z1385,Z1385⟩,(R u109 Z2317 109),Z3718⟩,⟨⟨Z611,Z5525,Z611,Z611⟩,⟨(R u93 Z1485 93),Z7118,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2558 113),(R (R Z4248 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4957 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z995,Z5875,Z995,Z995⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z7622 u64 64),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u127 Z3043 127)⟩,⟨⟨Z247,(R (R Z5146 u62 62) u126 126),Z247,Z247⟩,⟨(R Z1196 u88 88),(R (R Z6295 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2223,Z3531⟩,⟨⟨Z510,(R Z5347 u112 112),Z510,Z510⟩,⟨Z1413,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1413,Z1413⟩,Z2382,Z3764⟩,⟨⟨(R Z693 u16 16),(R Z5598 u100 100),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z7398 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2613 113),(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5010 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1018,Z6030,Z1018,Z1018⟩,⟨(R u45 Z1886 45),Z7715,(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z317,Z5201,Z317,Z317⟩,⟨(R u93 Z1292 93),(R Z6354 u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2247,Z3579⟩,⟨⟨Z547,Z5418,Z547,Z547⟩,⟨Z1430,(R Z6822 u88 88),Z1430,Z1430⟩,(R u49 Z2498 49),Z3830⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5645 u62 62) u112 112) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z7434 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2734,(R (R Z4462 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5059,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z6094,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2116 109),(R Z7786 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3359⟩,⟨⟨(R u65 Z434 65),(R Z5242 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,(R Z6454 u88 88),Z1349,Z1349⟩,(R (R Z2290 u100 100) u112 112),Z3641⟩,⟨⟨Z569,(R (R Z5465 u100 100) u103 103),Z569,Z569⟩,⟨(R Z1462 u124 124),(R Z6868 u64 64),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u49 Z2524 49),Z4100⟩,⟨⟨Z922,(R (R (R Z5715 u62 62) u100 100) u126 126),Z922,Z922⟩,⟨Z1645,(R (R Z7468 u16 16) u80 80),Z1645,Z1645⟩,(R u120 (R u104 Z2869 104) 120),(R (R (R Z4613 u62 62) u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4911 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,(R (R Z5790 u102 102) u103 103),Z979,Z979⟩,⟨(R (R Z1759 u100 100) u102 102),Z7549,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u72 Z179 72),(R Z5107 u103 103),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1155,Z6198,Z1155,Z1155⟩,Z2185,Z3467⟩,⟨⟨Z497,(R Z5298 u112 112),Z497,Z497⟩,⟨Z1393,Z6586,Z1393,Z1393⟩,(R u109 Z2324 109),Z3733⟩,⟨⟨Z615,(R (R (R Z5549 u62 62) u100 100) u126 126),Z615,Z615⟩,⟨(R u93 Z1490 93),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2578 49),(R (R Z4307 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4969 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z999,Z5954,Z999,Z999⟩,⟨Z1821,(R Z7643 u88 88),Z1821,Z1821⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z270 u8 8),(R (R (R Z5155 u62 62) u100 100) u126 126),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1202,(R (R Z6310 u16 16) u80 80),Z1202,Z1202⟩,Z2235,Z3545⟩,⟨⟨Z522,(R Z5368 u112 112),Z522,Z522⟩,⟨(R u60 Z1417 60),(R (R Z6787 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 Z2393 45),Z3799⟩,⟨⟨(R Z718 u80 80),(R (R Z5606 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z7406 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2617 113),(R (R Z4363 u62 62) u126 126)⟩⟩,⟨⟨⟨Z87,(R Z5022 u102 102),Z87,Z87⟩,⟨Z1025,(R (R Z6043 u16 16) u80 80),Z1025,Z1025⟩,⟨(R Z1945 u40 40),Z7735,(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z3319⟩,⟨⟨(R u72 Z329 72),Z5211,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1307,Z6378,Z1307,Z1307⟩,Z2251,Z3595⟩,⟨⟨Z555,Z5431,Z555,Z555⟩,⟨Z1440,(R Z6838 u64 64),Z1440,Z1440⟩,(R u113 Z2509 113),Z3860⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5658 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z7440 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2785 u102 102) u126 126),(R (R Z4507 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5064 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,Z6114,Z1107,Z1107⟩,⟨Z2133,(R Z7822 u64 64),Z2133,Z2133⟩,Z3384⟩,⟨⟨Z459,(R Z5253 u112 112),Z459,Z459⟩,⟨Z1357,(R Z6478 u88 88),Z1357,Z1357⟩,(R u45 Z2297 45),Z3651⟩,⟨⟨Z580,(R Z5475 u102 102),Z580,Z580⟩,⟨(R u29 Z1468 29),(R (R Z6933 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2529 49),Z4136⟩,⟨⟨Z927,(R Z5726 u103 103),Z927,Z927⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u120 Z2877 120),(R Z4628 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4927 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,(R (R (R (R Z5809 u62 62) u102 102) u112 112) u126 126),Z985,Z985⟩,⟨Z1765,(R Z7567 u88 88),Z1765,Z1765⟩,(R Z2997 u126 126)⟩,⟨⟨(R u1 Z195 1),(R (R Z5125 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1169,Z6218,Z1169,Z1169⟩,Z2189,Z3495⟩,⟨⟨Z501,Z5315,Z501,Z501⟩,⟨Z1401,Z6674,Z1401,Z1401⟩,(R u45 Z2330 45),Z3739⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5570 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),(R (R Z7198 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2588 49),Z4318⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4989 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1003,Z5978,Z1003,Z1003⟩,⟨Z1828,(R Z7667 u88 88),Z1828,Z1828⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u72 Z284 72),(R Z5166 u103 103),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z6326 u16 16) u80 80),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2239,Z3551⟩,⟨⟨Z536,(R (R (R Z5388 u62 62) u102 102) u126 126),Z536,Z536⟩,⟨Z1421,Z6799,Z1421,Z1421⟩,(R u109 Z2421 109),Z3813⟩,⟨⟨Z722,(R (R Z5620 u102 102) u112 112),Z722,Z722⟩,⟨Z1553,(R (R Z7413 u16 16) u80 80),Z1553,Z1553⟩,(R Z2651 u56 56),(R Z4384 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5036,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1037 u88 88),Z6058,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1999 u40 40),Z7751,(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z3328⟩,⟨⟨Z340,(R Z5226 u102 102),Z340,Z340⟩,⟨Z1328,(R Z6402 u88 88),Z1328,Z1328⟩,Z2255,Z3616⟩,⟨⟨Z560,(R (R Z5441 u62 62) u126 126),Z560,Z560⟩,⟨Z1445,Z6845,Z1445,Z1445⟩,(R u113 Z2513 113),Z3866⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5678 u62 62) u102 102) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z7446 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u127 (R u120 Z2815 120) 127),(R (R Z4548 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,Z5073,Z141,Z141⟩,⟨Z1116,Z6130,Z1116,Z1116⟩,Z2150,Z3422⟩,⟨⟨Z471,(R Z5260 u103 103),Z471,Z471⟩,⟨Z1362,Z6498,Z1362,Z1362⟩,(R u45 Z2302 45),Z3680⟩,⟨⟨(R Z588 u16 16),(R (R Z5492 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1472 29),Z6948,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2550 113),(R (R Z4182 u62 62) u126 126)⟩,⟨⟨Z932,(R Z5738 u112 112),Z932,Z932⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u120 (R Z2888 u88 88) 120),(R (R (R Z4644 u62 62) u103 103) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4946,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,(R Z5838 u112 112),Z990,Z990⟩,⟨Z1788,(R Z7587 u64 64),Z1788,Z1788⟩,(R u127 Z3037 127)⟩,⟨⟨(R u65 Z227 65),(R Z5138 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1186,Z6258,Z1186,Z1186⟩,Z2210,Z3501⟩,⟨⟨Z505,(R (R Z5325 u62 62) u126 126),Z505,Z505⟩,⟨Z1407,Z6737,Z1407,Z1407⟩,(R u45 Z2336 45),Z3760⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5588 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),(R Z7340 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2603 113),(R Z4333 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5000 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1007,Z5994,Z1007,Z1007⟩,⟨Z1838,(R (R Z7677 u64 64) u88 88),Z1838,Z1838⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R Z298 u102 102),(R (R (R Z5185 u62 62) u112 112) u126 126),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u29 Z1255 29),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2243,Z3574⟩,⟨⟨Z543,(R (R Z5401 u62 62) u126 126),Z543,Z543⟩,⟨Z1425,Z6815,Z1425,Z1425⟩,(R (R Z2458 u16 16) u64 64),Z3820⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5630 u62 62) u103 103) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2682 49),(R (R Z4413 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5045 u62 62) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),Z6078,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2084 45),Z7776,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3351⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z5236,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1342,Z6426,Z1342,Z1342⟩,(R u60 Z2261 60),Z3620⟩,⟨⟨Z564,(R (R Z5452 u62 62) u126 126),Z564,Z564⟩,⟨Z1453,Z6853,Z1453,Z1453⟩,(R u113 Z2518 113),Z4066⟩,⟨⟨Z907,(R (R Z5696 u62 62) u126 126),Z907,Z907⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7454 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u127 (R u120 Z2822 120) 127),(R (R (R Z4584 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5093 u102 102),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1143 u88 88),Z6150,(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2157,Z3452⟩,⟨⟨Z483,(R (R Z5277 u102 102) u103 103),Z483,Z483⟩,⟨Z1381,Z6534,Z1381,Z1381⟩,(R u45 Z2312 45),Z3708⟩,⟨⟨Z599,(R Z5512 u102 102),Z599,Z599⟩,⟨(R u29 Z1476 29),Z7002,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2554 113),Z4196⟩,⟨⟨Z941,(R (R (R (R Z5759 u62 62) u100 100) u102 102) u126 126),Z941,Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7500 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2928 113),(R (R Z4668 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4703 u62 62) u112 112) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,(R (R Z5774 u100 100) u112 112),Z969,Z969⟩,⟨Z1735,Z7517,Z1735,Z1735⟩,(R u60 Z2962 60)⟩,⟨⟨(R u72 Z173 72),Z5104,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1149,(R Z6186 u88 88),Z1149,Z1149⟩,Z2182,Z3463⟩,⟨⟨Z492,(R (R (R Z5290 u62 62) u103 103) u126 126),Z492,Z492⟩,⟨Z1388,(R Z6566 u64 64),Z1388,Z1388⟩,(R u109 Z2318 109),Z3719⟩,⟨⟨(R Z612 u80 80),(R (R Z5530 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1486 93),Z7119,(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2574,Z4254⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4958 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z996,Z5919,Z996,Z996⟩,⟨(R Z1815 u100 100),(R Z7631 u64 64),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z3044 127)⟩,⟨⟨Z255,(R (R Z5148 u100 100) u102 102),Z255,Z255⟩,⟨(R Z1197 u88 88),(R (R Z6298 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2224,Z3536⟩,⟨⟨Z512,(R (R Z5350 u62 62) u126 126),Z512,Z512⟩,⟨Z1414,(R (R Z6782 u16 16) u80 80),Z1414,Z1414⟩,(R u45 Z2383 45),Z3765⟩,⟨⟨(R Z694 u16 16),Z5601,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2614 113),(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5014 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1019,Z6034,Z1019,Z1019⟩,⟨(R (R Z1920 u102 102) u103 103),Z7720,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨Z320,(R (R Z5206 u62 62) u126 126),Z320,Z320⟩,⟨(R u93 Z1293 93),Z6358,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u60 Z2248 60),Z3589⟩,⟨⟨Z548,(R Z5421 u100 100),Z548,Z548⟩,⟨(R u60 Z1431 60),(R Z6823 u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u49 Z2505 49),Z3854⟩,⟨⟨(R Z774 u80 80),(R Z5653 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z7435 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2757 u56 56),(R (R Z4463 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5061,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),(R Z6098 u64 64),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2121 109),Z7818,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3366⟩,⟨⟨(R u65 Z446 65),(R (R Z5245 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,(R Z6458 u88 88),Z1354,Z1354⟩,(R (R Z2291 u112 112) u124 124),Z3642⟩,⟨⟨Z573,(R (R (R Z5471 u62 62) u100 100) u126 126),Z573,Z573⟩,⟨(R Z1463 u124 124),(R Z6873 u64 64),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u49 Z2525 49),(R (R Z4114 u62 62) u126 126)⟩,⟨⟨Z923,(R Z5718 u102 102),Z923,Z923⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7471 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u120 Z2871 120),(R (R (R Z4614 u62 62) u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4913 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,(R (R (R (R Z5794 u62 62) u102 102) u103 103) u126 126),Z980,Z980⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z7551 u64 64),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z181,Z5109,Z181,Z181⟩,⟨Z1158,Z6206,Z1158,Z1158⟩,Z2186,Z3488⟩,⟨⟨Z498,(R (R Z5301 u62 62) u126 126),Z498,Z498⟩,⟨Z1394,Z6654,Z1394,Z1394⟩,(R u109 Z2326 109),Z3735⟩,⟨⟨(R Z616 u80 80),(R (R (R Z5557 u62 62) u102 102) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z7192 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2579 49),(R (R Z4308 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4977 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1000,Z5962,Z1000,Z1000⟩,⟨Z1822,(R Z7645 u88 88),Z1822,Z1822⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u72 Z275 72),(R (R Z5157 u102 102) u103 103),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1203,(R (R Z6311 u16 16) u80 80),Z1203,Z1203⟩,Z2236,Z3546⟩,⟨⟨Z525,(R (R Z5371 u62 62) u126 126),Z525,Z525⟩,⟨Z1418,(R (R Z6790 u16 16) u80 80),Z1418,Z1418⟩,(R u45 Z2395 45),Z3800⟩,⟨⟨(R Z719 u80 80),(R Z5610 u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1532 93),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2626,(R (R Z4364 u62 62) u126 126)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5027 u62 62) u102 102) u126 126),Z88,Z88⟩,⟨Z1031,Z6046,Z1031,Z1031⟩,⟨(R Z1946 u40 40),Z7738,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3320⟩,⟨⟨(R u72 Z331 72),(R Z5213 u102 102),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1321,Z6382,Z1321,Z1321⟩,(R u60 Z2252 60),Z3613⟩,⟨⟨Z556,Z5432,Z556,Z556⟩,⟨Z1441,Z6839,Z1441,Z1441⟩,(R u113 Z2510 113),Z3861⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5661 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7441 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,Z2787,(R (R Z4508 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5065 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,Z6118,Z1108,Z1108⟩,⟨Z2136,(R Z7826 u64 64),Z2136,Z2136⟩,Z3385⟩,⟨⟨Z460,(R (R Z5256 u62 62) u126 126),Z460,Z460⟩,⟨Z1358,(R Z6481 u88 88),Z1358,Z1358⟩,(R u45 Z2298 45),Z3656⟩,⟨⟨Z581,(R (R (R Z5479 u62 62) u102 102) u126 126),Z581,Z581⟩,⟨(R u29 Z1469 29),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2530 49),Z4138⟩,⟨⟨Z929,(R (R (R Z5730 u62 62) u103 103) u126 126),Z929,Z929⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z7480 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u120 (R u104 Z2878 104) 120),(R (R Z4630 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4932 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,(R (R (R Z5821 u62 62) u103 103) u126 126),Z986,Z986⟩,⟨Z1770,(R Z7571 u88 88),Z1770,Z1770⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u1 Z201 1),Z5127,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1171,Z6238,Z1171,Z1171⟩,Z2197,Z3496⟩,⟨⟨Z502,(R Z5318 u102 102),Z502,Z502⟩,⟨Z1402,Z6678,Z1402,Z1402⟩,(R u45 Z2331 45),Z3756⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5575 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7199 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u49 Z2589 49),Z4319⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4991,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1004,(R Z5982 u88 88),Z1004,Z1004⟩,⟨Z1832,(R Z7668 u88 88),Z1832,Z1832⟩,(R u127 Z3242 127)⟩,⟨⟨(R u72 Z285 72),(R (R (R Z5170 u62 62) u103 103) u126 126),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z6330 u16 16) u80 80),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2240,Z3564⟩,⟨⟨Z539,(R (R Z5392 u103 103) u112 112),Z539,Z539⟩,⟨(R u60 Z1422 60),Z6803,(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u127 (R u109 Z2424 109) 127),Z3816⟩,⟨⟨Z724,(R (R (R Z5623 u62 62) u102 102) u126 126),Z724,Z724⟩,⟨(R u29 Z1554 29),(R (R Z7417 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u120 Z2661 120),(R Z4388 u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5037 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1038 u88 88),Z6062,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2001 u40 40),(R Z7753 u64 64),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3333⟩,⟨⟨(R Z352 u103 103),(R Z5230 u112 112),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1329,(R Z6403 u88 88),Z1329,Z1329⟩,(R u60 Z2256 60),Z3617⟩,⟨⟨Z561,Z5443,Z561,Z561⟩,⟨Z1447,(R Z6847 u64 64),Z1447,Z1447⟩,(R u113 Z2514 113),Z3868⟩,⟨⟨Z883,(R (R (R Z5685 u62 62) u103 103) u126 126),Z883,Z883⟩,⟨Z1606,(R (R Z7447 u16 16) u80 80),Z1606,Z1606⟩,(R u120 Z2817 120),(R (R Z4556 u100 100) u102 102)⟩⟩,⟨⟨⟨Z161,Z5074,Z161,Z161⟩,⟨Z1127,Z6134,Z1127,Z1127⟩,Z2151,Z3432⟩,⟨⟨Z472,Z5262,Z472,Z472⟩,⟨Z1368,Z6510,Z1368,Z1368⟩,(R u45 Z2304 45),Z3682⟩,⟨⟨(R Z590 u16 16),(R (R Z5497 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1473 29),Z6952,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2551 113),(R (R Z4183 u62 62) u126 126)⟩,⟨⟨Z933,(R (R Z5741 u62 62) u126 126),Z933,Z933⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7490,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2893,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4947 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,(R (R Z5841 u62 62) u126 126),Z992,Z992⟩,⟨Z1789,Z7612,Z1789,Z1789⟩,(R u127 Z3038 127)⟩,⟨⟨(R u65 Z232 65),(R Z5140 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1190,Z6270,Z1190,Z1190⟩,Z2211,Z3505⟩,⟨⟨Z506,(R Z5330 u100 100),Z506,Z506⟩,⟨Z1408,(R (R Z6749 u16 16) u80 80),Z1408,Z1408⟩,(R u45 Z2338 45),Z3761⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5589 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),Z7346,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2604 113),(R Z4334 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5003 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1008,Z6006,Z1008,Z1008⟩,⟨(R Z1839 u40 40),(R (R Z7686 u64 64) u88 88),(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z300,Z5193,Z300,Z300⟩,⟨(R u93 Z1281 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2244,Z3575⟩,⟨⟨Z544,(R Z5403 u112 112),Z544,Z544⟩,⟨(R u60 Z1426 60),(R Z6817 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3821⟩,⟨⟨(R Z748 u16 16),(R (R Z5636 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2708 113),(R (R Z4414 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5049 u62 62) u112 112) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),Z6082,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2096 45),Z7777,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3352⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R Z5238 u102 102),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1344,Z6430,Z1344,Z1344⟩,(R u60 Z2262 60),Z3633⟩,⟨⟨Z565,(R Z5459 u112 112),Z565,Z565⟩,⟨Z1456,(R Z6855 u64 64),Z1456,Z1456⟩,(R u113 Z2519 113),Z4068⟩,⟨⟨Z908,(R (R (R Z5700 u62 62) u112 112) u126 126),Z908,Z908⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z7455 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u127 Z2831 127),(R Z4595 u102 102)⟩⟩,⟨⟨⟨Z165,(R Z5094 u103 103),Z165,Z165⟩,⟨(R Z1144 u88 88),Z6154,(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2158,Z3454⟩,⟨⟨Z486,(R Z5278 u102 102),Z486,Z486⟩,⟨Z1382,Z6542,Z1382,Z1382⟩,(R u109 Z2313 109),Z3710⟩,⟨⟨Z601,Z5515,Z601,Z601⟩,⟨(R u29 Z1477 29),Z7017,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2555 113),(R Z4224 u103 103)⟩,⟨⟨Z959,(R (R (R (R Z5766 u62 62) u100 100) u103 103) u126 126),Z959,Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7501 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2933 113),(R (R Z4686 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21171 ok21171)
