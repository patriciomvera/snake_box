import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s31775 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 352291) (lf 6641539521041959993372) (lf 352291) (lf 352291)) (node (lf 57730333745223) (lf 130851011411976) (lf 57730333745223) (lf 57730333745223)) (lf 128108474212521)) (node (node (lf 110512261111943) (lf 963864884029186092) (lf 110512261111943) (lf 110512261111943)) (node (lf 1044936279962452104) (lf 8855193846986918133790) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 53331750395977) (lf 101165002326036) (lf 53331750395977) (lf 53331750395977)) (lf 16443662515)) (node (node (lf 11745222795) (lf 6641530507245635469328) (lf 11745222795) (lf 11745222795)) (node (lf 101716973740197) (lf 1080956277062467624) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348809) (lf 7969741127546529169444) (lf 53332287348809) (lf 53332287348809)) (lf 3383707)) (node (node (lf 118208171548823) (lf 702645109854011416) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575901) (lf 900818886621462580) (lf 4362575901) (lf 4362575901)) (lf 1585320401323098192) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 1008885487810928656) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 7084324429206577840156) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107668906183) (lf 7969876220142187741192) (lf 128107668906183) (lf 128107668906183)) (lf 68727060930637)) (node (node (lf 7379454317793767399556) (lf 864790088998453300) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11068532865973856059428) (lf 8264925058224903012382) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15101206673) (lf 101166076067876) (lf 15101206673) (lf 15101206673)) (lf 16443547829)) (node (node (lf 79724190736521) (lf 9297870661063897497616) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424645268) (lf 9297969755648862617644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272217) (lf 118759604551736) (lf 15101272217) (lf 15101272217)) (lf 3522841)) (node (node (lf 48929945329673) (lf 6420223625954293252120) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091053) (lf 9298059838636526469184) (lf 16980091053) (lf 16980091053)) (lf 1892515) (lf 3244369))) (node (node (node (lf 11074183301) (lf 1008889885857439768) (lf 11074183301) (lf 11074183301)) (node (lf 127004935774343) (lf 7379508363183486566428) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535388872717) (lf 78074720927756) (lf 44535388872717) (lf 44535388872717)) (lf 1135039063399415980)) (node (node (lf 81000834017446539126980612) (lf 963880277192015939) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 7896107270340352737310) (lf 1433647) (lf 1433647)) (node (lf 14161584277) (lf 1949806) (lf 14161584277) (lf 14161584277)) (lf 1711436585663037532)) (node (node (lf 1220629) (lf 7084333429808762830864) (lf 1220629) (lf 1220629)) (node (lf 466985) (lf 8855401020266358947884) (lf 466985) (lf 466985)) (node (lf 1810525) (lf 7969885260326791331908) (lf 1810525) (lf 1810525)) (lf 3162407)) (node (node (lf 972861642219094152) (lf 7379481339386699038744) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 581699) (lf 8855401035659521736776) (lf 581699) (lf 581699)) (lf 15906676933) (lf 3490145))) (node (node (node (lf 13355835527) (lf 810734798842003486) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 963856087936237596) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040845521) (lf 129751768203276) (lf 16040845521) (lf 16040845521)) (lf 62129856946281)) (node (node (lf 25839664226311) (lf 5829855753602429288464) (lf 25839664226311) (lf 25839664226311)) (node (lf 434227) (lf 7379481348182792060968) (lf 434227) (lf 434227)) (node (lf 1761367) (lf 118760544075846) (lf 1761367) (lf 1761367)) (lf 16175079617)) (node (node (lf 12147957909) (lf 900799095412162576) (lf 12147957909) (lf 12147957909)) (node (lf 105565532782744) (lf 8265042160611307880494) (lf 105565532782744) (lf 105565532782744)) (node (lf 6510338079) (lf 8707836094666878156880) (lf 6510338079) (lf 6510338079)) (lf 3408183)) (node (node (lf 120958896808076) (lf 7896107267041817853976) (lf 120958896808076) (lf 120958896808076)) (node (lf 12027736542807803314182) (lf 78074452492296) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040911047) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 7895918118056491204636) (lf 1400995) (lf 1400995)) (node (lf 44535120437257) (lf 8707610875103090622472) (lf 44535120437257) (lf 44535120437257)) (lf 1049465172316979368)) (node (node (lf 92919001325701) (lf 1008913530458210348) (lf 92919001325701) (lf 92919001325701)) (node (lf 7181017131) (lf 7084324430306089467934) (lf 7181017131) (lf 7181017131)) (node (lf 53331750395921) (lf 130851816718356) (lf 53331750395921) (lf 53331750395921)) (lf 2007157)) (node (node (lf 11745353871) (lf 8264843985735028801552) (lf 11745353871) (lf 11745353871)) (node (lf 103916265447589) (lf 9298167911833444024360) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401625) (lf 127554355527716) (lf 5973401625) (lf 5973401625)) (lf 3244303)) (node (node (lf 711652314142883974) (lf 9297861658262689251352) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8389107765) (lf 1008905279020564532) (lf 8389107765) (lf 8389107765)) (lf 15101305041) (lf 3162439))) (node (node (node (lf 1409392645) (lf 702645109250031640) (lf 1409392645) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 8264916049926136627228) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107668971721) (lf 7969885227341442498568) (lf 128107668971721) (lf 128107668971721)) (lf 68726792233005)) (node (node (lf 13624254603) (lf 963869282075697204) (lf 13624254603) (lf 13624254603)) (node (lf 11068532865973856010252) (lf 7379508364282998194206) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 132506252353681) (lf 1359910) (lf 132506252353681) (lf 132506252353681)) (lf 16242229462)) (node (node (lf 936828446616682632) (lf 756683907336044560) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 170428060811302) (lf 8265006130714777223212) (lf 170428060811302) (lf 170428060811302)) (node (lf 778333) (lf 114362363281476) (lf 778333) (lf 778333)) (lf 3473693)) (node (node (lf 10330573028832560988168) (lf 8264898033328603856920) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819226783) (lf 1135012667535753280) (lf 12819226783) (lf 12819226783)) (lf 8929278100447367282850) (lf 3490135))) (node (node (node (lf 1006706695) (lf 711654507528044572) (lf 1006706695) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 9297969746852769595420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939109294114947140) (lf 107761535320076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7584210991)) (node (node (lf 86321394720901) (lf 117653516156995) (lf 86321394720901) (lf 86321394720901)) (node (lf 1360112928808026126) (lf 963857187447865374) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 16443449541) (lf 114361557975096) (lf 16443449541) (lf 16443449541)) (lf 14020088509751603462204)) (node (node (lf 10182836929063844724740) (lf 9297942718657935556624) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4362543157) (lf 7084360467899201519662) (lf 4362543157) (lf 4362543157)) (node (lf 8389369933) (lf 8560226106682844512324) (lf 8389369933) (lf 8389369933)) (lf 3457321)) (node (node (lf 972878684850651272) (lf 8855220865286147522584) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1630403) (lf 1008923970718318668) (lf 1630403) (lf 1630403)) (lf 15369543845) (lf 3195235))) (node (node (node (lf 7305658333200028598407) (lf 963857187447791646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 8265105201110486532124) (lf 101716168335525) (lf 101716168335525)) (node (lf 13624729743) (lf 81373390077966) (lf 13624729743) (lf 13624729743)) (lf 1657386792662138960)) (node (node (lf 9961448974183116652550) (lf 6641512492847125954576) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170899) (lf 7379508369780556333096) (lf 12148170899) (lf 12148170899)) (node (lf 12617996332616565440534) (lf 127557308317776) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 138554573062336)) (node (node (lf 12147925125) (lf 1008885487811264528) (lf 12147925125) (lf 12147925125)) (node (lf 417835) (lf 1008901980485681198) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 8707908156658962727000) (lf 15101321431) (lf 15101321431)) (lf 3359035)) (node (node (lf 1288081172555022350) (lf 1008889885857775640) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 118210990497927) (lf 8707529810309797806088) (lf 118210990497927) (lf 118210990497927)) (lf 15503777959) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 711647910458277904) (lf 1138823) (lf 1138823)) (node (lf 55528894341157) (lf 6346436651858344083484) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333810761) (lf 114358336749576) (lf 57730333810761) (lf 57730333810761)) (lf 16040960235)) (node (node (lf 110511187435657) (lf 864786790463569966) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745452171) (lf 8264916051025648255006) (lf 11745452171) (lf 11745452171)) (node (lf 62127843385361) (lf 8707908119275567382548) (lf 62127843385361) (lf 62127843385361)) (lf 8389566517)) (node (node (lf 44531361898509) (lf 6346391609265000529936) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025301) (lf 7895990184446622285868) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973286937) (lf 101166210285606) (lf 5973286937) (lf 5973286937)) (lf 3490065)) (node (node (lf 963857191810515078) (lf 6641539518842936737816) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953559221) (lf 8855401024664405458996) (lf 12953559221) (lf 12953559221)) (lf 106994141370981130044981282) (lf 3490121))) (node (node (node (lf 4630814725) (lf 783709901133471768) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 7084333436405832597532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8560226109437932765320) (lf 8560226073697495678984) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507057873069)) (node (node (lf 1155085) (lf 105558217089088) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 9297969747952281223198) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728659) (lf 127554489745446) (lf 1728659) (lf 1728659)) (lf 7852466233)) (node (node (lf 1543675923) (lf 6641602564839673528336) (lf 1543675923) (lf 1543675923)) (node (lf 4362543157) (lf 7896107278036934131756) (lf 4362543157) (lf 4362543157)) (node (lf 1558297154291384394) (lf 129756331606096) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3408159)) (node (node (lf 101715094462601) (lf 6641602569237720039448) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223011896) (lf 8855446067257749012544) (lf 175926223011896) (lf 175926223011896)) (lf 7315693605) (lf 3473755))) (node (node (node (lf 2617434119) (lf 900805692213452828) (lf 2617434119) (lf 2617434119)) (node (lf 31338833174565) (lf 8265006121918684200988) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939107644646129676) (lf 129751768203276) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 132507192090799)) (node (node (lf 6346382602072256233604) (lf 138546787221571) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131404458746023) (lf 8265105202209998159902) (lf 131404458746023) (lf 131404458746023)) (node (lf 14832672917) (lf 130854232637496) (lf 14832672917) (lf 14832672917)) (lf 25636487262)) (node (node (lf 99516339626131) (lf 8264952072126085890064) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543129) (lf 9297969756748374245422) (lf 4362543129) (lf 4362543129)) (node (lf 16980386013) (lf 8707908145663846449220) (lf 16980386013) (lf 16980386013)) (lf 3457325)) (node (node (lf 1279072875734867988) (lf 8264952076524132401176) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 11953832472922519257092) (lf 1135039055815114828) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7449927751) (lf 3244397))) (node (node (node (lf 40134926016521) (lf 1134993975838007326) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716168319113) (lf 9298167905236374257692) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040845455) (lf 101164599672846) (lf 16040845455) (lf 16040845455)) (lf 16175194345)) (node (node (lf 87420906365063) (lf 7895891089861657165840) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 864783492532666408) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 127557845188696) (lf 119311441649815) (lf 119311441649815)) (lf 3227907)) (node (node (lf 47830836387863) (lf 9298167898639304491024) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548459) (lf 9298122879135705120814) (lf 1548459) (lf 1548459)) (lf 14967038111) (lf 3522875)) (node (node (lf 105014031999119) (lf 8855401009271242670104) (lf 105014031999119) (lf 105014031999119)) (node (lf 1646665) (lf 1114120) (lf 1646665) (lf 1646665)) (lf 7584161833) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 79169937760272) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 8855193845887406506012) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99135754527527676485877828) (lf 7231952413996934955016) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040943787)) (node (node (lf 7379382255801213173892) (lf 1008913530592428078) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403964965) (lf 7084333437505344225310) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101206729) (lf 129752439291926) (lf 15101206729) (lf 15101206729)) (lf 16443662517)) (node (node (lf 10035389073414974177288) (lf 7379409277394614468624) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9002857885867424759972) (lf 7379508371979579588652) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509769) (lf 8707800042780114944038) (lf 123709622509769) (lf 123709622509769)) (lf 3211543)) (node (node (lf 48929945346069) (lf 7895918115857467949080) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058221) (lf 900825483691229248) (lf 12685058221) (lf 12685058221)) (lf 1876131) (lf 3490125))) (node (node (node (lf 13221568645) (lf 900803493190197272) (lf 13221568645) (lf 13221568645)) (node (lf 6912548903) (lf 8264925057125391384604) (lf 6912548903) (lf 6912548903)) (node (lf 1663051) (lf 8707908112678497615880) (lf 1663051) (lf 1663051)) (lf 139104396091565)) (node (node (lf 42334217707533) (lf 1008913531800387648) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 8265006123018195828766) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564352197) (lf 1704016) (lf 14564352197) (lf 14564352197)) (lf 206715971371064)) (node (node (lf 12013707411) (lf 8264916043329066860560) (lf 12013707411) (lf 12013707411)) (node (lf 4362543145) (lf 963864884029259820) (lf 4362543145) (lf 4362543145)) (node (lf 1827027) (lf 130857453863016) (lf 1827027) (lf 1827027)) (lf 3522847)) (node (node (lf 119307280490633) (lf 8855211858086892765208) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575609) (lf 1008916274136842312) (lf 12953575609) (lf 12953575609)) (lf 16443580645) (lf 3375457))) (node (node (node (lf 11208302727) (lf 1080949679992627228) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999399) (lf 7896107269240841109532) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027415695) (lf 101164465455116) (lf 14027415695) (lf 14027415695)) (lf 16040943791)) (node (node (lf 774704907278172292) (lf 1135030259721961507) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071952929991475342) (lf 7379472340983537303592) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269854691476) (lf 118760409858116) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 25636487262)) (node (node (lf 99516339658901) (lf 864770298393133072) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115288604825) (lf 8265006131814288850990) (lf 106115288604825) (lf 106115288604825)) (node (lf 16980353181) (lf 8560262136579375169606) (lf 16980353181) (lf 16980353181)) (lf 3375413)) (node (node (lf 121506572181645) (lf 864774696439644184) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490495621) (lf 76974940848136) (lf 13490495621) (lf 13490495621)) (lf 1908967) (lf 3457393))) (node (node (node (lf 92918464454791) (lf 783720896249823267) (lf 92918464454791) (lf 92918464454791)) (node (lf 828755251310133384) (lf 7084306415907579953182) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1071978771065159822) (lf 8707908115977032499214) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 16175177937)) (node (node (lf 10671497359) (lf 5829873768000938803216) (lf 10671497359) (lf 10671497359)) (node (lf 93091568025198314593337380) (lf 8855337967672552390696) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134423) (lf 130857453863016) (lf 14430134423) (lf 14430134423)) (lf 3449251)) (node (node (lf 84023517438318590189256710) (lf 6420169582758764707864) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104466222563498) (lf 864790089602433076) (lf 104466222563498) (lf 104466222563498)) (lf 12986944728738600517712) (lf 3440961)) (node (node (lf 122058542669966) (lf 9298239960631389061144) (lf 122058542669966) (lf 122058542669966)) (node (lf 40136939708425) (lf 114358336749576) (lf 40136939708425) (lf 40136939708425)) (lf 132506789404841) (lf 3473789))))) (node (node (node (node (node (lf 548871) (lf 3408255) (lf 548871) (lf 548871)) (node (lf 417827) (lf 7084261378811794538524) (lf 417827) (lf 417827)) (node (lf 48933166964745) (lf 7969732104954111623176) (lf 48933166964745) (lf 48933166964745)) (lf 132506789159081)) (node (node (lf 84122371432581) (lf 1008900880973791267) (lf 84122371432581) (lf 84122371432581)) (node (lf 1400875) (lf 9297915704756752678942) (lf 1400875) (lf 1400875)) (node (lf 62127843418185) (lf 108861583835156) (lf 62127843418185) (lf 62127843418185)) (lf 1990867)) (node (node (lf 96217938911367) (lf 7084252365015470014480) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740181) (lf 1134999473396219944) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288983) (lf 8707610890496253411364) (lf 6510288983) (lf 6510288983)) (lf 3211529)) (node (node (lf 118207768879239) (lf 7895909108658213191704) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389140541) (lf 8265042163909842763828) (lf 8389140541) (lf 8389140541)) (lf 123710025179345) (lf 3195205))) (node (node (node (lf 1089541) (lf 1008885487811190800) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 7379472334386467536924) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035269) (lf 8560172030501967134728) (lf 128107132035269) (lf 128107132035269)) (lf 68727060930605)) (node (node (lf 1006739467) (lf 900818886352863267) (lf 1006739467) (lf 1006739467)) (node (lf 11068532857727317475340) (lf 8855220868584682405918) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16174948497) (lf 114360215797796) (lf 16174948497) (lf 16174948497)) (lf 1135041812513980596)) (node (node (lf 114908697043081) (lf 6420223621556246741008) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825623079) (lf 7379562415175108132908) (lf 3825623079) (lf 3825623079)) (node (lf 14564270233) (lf 127555697705016) (lf 14564270233) (lf 14564270233)) (lf 3375389)) (node (node (lf 48932092846101) (lf 7084306412609045069848) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980091037) (lf 963875879145537600) (lf 16980091037) (lf 16980091037)) (lf 1990891) (lf 3359063))) (node (node (node (lf 13221666949) (lf 1008889885857701912) (lf 13221666949) (lf 13221666949)) (node (lf 127005338427527) (lf 810733699934355484) (lf 127005338427527) (lf 127005338427527)) (node (lf 59929625501773) (lf 6789041407241773760524) (lf 59929625501773) (lf 59929625501773)) (lf 1135037413930598572)) (node (node (lf 86321394720907) (lf 1008916274136809539) (lf 86321394720907) (lf 86321394720907)) (node (lf 25841409253391) (lf 8265042151815214858270) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832836805) (lf 1998964) (lf 14832836805) (lf 14832836805)) (lf 1711436585663037500)) (node (node (lf 29139004465171) (lf 7379481334988652527632) (lf 29139004465171) (lf 29139004465171)) (node (lf 466969) (lf 8855446056262632734764) (lf 466969) (lf 466969)) (node (lf 6510321741) (lf 8560181070686570725444) (lf 6510321741) (lf 6510321741)) (lf 3309863)) (node (node (lf 972878684850667668) (lf 783709903146827800) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 614467) (lf 8855446071655795523656) (lf 614467) (lf 614467)) (lf 15906676901) (lf 3514795))) (node (node (node (lf 11208417415) (lf 864777994370547742) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999369) (lf 1008892084881031196) (lf 57728185999369) (lf 57728185999369)) (node (lf 14966988943) (lf 7969876222341210996748) (lf 14966988943) (lf 14966988943)) (lf 62129722695761)) (node (node (lf 25840603766799) (lf 6198790635077291409424) (lf 25840603766799) (lf 25840603766799)) (node (lf 7717953587) (lf 783718699239850024) (lf 7717953587) (lf 7717953587)) (node (lf 12617996333166656897094) (lf 127556637229126) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 16913400032)) (node (node (lf 99516339626117) (lf 8265042144118633463824) (lf 99516339626117) (lf 99516339626117)) (node (lf 864792845361676440) (lf 8855337970971087274030) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 778327) (lf 8707908152260916215888) (lf 778327) (lf 778327)) (lf 3424567)) (node (node (lf 990895282651824268) (lf 8265042148516679974936) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14430052551) (lf 8707502788712033533960) (lf 14430052551) (lf 14430052551)) (lf 16040911015) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 8264852999531353325596) (lf 1466531) (lf 1466531)) (node (lf 57730333745221) (lf 101164197019656) (lf 57730333745221) (lf 57730333745221)) (lf 1080992019110232232)) (node (node (lf 110511187370117) (lf 1080958476085649452) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745468587) (lf 7379472335485979164702) (lf 11745468587) (lf 11745468587)) (node (lf 62127843418129) (lf 101165002326036) (lf 62127843418129) (lf 62127843418129)) (lf 8389566579)) (node (node (lf 6420178585566483398790) (lf 8855139796094808195088) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103916265447573) (lf 6641611587432091074604) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288969) (lf 134151425392676) (lf 6510288969) (lf 6510288969)) (lf 3375377)) (node (node (lf 963857191877664914) (lf 6198817661073102192664) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094009373) (lf 1080962874132234292) (lf 4094009373) (lf 4094009373)) (lf 15101272273) (lf 3211591))) (node (node (node (lf 4630618117) (lf 711652308504789016) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 8855211860285916020764) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 119311039013001) (lf 8560181037701221892104) (lf 119311039013001) (lf 119311039013001)) (lf 110016824881924623630630988)) (node (node (lf 11476787339) (lf 1008905279020490804) (lf 11476787339) (lf 11476787339)) (node (lf 95119232770189) (lf 810734799445983262) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898621072) (lf 101166210285606) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 1884374)) (node (node (lf 114358941237388) (lf 8264898028930557345808) (lf 114358941237388) (lf 114358941237388)) (node (lf 170428060811286) (lf 8855301941074556616748) (lf 170428060811286) (lf 170428060811286)) (node (lf 761939) (lf 118760409858116) (lf 761939) (lf 761939)) (lf 3490077)) (node (node (lf 10330573028832560971784) (lf 8855193843688383250456) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105565935485086) (lf 8265105220901695832128) (lf 105565935485086) (lf 105565935485086)) (lf 7315726437) (lf 3359067))) (node (node (node (lf 2617319431) (lf 783712101566103580) (lf 2617319431) (lf 2617319431)) (node (lf 1035920284480454790) (lf 7379562406379015110684) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344237589254090412032012) (lf 114358605185036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7449960495)) (node (node (lf 95117487743109) (lf 123151745384515) (lf 95117487743109) (lf 95117487743109)) (node (lf 1360147563759878182) (lf 1008893184392658974) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 14564237461) (lf 118759604551736) (lf 14564237461) (lf 14564237461)) (lf 16980549869)) (node (node (lf 86321931657363) (lf 7084360451406527102992) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825639465) (lf 7379508373079091216430) (lf 3825639465) (lf 3825639465)) (node (lf 6241755165) (lf 8707800059272789360708) (lf 6241755165) (lf 6241755165)) (lf 3375405)) (node (node (lf 1286173) (lf 9297942723055982067736) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 1080981565829988428) (lf 1663171) (lf 1663171)) (lf 9003074085041038983332) (lf 3342691))) (node (node (node (lf 1122313) (lf 1008893184392585246) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 8855401011470265925660) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040681615) (lf 1163278) (lf 16040681615) (lf 16040681615)) (lf 1657386792527921232)) (node (node (lf 87420906365067) (lf 7084234350616960499728) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308936883) (lf 810740297004122152) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748119) (lf 129756331606096) (lf 119311441748119) (lf 119311441748119)) (lf 16107962560)) (node (node (lf 6641530511650192507012) (lf 1080943082922934288) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 172627352502314) (lf 1080959575597350958) (lf 172627352502314) (lf 172627352502314)) (node (lf 1843423) (lf 8781713156148537688168) (lf 1843423) (lf 1843423)) (lf 3391803)) (node (node (lf 157236471259158) (lf 1080947480969445400) (lf 157236471259158) (lf 157236471259158)) (node (lf 15503909063) (lf 82472499068936) (lf 15503909063) (lf 15503909063)) (lf 1908841) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 783705504496336912) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 7379454319987958022172) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933703852041) (lf 118756383326216) (lf 48933703852041) (lf 48933703852041)) (lf 15906726091)) (node (node (lf 110512261177481) (lf 900815587818102830) (lf 110512261177481) (lf 110512261177481)) (node (lf 15772016811) (lf 8855211861385427648542) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192721) (lf 1228822) (lf 62128917192721) (lf 62128917192721)) (lf 7852564533)) (node (node (lf 44531361898505) (lf 6420178585559972954128) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859460757) (lf 8264925065921484406828) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272279) (lf 118758396592166) (lf 15101272279) (lf 15101272279)) (lf 3178773)) (node (node (lf 1253401) (lf 7084261376612771282968) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 8855446060660679245876) (lf 12953559213) (lf 12953559213)) (lf 1892581) (lf 3375437))) (node (node (node (lf 9463472261) (lf 783709902542848024) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 7379481341585722294300) (lf 1368103) (lf 1368103)) (node (lf 8560262138234951729288) (lf 8707800026287440527368) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104127639725)) (node (node (lf 24740957888523) (lf 963875879145463872) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739076749) (lf 7379562407478526738462) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309215443) (lf 1507384) (lf 16309215443) (lf 16309215443)) (lf 7047159865)) (node (node (lf 3422740499) (lf 7084324422609508073488) (lf 3422740499) (lf 3422740499)) (node (lf 3825639465) (lf 8265042159511796252716) (lf 3825639465) (lf 3825639465)) (node (lf 1827037) (lf 127557845188696) (lf 1827037) (lf 1827037)) (lf 3440927)) (node (node (lf 119307280507017) (lf 7084324427007554584600) (lf 119307280507017) (lf 119307280507017)) (node (lf 175926223011896) (lf 9298167925027583557696) (lf 175926223011896) (lf 175926223011896)) (lf 7852564517) (lf 3490139))) (node (node (node (lf 4765048839) (lf 85767007789084) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 8855301932278463594524) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114897932) (lf 134149814779916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16175194343)) (node (node (lf 702640716170477700) (lf 1008923970718318659) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384938639) (lf 8855446048566051340318) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443285653) (lf 134152767569976) (lf 16443285653) (lf 16443285653)) (lf 3129454)) (node (node (lf 10537312403) (lf 8855247882485865283600) (lf 10537312403) (lf 10537312403)) (node (lf 106115288703145) (lf 7379562416274619760686) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101304989) (lf 7969930297422576746566) (lf 15101304989) (lf 15101304989)) (lf 3522861)) (node (node (lf 1279072875734867980) (lf 8855247886883911794712) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 97926681079912863791333380) (lf 8855446079352376918102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449927719) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 900827139132686376) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 6346436652957855711262) (lf 128105521160357) (lf 128105521160357)) (node (lf 1071978771065159878) (lf 114358739402766) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16175194321)) (node (node (lf 96216999387271) (lf 8264825971336519286800) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987412517) (lf 8265006128515753967656) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564384919) (lf 129756868477016) (lf 14564384919) (lf 14564384919)) (lf 3260675)) (node (node (lf 5838675991) (lf 9298239956233342550032) (lf 5838675991) (lf 5838675991)) (node (lf 1564851) (lf 8855446057362144362542) (lf 1564851) (lf 1564851)) (lf 1826975) (lf 3350935)) (node (node (lf 104464276177038) (lf 9298122867041077215256) (lf 104464276177038) (lf 104464276177038)) (node (lf 44535120453701) (lf 101164197019656) (lf 44535120453701) (lf 44535120453701)) (lf 7047028777) (lf 3391869)))) (node (node (node (node (lf 1335435) (lf 89619861962768) (lf 1335435) (lf 1335435)) (node (lf 99517413531813) (lf 9297915703657241051164) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502125765) (lf 7305739390291907379208) (lf 119310502125765) (lf 119310502125765)) (lf 1071986469458493610)) (node (node (lf 7379454313395251101828) (lf 1080959575597105187) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403964941) (lf 7379481342685233922078) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948553) (lf 8707800033984021921814) (lf 16174948553) (lf 16174948553)) (lf 16980549861)) (node (node (lf 1225023080250851340) (lf 711647911062257680) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9002857885867424759956) (lf 810742496027377708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509721) (lf 8560262118987189125158) (lf 123709622509721) (lf 123709622509721)) (lf 3375385)) (node (node (lf 48929945346057) (lf 8264852997332330070040) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058205) (lf 7896107289032050409536) (lf 12685058205) (lf 12685058205)) (lf 1925351) (lf 3539277))) (node (node (node (lf 10000375941) (lf 83567984271384) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 8855220867485170778140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1925323) (lf 8781713103371979554824) (lf 1925323) (lf 1925323)) (lf 139104127590573)) (node (node (lf 24740957888517) (lf 1080969471201927232) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062952877763674252) (lf 8855301933377975222302) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16443449555) (lf 1769560) (lf 16443449555) (lf 16443449555)) (lf 206715166064696)) (node (node (lf 12013723795) (lf 8855211853688846254096) (lf 12013723795) (lf 12013723795)) (node (lf 4362543129) (lf 1008900880974053420) (lf 4362543129) (lf 4362543129)) (node (lf 1827019) (lf 7305793459875714990136) (lf 1827019) (lf 1827019)) (lf 3178789)) (node (node (lf 119309428007061) (lf 9297933715856727310360) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559225) (lf 1080973869248512072) (lf 12953559225) (lf 12953559225)) (lf 15638241477) (lf 3408225))) (node (node (node (lf 13355786375) (lf 1134992876326379548) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241161) (lf 8265042150715703230492) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966988999) (lf 114358605185036) (lf 14966988999) (lf 14966988999)) (lf 16040911023)) (node (node (lf 774704907479523460) (lf 1135030259721961539) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1071961176664260750) (lf 8264916056523206393896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098997070428668052) (lf 127556503011396) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 16980517089)) (node (node (lf 10537345173) (lf 8265006115321614434320) (lf 10537345173) (lf 10537345173)) (node (lf 105565532881064) (lf 8855301942174068244526) (lf 105565532881064) (lf 105565532881064)) (node (lf 1826911) (lf 8707836089169320017990) (lf 1826911) (lf 1826911)) (lf 3391797)) (node (node (lf 103364630315148) (lf 8265006119719660945432) (lf 103364630315148) (lf 103364630315148)) (node (lf 125907571875973) (lf 76974940848136) (lf 125907571875973) (lf 125907571875973)) (lf 15638257863) (lf 3482023))) (node (node (node (lf 110510650499207) (lf 810742494416699427) (lf 110510650499207) (lf 110510650499207)) (node (lf 1044936279962468516) (lf 7379454321087469649950) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1071978771065127054) (lf 82473304375316) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 16175145169)) (node (node (lf 11745239183) (lf 6198808649475800924176) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593337364) (lf 9298059825442386935848) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430036119) (lf 134155988795496) (lf 14430036119) (lf 14430036119)) (lf 3482023)) (node (node (lf 87421443301523) (lf 6641530511643681980440) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548349) (lf 8265006135112823734324) (lf 1548349) (lf 1548349)) (lf 1585320401457348696) (lf 3473729)) (node (node (lf 999903581552427150) (lf 6198817663272125448220) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 48933703852103) (lf 118756383326216) (lf 48933703852103) (lf 48933703852103)) (lf 128108608430249) (lf 3506557))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 7379409283991684235292) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 8707601867903835865096) (lf 57729259986953) (lf 57729259986953)) (lf 1080992019110461640)) (node (node (lf 92918464454789) (lf 1008900885470511148) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154485291) (lf 6420241643651337650206) (lf 3154485291) (lf 3154485291)) (node (lf 44535388905489) (lf 118757188632596) (lf 44535388905489) (lf 44535388905489)) (lf 1990835)) (node (node (lf 10671480967) (lf 7379400270195359711248) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025331) (lf 8265105207707556298792) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973401673) (lf 101166076067876) (lf 5973401673) (lf 5973401673)) (lf 3178765)) (node (node (lf 118208171532435) (lf 8264843990133075312664) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 8855337974269622157364) (lf 4094074925) (lf 4094074925)) (lf 15101321425) (lf 3227973))) (node (node (node (lf 2483101701) (lf 1080943082922860560) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 774704902915325980) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455598217) (lf 8707745983091911983112) (lf 114912455598217) (lf 114912455598217)) (lf 62129722466349)) (node (node (lf 9597722763) (lf 900818886352986164) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865973856059404) (lf 9297942726354516951070) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 132506252353737) (lf 118758262374436) (lf 132506252353737) (lf 132506252353737)) (lf 1982694)) (node (node (lf 79724123619464) (lf 7084306408210998558736) (lf 79724123619464) (lf 79724123619464)) (node (lf 3422871575) (lf 864785691555921964) (lf 3422871575) (lf 3422871575)) (node (lf 123709622395033) (lf 129754720993336) (lf 123709622395033) (lf 123709622395033)) (lf 3391773)) (node (node (lf 48932092846089) (lf 7379454317788934766616) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953575599) (lf 1008911876090331200) (lf 12953575599) (lf 12953575599)) (lf 1990851) (lf 3408215))) (node (node (node (lf 13221798021) (lf 1080947480969371672) (lf 13221798021) (lf 13221798021)) (node (lf 783718705347707014) (lf 8264952078723155656732) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 59928820162573) (lf 1146892) (lf 59928820162573) (lf 59928820162573)) (lf 1135039063399366828)) (node (node (lf 95117487743115) (lf 1080973869248479299) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049810471) (lf 8855337962174994251806) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443482329) (lf 107764488110136) (lf 16443482329) (lf 16443482329)) (lf 1711436585662906428)) (node (node (lf 29139004497941) (lf 783705505100316688) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542185) (lf 9298167914032467279916) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389402717) (lf 8707755023276515573828) (lf 8389402717) (lf 8389402717)) (lf 3326247)) (node (node (lf 7969822186296669536392) (lf 7895990173451506008088) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 680003) (lf 9298167929425630068808) (lf 680003) (lf 680003)) (lf 16443547845) (lf 3539297))) (node (node (node (lf 13355901063) (lf 900806791725080606) (lf 13355901063) (lf 13355901063)) (node (lf 10920940896786378440740) (lf 1080949679992700956) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 16040730767) (lf 7969930265536739541004) (lf 16040730767) (lf 16040730767)) (lf 1657386792662171752)) (node (node (lf 25840603750411) (lf 6346364587667236257808) (lf 25840603750411) (lf 25840603750411)) (node (lf 417811) (lf 8264925063722461151272) (lf 417811) (lf 417811)) (node (lf 103366625961301253300994070) (lf 129755660517446) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16913400000)) (node (node (lf 10537312389) (lf 8855337954478412857360) (lf 10537312389) (lf 10537312389)) (node (lf 499763) (lf 9298059828740921819182) (lf 499763) (lf 499763)) (node (lf 6376054815) (lf 8781713142954398154832) (lf 6376054815) (lf 6376054815)) (lf 3473719)) (node (node (lf 1302559) (lf 8855337958876459368472) (lf 1302559) (lf 1302559)) (node (lf 15503794375) (lf 81372987424776) (lf 15503794375) (lf 15503794375)) (lf 1892551) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 684626312694005776) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 8855148809891132719132) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 107761266884616) (lf 48933166948361) (lf 48933166948361)) (lf 1080992018976014504)) (node (node (lf 110512261111941) (lf 1135001672419401772) (lf 110512261111941) (lf 110512261111941)) (node (lf 11611234443) (lf 774706002426953758) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192777) (lf 118757188632596) (lf 62128917192777) (lf 62128917192777)) (lf 7852679221)) (node (node (lf 1187857) (lf 9297861653864642740240) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 7084333445201925619756) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287234073) (lf 8560262117887677497380) (lf 53332287234073) (lf 53332287234073)) (lf 3408145)) (node (node (lf 963853893275631750) (lf 6346391613663047041048) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107757) (lf 1135006070465986612) (lf 8389107757) (lf 8389107757)) (lf 1013431976714764496) (lf 3293511))) (node (node (node (lf 2483200005) (lf 774702701744513048) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 9297933718055750565916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443769540) (lf 8707754990291166740488) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 110016382146554406048989228)) (node (node (lf 13624270987) (lf 1080962874132037667) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125925) (lf 8264952079822667284510) (lf 130303739125925) (lf 130303739125925)) (node (lf 1761491) (lf 114360350015526) (lf 1761491) (lf 1761491)) (lf 7852597337)) (node (node (lf 114358941237384) (lf 8855193839290336739344) (lf 114358941237384) (lf 114358941237384)) (node (lf 170428060712982) (lf 9298023798844391161900) (lf 170428060712982) (lf 170428060712982)) (node (lf 761931) (lf 127556503011396) (lf 761931) (lf 761931)) (lf 3522845)) (node (node (lf 84122774184073) (lf 9297915701458217795608) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 8855401031261475225664) (lf 1581121) (lf 1581121)) (lf 7047258149) (lf 3391835))) (node (node (node (lf 1543626759) (lf 810733699330375708) (lf 1543626759) (lf 1543626759)) (node (lf 1035923583015338118) (lf 864776895462899740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827885064449117683724) (lf 118756651761676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7449927727)) (node (node (lf 95118293082253) (lf 131948912148547) (lf 95118293082253) (lf 95118293082253)) (node (lf 1360147563759878158) (lf 1080950779504328734) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 16443449493) (lf 127555697705016) (lf 16443449493) (lf 16443449493)) (lf 16980484317)) (node (node (lf 99516071190675) (lf 7379508356586416799760) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 810743595539005486) (lf 3825639449) (lf 3825639449)) (node (lf 8389369885) (lf 8560262135479863541828) (lf 8389369885) (lf 8389369885)) (lf 3391789)) (node (node (lf 1279055281468375052) (lf 7084360455804573614104) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1728707) (lf 1080987063388209228) (lf 1728707) (lf 1728707)) (lf 7047274567) (lf 3211625))) (node (node (node (lf 22541666230281) (lf 1080950779503992862) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402149) (lf 9298122869240100470812) (lf 128104447402149) (lf 128104447402149)) (node (lf 14966907023) (lf 118756785979406) (lf 14966907023) (lf 14966907023)) (lf 132507192107241)) (node (node (lf 96216999387275) (lf 7379382255796850196496) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308920467) (lf 8264952085320225423400) (lf 16308920467) (lf 16308920467)) (node (lf 122610110881943) (lf 130855843250256) (lf 122610110881943) (lf 122610110881943)) (lf 3162371)) (node (node (lf 1237015) (lf 1134986279256686608) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 1135002771931103278) (lf 1564861) (lf 1564861)) (node (lf 15101321375) (lf 9003074085033454960744) (lf 15101321375) (lf 15101321375)) (lf 3440955)) (node (node (lf 157236471259150) (lf 1134990677303197720) (lf 157236471259150) (lf 157236471259150)) (node (lf 14430036103) (lf 90169080578056) (lf 14430036103) (lf 14430036103)) (lf 7047258153) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 864770297789153296) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 756690504405811228) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874249) (lf 127552476479496) (lf 57729796874249) (lf 57729796874249)) (lf 15906726059)) (node (node (lf 110512261243017) (lf 95662612267043) (lf 110512261243017) (lf 110512261243017)) (node (lf 8633859947400709554314) (lf 9297933719155262193694) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396716473473078755400) (lf 101165136543766) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 16980549875)) (node (node (lf 44531361882121) (lf 6641539514444890226704) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322458773) (lf 8855220876281263800364) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384969) (lf 127554489745446) (lf 14564384969) (lf 14564384969)) (lf 3195157)) (node (node (lf 13745439023113) (lf 7379409281792660979736) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559197) (lf 9298167918430513791028) (lf 12953559197) (lf 12953559197)) (lf 1925349) (lf 3391821))) (node (node (node (lf 10000343173) (lf 810731500307120152) (lf 10000343173) (lf 10000343173)) (node (lf 3154452519) (lf 783712102170083356) (lf 3154452519) (lf 3154452519)) (node (lf 8560262142083443769480) (lf 8560262102494514708488) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104396091621)) (node (node (lf 24740957921293) (lf 1008911880586788928) (lf 24740957921293) (lf 24740957921293)) (node (lf 846771849111306380) (lf 864777994974527518) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134419) (lf 1605700) (lf 14430134419) (lf 14430134419)) (lf 206715971502168)) (node (node (lf 5570224147) (lf 7379472327789397770256) (lf 5570224147) (lf 5570224147)) (node (lf 3825639449) (lf 8855337969871575646252) (lf 3825639449) (lf 3825639449)) (node (lf 1810643) (lf 129756868477016) (lf 1810643) (lf 1810643)) (lf 3473695)) (node (node (lf 119309428007063) (lf 774702703892070424) (lf 119309428007063) (lf 119309428007063)) (node (lf 21475369020) (lf 9298239982621621616704) (lf 21475369020) (lf 21475369020)) (lf 6778560549) (lf 3539291))) (node (node (node (lf 9597689991) (lf 963856087936163868) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241189) (lf 9298023790048298139676) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027415751) (lf 90169349013516) (lf 14027415751) (lf 14027415751)) (lf 132507192058031)) (node (node (lf 774698310208405636) (lf 1080981565829988419) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 855780147877691534) (lf 9298167906335885885470) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098999269854691524) (lf 108864805060676) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 3129438)) (node (node (lf 12147925139) (lf 9297969740255699828752) (lf 12147925139) (lf 12147925139)) (node (lf 106115288703129) (lf 864786791067549742) (lf 106115288703129) (lf 106115288703129)) (node (lf 2072797) (lf 8560226107782356140102) (lf 2072797) (lf 2072797)) (lf 3359023)) (node (node (lf 10478164998020038557708) (lf 9297969744653746339864) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 11953940559313576148996) (lf 9298167937122211463254) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 6912794663) (lf 3375473))) (node (node (node (lf 79791760605869319544422404) (lf 963862690173468712) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447385737) (lf 6420223629252828135454) (lf 128104447385737) (lf 128104447385737)) (node (lf 999913480043151502) (lf 118756785979406) (lf 999913480043151502) (lf 999913480043151502)) (lf 16175177961)) (node (node (lf 9731956871) (lf 8855121781696298680336) (lf 9731956871) (lf 9731956871)) (node (lf 64324987297813) (lf 900812289551695912) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134471) (lf 130856380121176) (lf 14430134471) (lf 14430134471)) (lf 3326211)) (node (node (lf 2080563219) (lf 5829873772398985314328) (lf 2080563219) (lf 2080563219)) (node (lf 1564843) (lf 9298167915131978907694) (lf 1564843) (lf 1564843)) (lf 1843297) (lf 3375425)) (node (node (lf 122056462221454) (lf 8855446045267516456984) (lf 122056462221454) (lf 122056462221454)) (node (lf 48933166964805) (lf 107761266884616) (lf 48933166964805) (lf 48933166964805)) (lf 108807456308923179341512744) (lf 3416479)))) (node (node (node (node (lf 1597579) (lf 79169938022416) (lf 1597579) (lf 1597579)) (node (lf 95119098552453) (lf 6420241642551826022428) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595147973) (lf 7305793433487435923464) (lf 128106595147973) (lf 128106595147973)) (lf 1941613)) (node (node (lf 7379454317793297612932) (lf 1080959575597277230) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 783713201681711134) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399313) (lf 91270471270436) (lf 14027399313) (lf 14027399313)) (lf 139104664461493)) (node (node (lf 1225023080250851336) (lf 8264852992934283558928) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9002839869819446395028) (lf 8264952087519248678956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441666201) (lf 8707908129171172032550) (lf 119311441666201) (lf 119311441666201)) (lf 3408153)) (node (node (lf 48932092846103) (lf 8855148807692109463576) (lf 48932092846103) (lf 48932092846103)) (node (lf 16980091061) (lf 8265042170506912530496) (lf 16980091061) (lf 16980091061)) (lf 1990887) (lf 3178833))) (node (node (node (lf 11074117765) (lf 83567984533528) (lf 11074117765) (lf 11074117765)) (node (lf 96218610196615) (lf 9297942725255005323292) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663115) (lf 9003074032256896827400) (lf 1663115) (lf 1663115)) (lf 1135039063399416036)) (node (node (lf 42333143932933) (lf 1135012667535679552) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707709974640019669132) (lf 9298023791147809767454) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564352149) (lf 1900648) (lf 14564352149) (lf 14564352149)) (lf 1693417238545760312)) (node (node (lf 14161207443) (lf 9297933711458680799248) (lf 14161207443) (lf 14161207443)) (node (lf 532537) (lf 1135001672419475500) (lf 532537) (lf 532537)) (node (lf 1728715) (lf 8560262128882793775160) (lf 1728715) (lf 1728715)) (lf 3195173)) (node (node (lf 119309428007049) (lf 6641611576436974796824) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115624304824) (lf 1135017065582264392) (lf 106115624304824) (lf 106115624304824)) (lf 15638241445) (lf 3440993))) (node (node (node (lf 10134610055) (lf 756694358199435294) (lf 10134610055) (lf 10134610055)) (node (lf 31338833158153) (lf 8855337961075482624028) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040730823) (lf 118756651761676) (lf 16040730823) (lf 16040730823)) (lf 1080995317913796782)) (node (node (lf 1171471) (lf 1135039055815114819) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 9297933724652820332584) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269451923604) (lf 129755526299716) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 16980517057)) (node (node (lf 99516071190661) (lf 8855301925681393827856) (lf 99516071190661) (lf 99516071190661)) (node (lf 105565532881048) (lf 9298023799943902789678) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510338135) (lf 8707908146763358076998) (lf 6510338135) (lf 6510338135)) (lf 3424565)) (node (node (lf 120956816359564) (lf 8855301930079440338968) (lf 120956816359564) (lf 120956816359564)) (node (lf 1026930679425286276) (lf 8559919828922833928200) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15638257831) (lf 3506545))) (node (node (node (lf 92919001325703) (lf 864785690951942188) (lf 92919001325703) (lf 92919001325703)) (node (lf 1044928033423917192) (lf 756691603917439006) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1071978770662473870) (lf 91269397528596) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1085498367919587536)) (node (node (lf 96217938911371) (lf 6346382602065745772560) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568007182266614972436) (lf 963862685006004264) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8191327264458147414166) (lf 134156257230956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3514795)) (node (node (lf 118207768879251) (lf 7084252369413516525592) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575925) (lf 8855301945472603127860) (lf 4362575925) (lf 4362575925)) (lf 1585320401457348688) (lf 3506497)) (node (node (lf 303139) (lf 6346391615862070296604) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 127552476479496) (lf 57729796874311) (lf 57729796874311)) (lf 132506789388489) (lf 3539325))))) (node (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 711654508132024348) (lf 1368227) (lf 1368227)) (node (lf 57729796874309) (lf 7969741112153366380552) (lf 57729796874309) (lf 57729796874309)) (lf 1080992019110461608)) (node (node (lf 110510650499205) (lf 1008900880973979692) (lf 110510650499205) (lf 110510650499205)) (node (lf 3020251147) (lf 6641602572536254922782) (lf 3020251147) (lf 3020251147)) (node (lf 62128917192781) (lf 129752305074196) (lf 62128917192781) (lf 62128917192781)) (lf 16309182643)) (node (node (lf 11745222791) (lf 702640711807500304) (lf 11745222791) (lf 11745222791)) (node (lf 134702322573461) (lf 8855446054063609479208) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106505241) (lf 118758262374436) (lf 48934106505241) (lf 48934106505241)) (lf 3162383)) (node (node (lf 118208171532423) (lf 8855139800492854706200) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074909) (lf 9298059832039456702516) (lf 4094074909) (lf 4094074909)) (lf 123709890961617) (lf 3293509))) (node (node (node (lf 4630585349) (lf 1134986279256612880) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 7895981168451274506268) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906181) (lf 7674737322161552801800) (lf 128107668906181) (lf 128107668906181)) (lf 59930162339885)) (node (node (lf 11476770955) (lf 98961147322420) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 7084360459103108497438) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132505178546321) (lf 127554355527716) (lf 132505178546321) (lf 132505178546321)) (lf 1982678)) (node (node (lf 936828446616682632) (lf 7379454313390888255504) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1396146674166186006) (lf 7896071249239915102252) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 1008925627905540248) (lf 108864805060676) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3440925)) (node (node (lf 10330573028832560988180) (lf 756688305382555672) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953575583) (lf 1080969471202000960) (lf 12953575583) (lf 12953575583)) (lf 1990819) (lf 3424599))) (node (node (node (lf 7231862348606289805445) (lf 1134990677303123992) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035923583082487970) (lf 8855247889082935050268) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 59928551661581) (lf 101164465455116) (lf 59928551661581) (lf 59928551661581)) (lf 1957999)) (node (node (lf 95118293049483) (lf 1135017065582231619) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049777679) (lf 9298059819944828796958) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832836757) (lf 108863999754296) (lf 14832836757) (lf 14832836757)) (lf 1711436585126035516)) (node (node (lf 29139004465157) (lf 8264925050528321617936) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953542169) (lf 9298239971626505338924) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321693) (lf 7969930296323065118788) (lf 6510321693) (lf 6510321693)) (lf 3375401)) (node (node (lf 972878684850667656) (lf 8264925054926368129048) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1614019) (lf 9298239987019668127816) (lf 1614019) (lf 1614019)) (lf 16443547813) (lf 3162467))) (node (node (node (lf 13356032135) (lf 86866519416862) (lf 13356032135) (lf 13356032135)) (node (lf 10920940896786378440712) (lf 1134992876326453276) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16040681671) (lf 8707836057283482812428) (lf 16040681671) (lf 16040681671)) (lf 1657386792662171728)) (node (node (lf 25840603750407) (lf 6420151563962208682000) (lf 25840603750407) (lf 25840603750407)) (node (lf 942131) (lf 9297942731852075089960) (lf 942131) (lf 942131)) (node (lf 12617996333166656897046) (lf 118761215164496) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 16913268928)) (node (node (lf 12147990677) (lf 9298059812248247402512) (lf 12147990677) (lf 12147990677)) (node (lf 499755) (lf 963865983540887598) (lf 499755) (lf 499755)) (node (lf 778271) (lf 9003074071839315427408) (lf 778271) (lf 778271)) (lf 3522871)) (node (node (lf 157232243326990) (lf 9298059816646293913624) (lf 157232243326990) (lf 157232243326990)) (node (lf 13490512007) (lf 81372987424776) (lf 13490512007) (lf 13490512007)) (lf 1892519) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 702640711203520528) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 9297870667660967264284) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259970569) (lf 108860778528776) (lf 57729259970569) (lf 57729259970569)) (lf 7449976939)) (node (node (lf 92919001391241) (lf 864786790262095907) (lf 92919001391241) (lf 92919001391241)) (node (lf 15772000427) (lf 7895981169550786134046) (lf 15772000427) (lf 15772000427)) (node (lf 53331750363153) (lf 8707800032884510294036) (lf 53331750363153) (lf 53331750363153)) (lf 8389566565)) (node (node (lf 9346855575561) (lf 6198817656675055681552) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 783720898263105580) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288921) (lf 8707908128071660404772) (lf 6510288921) (lf 6510288921)) (lf 3457297)) (node (node (lf 963857191877664902) (lf 6420178589958019465240) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8389107741) (lf 8265105214304626065460) (lf 8389107741) (lf 8389107741)) (lf 843877) (lf 3342663))) (node (node (node (lf 4630683653) (lf 774702703288090648) (lf 4630683653) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 6641611578635998052380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7969930299079227113608) (lf 7969930263337716285448) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139104396091627)) (node (node (lf 909820592747806859) (lf 900825483422752832) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 130303739125901) (lf 8855247890182446678046) (lf 130303739125901) (lf 130303739125901)) (node (lf 1990867) (lf 118758396592166) (lf 1990867) (lf 1990867)) (lf 7852597305)) (node (node (lf 114358941221000) (lf 6420241635954756255760) (lf 114358941221000) (lf 114358941221000)) (node (lf 1515577) (lf 900814488574951468) (lf 1515577) (lf 1515577)) (node (lf 778315) (lf 127556637229126) (lf 778315) (lf 778315)) (lf 3359007)) (node (node (lf 101715094462613) (lf 6420241640352802766872) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926223011896) (lf 9298122889031309770816) (lf 175926223011896) (lf 175926223011896)) (lf 7315693637) (lf 3440987))) (node (node (node (lf 2617368583) (lf 864776894858919964) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 7896071240443822080028) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947084) (lf 127552744914956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16175194347)) (node (node (lf 95118293049477) (lf 138546787221539) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384971407) (lf 1134993975838081054) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443482309) (lf 129754720993336) (lf 16443482309) (lf 16443482309)) (lf 1139544861982818492)) (node (node (lf 10268876947) (lf 810727102864588816) (lf 10268876947) (lf 10268876947)) (node (lf 4362543145) (lf 8264952088618760306734) (lf 4362543145) (lf 4362543145)) (node (lf 1843421) (lf 8707836088069808390212) (lf 1843421) (lf 1843421)) (lf 3440941)) (node (node (lf 1279072873654419468) (lf 810731500911099928) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1613893) (lf 1135030259721961548) (lf 1613893) (lf 1613893)) (lf 7047274535) (lf 3178861))) (node (node (node (lf 40133852274697) (lf 1080950779504255006) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168335497) (lf 8855446047466539712540) (lf 101716168335497) (lf 101716168335497)) (node (lf 16040648847) (lf 129751902421006) (lf 16040648847) (lf 16040648847)) (lf 16175194349)) (node (node (lf 9731956875) (lf 684626313297985552) (lf 9731956875) (lf 9731956875)) (node (lf 1089970077883973778) (lf 8855247895680004816936) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14564384967) (lf 134154378182736) (lf 14564384967) (lf 14564384967)) (lf 3187075)) (node (node (lf 2080579607) (lf 8855446040869469945872) (lf 2080579607) (lf 2080579607)) (node (lf 1548467) (lf 8265105211006091182126) (lf 1548467) (lf 1548467)) (lf 1827031) (lf 3506491)) (node (node (lf 1288081172555022350) (lf 8265105198911463276568) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8486466154191170060422) (lf 91268592222216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584161865) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 900799095143686160) (lf 1597575) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 8264898035527627112476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745161) (lf 134149546344456) (lf 57730333745161) (lf 57730333745161)) (lf 16040943819)) (node (node (lf 6198790635083801870468) (lf 95662612439086) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1417261) (lf 6641611579735509680158) (lf 1417261) (lf 1417261)) (node (lf 12396716465226405969936) (lf 118757322850326) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 139104664576181)) (node (node (lf 1224988445433233416) (lf 7084261372214724771856) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 6936804533563976614036) (lf 7084360466799689891884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384921) (lf 134151559610406) (lf 14564384921) (lf 14564384921)) (lf 3277077)) (node (node (lf 31337759301653) (lf 711652309108768792) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980123837) (lf 9298239976024551850036) (lf 16980123837) (lf 16980123837)) (lf 1990885) (lf 3457357))) (node (node (node (lf 11074084997) (lf 864774695835664408) (lf 11074084997) (lf 11074084997)) (node (lf 2751782919) (lf 7895990175650529263644) (lf 2751782919) (lf 2751782919)) (node (lf 8560262142083443753096) (lf 8707836055084459556872) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507057823917)) (node (node (lf 42333143965709) (lf 1008911876090257472) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062952877763674276) (lf 7896071241543333707806) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309182611) (lf 1622086) (lf 16309182611) (lf 16309182611)) (lf 206715971502136)) (node (node (lf 10134659219) (lf 774698305845559312) (lf 10134659219) (lf 10134659219)) (node (lf 466997) (lf 9298059827641410191404) (lf 466997) (lf 466997)) (node (lf 1810635) (lf 130856380121176) (lf 1810635) (lf 1810635)) (lf 3490079)) (node (node (lf 101715094446217) (lf 8264916047727113371672) (lf 101715094446217) (lf 101715094446217)) (node (lf 21475369016) (lf 963880277192048712) (lf 21475369016) (lf 21475369016)) (lf 15906709733) (lf 3318163))) (node (node (node (lf 10134560903) (lf 1008892084880957468) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174537) (lf 900805692481929244) (lf 31338833174537) (lf 31338833174537)) (node (lf 16040730827) (lf 91268860657676) (lf 16040730827) (lf 16040730827)) (lf 16175194287)) (node (node (lf 774704907479523466) (lf 1135024762163740739) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1071961176664260774) (lf 9298239963929923944478) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 990910679371776148) (lf 114362363281476) (lf 990910679371776148) (lf 990910679371776148)) (lf 25636487262)) (node (node (lf 86321931657349) (lf 7379562399781945344016) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973658265) (lf 7896071250339426730030) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810589) (lf 8707800060372300988486) (lf 1810589) (lf 1810589)) (lf 3457327)) (node (node (lf 103914386137229) (lf 7379562404179991855128) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369576645) (lf 9298240000213807661152) (lf 15369576645) (lf 15369576645)) (lf 16040927463) (lf 3408241))) (node (node (node (lf 84122371432583) (lf 1008913530189774888) (lf 84122371432583) (lf 84122371432583)) (node (lf 128105521160329) (lf 6641584558137745408030) (lf 128105521160329) (lf 128105521160329)) (node (lf 1071971074081079438) (lf 8707800029585975410702) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 132507057856721)) (node (node (lf 96217938927759) (lf 9297843639466133225488) (lf 96217938927759) (lf 96217938927759)) (node (lf 93089501971846011145191444) (lf 8265042157312772997160) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 118211661586583) (lf 134154915053656) (lf 118211661586583) (lf 118211661586583)) (lf 3416479)) (node (node (lf 5838725143) (lf 6346382606463792283672) (lf 5838725143) (lf 5838725143)) (node (lf 1466539) (lf 7379562419573154644020) (lf 1466539) (lf 1466539)) (lf 53332555800657) (lf 3408193)) (node (node (lf 122058542669974) (lf 9298167903037351002136) (lf 122058542669974) (lf 122058542669974)) (node (lf 57729259987013) (lf 108860778528776) (lf 57729259987013) (lf 57729259987013)) (lf 132506789404873) (lf 3441021)))) (node (node (node (node (lf 1335443) (lf 963849490866397200) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 6641602571436743295004) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614601) (lf 7674728314962298044424) (lf 114912455614601) (lf 114912455614601)) (lf 62129722662957)) (node (node (lf 7379454317793767399558) (lf 1135002771931029550) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11068316684945203691532) (lf 7895990176750040891422) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16175079633) (lf 1343524) (lf 16175079633) (lf 16175079633)) (lf 16980549813)) (node (node (lf 1225023080250834952) (lf 8855148803294062952464) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9002857884217955877012) (lf 8855247897879028072492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272265) (lf 107764488110136) (lf 15101272265) (lf 15101272265)) (lf 3424537)) (node (node (lf 31337759285257) (lf 9297870665461944008728) (lf 31337759285257) (lf 31337759285257)) (node (lf 12684992669) (lf 8855337980866691924032) (lf 12684992669) (lf 12684992669)) (lf 1892547) (lf 3211601))) (node (node (node (lf 13221601413) (lf 963853888912908312) (lf 13221601413) (lf 13221601413)) (node (lf 127005338443943) (lf 7084360458003596869660) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928820162629) (lf 78074720927756) (lf 59928820162629) (lf 59928820162629)) (lf 1080994218402152620)) (node (node (lf 42334217805837) (lf 109956263641155) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062952877763625100) (lf 900806791993557022) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443400389) (lf 1933420) (lf 16443400389) (lf 16443400389)) (lf 2072701)) (node (node (lf 945853788350218387) (lf 6641611572038928285712) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3825541145) (lf 8265105209906579554348) (lf 3825541145) (lf 3825541145)) (node (lf 122060556353738) (lf 7674737355146901635140) (lf 122060556353738) (lf 122060556353738)) (lf 3309861)) (node (node (lf 828746454143238280) (lf 7084333434206809341976) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 565315) (lf 8265105225299742343240) (lf 565315) (lf 565315)) (lf 16443613413) (lf 3473761))) (node (node (node (lf 11208351879) (lf 774706001822973982) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999397) (lf 9298059818845317169180) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027382927) (lf 127552744914956) (lf 14027382927) (lf 14027382927)) (lf 1974385)) (node (node (lf 17043571204103) (lf 5756068777307456864272) (lf 17043571204103) (lf 17043571204103)) (node (lf 1466419) (lf 6641611585233067819048) (lf 1466419) (lf 1466419)) (node (lf 1098999269854576788) (lf 114362497499206) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 16980385985)) (node (node (lf 10268876933) (lf 9298023783451228373008) (lf 10268876933) (lf 10268876933)) (node (lf 101716906541208) (lf 900815588086579246) (lf 101716906541208) (lf 101716906541208)) (node (lf 794719) (lf 8560262142076933308496) (lf 794719) (lf 794719)) (lf 3359031)) (node (node (lf 120958896808084) (lf 900803493458673688) (lf 120958896808084) (lf 120958896808084)) (node (lf 1630279) (lf 78074452492296) (lf 1630279) (lf 1630279)) (lf 1958119) (lf 3252619))) (node (node (node (lf 110511187370119) (lf 900814488306286627) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044936279962468488) (lf 8264898036627138740254) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1712209) (lf 1212436) (lf 1712209) (lf 1712209)) (lf 2007283)) (node (node (lf 10671480971) (lf 6420169578360718196752) (lf 10671480971) (lf 10671480971)) (node (lf 93091568025198314593222676) (lf 1008898681950797864) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777753) (lf 91270471270436) (lf 1777753) (lf 1777753)) (lf 3547567)) (node (node (lf 87421443301511) (lf 7379400274593406222360) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362575917) (lf 9298023803242437673012) (lf 4362575917) (lf 4362575917)) (lf 1585320401457315920) (lf 3522881)) (node (node (lf 319523) (lf 6420178592157042720796) (lf 319523) (lf 319523)) (node (lf 44535120453641) (lf 129751499767816) (lf 44535120453641) (lf 44535120453641)) (lf 132506789388457) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p31775 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9e27185310f4e1f9c3d7453b815214fa25ec6130a7d06de0db8ecc88430194210447b897a14fa236c46d0a7d11de23b853b08f51c1e3f687069d9b00d404e476990021da41b5458f8bb63b321f0c58f07c138b60dc80350131380e1038e0289bf081c71644db89b614d426f4ed98bb2181a76bc3c7007e0f72185c30b06060de276ac6850d493b4e34283789d8339e474444218bb60f242108ec09d9b16ec7664ed18ba20f823f7c5511d791f263f787c90b213b3e103824a883b176c20e85bb0c113b3620e86049d9706bc71447b781f604b23c6c7250e611d0e3c6823b0f6e1d0a764c5df1bc6168c32e44ed89da13ac29f4ec78cfe17142d44ec58bca016c1f74ec38b721822384c7df0e113b0627883ee9d7f002c00381889d7b12847224321844205a418ec32106de0c7275dc55f1d731b5475bcd8d03d53ad62a78eb38ad21632701c0671c053ac60ad855709b1063e0c78b7f071a2c5a0c7c38306fa0dfc590418b831e004c0c54ca79d623acc653825d19993ace130826319413ac65fe8bf304be2fb2757c205007a08a2756c5610a59191609b816a8c83153c28f858c8b2b19142ca86409d57152405c8e3f0c520a94754c7f90ea31f6c3a84ea788f611cc056810a8ea71e043a94ea58b9208c2751c55703b91306260853e9d43184432e4e9f814a0342351c67f0d453a7633f85c50d453a6e2b681f89d3303fc0104e978a9e1632126c3a904993a562c98e938b2a19726cfcd9f05993a4605c8a629d1f155c0f04e8d8cfe378a745c16706353a26052810a9d0f15bc29f4e85814a0352355cdd506f21a1417746a78d4e16743554dbf9b7e14fa741c1531ce13a0610385e7049939fe1d28e069cfb14cc29b84729cf7153c7224e798ae607da3b8c80b06d61e043b84e77865639d640287638fce1d8a739c4b70aae054c26c4e718aae077a737c2b7057e0a3406947d187521f42736c56d0b1939ae05280d29cd30c0c0b54e6784120a340104e65874a0ef2731c0f50259398600a85a89cbf17541f0c3c107c1397610385e30b51396e2b584749cb30a2c16a4e578d0e14fa3f9c5d70c0d1bde3f986f70f7615ea72ac3810765394e3fb87e58d721be637c87e49ca30e0c3614e4f877e0f4a3c4c7ed0f11393664f8cbd04aa32a210ac1fd0429392e02b8098897712ec29f4e4987121b0a723c2070bc616a400b824a9c8b15ac2c640db851602ac08540d781ae002406d452d8a5a15ea721c16f03d5390634d86950b5138fe1c686290d8d38f62be852d876a114e3e087c30ef91136226852d08a5365e2a486211b2d139e2738dfb0e65028610280370b8e0c3c138822e813f0284003809e9c7712d471cc45f09f938de05480d49c6b13e429f4e338afa38c636b8e2f9b161ee238fc7e70e3d133e2d68214897f12fc267853e9c5b17741254e2b87060ed2714c13703191c5614582b489ef1fbc38a445b88aa116c27b853e9c4f1cf43e64e258b9201141ee473d8fde1cf2711c13906f137f605b80b914551cbe6fe872e9c43087401046ff8e7215f437f87c49c1f383c3974e1f8c8e0b6a70ec5e70495386e103824c9c3304ec0c44e17826e062270ac5531afd384e08482da9c230e7c6bb4e0f90021ee2706c16502a60082705c14f02be0082704c1091c0f0a2c16d4d778aae35da702cdff0af91f4e1ac8dda8fa315cc08481f88e2f081c2f4824c8c57187415045af895a1372001c7d30e2d000600180010b5e0f4c3e8862a8f071fbc3c14e038bd2092a3e8c7d10fbe1e12700c7250f751d363fa874c9bff36543dd4dfd90021fc23d4c7c30f5137ee37c87a68f0f0e540f0473f8f0e1edc39f4df98726374a6fbc75d0fce1c9a6fac5591be934e62f88d389beb0e8c0f04df38d220e243624df18be2083c6844def8be201b460a4ded9bc2199a3ffc7ff10021d626f5c28b05ad33ee2ec860499ef164c352460d8c1a1ab43578cca8c1b33343588cf08c17182c2c9860c99a7334c67b86b319f537a616f82f89bcf1cac3fd4de5816218746e94de38bbe1a926f0c7ff10021f523ecc06d17e11bee37d87d89bbf362c3f84ddd9b2a373a6edc3930779373e1c38dce9bb30d641de4dd786aa36126eac20904160de26e9c28b057537462f886689b9f153434886c49b9b1bec387811a9b971ddc392c7f50e4937266d883b08e231df408d86fd8dfa1c426e3c35d1965371610d83990569370e1c1837f166d370608181f89b7f04f40fb4dbd8eee1d6e3fa875a879b0f2c1e6853e9b770c046da4db982821a2426c4db787060e0452f4db585160e641bc4db38a9a07426d8cd950eed1e8e1cd815903bd1c0638087a309cd36be1b4832a9b5b08d46544dab85c20caa6d4c54d0d89369e0b081c89b4b1cec3a0c7ed0e81368e6c083b69b43038c63547c790160ec43bfc6ff0efd1bbe37787c70b21367e36b88070eaf1f6c3ab4d9d859a1f543aac8010ea9366e09b80209b3312b426c4d978cce1b1c3eb8d958fea1fca6c9c1ed1b231dd46c7c8010e5d363640487378f861cda6c5c8010ffd362605882ba9b0f0d4c6c2c3910779360e1da8d818ffe20043ba4d7f873e07826bec381076a02d43be81d30e571bf43954d7b8e4a1fd43864d79874615646bbc15b03bd35d62a3838103a135ce2b081ea8b0302540e4457f8b0214a42bf4d7186760eda6b7c43b08e5) (ReplayFast.packedGroup 6 0x403e40287f70daa14a43634e71872a39c2806ca9b201719243695009828213fc0e44e498d223922803c5df0cb9401611590038b8e170c3675001850a0a92364c6290a921b227ffc5491c7d1d3e3ae874e9ffb03cc7fdc4a302593fe6251865701f611e27f3c43d1fcd3fde31b86310b513fd62b186d49f131a447dd47d79f16199c2978f890fad3fce6c58ff18abe1b527f7c39f019a076c0a5815700ee023c7338fc29fd3032c7f44345868a0ec27f6c21b062d3fae32486d69fd303140104fe781de02ba7f2c21b04f13f8e3b787fa9fc337243624f8185063e027efc5670da93f761d88fdb9b621b1a7ecc79108913f5e0b084d89fab153c75e4fbb85c23eea7e9c23306513eee1c48fba9fa31d8c3994fcf8b8a0f727e6c5e3048d3f2e36a8f6b0d6d3f262b5849f0b193f1e1cf85531ea13f0e0668fc29f8b1fc46f94fc383b60aec15a81571f793f0615d8fbf856a3ef62e1822e9f770bec3ae87f70d893ee62f8866a9f6f0d6403e81c69f6b0e3c2a6861d0d8d3ece10d8fb10d960ada7d8c21b06313ebe37d86689f5b12b427e4fab9cea0ca27d4c4a3025d3e9e0668df49f4b0fac2d44fa38d120c6a7d0c23506513e7e06681da9f3b0b8411a83290ec6201436a4f9b82c20dcc18d4f998a3639127cbc16106353e562a78f938a423af27c8c6491f153e3e3fd87990af1027602a827101393e3675a8a589f1737b436b4f898f2a113a7c3c75705953d9e1708f669eb70ea47ad4f858a0615fa7c1c6d51b1a07b27c0c20d05693dfe6c586d49efb05140e84f7b90063de66ca8df29eef0c7c7bac377056d3dce297844e9ee3059c0ef4f6f9bbe1b127b6c6b91ed71be44024f698ede20227b3c7710db13d961d282da9ec7154c7784f618a7213527afc2e10ed13d7626f84489eaf3d5c2254f5b81ee3a6a7acc0f705b53d5e3cb8728813b00dc04e47a98f5220223c8c7910ff53d562e3822a9ea71fe43cb844e9ea303340f04f4f8b823d3615a8f4b851e18f27a4c4d91e8f13547a2c0430fe93d0e02082289e8316f411547878aa61e1a79fc55303c13cf601b822c9b3701746cd4f3b82720bba169c05f05a501d62de8606804f009c03a44c780be131a79cc03d04593cde2b881f89e6b001c1174f338d020bba798c2ef0b2e08ba797c29506f1186630c82949e5b09a470141ff858e07fa795c5bb08463b5a794c44f09bf1e5c3d6426d84da137a236c46908d93c9e2dc860499ff04dc0fb47038b76109c304407580ea33fc3814f258bd20922382c05901390306376870501813c8e22c8e869e17171c11747cd9e161f32790c3991ba53c7e0b08d989e3b05f409f4f1b874a361a743c4ad1d0d1e86258813e8e7f175c3d043d5806e0ae210ac5b5042a1cfc1ea4f198b9208ba78bc393077a3c561ba82ba9e2700e4212809a9e2317241164f0f80ae06c404b4f0d806e08a2785c73d042d07fe2e7825b03fd3c163b0832a8f9715d437542d385a6178c70d44c785a61f2a23dc4c708f51e7630a8f048f1315ec3c1c76d0f750f8624b879f0f3a1e0c3c483e09e13166c31e4f078c323c1605382949e071f444e3466d8bae16dc33686069e031c946ba4eff8ad6190277ec54f09ad23c6287850311e13bee3c48e5e9df3055409f46f18de203a277bc65708ed3bd601c83dc9de717643044ef1872a077a777c3a703e53b1e05480d28fbf0ba409f47a18ce21812384c7df1a091bc638486f08f0b1e843c24eab8e7214c2734c3dd0b8a1362727c56d03e937062b981f484771e0c11d43e187c2393a684c00b031933fe3c183d499a716ec1ee49e18a06143c4f048019b1e07aa1e9c3d31cbd1fd62e083dc8fdb14e429e84748fcf030c010478f8aa607721e9c78f07a607fa3efcd0904b233fa3edce450ad63b9a3e5c5e304911f0e00180048f8315cc0fc47b58bd20fba3d9c5db07dd1d0e2f386a480570efc01545d18ba21d0a3d8c38d1d5518363068cd2899f0f1c76343d1827239a20fec1fd099d08660fe8218842707f4109421783fa085a11dc3bf07a107fe0ff823a8f030ea46e047678f021d9a39cc7810e711cb63c0872c8e431e04390476f8f861dba3ccc7c30f811e463e187988ee71f0c3c846f58ee61bd23cbc7db0f2d1d263ed87488e1f1f6c387475d8fce1d723b6c7f50ed91bce3fa86f28f2b1fd43ca47ab90021eaa3afc8010ebd1e863ef87a08ddb1fb437645918f961642298c7b50a611eb63d885308f571eac298476f8f6614c23b6c7ad0a610dae3b7836a8ed71db41b546f38ed60daa002c6f300091bc637880048ddb1bb400246f58dea0012776c5531cd93ad62898eb49d8b0f24762424d840e0932752c2051d49397e0298e5e9bb70e946ed429584120a52124c2070491091e103824684630814118422f840a08ba115c205045508b6102822c848b081c12243ef87920fba177c20b05dd08a610282289b530e3c6d443dd878e0f72775c0631c391c5e03387169c4b0f1c7124ee982f6008215fc43d0a7d0ae615c8371057d3b9e29b84789dcb195c33e4ee3807210b2770c5330a6e11d276fc5c11dad1d16137824b80b2081c2f1824a87a71dcc3a2402b805602e41e94edd8abe38ca76dc2070bce091a70ec2071c3913466e583ae898313442604ed183fe0b1c11d43d5877e0f523a1c1ff1da20b1c3a14ecd80c63a023d7c1010041)) (q (ReplayFast.packedGroup 6 0x7428d0c51d038d45ee27f81c68207040c8bd4c7198e240dc688519f9bce36a28cec7510e51466e7d083690591466651c836b16d1465e74480071d0946566b7847701fe0a528c9c15102c60082860c603218146466e583b4a31f36441da518d863a3c4426d518b936e0d446234e8b87363a2a8c4c1610639461e84381f6a30b184415b518386a2271a8c0c235067234428bfc9ef02ee266a8bec37706e20c628bdc0fd004142660a6802087970f2c84c4dbf83ee36fc0c6517986320c6c020822ca2ef188c59d51758a92153453151738732059c2ab81e305660c7230dc43b0c3545c617480209f5f3ebc3bd516f85920c940f346fd8dfa1df28b6c53d08e5459e16b916705b545960ef916503c145ae56d8aff221a285a8b4c16d04660cb270ec05f1c39459e02f8ecea2cb00ec06a516383c2077c01d8e84a2c3372c1db515f9fa20cb28aec2830579456e6228cb9022231aa8acc0db1d1237128abc115188945561758378a2a70f1c1e4842ca2a3038c0f6514f82ee079a354c5970b261aa28a6d121063d452e1bc8dd5051e16a285bc3cb216d44de1cc9136a2932bfc1b58a16a28f00640c65145846a450e5f88ca9228301641224dbb85160e646dd82b4a27f0da4165513d895e137289dc0ab052944e611282b8a26f0adc89ac30106f144ce3118cbea263059c0f151078aae441a897c4af09a94476314911ca25b0e0c7ff87fd0efe0ed2895c21b06de0c5a894c35107653dc61cd8f70a24f05dc2b281eaa043188481051258a9a419a891cf11045a00dc21b512186ee0af288fc20d0545447605c82a4a237193c32985a8a183025482fc21b050141562b784789fdf0a2c15b46518ca219542d445cfa1ea3fba2d9c5cf21810bd62d982f49f6312b482a4f7d81e6417a10ac3871ef907fe1cc8fb08097012c0ff40318062085288cc13b0319278628589e0a22f0e2c84b50dd871e4372713c05b1c4d43562ef90d48d930e343644f51873e3d427b8c5571ee144561d38e9aa1f315cc87c4e61860e3982788c0451e211ed603387b49d4b01147525113874e41ea888c23f1bd5443e2a184870af9425e2a59096a21b152c1d98dcb212d442e7128edf056944260f0908901a9441e0ef81e1014a3832882c16503c5440e3bf8e2a9f470e3c2a687251b2a07447d18da8a2030e740b0869f063543fe2b190451ae143f61bf83aea1f7159c7bf436b8a960daa87cc3a9021207ea87bc55f0af543d60669026a1e708fc32a8deaa1e31ee42bd44e789ce07aa877cd8b0da543b61ba836d056d43ae1cd8d768f87028c01487c2a1d315940b881ea824f03e409350e78ac215f476e87b90c8e363c73f90e581ba07b2871c57321c303e40fc50df9c5e1b521b7c37706de086c15b4f7587323dd418c50dd8a9a074a86dca4b016e2e6286cc48b0235431602f8e809e671bfc0f6436b816e074a191c285075e0dac19182c8849b09340fb4e6182723cca713c41f21890f4e01f80d885eb0bd410b405380a60f4a2e8c0530ba1175600b8e6087a717541e941fd9c4e07f286bc03d01b14356308866f0cb9381670286c6a1a70f9c03450cd807a433285ac5b72169434602084daa19f06b404b50cd8b860acc11650cb8d961372864c69f063d431e01e82b6a18b048c019809aa187159c0f650c18b56096c2fa50bf8a9a0e3c36350bd9b220eca792c0671e4942ee3a8877aa173159c7ef8d8d1c851f0e3e18148a16f0f2423950b58cea181a859c961120a02fc49a50b186ae09e2857c5671f05412e020904aa15b02fc49750ab8a2e0fba854c0430c8939763088e5ca14f127409750a5878e0f2421950a3844a0ad2850c6cb09a9427e2cd8642a13b24d451180b7165d426e01c803509ad41be2b0906ea1330f2423e5097817e074a84ac16106ae0712849c5c10b7e1352848c49b07c6042477b508f8ec61de230bc6170a7d4236104820705a9422e2ab80ad0a7d42266fa803b2091421e0c28187004142162af85470ed9420e256851509ad412e18a904a8d3b0a4416d46978d2e1a742d450818abe41fe7f88e2f0af541f62b8818103e941ee2b8818103ed41e62a39066a0ef151c8338e010af541d62a3906720e738042be507180e2047a837c1ed0553383c2bd42a385520d9c15150558a2e4152836c0dd08f941ae256856f07c6145427e906982da3aea833c38b016a074a832c3a70dd535266a48c3107f23552831c0f507da11da830c0b101ba04aa82fc079025941763bb83b0a0931564824505b86fe4002681cc051a1e096c6815059811e04ba825c5c704610b762ac904a85b30b741ba82d8a0af056c75150278736409a7c7c0fb0cae0b6a71fc5431f1e38fa82ac15b09ad414e0c181c6a0a31dfc298504f89521b92826c5530f45412e0ac90498746077a823c3b1208b360436a50438c8e08cc1d282d6a08315146f9503f850a1ec281ec4b5027d40ee1d28dd8a0730e546bb503780be091281ac2850c4a02fc15250339c0611da818c4a11d6940be324902d8ace1b5a815c6fb0cd540a621e80aea04f05640ed50258b8608b27d1c1411f45408e1d28dd6a0431524363501f8aa63af280ec2e10ee21b5280dc23d06bd40663428f3a9ca7394c6d450178d723dac36a50159d6a2f0270fc0dd1c3d1d3e1c282e10666083c17b874f05511dae3b1876aa0271d5c808c2350591) (ReplayFast.packedGroup 6 0x1b44cd41a980de14440d4421384261b9a44cc48b089d19b615683788427098c1a98355042619b43e4c89924661f2244cc05700ba3bea336c39906a60d54086915f246a226415a82b901b619b43e4c9c70f922a82336d23718d619b472691ca913304347449231113248e657289c7154201b40b78beaa46b0d541a9915f021a089404b9235246736b44d487c914fd457e0868ebf0312025c00c810b1df748d444ccdad239631aa109c2130ae621de0fb805d03f1084e7b882128e7b0e640b180cf03b5084e73c92331132098c1a9887707320d54197915f052e0bc439e83792472002c011818d19522fc464f8253042626a439d806f1df62bdc1f18cb6a4730e647338137063e1a2491c523b9b163fd291ccca917e231fc64f82531352285c0d08e528e7b0a5c178810d013e025c1f8800b004600e40c683e3043332a464f8cb5196e397c2da878b0e7a0862919c89904c60d4c43b8399044a0c341bc8e67246604fc29c81f6a46f32a463582c7198148d657287d9138d48ce1318353113221dc112820507320de41468ec1a10e1a9a44cc26306a60e641aa810d04160ddc1748303060a0c0415a88991d8207ca44cc877031a15c40fc80a5246521de44c8dad10ed48ce010803f09e6136a918c033012d31ce74c81f298831cbc3604be197c2310408a8c72a45f14cc29b847c98232f845ed8111182148b602b8188a45717e42d4522981b63a2415d5227a39648268578a7e916b0f8c2b7847284c7480c131821b116a0e641de8b5924120a042ee8e1b00be018c0f98da11571482690488b484c722d41cc83bd15e632cc1198247228617741318cbc916b0e641de88b513b60d0c65948b98066026245ac399077a2d64913821b04f20434044807d116a2ae48ac8da0916b22d445c91e6a44f0e641de8dad15e545b62b7916ca44b015404d92238012042a907d20f154148860b08cb18a2e070a64ec4910bde19a25f6cebf00ae025a12ec5651fea05dc75b425797da097412b8c9c97db2fbc1288bec84b332c412c825717f932c6658826317dd48765728b07240e29fa303c5970c0d486e3af8722a41f08d4907520d828207128f3c57303ee479c0fc51cf8686276a8afd203176648341aa835313ee2c24036915f074a473a8afd21b24062ecc906835513ee0cbc90e8ad502de48648ea823322bd487690d828b24062ecc906835506a62c244fb806d0732043490e8bf11b6a016404b8301243f00cc15a521da4360a2c08482d4a437480c5d9920d06aa0d4c58489f700da473e8e79142a42f0de490ac05d01b54836906921515aa480c5d98ddb242d486614582d51bd603743238d8d9b1a430a7bac2271ee9485e5848b75239e038c638c34118e148569018bb30732484e1d383bc84970b6c12582d4a423091481b806303e5483e1a08caaa41b483456a920317661b8c85780dd01c62dd41d286571c0d48369018bb3074e361a905c28104f6482602c8e80a40f19248d88d8d9b1a40b2902c3511965480e1d686e6a403158c7f551ff8e6e47f64048fdea3f73afc78751f98516384e1d48e12a3ef05bc19551f182da07da8f7c06f0a2206aa898c5572261447e7e6911ea3ab159c721519b8a921114363516b8fda13f288fc717206e11da3e4c16f19251c668d88ad48c4f0ddc18f42e587061b12070c0e102b205e682486e682672a448d88b1281c304cc8a48193223e0cbc1ab91d50eea1ddc6c5872522d61b547ef852923b2215c5318a29141602e407087d123e1038605c87751b161ddc7ef86d31fea1d343af91f3046a466c325864d04060b94173832d01c205e438c87c90c4e416a8ecc36b20ce2cea709c6571c25447e09991490dce04341da877701ae447c5148a6301720cf462c511f82c2447a8a4c38106fe28a22f6ce9903f104ce37591d90dce0e7431c8133051647dc15b41338c720d5c197839d032605841db87750eee1de46c78d8b0ebe1c9437c91ef229246647fa8235233646c47d086d3065a038416f820302660b9c325864d02f21c648fc831f0d121adc2f687c911960dac42b51f9873a47de18791f58aaa1b3a8f7c33d070247bc51c436f8c720dba8f9c75f1b161da416286d2a3e328e41c091b703a547be1b283811f42285a8f6c3732201466e3bb87250eea466c8a451eb893610da890c39922420c5a8f4c21b0571479e0bd8e9885270a4c30d5071890a41c28b6d16d09f942ee85d905aa3cb0f8c217516f81c645ba8f1d19106d5478634486b6a3bf088418e511f8e4a15541c0836b0e9a0e7459d869f016a447a8e8c555073a47428eec4d106d5476e2f88cbca23f1b3c18e861d223d476619e8cb2857b0dd415e51d782ba0c5a8eac3af21fa0e0451451d387020daa8e8c69f0d9d473e584823516e9473601f84d6a3972b940718a7ea393015402e81c0a38f0f8c23b51c5853e470e106831ca3830d3c1db51bf841645c270fd02d1c3e430a8dec18121f146ee6f390dca3731a2436291b78a521b528dac28f06f145be6c7875522de1da28d9cfdf152146c62b39150a35f43ec3f84ee982fe3ba26e6ca0b01c628e239acdcd0e6946b65489125141546ae589912514711e860bd87a09d33041474c519b8ebe1d5411a8339233546a610d827a9d63145c2568eb0a34f153436342c586d20b1419447af820e1eba8d2c2e91b69468e2a6838f233e))) (q (q (ReplayFast.packedGroup 6 0xd4c6088533188a0bc41d38877048a07dc0868bf10dc6027c787865f07e2002c01180370072063464f8cb509360f8c2da8cb9043200ac22087850929304662281e11cf2304405a898500da285a73cc3a7021a2fc404f8e791e1e015c00580350072420c0c642cd97e248d460882cd15ca0a143d88afe859b0b344fb40d1a46200cc00880d0982326dc0368ada8fb3084c0868f7101ad0b1608b835506a61f6491382c500da45125f0cc1117c2043c0898c5a9b9b42ec4414c53816a3a42621c4ad09ba136428a8ede91131ea42714885896a14fa2f6c573079a17b2441c37f07691f3e34f8e8a8f831ccc38cc71f034d1bbe23c847708763e92345c5c71e720c5a2e3c3170b8e0c6a326c595197d18b6032818c822f3dc408b43238632170c8bc42cd80da2c22164c27b0502016470d42c59b6a266a08bc2c5022e294407092051309045e1628a39022e0e7436e8a6f240e484c50542c586460b3408b862d073a0b14164462d86462d64070918319650c8e08b839d059a1a2c32682c5871602d4142862d06460b12326c64d0d16084c5a18117240e2a441ce92128d17084c589864d16e60b3405a868b0716043406b8b692332314c623848b0e521abc815468f90121cdc874468b8c4a2da2326c6dd022d0b9e8ce82a4822f045c373413382ba477a08bc3912426045c09989852172282a099c3912426045c51c839114e2084c514838d050a0b3450591b10e621bcc16f8f96822f045c1d680e1026648144fb4133822e084c2a68381076a1ddc39291d8822f0b3410982f102662ecc5ac8b29071e02d414291250c5a0c8c162836d022e037407187c1157104ce17381330dc5192e02e818882671c641c882cd042604cc5a28eb707160a1416282df0c5a2d1414287688c5b0e2c391874b039a373414f42c587160c6418d820d02823a7a099c71907220b341c78133016a0a1489287230e521d4414f820d06460c62099c213136e197c38c8391059a04cc1d38343042615341c791d9110a220c44388890a9a0e3c08687230e5a362c3af87fd0da636a4363864d0c960b14347868b0dde1da43e782df0c5a0c6418d80b70082055406b91ab1d320b1c62151ab910a22243af832d065205b416f8c732317055418d4e9fa36607326e6c14123851c661098b75162646ac39687fd1ffe2da22d8c57103f50b9e166821305ce2ecc5ac8b29071a449405a82850e521d442d8432385be1da2173c39105ce484c19145b182c24712191c2cd02663e5c16f828507161da437987230e62449438c4133842604ca173c21316ea46ac3918d8b1fbe3fd4550911316dd0b3634f8dcc8593043410980d716522cec07080b72315085e74480071d3d045e14287230e521c9439587550ed21c3c3a88777059a0b241018117054a0a7c326864b04a616c401282170e760b9c19188b70ddd37366e686e69b6336c46d4523f8c920b3291ec3a703f148e62f7866aa43f1a8434c911a9b0b0e9c6c24dcd8d3e37328dccd8b201537361c892131b9946b63958808a2df467c8924dcda43e1a241098dcd026648e48b791ad141545be1c6828522de46c43f88737101246e291cd0af15a946ce8ce829e826704cc39b88092365487e3448213243d34561d38dd698e308d4638425f84be345290fcb751472467c8d54dcd9b9a038c56a91ada33e46b2797c0ad08763cba75bcb45016a29c2303ca91016a282a12cc25917e632ac12d8ccc8427181c1098eb722cf18e4375506d8f2a1c3c227811b087241b23f2c7e50ef1139e2b284e68faf122c32487d6a2873a240038e6aa283156482483110d9d3ade10983990d3e47d2723c17f1b8136d607190ae8f93196c76782d48c0f0e64109860706a60ef41a9839906e60dd47d946078c0e0d543e48db50fa226a26dac2130c0e1f241d2828b226e18cc31d86dd1b6a19b41758eb70fe6391c7264eb78f920e9414582d70bce459a3e4c2130f922b9436e8b071bdf192469ccec919811f2630383551d6e1f247e68d388f93181c90f835504260e6491a92390f921b2c33680350c4e487269cc233048e45048a185dd00da34e46f752398c0e487c1aa92350f92089401982b8a46b2fc46d6806d138d1f263038355021a3c3c04b8e790f9137be4e38def16e519b61cc83010cd9487e1dc86079bb6181a90ec399044a487a69cc9f50c9234e2908c5e30cb9181e1cc92130c0d3ade36e82128c0f084c75b86dd2439090e2ec86070d49084e1098243074a1b9a907c0c7015d48261c7836aa397195c16c515f9d3237028acc38f1b65090e37382130772090a3eccaa12172271a121c6e304261f6438b83a706ea0e64086915904360adc33a866f0cf20a041218476a2b33b6c3ecc21306ea0e6437187d904360adc33a827a8fb3084c1d387d89df73fdc30dc61b0b511f663ec91cb1d6f0d0465947d9a41242bc907424380aa4562109c2130fb2195c1099203048648d455c856705160b6c06e8f828fb3090c37442638ace3adc8164243a46a098c1a983552422084c145810d22be178c1218e7f1df603744d487d9215e266a8afc21304c60d4c145915f22cd48d63e882129df70e649188efaa4670fdc6135211842637ac8afc6570dc53bee851809684c7376c109c26304261b9c119835506a64504122903700c6484477d9238935329fc85c89a89df7450c63591cb01c6) (ReplayFast.packedGroup 6 0x4b962478bbc8fcb1f941db51719baa45c41bc51a986ae46a269bc2c71a6d42c62f986bc9a0f086c8584c71953a31c453e4c5d98ba0a746834f338ac23cca971c44112894b862858ab2a5bf123c2448b5ea5bb122457a52db8a062ada96cc4a3019a04ba96bc535027d4b5629e847c991b302c609819f1919348633d860c99171e642bf4c0b9a42302c0d08c8aa28f00448a352d381f241f2923c3a9248d48e62419238a5a3445c6e588829d273a4c80052c5811e04b284bc0bf0c4a425a943c6910d91467696281fa982330444034fbd857601047de4e93a33a1d2a193c16f064d1fce3f985d71d25469e1c787251b2a43748d380b1250d4b3e7f58ddf20414b362ab8f5085e70bcc35e50e18ae60e9c87047c98a960852193c7c923a9079e6c7875f0ed2079c1618326a59719242b382e12532200c36c52c99bbe1b1a7d8ceaf1e86076a00ec5571f61005600a801d0b51488e02a922301314b1e2e18230a58b04ec1bc517f98be192a75bceb722fd470e8e18aed06622bca961cdd51d314956067815703b5492e92a924aa58331145f8810f18d54afe01b809698bf0064009810a803b175400e810a98af11bc232842c97b7315c5ed825b18bd04ee09d92bd8d0a0bba083c10705b14aee1078af2a27f08d41a0913f1f414a969528fc4a57346bc7ff47c78f8e3fd27b5cf6b0d753d9e1428f669f3b0ccc7ce51878ae2461a882c557073e033c88252b7870e3f4a08ec70b02394ad63e88a90a567083c64f52b186fa0bea957c37d06fe2c72956c18725570fb403452a99bea42248848e850d394a9e01f8e84a54b0e2493452a3896614fa950c5571d0d4a7e30388b89c8f3a647238020a53b121408f4ea98db2430c75483288e674754399929b8ec647da94cc285070a1bca94bc5491be54a5685c8aaca3ef0b8419a91f69c5b10ac71642c98b26170c1645293870a3f4a347c68f1fe940ce2b7903320a945de19a82fa9bdb19246f6900a85431d3437982f3054136ce6d98bcf168a18945eb4db39b6618848bb4db39b662d0a948c34722c20852947c5230b014a361d083789bbb0e1c6ee528b843e09ea8aec5ef19d1006e106915c802b006c00a810aa5130cd419552878c3a0ae26fbcdf70429473e1c38145239e0852942c2cf0a7d47ee1c791fa8d0f1a1c25a82ee9bcb0e941c98de4a50745141d95281866e0cf45bd527f82820bda93ec2e105f13b9e2998ee68d071a9c34184fc883f107c04c527ba0f61a9a930c54d24c149e61768378a4ef006400580d2a4eb00640695273866e3eac7ef4e1f9b1e362c70f44af895e1362938c32b02da43e2937c33505ed49b61be9248a4d70e041da526985c247ca933c3e30869478e1c091e2a4cb1554256851708da13f2931c389204149861a384d10429497e10e80890501497601980d2a4b7164c32e4dd9874e376292cc173248946ce2a691b2a4af48ec3ba47118e220eda92ac349069a276a7e9c33705c2159c7ef90af203a201406e82830ec63f4c16a52538c3a1a2436751698cfe1a92787d0f922d23c3a928c28304660b52927cdf7039949364018fde8d1b1a343498590a4271a24909524b96f60d444e8519d9b163faa84bd001233a425a38cc7190e4d472e34291ca9bbb37743bb924986920eca167c4b1095e0bba055c2cf01553d9e32485631ecd491e3af8769050643e4084816d05aa08cc19352459cee3fd237ac143028e1bd2921c6470da1489e2e19226a48316f411752359b1e430a913c037045d37961458de510061cc470f5213841a0be2397c72f1be546ce8d98dcea11f423c1d74de5871e15343928d951bc948161708803100a1d6c3b186f905f60cac0cc86b8a3f748246f390209bcb43746f286c6a3bf15348eccf7b1fbd475e39281d09e33011478c51cf8e4e1d7417b4fd182ee15941958fd103d5472e00582eea38b0a0c3b451c386660ce45bd51b38ff61cac10a51ab85760adc785c03d1e15467e20f84fc822f00f401d83168057045c015519982262fc28a2d0fb0ee944961bf82a09a13181c68480d4a06711f41f184aa8c27184c23e46078022001c06a42138442475a070d0fb0e4501b62b381ea805700ac3e8806d0c0e2ecc07089f715aa084c5a2837f1b230cec6c849a9845a00dc18b460780da2b548198355217227da068c1590d16409a036c6e7228a3dc41aa83531352084c3c2810d224a266c303806d188a03445f85125a332261487d872322494666086816f00da324c8fd8bf0a3070cf48e75179867643f2725cebf1c9545ae22687911ffd451681986e6a177385c0ef4d91876636448ea5033805640ae1c88e649f4b45542d44db38c522f32361c0d503c50a6614c86c28f870e3c6d987c321b93e5e1f18f398ade45aa787c10923953ade0b9816f15a13aa61198e9f8c8e037416c4e91a0660b623b3c7670fd53a2e3e386d69cf30a448144c538412081c16b4c118df619923ecc43b1d0d1f267e88326845b0c5c2e3822c854f3aa41534785936e42e4548423f847e0b6230cc6590cb616a22dac74305b1125610c806305a90b3601d803d06390b168cf90dc84331f2416d402b8056045e10987d91bea31146298a29016e2cea015c02b07221b9a015c02b0dcd02ae055861880571f64109811706aa0d4c16283a7182214cc43b8245005601ac166402b8fb20b14109811706aa)) (q (ReplayFast.packedGroup 6 0x18da629c489091e295a321c00b05d2055411646379ee2005c2ba86e723a21a7c60186750cf24cac8ab85d509fe18c608a90808bab1a7c601932b22ae0f366d383cc895f0e6c89840dba3a21b9a00bcf710c861b741aa8353002e126c33d8ef925d212bc65d401f89fe420200bc01f0c860e4436e835507720d4c00b80db084f13fc7b8842081b719f421386310c6e036c9748ca5095f269470e8e4c81b710d4852806107ca036c8aa8c52884f3dc499c43cd879a32ea00bc64307720d5436e83910aea007c7b88675204a005c2d284c5228648a473782bb00c2089c187830d051e39f42138527095a427a213c5f7084e44f42ea40179ee2169426292291cde005c03092e9044e0c04187830d1cfa17dc257914aa04b3b0477cc4ff08413b0698180d722ae3b04765d081040f142c1034ec18bee32ec478856f095a0f8c7d68e7d00ba385c8b484d8896312c477c46438aea007c7b880dd0dce474434f8555180619d433c80d722ae045499284ff0c8605848e484d903821f3625684b10321190e27f83cd8a164cdc103c50f11d904562a38543120d007e2ba857301fe3dc400f816106aa1b9c1ce91d10aaa300c33a8679079a0454291843703820f6498d401f821215cc2ba801f093619e433d91d10dce0ee41a981f7206e190c1034421a606420212dcbf1197a096c6544207a5d2108200fc5730aea081c60186e7077207dc00f83130c8713cc29343138a2a1a9a00fc5730aea081c60186e7077207dc1a990b71ee20c4c33a801f25d2042481b84219c9a4b0a00fc399020a10d41f283e3084206347659119003e4c2418f4313873215cc85b810501fe19f4321841d25d211cc15c8e6f007e0c4a321c3990bee17f421082b91cde0adc01d83771eee1a648a5442181fe08141128ec0840f15cc85b8f71020a03fc0848575040e0e4436e83b906a607dc89d84210f9a149c278919508e635bc797864322e20c2406b83030b82011a3e6c57303ee041428a818d0f9a3b2c88c800b08d2409425d831e884344ec103810906a640dc2b983b903ee0e4433e84211cfa11cc3e6853d0a2a427c65c8bf11952327c1298c06a277081c0848353206e15cc1dc86dd072242dc08280ff227619d498292fb886e4bf41ec861522e144ee103810906a60ee41c88f71020a03fc33e80d722ae4cd42b990b72276107423992fb1de544ee2fb857307c646548aa86a4840f15cc85b8f71021215d4373839d23a219d431780d72276455c99c84ff06c2206c99d820702294cee08280ff1d3245c425881f11df14ce606b9157022a4cde21a83e3266b23c465d53338dce300e31c91d08b57300c2d55331a326077a790c55f0af932965fd8cf119ce32941308c068b4b0e64080828b1e420adc01e80d28b3f16942cf86a4a65f02c46a6c38103a535066a08d4d07f23562104c209056d4cb61fb8c289a8310142078d408b57339c5fd8cf1082a16aa995c2cd1d094ca674281da8b3309fc33e85991c354c962af857b0f721eec6c7872526494bde24092f6a64f142c52b5325a1864c5296ec50b1425301e60392dd124d44262ac8df5014a4422991c489091e4c8628789dea28316e42de83188f9b15cc084810503ee11cc88c8f2e8b670e748a045ab99e22fec6798caf194a16ac2d980250f994c7e1d28716a2430114890481b90364c762a19080a21b0e2c8864875873a1a5c367485d90ea097442e531b9dd207c46ea531997b20eca986cecd1f594a3e0b682a8a13f0c3484f522b86ae0584947420787b24c32099c357040e088409982810d421a649154f1d89623c7298ad315122109362f38ecd0499081e1028206a62f389418e531591f2445c48d5313816e27f2988c5610dfe07a2987cfad13c14c360b48221008d045606b8cbd188a32e45f88415022a42ca983c11701b14bfe55a8a89222e280a84fce25260d3be61748ef894f315142a38a1a94e741bc5398a791b9a29d279ec5c31e793c761748f1c8b33164c84f441d8bb6107430485990d42136c0b492fea6170ba40aa818b027d4c2634c8ff6a60f0c3c26e52e9861a4ba2982ccbb197a2fc4654825b13494c0e2a285470a86299a980c5450a8625b297fc15500414bf621b83d70c854bee29b853d0d4216ec26a52c3934a32ea262c009000e042a25dc4c509750c4e29b853d09ae13540b4815506264b0a97cc48917314bde4b384891779462e34c918aa2970e648a550998392071c0a681909abf00ec84c4207840e09e26a9c725222d30be6a98d5f080a30ba97acca1053a333a7bbc3991eed31c665f8cb9196a10fc638415d82ba011a5ecc38106fe0e0c51641138222044c5ec52e380b600dc04d4e0f9c1e07aa8cccc6b233232e28a6c0d722b63c948a69237083a393449142a98ac20aa40f5514d81ae456c622923719724b8c65a5135817202d45034309861244d268dcf11257e10da680c15d029a3a62603c48f090224a2601cd1b180609541308c069807300c12d8d009a37343461a82531a352696287850b134944861cc803f00864532677c36122411abe6748cc90d5e33ba979c37706e20c7a8abccb922ae2fc2629c5a918a60052313ce6f05720adc01d862689eb13d423652f18302147427e52ef816e2882976c5450a862b3a172c54505c94bae2568e8708aa13f2974ce25061e136a973c5450a862ea2953d2a709ad) (q (ReplayFast.packedGroup 6 0x19c42e380d106ae0b4c13f40d1822e15d40688355064500361ce800f001a00fc01e86970b963e92068c5c7022e11c4235866f0aea034406d83991bae0dcc0b083e681a3045c2e3801501de19bc251857501b60e446eb812f06e6034498346099ffe28822e3cffb00290576112815c87a7004400380d8826713440e941178aea045c3738133002a128c09782dd025a02940b0869f18060f4c26d414d829a3c72105c20b1e5d14e67f987b888e72fc465c8409196904ce00a84a3025a03ec07c80dd025e02940588575022e1b9c16e84ff02c2474434f85231806155430e86750c5e3b7c06c84dd001e00f429c853d026611cc7928e4d14e6151c2a18a14822f0d546d38f71002a128c097812d014a0e441aa83bd06e6045c06c86dd260613fc06e90e12046058429185c7062e0f74159821b20de31c225dc55f1c6215ea213cde71ffd106e36387fb0f3243da1e5cfa321ba0ddc6c442218dba108200ac22109fe00542ba83cb0dce0f348cc8f710c610f9e25d831a879b19e48e843cb8dba109c110c01508360884338867323320f32110c41b1b4e106c1e58ca50442417c81580150d86126c65d89a51db60962110c3cb0732106c65283bd06ea0dcc11080150cf619d46069141056e176c10d860907c60f9c84c86c28837005420d8c19181a306c32b8ca506a60d547e693049837005420d8c191ee208845818ca506aa32ec10389e1258215bc27e847d1d7e3b1a261cecd04f9106e1e585751836130c33980150835130e1e585750986306e1aa93328987306c2618ca506a6380c9824ca5879630862ba93329837130c1e580150aea126c33e86391835130e1e480150aea19ec33886750bb63b9c6108ca506aa0d5c3738ec309853296338867b002a1b0a610c3cb073219d410280150cf619c477385750bfa189c2d1887518371b9c1aa86c2981b19ec6064c19893610d4606c67108ed16ae2b784fc87970f2c6d385aa960714e496a48f180ca0fba30dce0f0af9082e105861a8b570f2c00a865f05e215d4478866f0ce219cc8e886e707223dc41de91990b56081c5fd8ce719e210542ea45ab886a4c7c13f85aa91e33dc4478847f0cf2474498184638abe118a478c0151ee223c465d820701ae2f82478c49b08ee0f8c65d919911e11a8626c84d70d423b5a40dc43d20a9186e1bb82eb0c350f2e00a865f05e20f2c1aa8353103619bc33886730cae3f348cc85ab040e32ea2d5c43507c60f9c68d88f10b55206e1e5835506a60054361849b0cf64c147018cbb13c215bc7758fac8d8711dc20dccbb2332081c1f188f0879700542ba86e723a21a7c2aa86750cf219bc31a841b079632ec29c856f1fae278220dcf7101ae2f8408a847707c6106c1ab88f12101106e23b8f7122463a448a64221844215cc00a857508351a6660c83f718351a0e69683f91a5d189e2d4828f1df5106e601841a8b4b3504610932d1869088600a8575044219bc8e885730835149e29e85370c4d088600a8573247a0882186cc15181a0fdc6074221802a15cc2d284ff061a15d437391d10d3e155433a867908f211dc29e82210a4e0584313d31709b9149e2b9852709e207d2110c57308f210f423b85550d3e088406b8be10c61169600a8573061a0f2c2ba841ba47a1b9a1e5d1d10d3e155433c866f08f214f47a383ca861b00542ba830c879714f429b84d8861b15cc91e849b0ae61b9c8e8869f0aaa19bc23c84770a7a0f8c1f3830d09b2106c26e430d82c205540c68dc084430e742b983cb05ba088470982d9075242341bb8f2d00ce464c18f42218e2e0d8413e830d04421b0a261c39d0d9d118e86f857c863310f423a422786e60db418c42098abe0dfc71e40ab8afe114c1db40178032002c06a4015802e195c23786530c9e11c405582090cde3dc48e883992452017426293031cde089c00a801f0d050826055839908c60e9c1de801708e2118c1d38355015619bc8e88f71020a11bc23586730ce2130c77c8399040a08242cf921e898710d42188515098636fa191c66f01b508269748322840b081410443238732189a116c5590d9d02ae00b84710c9e194c23586570ce219bc05591d1064613142d2863707220ef4169837304fe08b423d860c8647361419146378aea1b9a2d2c6a10d32005210bc523086902ae23183b906aa0e4400b866f0ce602ac8e88f7108de19c48aa821688c7005c33783238aea036a10bc0d722ae4c0c7658435086213fc1e383d71036446a00bc21708c619e400b8f710b49005e10b8463002e19e460186370aea0c8a231c0170aea085c60186e71bb6085c31b801701ba118c33a905f1ee2450c81b915704b242bc4874463842e18dc00b84628bab329484044638aea300c191c6e71ee2450c78b42178c6e005c10b849b08c619e422f845923a215d4373902b064516662a2854316050c8e2ba91d10dce0e448cb84af077a0dcc191831b0976369c8bf930f08410c8e0b0847b22fe4c3c65d42179ee2035c10b8637002e03742ba9157022a40ac373932523a213fc33a85d4842f3dc431b8ec11c3a131400b821707221b741de83730b3208b41918161099a4ce22ccc27f00be166210bcf710c6e085c8ab81151c3a005c06e85750dce4c9427f85d49d8319f470ec67523a23dc477c867523a23dc431b80171b4e3b02652c5450a8e297a31bc0171b0a) (ReplayFast.packedGroup 6 0xdf41e351878a0642021a2c37d068945d629c857ea2e30d74664515398061baa229c54721ee114c72a4f019e021eea8a6c37d068e0eca7acc3a91eb130062b88e6897bf2fdc60085d117bd452e06e9236a2831ee42bf513d8abe3faa89dc49314f137ae1d28deaa2630e4c81d4edd819a0ad2688c55f1db933d624d88b498db143c84047098a861c0a12fccf519c231b42e88cae84a31c24688825104bd448e2a286c288e71a4423951198a1e15ea86fc55f0a7215e2698c29d1a61435e2af9076a19f18947c850cd87fa105460e4ddfa05a377c7ff41b98372077a688cd1104aa348a865c351001d38ce2af86471c6542de1078c549cd303dc73450a5a59240b284fc0b102554266220843f18a1425e266904887cb0f942bf508d81ba430a812c09102591d1672c87451bb53fee1c590969fc30e541de4fd7870640827e6ccd719be0fdc6744fc39db239322fec547070229ca2f3c5fd090e179a60fc405183d3ece3cb87be9f53114c1d94fa59aa61eea7bccf790f753dd6066812a89a313440e84d05841e341235ec5eb0d793d5e1a483831b9237ca7a3c6391fdd3cde1d181e29a77033425746998d3210142078d3a9e6b1a7c2aa84dc9e5f0df492b92489e5b0b8419b8fd09e3b1b348654f0b87063f82783c57125e13bee04881c89df3155426b4ef3870644a2775c4930af9095e12b87a09dbb12242be4ecf9c5e15e2765c275045d3b1e1d38f369cb30e9472c4d419a82100c20b840d1a853b0e1fa840118453b062058c2a9cf3336467083f917f5186e2b0861a9cd30ea40fc4e638b1214fa71ec40f246536fe6df9158884f109c88b4e319c0a482270ec20104061bca709c54d1fb242fa702c0b71ead379e1c787251b2a466c86e4dbf9bce42fa6ccc6890282468a30ad1bb217d17d6308861505b516b62c9859b0c7d0c362d685f485270a4c1864d89871a188c2a286c69b0b0e5488345bf8b7e1b2c3514d379cd2135a693c3bd072e1b8a68dc61124b618f2689cd13160e17bc57b4d138be217cc5e14cf7871e372485f4ca58aea1b8a60cc50f1831328602b90ce8d831a2430e86c09917016401b826b013531d62e284b6802b121c310801498e30e540ed4c1b88aa3a1a60cc545210129e63248edc94e7158471e4a6d871a188c00a49e1867a0eba42ec56d074e07da3e0c16f1c860cd43e0430f861e3c2a3d0cca11956094c5f9479da32235d23c6c5630ee3411471547038ac21b0e2be86839c5e3f7a32cc3951d1d18be29e853709a917f62fe8965090225aa2fec48f09122eea2f3c48d092625822eac50f0afd171e1d39186897b05bc15444b78a9e144c6cc44738a9a15e46ff8da888e3424c25e863c88df1e340f5443785c24962210c4991c8910761c186231fb6220a1f2c6670df61efa1f0c79907c10f5e1eb83b287c3142c2bf43d799161df21e4c5f90cf90f1e2bf845324910c0614287711fd50bd62ae85030af50b361c381d085271a0c20784051a4d091e12382450b263cd2124c2290456001c2c98ece829f053c3d042218a8a45d2016c02d05e9082e0808e78840b1964149413387323eca08bc39f1f8503461f983e0802b1514702400d9ee20814610801509460c8c006400f870204ca006c575040a1b9c006867523a100361028015094615d409680fb07561b9c077812f001e19f4329864f1e0e003406c400f840a045c0688361002a128c2ba812d01f60eac373839d01de04bc31786350f3a03648aa8dd50612003c2d485e704f9081608b801509460e448708353077204bc09680f50416088416684ff022e034400a84a30cea081418085f70bfa092415b8377078e13fc7f4914b096e4c2c1f185ab22d2385c7bb43019de60b4e2cb8cf6859b13fc00a84a3025a03ec81b80f5025e034412d89a505a610d4933846f07ca217433e8fe9055e49e47fb424986020aac1bc420b841613fc08b8353002a128c09782490ce204b407780f501ba438406880d9001e00fc75f82cd23ca42bc36142cd89fe278420e916c8417005408b8353094604b407d82490cea19c41dc90e10dba0e4465d82cd0ade42dc2ec8703079217f410588b4879311cc2ea42cd88e24202124c11706a60054251812d01f640dc07780f5025e0ee436e839101a2092433e846f21ae393453c82cc849343347268a79210213fc4d282d325f5045e00a811725b2045c6018248864703e40964249822e00541918671073219bc102864f0ca6195c06884a3025e398c06280cb20be0e641248259084213fc21b89a505a63fa48df83d7231616a2191c015022e4b6408b8c030aea1b9c00a81170b8e03ec07a8a6d064617e470d8fe48647005408b839914da19d410288f10b8e03d419183bd06e6108425184ff1de617dc53983c7878e0f242174a7387323fa48c5862694db00542e380fb022e0e6406884a30cfa417c981832305660ef4113903706e6096418b84d3210210de27f8437134923c62dc8f7490e713c447842cda10213fc21a89a4822f0054251812f025a03bc08b8f7123a21b2c16680d8822f045c31b46c38a06143c4cc46978a1e263208bc0150b8e03bc1c88323077a0dcc08b45cb98ea34dc68944718a8a151c536825d141d0f9e1c686c4822f3dc498340db8716074a068c575022e19bc068835501b503460688da686473ea400a42d3a2a6142c43940d1822e))))) (q (q (q (ReplayFast.packedGroup 6 0xcdc4e653938aa21b3a9c8c14b0fcd4e3e2ec91688cef19dc67d4f7b8a8a3dec7f8537f8a863442884c3a322114ce683090c2a4634ce45c14e8f804205ac0638e8e8e0b124c83a46138c22184a090c121246109ae13587048b4316849bf53058b424c1292dc5a124b54b0e2d092c2a61f1684987459f8b42167a97ec5a125f94ba62d092e898cf168463347e78b421f9a6c2c5a11b09171e2d085c6a0e3168483846278b42189a43ac5a110e934062d08d009abf16846af4e478b42391a774c5a11dd1457e2d0915e8c33168430c46ef8b421bba88dc5a1223531ce2d08c72a39316848e445ed8b4217b23d7c5a10f5d3a662d08e988207168408151078b42441a7fbc5a11fed19462d08650a10f16848434e0b8b42382a706c5a11c193fa62d08fe8899f16842674e418b4239022d4c5a10b5100862d0802083bb076c0ee836d0a6607da681c49f1d2d0986287852c84a7340c1308d1d04a630e2130c26104aa30229c6c0f924ad4e2681093890fe14e2e3108cf6a713362c8175387828213629c2c49314d93dbe7b78ff48a4b1494210538387524a329c0c21f1fdd434678890d0a6ff382c70b537d87063642083c23d020d4dee502916f158d3ace28c8eb2a55b3fd42848f6a8de3013405186f08b47168c31f406780ce09b2024c049004d499622f82d8a2d718a48b5422d874608b2919c1f503e614cc9194705806e1c1290fc14103a948161c0852ca31f0d247d450f58706463a698c3810eea1ddc6c787251ae606640e84c5b9a62316a08bd0f5022d3c7e28b8f1e9d87155490f4e3d88063b0a6eac4071c7910de19a8436994300d46504d9b9baa366a710c54f1c41479e2dc86a2a28f159c0f44ecb8b7a3b2a150c3850541447619b9204a1d315bc9324f67870a3d9a684d1471a111bbe2b786eea0e30e6c8f34627a236189a164c5b705912bf61c6911c95d702e483848f18b6e23c2571c1052559084e1ab82128b8b17142cc810d0a8e150c2948541142a4dec6038af50a1a15fc3dc87c51b1e362c3bf915115c62bac1d181ed21d2037457e8e87087a40b43238e7f22c92bae578914d1ee22baa9bdc5430b8a41ac3478afca6f312b428a92d48b8b16642a385430a52097450a8afd134e12b400e8eb10a2e056c81c85c50d3e3cdc5788aeb007e0d241be83dd217a05b496a5377a4761ee27d4cfa90af53b761cf8edc9d3f3a7c1d9537585c23f429b9c54b001d4ac66d1902e9b270cc417092b082230e042b085fd076a04446c953718abe41ca7a3c3a11e8d1e761c0879ca6df0034015536d870e0daa9b5c51908410c46188835ca0b702e482d4d819b02402a9b4c3810a960742608cc1120594d9e93593659fe61dd29a8c68926a14d8e24f8eb4a6c33954268877526bf14a47bf535d89523ad29adc5211d2d1f6e25087da9d3f1dd46c78d8b1d3d4d662a28f56a6af37fc17a4f619d2e153c7b05355a67a314414e8c449b6336c41d94e9fa1863a7c81653538a8a15ea9a8c141096d4d3e217827708594d362a390809e6f156479b45a7871a00522d0c5a70b421a929a5c50b21014d262b38d0aa37f15ec70080da9a2f109421584da9a170a1480e4c179a16345c1298c169cf346fc73c53478aa610829a2c16d24894d0e379905ca68319246684dd587463752400c52910014cfe6c983b6a67b32fc14ec29d193d4a261709288a677022410e82789e3f1a7c78f4e5d85b6397416a53398056258a99bc02b125530767618c1ca66b004400380d29b5705dc19b8daaa17b42f40f553338a9602dc007533187523a6a8b9c69f22e647426e0c0f91b814cb61d480f703e54cae2a186291fb54c963e2877f11054c6e1bf8a72a62f12242a18a72a61f0ea42cf530b8a2232ea984cf3908ee05b43238262a5d30e542a98f3f25d2077a982c57325fb07e443b9106a5f70d447fa92f19b023952974c85d24b644528a8c56122a13f6e1c18fdb07694b561f185aa82030a2c0638101205113461c084d0a153136485484d4a5930eb437546fd8dfa047a930cd8f1ae536e61be92608b3f15b474d859f03ed0ac63928d9522b236e436242ad855a0ac41bc52c3811601fc010525b814a00ec2cf525783f248ce1b681e0a43f1a7c62191d0a2c345848334d9b8aa215b41d181df1e7e422474d81f7014a167e2cf8d9a8b8f167c2e351e78b3e4cc2313c59f0c4d21d62cf88749a03167c6804d5f8b3e357a723c59f1c8d3ba62cf8ee8a2bf167c8af46198b3e1862377c59f0ddd446e2cf911a98e7167c63951c98b3e479a3d7c59f0f5d3a662cf8e988207167c08151078b3e441a72ec59f1cb93fde2cf8ff68ca3167c32850878b3e421a705c59f1c1538362cf8e0c9fd3167c7f445cf8b3e173a733c59f1ccd39062cf8e408b53167c2d440218b3e0082765c0371d9546fe8df8bf707ea2fd28dfc40d0806335220dc545083536162cf8d8489af3a7426b51bb875a1b928cbd19723762c6c3108b1ea37718a43118b8aa32f2e345908625172d465613782d48247048c45c5193806a015c0d680989f9f0e042a3919103a53886256851309a9351e0f184d709b2325601f8fce98cf167c15d82b7014a3882632c37706e20c5a631c20f05451f9e2cf80c90fcd2fce64a8bf3032a3202220c44118ce319421f8c6298cf11142238d468883358463384411a9d462e1b283b2878f) (ReplayFast.packedGroup 6 0x225a44ed0391079225e66c8f2b19e121f620c87d11122154c2a48c57207e224c1bd887d11423cfc0ef873d018e0544843915e91270e2462b488d908e444c438486190ce444c41e484d8c421b7c42d48138c423d723d6c4190f5a1b7c427854b11611eb69d4885b0a962342272c3c50782139220cc7ad109a1064466885f26c623223d6c7ad109a1064429838110be232428988130fa24e9c44b47ad8f5a213420c8dfb10be232440eceb1003a325482b47ad883220f442684191bf6218475a851309421eb440e4861a7861064464482b90564134430484d9bf6106445f484b9b2a1c948ac93511b51205e8438e4e9027106442688668f5b064c3d6450787ba388220cc4191bf6141c43788c510be3ad446a4507893e12846fd8419118a141c4098825109621646bc88450f5b144444645078832141c3d6881710df127c408c8131cf51eb6283854f0832204482b8e1101621eb446e849f1bf6231c75a88d710bf141444447ad90260efc3d6885f10de45aa3d6c549077e0f141e185670f5a1e5c225886f88fe3912408cdfb10de222c40888929117153c4098ebc90df212442d83c3078a15242b39102902315241e283c310221dbe2b3876f23f9205e43788dd108a159c1a887a88a0f227c2b6854f102610646fd8e9708fe128440b8e051c52231446e88590fa23dc444e903f11163844882839f108a3a0c0ef850722be3a3c0c388d49c8f1414288883e902f15b474b8dfb102e1444282880d103e38e683e8181095a38e244fc56d102610646fd8e2911ba3a5c44f88c5109621643e8889d207e222c708888d1089224e44988c69c5315b44098d02914b0e7c70a80c703be033c987489f89422092449c8271096216a446c10d077e0f0437ec06f17f6336437e8ce090232194408884b890a381241ac5491e1520ce2b387aa9027144c35347e98eea4ed23d4c3c50786152482893a4883310643f490b90f511fa620c81e5109a1d4c8248d790aa2059c2b587e91c891f7632f8dfb077e0f0440b87dd0bde14442c7ccd919e2163c67047e9a172159c41a837d06923cbc85e883f02da4baa3eecebd10191ea627f85210a26222441f47538cbe46ea37ec03900b60262334c77f0c5b0cf41db441988323ebc6fd862d10a2120c3e8884b0c9217bc33491b90fa918b63a98df50832422482485511bf60efc1e086fd1af21f742508ebd018637040b68137210e18b43d484cb1182120c69f47dda11241246fa83a30c0e005c8b2915f1c521dce21e8e868dfb1d4c6fa80b10832366c1d49089209237ec7e380c70f4a1f743b98893102620cc03786fd1ae11dce6fd87728fbb120c24588168f4b052c72347739ee2192419e900b100e202c37d877f0cd20ec42f7837d11491d4e3b98faf10b610643a987a50a5237ec46384830aa60f043ee888d073e38547e380c71c2244140ef8e83104e3834423915f00ae01bc0328bf68fbb1f44867889e8ea71dcc20c8faf10b6154c2b687930f36362c3a987dd111a18941bf87e924ae1f4407c889f20b6209a3f4c88d016240043e8889e8fbb154c1cf8e15018e077c067930f2016227a3d2cdfb118e120c1df83c30892112c31280b11c2a22323b9c4190ada3ebc6fd83bf078618842a4838320424efc3fc87970892114424180b110a2205c2a9938c883337ec1df83c310ca120c20c87a510e110667d788491bf621941d18483077e0f042f793b308321dcc2f787dd0fd248e430e822d0d121ad29d9c5111aee20aa7b4c3c50786158c7b48ff49fb306048744faf9fb20e046fd8faf0906219440b8f5b11264e9e6c083b49f5f3f647d788111bf6219432f83bf0782128466b8cdf0b1e4572985c141276d3ebe1c08fd91bf64c2c40b85ef0fa2204c3248faf07694c2e2508cb89c270efc1e18e12909b4e9c9e593cd10b637ec428854f261620a49d98f1f21f621343ba926ca79b159c2a5838127994f2e42993cb0702159c9e6c3c5078641441da53cb870214a4822d04507694e9e6fd93c927524e9a9e4c3bf0786219443388490906384a9e3ceb3278b154437253c38a1222223d4c56309d33fd43d484e88f4b0e0c2a487a4a783154c1cf8e1524b6077a9dfc3830a92315a9dec3d921054eee1a893329fb3122c7024889878a0f047fa85631111315e1df83c309161e963108fd920410f6e1f185ab22da3ce425984b50ce2315c88d83db1d3113969cc87a509c94ee67ff86290ff21e5c22853b78d3e12da702c3bf0786474c2a58e04a76b0d4472a53b384ba215241bc3bf078a0f0c2a580b70f561c8c3c991d30896122c45d4739906e35e442744df89be112a274c3c5078213a2298c3c5078614c439c81eaa7634c2406e90aea75f059c25b4565878214242718564a74b0e0c1d94565878a0f0c2b285090eda1e949d24fdb8a9218847ed53ad82b621629d3c567274d4eae1f18854a75315342a48852a17f188485f4e138c42384a9d3c3c50786440e8818530a6130f8c9844dfb8a9e147c21044e389c637ec4028ff4a74b0f141e0817109c94e8e2b88fac98e700ac4b840ab8a1e02aa258c4b118e54d0e142837f26854b969728bcea7434dfc9cfce0126d94e7610d920aa7371524688521b842a486c944539987860f143b644e38a5614a427152a9874615649545397873e03346e953958c32041a6f0c6691bc240b24e6c33d0686)) (q (ReplayFast.packedGroup 6 0x21549d5849b095a16ac783816d02fa060c4248561105e07bc29b843d21060f6401041ef8ade126c1e283c308ea037475581ee905f12b42d581831e0e15bc0d685a123ca20ae21e84c0904f179c2be45b98b7216dc116478987da16aa1dfc3bf02f21e24413850f108e3ac400e8f711d39209e6bc880c8f071e0c824480d82f2143c2af883d0a864e643d347898f12143c2818d79107d1e2628188d6877f05e41df85030a1e20fc3c488c8877f0efc2af8545078a0f0c6bb8eb106f61a247f186c48f8305640a690270fce060c03b81c083bb077483e8157029603aa1dfc1790a1e0efa3d3c8030da91e0e2b884ad02a6059429d908b210e00841f493a28a7715c4256855703ea495c29d9086877f20f41df880d0abe15141e283c30f561fc47ff87c0877f157c2a283c5078620f43c1939a82f30efc3d38178904b0e7c7cf41dd830241ec83e81dd06e60db407881df25ae1f9a407c57101d607d441592568f834b3441747a98aae12b441c47a78a8a20923c4c5451c22415c058880f110105e644483bf02f24c74464417982f20efc2af88270f4e1ea442687890a7215ec2a188668f131e2485c883c8f53209c3d387df10e223441df87898a861e223d3c3bf0abe1ea446885430f4d1ea60bc83bf104e1ea43e0883d109e229c9b2914c902b3a1c831843d1c191f062a188248f530efc2af88271162150c3c488630f5215c4244883710291ea62a183c507861e0c2bc417982f20efc41388890f52056c2af83c50786412445e8ef10a6e1504468876d10061eec36b85790c8e11fc24088b5118d05e61d6882702b605e23d4cd7911ad0efe4138889077d1e4e3ef886a89c715c441b43c18ec6138a1dfc41911a60efc1e090390686210a1e0c41911a60efc45b83311ee222aa1dfc419078221ac2b387c1116e0efc46d87a911950efe20c87c10dd610643e088b7078221ac43287790e3e1dd46c790c301ba21a41df9049099a1e4a434c41910b608b475881410cf2210c0d5806b08324664096882290cb10641d9926d06fe21864558c03110d1f0620c87c12072210a3e0ce7108320f0443585670282059c3e088aa878310642b88865078237d443043c18782218620c9202878321841d683bf078221a46708cd9083200ec2b886eb0bca134c27d86a5045a07d4739863901d64422434c4cb077e0f042778cd490c315c420c886110cb137c45b4861875a05e620c817890bf35e4421485b9e6e1564621822c909f059c7618f36909b15c476383a71bea4124422d25b03ed20e628a84d8906f156407c81f524ae4224415c0c3210d20a62f586ba8f130f141e185610f111f7e2b884de82a312d40c281510fbd209e20c88570e72106442b88258abe1e9a40fc4190a8a1524465481381d648ca407c3bf07864ee2075c0f101d600823eec3a723911eb62a293571be51e9e1e283c30f111e4e2698cd88e73150c42946fd9c1a3a8a274c395074e4c12272cdc91ffd137e1ca83a725f9112e11a832c88930f141e185630f5510662248dfb0896106426f84e909ca230481c8f71107e391c454834d0dbe235c348901689cb106427484e51bf640e442f88650d1e20e2274c44b089237ec428885f10a91396225841909be112442e92e902da13a442a4419883211244598dfb10be22ba271c8051fbd137e22485630ace215497488688897137c1e0844b0a0a138c272444b9bf6112c45f458f8bde1ad226fc44b08922322225c449078a0f0c2a58f690a9e137c43485670eda112c39885211c8620fa26fc4490a96163c7b4854f09be39b436f847f11ae1b8470988d488973af4225458f889210646fd88af11661414272c3c507820f0c2b187a6889711246fd88c110d2112c40f44df89fe152c2248dfb10ba05b426f88c121c2207c36f8485113e235a26fc56309c911262898448889712142b3854b09bd112622484191162112420c85690896340c45d444b9faa106422488150b1e218c2b487390fa222442948dfb115e120c1df83c30dfa02dc22591b90f251bf622484190b1e218c40a8dfb115e213c43e86fd11791ce620c8dfb115e120c32f87388b1f10646fd8449115e15a42b3858f117622c424187398f5a22f42a8858d083222ec6fd88af09061eb445e84a1102a20dc37ec6fd0e711eb61df83c507861524409458f88921064458844908321b6c45e85670a924e6492644498892154c75e84490396154c77885690b1a1eb42c7880f0fb9163e22481cb0aa63bc497485690b1a1b7c3d6858f1bf6209443288710a92224c37e882a904b15a422485530b1a163c6fd81cb1de21b7c3d6847f0f0e02c41e283c30ace203c41285490c423ca2412c8c70dfa211a407d03908911eb63708dfb0942231441286fd275a2112224d0311bf6163c43086e10f5a1b7c44b88a10892384c41384df0dfa159c44644498b1e225c36f87ad077e37ec43086e111420f141e1880f10b6213437e844910521e4c88987ab0ace4f22450c82511ba216444fc3bf078638c2430c6df112e163c6fd8851118e384c430489788fe3ad2430c6e11189137e1df83c5078602dc26f479b8f361cb488b458f8dc2163c46646fd877e0f040c985110df9163e44b86e10dbe37ec45f88d110a617bc2c78dfb117e1444430889d909649322c7c3bf0782163a44bc5530ad216343c38dfb117e0efc44e85ef0a22) (q (ReplayFast.packedGroup 6 0xf6c84380ff063139ee2aa8e610a7d39ce01c87f49cc3155421d843d1c82382c26c4e51928629e44b24e47891e4502721c03900860702718c55f0afa1ee487d8a0515524e8455f4e2f86ae4302714ce4110b5332e1ae89cd1995384e15d82b90082399a677c22523d233ba704c05d1c2d339e2ba84ab0bce339a6c1c9cd22e1235e24d83e311ad0f1e2498489174d007e31b8559078e15d425691051b06007c27f8e87087610f472083eb0b56365c46e90870a1e23826a4c50f11dd007e31b884f095a35242ac83c70aea360c4668e87087639041f5801f0a86246c84b8d96803f43dc00f87c502da1dfc154926d122935261e3839f12b2150c6bb8c6d11d51ea68418e9d0f5134fe25685aa983f35246ea8c1f1a7d38160c390871cce02ba6fdc0c71bf537fe74c84b508da16aa6fdc0cf210d372624792f89b3b14dc057401f803e16aa6cdc5430a8a213c567421f85160ad410f93949aff122479948dd83062372151c0c70545344631c8dd2878f34447088d9d1ee20e7c2ba8d9b0a8215142a18d7f03be031c256906b1c1a0fb46cb84ff099a360c97283c7171936767088d111ee2366c2a190b913b1366e1cf84ad0aae3a0c88281df1d1e0fb400f8d97a0d216aa20fc05b083d34464668e111ee234426c9c21b1e8d34466c985751a220d44287835d073e155c0ef8ccb0dd61b9c2668639045934464cb89910a86207c6884d93956a150c63689929b07459c1164d0386ea21dc73341038ae20ea40fc81f7030a040a67fc3411f4132561c98c950dba248264acff11006365457e8da906aa375c3448f9a98af406c3d78e5895fb3dec48a48dd82fa008246dc51d00424b0c82948d79d4e060c8b648d5856a0ae42db8f4a91a7075c0ef48cd919a0e7c468c105220d2336882853a8e7b054439e915f1d32061c8438e6710a5232e73b8ff0829f41ec1b98181029e457a1edc49b07b523262af9074918f44f42498e2f0ba9168e10d8dc505721b2c8be40a7a2ca029c1bc8e611e7608b42cb85a2918b159c7ce48c38baa38bc89e45ed8ae633fc2f648c1a28a18b245fc3a91b3522f68a28d7091771c943bb926c916f451493648b586fa22ce1da8349116349a43ba47a59f66113230fd36521f90a8e06780208423187c10882a282af41240ab87a51be922be2f88fb924a61ada455c5471af922a6849863e914f02e431282a48c6718ec31985a8914b451493548a1870e074a44fc057032122661d3927a912f0e4c6ec48939efe1fc2448cf7f0e4522361cf925491134d941da48878a8a15f46ff8ffe87971c941e546ff8ac21bfc8a84881a4121c943dd939a90fb0d9c1b548718ace1dc2252c4a50c811bc62a988a482f305e437847c382f21f0a346c1790d191bd60bc86f4800b05e400246ed82f21bb22c8c1790b2121ae06e816d1c9d21a628888678bde1aea432c6211131218e310848b1b2e199c1b38d9c90c30a1457e485f80de4a7239ac73521852166301867c90af153410a42a19b2a0a847284855a6ca38aa429c43d241d21463238e8a90930e2400a411182223f3a423ce0d03bd211681b824500c63bba421d04924b637d23d2c0c70f49006e3b4801b05f114c61ce861d0d9614c241fc77724d520f66c18fea9073191c419c3a91c1102ae1a880aa904715f440fc7c50efe49b2072c4870bf9030602680e50e4a3654060480d8eea1ee43f883b30f574d4c35882e4818305e41c7854d22b2074c8108131005203023c9c2291eaa43423b7cfb1193d1db614585659c3e3f12298c31f041a4492224c1671ec510667d2910e878b152c0708d4c87871c8c3dc87f121ba466c2be41798832157c0bc83c5078642143d344198832232c20c84490a621baa224c1790a961db420c8531116e159442183810ede236c2138db9110e22ac1cc802b10461e4c3ba877708921c946ca91a711a6074c36382250162187407c82bb06ea0a340fd47938832159442181790a624ed445b476f82f2152c20c8531116e1594421876f0e4a1ddc3c98887017e432a3c9c4190a6222dc2b2884318064534455476f82f2152c20c85651086085488b88608edb10644358531116e05e42b28843276a1dd43c9876c8acb106429888b702f215942b3856310d6234c969882323c6232a2b2c4190a6222dc0bc833d25e21b52298c41902f21e4c20c83c3078a14c442186a722261dbc435453182f210643c984190aca4384435856702de14c22b2c41902f2208c2b287938a96232a2b2c3c3078a10640bc85650f561c8c01588ab26da232a2b2c41902f2156c2b3856310d6234c8898843005622ac10a81450e4e1c7c1a691ef118614541f18fad02da486a0f7c2251eed05e60f7841902f220344694179883207bc0bc886b0f26236c42b856510bd203620c81ef10ae1e4c46d884f115605e443583a31aee210c406929b100920360f7841902f23f7c4354179883207bc42b879311b60e8c0bc84ff1aee210c284851111a61e0c461479383de106442b81790d7e1b9c40688430a12234c3c9841903de215c7b888ab103e1db47e2480d83de106481c88568edb0f141e188328e730e9c2b888451d8d078e1cf80cd03c5075e0eb81650a76496c8838061274507ee2b8908703f50efe6de8d9283df0efc39c855f077e07bc42c83c507861db43dd910f10a507be1df880d02f213fc285850310a2) (ReplayFast.packedGroup 6 0x412404488dd036610f467390330bce13b47194fa5895646622f1c099043a00cc15c8675241516f625986a4803f15bc2de805f003e32322dec26f0b7a3a9c2f180d29f37431413f801f8bb2007a769c4ad2136345c04c47bd8abe1b5440487370f321ef496f857e8feb45a435185f92739134e3fa84d30d9d384e2aa84ad2106135409b86cb1c25345e02b805b1f591ef68a892ed2101185e30b921087d30f8c96a8ec9160509be38b826e80d30fa403445c7a4be4cec38b8c0c8b7f0f8c77045bd9c36007a137c01f0bb609fa08cc56f08ee11d421d9006803f09fc00f827881a709fc13c85bd0e7d00c600080d30b7e1b742e386790cf619cc018845909fe3a1c2a09080806313fc23f857f0f7a1c7c3df870f0f76365428a800106a60d64197803100d609bc13882b90162048c08c83ed266a452c9178ef116da05040d589cb1be626f2018c515049e0a5c2778d1704d23a043a180070b2e0f741498cb50062327a68bc24f04fa389414980528b8f00042df86dd01a6000428a85c6939b037465c8489091e42bc55f45c786b215d465c84891f36151497245bf81a614547a544c39cce319a157c56f08ea10f492e40d380020ee415785bf01a619e433d849b095a0d641c985c70986117c8bf85aa898715c443b81f7030a319c681821d0572048c26145c7895a0e4c1ac8ec70b8e09c44e682b88b8f4b0499a8f5d1d0216ac13e83eb0d4a0aac76940d3895a000415783b906b2345c2e38f772332020406992d49a2f00042df86dd055e00041ac93031f3632e226bc4d709b116fe15780010aea3e9425584ad0ade4b542df84590a7e155437145bf86a60d641c98ec71d7e19147ae92c104e2345c2df8e6e9ebb3afc99a8f5c9f4b12b400083b906b23d2c2e38f771f430f8c7cfcec908ed23362b781f7030a3a622e3c3930ae23b1c0fb8185119a3b1c8ab80a50b8e00fc8f24ca9896a399c34348cd811a09c46819087014a0ad2029d2371952014c65b42af80020e4c15783b906a60d642568557220a3a0c46681df03c23a3c7cf867b0f123b3409d922d06f20aac13e4f9f895a00041ac878900ba48b48cc4f9ba6464202157c00107720d4c1c98f4b194a15648248df5018e12b4706808125aa3b3409d928d05560abc13e938f0d9d3dde8bf92d49ed3399c3554f5da4ea06227a6d143098a3f027a5c5750956179c65c4f298712291a646c05f00aa09fa605c28b07263efc6fc4be79d8e00020d2cc8d181606940d18be69e13164c7844f079e9a0ae2771c21b22fa371272fd19922b638c699a88b89adf15142a189ec8c27170c15d86130c79334630b865c94eb29d453c8a809343268437f898a8b870aec2e182b48d0f1a1c1bc40af80420a8c0574b6d8a8a150c5b64ca784b2091c6534cc989661a1c8da85a89603124c2448b008bff17fc9454cc78a3a4b52662c2e1028a45da640c48714f130862aa8f1e8cfb10b401c843484db0b64136867c939b00cc737478b87c6003424d8ee30631183e1cc912a81a73afc0c4801901a6456a229c50b153500060008c210f9510fe6b78e7d10e90ede249848914c908ee2858a5e805f157c41140238a8a151c52a401f8b7a1812004c28b270500062ba87cb0002145400f80230012126c256802f25a9002624d8515095a0f8c7838d8306ba273466583191a9200241ec91e5085a331492e86752131008e3e580010936145425692d5003e15d4011802f8dce18e42aa83a10d9e1a6c34a843e8047000428a84ad07c64b543e5849b07e247e47838ecd1b060d744e68cab063212246638e5f00460f643c5823b1989000600f8001005e0edc08a89171e761584341857a876f0edc65d85171cf50ede0178001095a1f2c27f92e1076e18e42aa83a10d9e1a6c34a862707d6365a1dbc02f003e0004970856126063724361402f803e0edc01781150abe15ec3e2877f24da49ac48043b7803e00bc229857f0f8a1dfc65d8517139a0eda017c02f0f9618e41d085550d9e1a6c34a862707d613fc2b78fad0002007c21f847f08c613b62a38543264d10fe31383eb223615bc3778f2900ba3a9a017c01f00024c0c017855f1d16142c9ac8966805f007c000802f260603462858e30805f15d4244848f25ca4d645c040018f96000427686370c7215541d0802f0d9e1a6c34a862722360fac23b8fd9199603441ae89cd099237246678cc5087e2562276c7cb09fe18dc31c855507421b3c34d86950c4e0fac7a593a281a311dc7ec8d8280031f2c66480010c6e00be256856f0c72155429f8459005e145c0c092ea805f15bc66584ed03e9000666487cb0cbe007c31b86bf0c7215541d086cf0d361a54313911b07d611dc7ec8d8319960d744e68453099a13246638ccf19a23204662860f07e610fc017800101a133262b784ff199218dc2aa92eb1e97060473dc35d139a32ca664c4ff095a15bc664820703023eb41f583ed1cf618da664c4ff0f9618dc31c855507421b3c34d86950c4e0fac9d1818106ba332279dc50b12ad3cae24492e499934c8c4e68cc89e530e8431c86571e8e374c23b803d1cd5114e244848f14ae2e041a4845291af147446b4eaba0d62ad2745c94f129a3a2c48a4ea3920e23e44828e8b89021b0a276c56f09da10f422c908703f20db41ba90c705750f6e66f8ce907ee101466b803917f10c6624d83e30ade)))) (q (q (ReplayFast.packedGroup 6 0x1912263c3e30ade471c2df87ed19a1034e2b7805300020e4c2ba84ab077a034c98f8ee10fda185c23b40d381a6131a029c00106b20934029917f0c01014e0298601a6f23d2a029cecd049e3d2c1f183f11d92014a1edc4ef1f3d093600083a707260ef45f38001074e2334000839317ce15c41d381f7030a21dc1268c6706a61a1c2ba821d056a00ec01f8f1d0dc509362b88001074e07dc0c291130062340c652884d022a09340468277040e0f6c2788ce6849b00042b883a710ee093430043db8aea12ac2f383db1ca118060008ca5109a444c5f383930ae20e9c0fb81851a0608741a9827d1e960f8c30085fb1992197415c803f0cf614549a7465d8d961b3427990a88baf43cc1458269047a1c547f782a324f23fda2e3c4ff0975131e255826f08ed0a3e46e8cc684e7175c139865d051e4612261c1b1035e011c46e430986b209fa090c05d1c3100c6018800109860482182c6851bc61d0c6f54121800200c46ed83a505160e4c2ba86e306f2048489b830906160c143668c43056904861c983a505160de42aa91cb0241130e1d2828b0726195c6f5837903731a143a141218ade0e9414583930d0e14fc0dc846b0f5e04846f541b99cfe196c76a4121a4f21d0a018c0010986444c09081b900620e4c2ba849b098e1b8c81c93790aaa3c7c35744c78372048424d84c30a3a0004889847f006215d476d83e90bc6060c0be86e3098e171c3de860c8b8f06c40d7825b0846420a26bc4ad09ad131e26385c68f7b10f496187739c160722261c1210372126c261473986120ad2357d2151e99130e09085750dc6130c33dc4590c19130e0188edb03720484000803108fe130c35785750dc63b1c1c983e90cf63afc5f683bd04b24b0412b837324821f3c7ae467b8d5e19ec1f446af885610a412d467b86be2fb49608f711eb9130e76384c70986145465d462fa2fe4de2306c5551d0d178e1f18ec9245d171e3818a748b8b12b477c41f383e606140fd843d1c0913b61bb813f1ccd131e2a185c514f9130e28789a0824306e401880010726130c26384ed00aa06ec0908097257e131415c85ff0cea166628a878a89db00042638031098606e41c9857526de455c2ff84ec898f130c0dc8001098e166402a83e30ade0e4c889922921aa3a9a2ccc4c3098e01540188001072615d40908097257e131401a82b9056a17fc1bb831f0d961b8a263c031098640dc0dc84c704b614548f285bb1db1131e5808cb8898706e41f18031000216fc8ad9199055e3bc46509378837715bc1c9911311ae19bc91441b9800215d40dd81b90dba12aa0dcc1bb08fe000401881b90b8e0e4c2ba86e326de19e433d85ff2452178c02f825a837700040dd86dd0bce00c400081bb0dba182c2b781b90b8e1664263825b22ae2fe467484c31d1210140308cde8b3300040dd80310372171c1c991570bfe1ce476141bb800200c40dc85c7072615d4371936f1972455c2ff8e89098a017c030805d0b32301c12d8671248218348b68e7d04ae06ec7784599837200041c980310aea171c371936f0bfe455c744805f098a32e424784890b32096c92091e7182e4b943488b808b3316644d290808c1b19d49208e6e8bff0e9c889835f0779131e79284c700be3a9a0dcc03100020e4c2b7860d013e444c76d81b908fe17fc36e86790cf619cc317847d245e10f435785e31c9a00dc169822e8d5f0d543d1925d1e2d17fe0008393006218342ff81b9813e456c019809b0022015c02d8ee11e7206e492e462f9c4e4b8c15c460d806200042ba8ec7233211fc2ff86dd26de19ec2f18edb04b5178e2af85990bc517fe2ba84aa8bc715f43dd8d950bc6410457386ff1505178e56f86ff14ed171e9129113013d130e5708af9240e29ea03ece83054500c603e8001072600c41de83a706ea15bc1f184c30936180c2e38c5f191a319c3378ea68b8f126c00083e30ade0e4c8ad91990b7e11d41578081087a211a261c07d00020e4c01883bd074e15d437184c309da3c5c3668f2318be455c02a809503124de2276ce8900ba4de2261c5750dc601f47d084c30a2a0fa2261c07d000200c41c983bd074e130c02b8095084a10ac70b90491eba384a261d2c101a214742c0803b036723742aa877281a33d748248e1700c61454950827f0bf6108c8b4862e80fb00041c98031077a0e9c03e80d1036619e433d8c8d245106ce018807d00020e4c1de83a7139903460008393077a0e9c1ba83730aea1b8c0998f9b00aa48a474486cb056a179c2558ecb0d5d01f60d98517098606cc03e800100623d2c36e80d10ade3a040e185ff1c161fd421e8d2108f219c430641b380020e4c01883bd09863d2c36e83a70bc606cc2b78d16898700040188f4b0dba03442b78393077a0e9c8cc8e330a7a11542d581b389fe1ef2068c56f00020e4c01883bd074e06cc06884c518be0174261866f0cf213ec75340d1836615bc000839300620ef41b984ed0b8e237421e8e33035a3fb4000803103660e4c1de84ed0b8e23741ba88530dba0e9c0688489091e2e047bd8bbc81a34c0c06890809c67466433d867304fe4c7c23e44ed877a0e9c7259199258219ec339827f1eba4c7c031922f217506ce000839300620ef41d385750dc606cc2628c5f00ba130c01086cd015a3a1a0d9c00100620e4c1de85750dc60e9c7d291931c96) (ReplayFast.packedGroup 6 0x41bc25d80dd015900d618289d90a1e00d4271934d14990c16000847f005e1204244830507af150c63643cd8a1e12ea182c54311d6275c07c91c70c8e171c182402f80020f340178ab5174e12348358b98805f000401783cd090e42e455d43cd878e11fc1eb8ba712b212341e68b9887af11fc2408487173e25741e6c0f91f4100be4ec848713b900061e6800116da118a000c00101561092000c001084a0f344e18543005e213c4de4001879a00041cdc5470a8628d2000c3cd084a00042cd85610afa1ee43dd87c51b1e1c943bf81eb229a12c4517839b06fe0f5c50e459b8796270a000c425079a000454e898f0a86157c2be87c50efe453454b93b5109e27fa212c3cd08491666706885a89630e046ba819707650f3625880ab079912c61e680010abe12c42a3854325ce2ad4526850f0afe1ee46c78d8b2362430c7f586d712b203745d3864709461392275c6531c8219bc11644e58ab21f6423b881507d638a226bd11b0ddd12c615783cd879a000426b84e50a8e150c6b78981109e273c258926c89cb000438184d78796265a258c5610eea1df46c7879903d615fc0b6850b26f2277a002c13102f1000e001800481a30e648d384b101a1133e24e91c6898f06140c387e68963086c1b0443f8676058a216c8871ffe18a42978f528003000431b442b8a8e118a000c0350ae220dc00080ab26ce0f2c4c0442587962d52000c0010069108e05f8932800315c441b800108460fa4000c00113b226cc2a1855f0afa1eec392911712fa138c01a400180020f341f48423949a150c15743e98a8e31b21ebcc030f950f364ec83cb8a86118a1cdc50f06a20f5a18cc60914a900067d3800086130cf430f42319ef626c20b1c38309c905462b8815102c6032406180eb210e07d20b1c57102a2058c409908701d608c20b1c39b02c6076a182c3e3094603e418c8c0d0cf90b268718dc106ea06140c387e720521bf2157c50f21bd09ee844853a84a31eec83687be846307e41ba8d9d24ad00d601a82510c5e39ec01a83e30aea08c43e542519cf600d41f1856f0aea1f2c24d86e70b3219c433a85f7087d08c624d84771dc21b9c329866f0c9e21d2103c231008200f479b4035802215d43e580351cf600343739223073a09441e68e5f040e18c2128c55921120784303809884870e8c10bc5592112078471b860c806b1f2c2b78575048639ec00686e7073a09440828099006e00d410b81f684a315bc0fa42438f9615d40c282431d3239ec00686e7232600e42e284eb1e69090e0c387cb0ade15d473d800d0dce02648c98037073a07e410bc373219106ee1d19164811b1c5c70d865308ed01fe13d827f006e026203ac3a505160e4c15b8f3106f100460008011074a0a2c1c9830506f100c616480950c061c5c10b40118ade000403a90390a2e0044046803106aa05340068d1700fe026c733802109360f8c0dd82af205100c6046800100ea004401885170dba12b4663849b07c6060c41781bb0b7e135a018c031000201d488980110abe1b7481c81151d16090c87d8afd1241090e3dc87f10afa090c7ce8c06811b000400880750a2e0d64128808d2352058433a860e811b01d428b80010022094404682c9812a180c18442518ade042e38b930c811b00c40008075222600442af9039022a3a2c751808d01ba42bc64a408d800201d41ac801100624cec889855f2072045428b8ea30fa632541ba90fb0e46228416680b102820b2203ac10b011a12b40008011072615bc00680750a2a4de424d83e31a2e3a9c33786710ca6193c914842d0b7e133c70b84d880eb488c04f821b06a601d404c83ed00b2303413d40d19b2a0342085c08d0002004400682510a2a042a128c3a7013e086c1a980750962061c04c410b895a00343c5831909360f8c338810a84872524820893e811b023400080110dba00c412185452102081c8358afc8487248485c88f6811b00041c985ff006200042b884df022a42042b88001074e48f4018801109fe081c466849b011a0f648f240ad8c8e471a03fc03700eb00d4632921c802301d40088031000215d428b8edb0dc6155478f80ad1e964de4121807f194e09440d68f190b8901fe1c983b906aa01fa164c1c32052237203fc25b00fe022c0d88ca9198d090e0088242849b03740b69310812f4de4255407580223b6c0088031000215d43718555015a01d41dc835f23a218ec3368fc280eb12b42b7824d0a2a01d468b809680eb096412b85d900e90936305809f04b1042e73e909a812f426c04b40d19f6a0f2a056c92d124624a4040c5431901014e32484ba803f247c53c891280230934000839300a60204008805f2452042c70d82c9015a166c306863c8023093404080111e9602543174011849a02040298001072615d413f801f0bf6004422c842901a21b8c1f4805d1f6d0fa62b792290c661b3495140d18b7a3dda008c24d01020f8c2b78c5f098a014c00080d10022236c126862f010103461c992291d423a9a00fc24d0102014c2ba84ab003d02060688f4b012a0204029824d00020e4c1de83751f421094215842307d2385c2e2442387c615bc00083930c264de49168e831eb906ce712910b056d034e2dc860481a3034c9bc8ecd00a6034c126857504f209fc10e821b0bf61b8c26384290846178c1f481b300020e4c068908303c2)) (q (ReplayFast.packedGroup 6 0x25da432c56110b743ec1e146558caa08fa429c0fb1ded1e9e07d87a68c3f03b4079802083470334307419d8702068c30f83b30e46067493041a39aea0e0430f81a30765211e4418a1e906f03ec2b78ff9006704ac096843d006520be1bf89fc902b0e947f0884f102912f624384bc902b0d7c14ac3a51fc21fd480d80f31efa0a5416c47ed890e18947dc45d78d7e1b8a179c28b0fda0bcc1d28fe1072a4e5c2eb866f1bd5203e07d84ce8feb0e5432c8e830fcd1fb606686008f9f0e947f083951ee21964741835f0fce406c0798f7d0f7b19cc16c47a789463a423c5c57d08fe03ec32b8e908f07469489b863b1b7645547f480f31cb91ce607d8657099d0f0e1c7854307851bbe36883a501f6195c251869d0daf04ac096803380660362368c3a505163e3a342cf711ef6273a33bc885004119b624390ce8bc743844c742319ee208c225ec55f1d9e1b421f0d0e113390b9e88b80bf05cd0bce1ca80cd1dba3ef463841e18902122449a401f867e112a000c001003e07841f089c3128a0bcc1cd87df153a143c83590fb25be45021f0c1e1003e0004179854707c235bc4778981109a12b44cb920713d6166433684ff1b2d0f8617981e1003e00041f084bd0cee15bc26f85e3118e2b322f1d1b11b1e1ee42f14677897a4c044b5884d227a246c40487990bc741ac2f385d4897b151c08a83b7118629921f0c00105e615bc25e84df0a1e000400f81e100220bcc1f084bd0bc60a14294866d1b362aac1c2901c8cdb000400f82f30a8a46c46c787b90afe123c36e86768bc7151459e884d151a41ac87d8e47165d12f636e930287c3151c9808907109a0f3685c891a85e7007c0f0801118da23bc00089b50ade0bcc4c090810a16277c83584df132d0bce2af889120cd09466a4908083c3007c00084bd21c2078454e906b0bc6094414fd0fb2281078600090e1097a007c2af83cd0a82151c1f08acd25da265c503850f227a213c1cb8f5103c2200c402880915562a34058874d0df21e641a68285070a0c0480085d5053e198c17943e1897a007c85c89eb227a41ac40489df0a1a0f821e6c00121c212f400f866d159a0f344cb466d897a007c63689eb227a29e4404847f0a1a1cdc3cc866c8cef41ac5de44bd8d0a0004870801f097a151c33b90b9159e1394503467793da13944c044bda1c212f46368996897b12f433b46af8a16277a25ec50f09791a16000801f21c230644cb85450cef41ac9a589de803f19dc34283cb0912007c2a1869718da23da336c56103da07ac2bd80dd02da19b233bc0010d0a0f2c240801f21c2150c33b86978abe224c7ff4685879612242a18685002231b447246858796007c00084810a861a148708677a10219dc835850f13cd1a1635785430d0a43841ca908109fe1a5c25686591d06365c1f687e68d5f4b34342d31d21c2157c28786850d5e25d2342c4810d0a41ac4bf46af9bce1e9a342cde7249910b62a1842c8cef143c4cf467581724c4a336c4ff1f2d0f961c78f28860f142c2878994852b115c950411993723ffc4fc40ad8c4218944dd401f80021b740568543003e046423142518a1e142c4e041198902121c28789e4803f02b408c85e70afe1efc38787b90aea12ac0008251052a00442a1884d21f62b1400f899d152601bc05c811e852b15fc3dd87250022035c18383e484a302b408c85e70aea12ac0088543000229e414a854314f20044426859904a21a122ccd2a1087a15543ec83eb07da39042cc429581ae19d46254119815a150c00090e10cf6120424389e5097a2b12056c0010dba150c00081190022157c14a847f090e122447a850f0af602b43dd891f0e4a21341f242958a86157c2be87b921f604640088001072e0a5410b8676852b046400880010cda13fc14a42518a86157c2be856f0e06094454246858e06007a336c1190022000442680d70d0a19d4336468582320044000884d01ae150c2af857d0f761c9453c83e51bfa19b628a8c4c87cb242c88b893a860f37f46254295895a4de42aa8397074e061430687d9087a0a54843837907b219b495e830709a9094631280b907ca191c128426181ba48f208cc49d000243841f183cb090e4c7408c80dd0a1e098233dc54321bd19de2a1855f0afa1eec392867714f22a1420c89fe8cef2a4c88b8a0c8ceb19d405b80b9143919d685688fe8cdb15549de465d890e122447a464fa0d64bb20cbc1971e011916532848d14ad00be017898089cb128c27244eb8c9e13aa269c04309a502be73380ae8c631524432462f8a2a1e0a30fc5471a6117de29e85f680fb0e7c03e4617870e33122dbc5b70ced184e27086a68c1f0e84688460980221a9a300cddb05160e941c987388bff15bc97545fb870236c22fbc5371a8d178e5af848d16d5171e06e933e8b8b28942dfd1451105166e1d086390d9d135e34a869b09ad14364ef848d13d50f3632483cc860b0c244da4261933a15847c1400180024d9431640358a8a0e0c130402f8ae203e46e085bf24ae0614064880e800318dc01a802f000211fc182859b1b92256428684e58ab21f6427583a320c6441c272450d956a29342a389d91732143425e459b806a3aac182c001006a12042a183048977363c6c581ed01ba490c8e34305860a12c655990b913ad0c162af83050a1e41fa212c16d26f10c168358992815b) (q (ReplayFast.packedGroup 6 0x3f1c04e89eb130204044e183e121c2265a1f0d02f1006202425087250e6e4ce486e41019f8e26047ad8de5132d0276056810107c23f1c4c3856b1fbe200c6c58d951f6a3f1c4c384a10e464374058812f02563c5c15c8641013904067e380ad0202171c2f190e112e9178e85f87f11b16178c90090e109423ad44cc45c7815a04047e3810d017a15ac2508cb9090619044bf40bd8ace18841c790bf0c2a4b3c3f887fb017a20c46c7872b00da430c0029158820318847e38393074a0a2c7ad8ddb065e0f6c4ba838f217e18543fb80b10eba37e430082b5020226421edc28b074a0e4c90c8e1f1bca1fc4931897b22aa1d0a080c20d055a1a446f440ad93da27e405689f913da0f6c47b8101133e4ba488a898901ba17b43e889cb21b21c2c38687550e4a21f491f410193da23dc245920713960e9414592191c3e1c8c3ea8ddb0b8e275480d936d13123d8c0808e0c8b8f376c14583a51e36171c89b45ed816202dc70a898887b70f6c870899e87b727b44fc85ed139619248178263101205b439b84a12186037465c825d090627cc4f383db1f2d17b625080fb025a1d1473f45d5816e43646bd936c8b8f18747dc89ac8a7304c43e1450f869226f2286c39f25f902b62ca80ad197d137e1418e1e885b3004216449580da0014861442d9fea27bc7ad89c487d30cec847801e86ef0ddc10a43d78a561c021dbcb3d20ce25b21bbc1450e310c16591911714950946243825108310abe15b92130d9d09463128f7284870ddc1b8831a846310b458642179266445c48141a38ab242242f69048833b3ffc4864197a6ee15e209ac0f7092a4cb201ac0f50e1100be3538001810e00d40008011136a04d418489d88003000401a8087042e00bc2a38981109e273c09a819713b100be01a8087026a2764840833d1fe2118c285932110161dfc23f82511caa00ba0cbd36524d900060008217010e04d401a89d9032e068c1824197806a021c09a89d926ce2602055c775110500d609a8035002202ac1218636806b000460080ab006a3e9c043819721720c245464035810e065c2af803521722b3a0cbc0010fa204d404390b9156902ae0ce8231010e065c483800106a202ac23f8c53076e1f4432b8a07238e15842e34197810e08c40ce8001032e1f442a38011123635f4546419d826a08c40088087000225645928a4d0a8e419c39287bb0fa20abc55a41978702151c2b0819d0af63ea40cb82a887a3388c0b543cb891a2e62187c37f07022892118c1350aea08c437542af8ac24462118c2af08fe08c441b8000855f08c404381350baa1f143bf82af0a8e29348bc8a2484630004118847f042e3d1c31c806781f6195c23b8ee500ce0b62118c001026a085c1188d930946360a118c001042e0e8431c828b18da15042cd8c032355085e31b8135842e021c09a89eb0abe08c400888ef136a124c9c2907513da2604426899721f61ee483586af0afd08c610b8087026a00042ba830f04622602187c087042e00046008997021a157c09a883b0582151c12890e70afa3ccc4da87b90f760e2c6c7872503a2074c036802900090946043899720d6143210bc0010fa2085c09a808704a22b3448d850f092645d2128c135042e143c14f906b0bcd085e2ba81350002085c118c8150dc5085e04390b907d2281a09ac217010e00041188135132e30044779091091e277a09ac0870462085c09a88ef091e41ac4ef4135810e08c409a89810dba1a144f64135810e0004118810d10760e94160854701f615bc32b8ff9101e4934703843913be1c944da90850a16036c83782a9017604d40bc423180021f4436e8231042e021c2ba825118da15141874251810e4c04128430f8c9e4b92118c2310f9e0002118c6dd260631b210bc30f0ae2137c2af82170022021c11889b511de41d44c0430f810e1b742af830f132e448c4f6430f8dba17543dc82af21f64bb2118c6dd26060aba10bc0010946195c83187f50ddd08262af8418810f00043e883d70462021c4c98543042e0044470898d09120822183c4a7012604ba10bc23107ae000410b899d090e0f2a10bc6110795021e000823107ae157c043801111c22634244907512ea0e54183899d061e085c4cf430f84620f5c008898d0abe224c6c44307860e1b744cf4307891202e42a186291c7e3ffc3fc86570f2e113c183843919e9021e1eb8231000218f434b830f04620f5c4ce8001102a000411880fb07a20c1c306849d087a04ac096808701b10f46243867a861f3e9c1458397133a121c2af83a50a8614e42bc84ff060e376c256855507a237e415b86cf061e09a47468dea87a3155436584d909aa4a341ec83d08d2f329431ec6dd00020f5c118899f0da21a5c4c6461189021ce44ca45c39bb60e4c14586010b8637e4783835f0c7a09a43088dea90ef16b485a470980f604b232ec883137109b6136897689cb27749358986846308c41eb84e50cba1c22272c6830ac2150c000857d221e15ec23f848109fe279407d930884630f5c11883cb0902122483588ec84db220c4be4231846213940008231079611fc41b85431e8e18e4231847f01f6195c831826c846318dc11883d70dba21da442c489110d21de008854310ee118c244869711ed21de2a188e50912118a118c00107ae1b7411883cb09021a5c39c89e684631b444dd88650462) (ReplayFast.packedGroup 6 0x2f4475848b0172034c4be91170e521c3c3cb86fb023e113403583cf24721a9c11f89d681a700cc4d980bd13b222fc4c988eb0172122c39a80dd0c4a1a9c2b38f8b0c8e034c4eb8499238d034e91c90fb0fa902f601989b31eb6264c4ec862509423f7c40386a70df64f1c91c89d6806700cc45f80bd136a16fc4cb40bd817a22fc460898d11c21894441848b01721ddc3bd87950e1e1bec226811f24721a9c1e7806b047e265205ec8bf1182263431288830eea1dec2508d8b0df63fd491c8999278e2652019c0bd061e26d44c083b50eea1ddc6c58725006623bc8db9066806702f418783b50eea362c2b58f5b01f612844cb902d0c8e00cc23c40bd820209b406990f9017a220c10f83b4817b05b405e87750eee1d7c392874d07c225dc46f837f114e0cf46d743e18a963532136d14504d904067ad80d3094209b43ba87770ef6363c6c587250df63fd41f0838102010f862b389771306189425d923912fd04062a5911726d2074c014810084db49ac136421f870225da069c97525a22632056c665088a374203fc0d3013a01fc4e489eb015a3f1c47a8db5133a385482490890c26031c4f8908702a6457a056c9dd130e152c8f188f5015a267427287770e4a353405884a1023303e409540ad87020ed425087750eee363c39290c320c2353203fc0d300fe276410f89c280ff034c04e80ad137e192403f8fc711d6122c90389930ada385484486a71d9237ec6768e4f22be162c71d40ad80fe3f1c08c82730916087c05643db8e7a1a9a13bd0ef0ee902b64c780ad1c2a422405880c70d4e1c4484380dd1c9d09ce10f88e6823301fc7e38273240e170c1979173023109ce47392b1065e0d248b988e8847f126428c91e4843f087c80540d38b3a034c11f88f5135627744f591c123c61dd44c38d8b0de20f6a11fc0d3013a09cc4ec89a723820d3c3ba875f04ee08fc4cb427785160ea487c928d02da0b7c195423f93b208fc4d34273813a0e84069859d0aa20f84378827311d6268c4c9848b1fbe0d044028277100d09ce1d086f10aa209cc24588c113160cf48e0877b0ef209de37d86f9115d09ce47088e3047f45148e040d38b3a027406989eb13ba23d419e9333130e1bc44ce825d13e23f7c405877f24da213c4e940d38b6a1bc406989d91182265a10fc6691015034e04e83a10b6a1bc42ce821f0516154411f88eb1326122c8578fdf01ba2024353873700da05b413980d30a3206cc4eb8cfb09de1802069cf3926120fac4eb80d322b909ce2b5858b183609ca11fc09d0b3a16d437883a1047e171c13b88e08b8f122c65c427785161a9c9e381b30bd108fe378828b074211fc2c58499036608fc4ca8cbb196a09dc1fa80d30b8e32da11fce150162087c2f487350bc60374069873f047d17a62b388ed0d4e0cf42f78fcb0d1238822f1ccbb197a1acc2e1cda31fbd16d61f089d913020e041da87751b163f7c4cb88330c8e1b4a2cecf5b1f8e16747ad8fc707c227644c088a5132d16764ce914509c912ce7f4812887c3027403fc07f1dfe126403f427389fa12cc6f185b484d70e8436791d1235501fe03f826b04e6120c65c427393ae25fc4e08381274d09ae2a8858b04e617bc65e85d904d509de65d8cbd081632d2139cebd04e509ae1d086051e4e18ec9c9407f87420a2c0d982770b8609cc03f858b19ae17bc674860b043e1cfc30285dd0bb6360c16c8cdf1b8a39ac1fc921d17f1087e1d085ec80ff170c1d0828b03660f8403f9335117239e42e38cb880ff0e8414581b31ba61b2c7b0828b056a16740d985c71cf2027c135821f04ea09c403f43e187420a2c0d985510bc509de7ad87ef0b1603ec096812b016217a42418d8307c21844305860504ee23c2308c48322b918062418fcc87c3196c1f084768bdb18ec9c045e38742178c36782051c8117a64eb897f078a26522f1c6cb225e18ca2e3c65b0bd249922e1c483091623b2287c5a51a8230721f0c5e905b109ce47689d723c625fa08cc50f137d02b619e89be813b1b8c37280ad013a165408c89eb226626d208cc6e5013a02b413989b90232109c3f889871b164ba41edcfdf133909ce056809d0b2a188465f4101905a04341608f5b092a263205ec0bd017202dc4bb40bd91be02fc472409d815a027405e89eb0202265c1d3911507b6270c3248393077a330468d8465197e32e43318cbd04e61fca1edc1010fa2265a080c8ef13d6481c4e18de513023d8c6ed83a505160e4c08040bd813a02b405e88f507b64ba44ce83e11b6a27221f0d2e9133a1e1c0638f63074a0f8490c43db91ea15244c39209016e1c8c39686151b1e362c3fe861d1b521a241ed899d074e44547fa8df313e2274c46691211c410f6e47a8de52362272205ec0ad0c42152404e83db017a170c3c392e9016223843eb898e8b8702b404e80bd07b6170c32485c723f6218c4ba80dd2229171e46f90bf23721fc22e1c8e723f625e205ec3db015a18842a4809d017a1e1c05885670b861f5c44992631ee226f22e1c56711ce4b3c1c48f7111d102f605e8979240e237a05ed1fb01790f6e056854907b6376c19785c30b8e1bc47b181410bc63e244c845e39bb60a2c1d2830a8b8f1f444ba45c3815a188430a80b10b850f6e1d280ad24320f6c3c38f63018e0f861d28fe11ee2406c706410186f20c2c80c409d815a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9fe195832902da08cc0e3827f09fe20a211ec37f148a08f48a285b484b30bc4940825905c2190451482d1152246f49969345167d0b461be92b7047e0b4474f46418ab20e8c0ef8df5272201dc7fe425985e24a0488682588c7f1d843b186f3100a0a0c36c86471eb1096617892810c7e0d6c6bc8a171a0a3c347a0824904b118fe11e82e109ca282c8de932d268a29a2272c37d250508f62ac83a303be37d411e939083b700cc0ed81dd96260cf46bc910d1471076e01988b503b607741c0833d0f8e0ec43ba8d8b1fbe139454841dd806622d496881db83b607741bf833d0f8e43f453487751b163f7c9698a0a83bb0b74940837f0f8e43f45c7877503ba362c7ef8aac8647023c191463d9c160702191c4a3064516462519059258a03bc98341db94520b7458e41178516076c08b42e384423d5a150c38306620a8482e417b82f603e40658083024903de37a85910d1a0b8c17c40cd851603da057c0cd01d6204c0bf80ae89cb4b4c59f41db873e223406681db09ca052c30f46118516374c15a9227024918060628fe911ba01dc0e345f58ac64b4c5d5417ba1c637041ba817b02fe3ba47f48fe68bdb19242f4c2732015178e7f4812485870b0c19445d58ace08fc19e88508ae70a042b982788b8f148c0e440f7a65a0ea407b817b02fe04d47f484e48b8701dc01045b5878a2bb2157c3a1055d15ce2ee85731c35167607a92aa8ae7181401ac49d00691396047812489c735e451444cf82da483225dc28d1fcd11e6267860a815b17c40564203965202fc52842018402080c3b4444da22a11162a78f231d690f8624c83e0885b0cdc95243e187c639f475940fd895a144c2a7856d0f024cc407e81031c1a473437e43c5869e0ec21b3d1f30ee90c5619e900b10161dfc4038757100a1d8c1d8836706ca48fc435832a86070c0c727421f8916087a181c53b1a110bfe32490a48597086c1a98d8721da1b0411342b186ea438a11ec0f31efa08f43de41399bb60a2c1d2928d1bea422482481390606315c1514273900e1d5c4028763227d09b627f86bc847f159c19e90af0daa0374402880b05b21d8c3bf823323160ca2038c5f300e22f720fcc38f056107ce1a780e683c7086c6e28ee31b323192080c33d26e5039e8a28e5480ff0dc4148916480f702fc1e2403380f621bc019407b806601ec07391f9006601fc03d80e70dba27dc4f485490da223cc01589d105160e942b2899a81cf01fc03d89e9020227dc07390e111e600ac4e883a70a9237cc3f887fb1b161cac2b98ff5241227bc4c281f71bf61962073c9e9020227dc2a489c71336039c479802b13a206e639791b081cf271c4f4810113ee00cc03d81b9133621047ef8803101242bc392873701ba039c251806d02ea3dd43e189848373271c1c4854905c20cdc8f98fc4834746bc364407b80fe068c4cd807b13a200ac87088f280f7068c4cd89b700fe27a408089f70d221b243f887fb1b161cac88b89850fbe01ea0d1c9b713d2040495c89f6820301fc36e803281a30b849a1407f81a2276c01989e900fe23cc01589d10692040493687750ebe0b849384101806627a403f88f3005627444ed88b7133503464f4803300fe23cc01589d113b60df445989c6813b22c41d7407f8202276c4db837f00fe0b0404e89e10eea362c216409d93b626dc1bf899b23064a0a03fc09d136e01fc4fb854913b6460c0688f0b0d22274203fc09d136e01fc4ed89c7074218e47d389850a960e048c189e126e613443ba80b10282362c8f982bb1fea0b841ba89ef13a203e467781f2813b276c04e89db00fe460c88689850c26138c4f7407f933601fc4db810182021b9a068c9db070627843bb80d11a762612080c63913b6128c0808985070232fc65c83b5088a1ddc39283e0820315640f180cd045a050415c8689041a0c544e8837d069249b46de82fe813b44b44fb407f8b7e276a03dcff513dd00ce019809d00fe01ec47981010346271c0dc87d1133506e61d2828b251a0b7c01589d1243208cc93941a38066027403f807b11e600ac4e889e913ea481c4cd83a70ae6068c0fc898501ba1752080c03300fe01ec479802b13a227a44fa89b7070a06e44cd8f03017218940808e92837300ac4e89207138e03861d28fd280f701fc8708033013a01fc4f4899b00f6261405e89b701c20e94145921903724a32070c9f51bde271a069c387203902f6070911680f700cc4cd803313ea01fc04e8df5018602c44f48fa7136e18942ac807b138e0e9407d8cbf0b5a17d431f85970d4901ee2b38625050a40bc3248e931f22367c4038263070a120c06e875702da27444f182cb20e208cc03d90d2804f009c226407f8dd600ce04e86df013a01fc01989dd137227ac05e92d1130d02f601989dd137227ac05e89c901a623d405c8dcd0c3a08b4824833d062232ca069c9dd11061dd46c58ff5206227c205ec03313ba22fc4ce90fb0eea1972019c033017a034a10fcf91020314a43eb40d39bde26fa05ec033017a270c06989b4817b00cc05e8def135d02f601980bd25a225e4069cd81110502f601980bd01a602e413940d386fe0ed43bd86fb0e1e1ddc3ca86251b9a239c91c848b023e1a9c4e0844d00d60f3c11f40bd86fe18946fa80b11b9a12841da87750ef6362c37d8ff5247227149e389c0806700cc4ec89b30c4a) (ReplayFast.packedGroup 6 0x344c07880f58bd229fa078c649182103ae2b784bb06b2023c092812f0ae603d422c821d0ced034681d80fb0c2102b604890a6811b3ba429a853303ee07d41b980f101d6357c09f407b815a1b74046807b165202b406890b915220d440c98b3b04ca28a42a592fb26e6134459f80b1028215c42aa869f23a212b426e84d90a7e18d433c85150a4e0f741b08085024d0466846812a80f7023459d80ad0dba01ec594408d811a1b74056408d811a02b4068820706ee064c5d291830d4e0544528838b03ba069c0a091d11d8619e408c41dd81a20544528854b040602b439187290e4e362c3cb86f90daa1b4c297864701f2128c8e390551dce11dc5ce843b07d6144443a86bb0c3a113c2038450811b081c1bb819323060dfc1d987750ebe02b4132808d1e1e0772046c37f07661dd46c586d50a521b4c1e087770e9a1c94068828523e60b7c04681d1078a4742046c2c10c8e02b407c84a3238e418c23b8a5b011a144427785ca87830dfc1a883b30eea1ddc6c587251fea2f2488b8a6884cb09940684377840e00cc1a0d2d30d4d081e1038ab9174a16d406882dd017a294219fc4a702590cb604789a8840f0344103819305ba01ec53188a51595081e0199183040e0dfc1d990b90eee282c6a98aca840f3dc406841dd96d228e41a8910c81a302b436e80d1040e064c594807b1675034605686dd01a22dec103819300f62e22068c0ad0dba081c0569281065a034417083850bea07745ac932d02da18fc19541dd8bea3e741918af281a3081c1969281032601ec17080d103ba46f4996934517910cb619682e115720cfc1038d7914a22e949408567222e1c8c6c78d8b0ebe3aa219fc32d15722d64142838507ad0cb6103819300f622dc56543018de61d8467f41dd96b207745b442c78e66282a103c0ad0dba081a12ac54b2435081e8c18dc6834f2944101854b03a904d60a281a7040e0dda056c0ad25922ec4284813504aa408c1aa8b0706822dcc11a8edb195509560568509026a4b241808bb0826b14240568b4325922ec44fa82c7160e0cfc1e08b73074a42e456981351cd2300499682830ab62f4c0b686d5248a4ab4401880506ca1d343b1832d04aa18ac8e843c18b222c1c4fa833f02de0f0422542c78a1202b49648bb11b0e3c6c1d38b7306862b4c7ef816f100a20243b18737065a451c1638d388a1302b45c98531160e4b245d8850916860e14353911315a6159c7ce80e116e514c696480ad176214245a18b93070a0e5c81d8dd916e64d245694509815a2e4c4fa8b43070a4b245d8853116e60a142848591a1c22b4a298c43717a630043998ad28a130b843b591f689cb0e5c8f683bc89c72d3c17085671f963f7c7e8901d0d12200c5b782830eb61a1c28b8555270e0bda241c2e115d910a62148b8888f302442e34443866e2d3a214cacb07af159c80e42e7a23a1b5214ac38b206909960a886a6815b02b487086ea82ff14240bf420787ae1c6a056c26525922ca414a80ad20462c4c1aa86491522159c16e8a29205e098c401880902da1c9439b81ed01ba0b9c56d8341040d0b9e04781bf024a050405881cf0a962cea056c265163a4b245948295152202b41d292b709c5081e56d85f1162633343f99340815b09945898b1d052a2a4459d8649205e098c401880702da1c9437d820715b617c46e880ad1822110c6bc88a11451081e58e92c916520d640478207037e28a40a0854b059909961738265052a4b2455c902315420b745058ffb15950b9e132829505ce0c9681186ea85cf099414a82dd05ce0d5419284e50d4e0d042f890af199a3b2406e8478864b0a5413282e706030d548f68d8685cf4b245ac82dd14a20e2c1804265852a4b241738ab9155a0e5c1328aa1207610a453f4265955a0c9453f85f1041e0d2c11a826523721d1a192c359066e32ca173c295064a1bac1cb83a520764a4c5768b890a620b9c52244298be24acc7a08cbc864b0a546bc8591259628e405e8b68840f023c10390491bea09e41409391048216e4031805f0c0a071c214812c852b1e1414a85ad0b6a1bac1928a0b1596189488b854b017e1c8c3948d8b0f2e3fd436986d515a2191c297880f089e120c5614325874a3f8478d85b3064a29fa14ac5b5155a0e1437585ad074a266c1a6829514160b84565911701f61c8c3af876924a20ca214ac5b513362ab437585ad072e175421b829515a117562988a7e8b5b16d46f78aa0864b16b42f890b519790c0632482850ace402c1318301100e0c947c345b5a17200ca26fc733169d0b9e1c58625222e0b9c26f87228b232e245a78ffb148914c63b7820f171218942f88cbf10ee32f2272cae5142e3fec57f43c5828214c2168c50510cd081e1d185592006081a158c54b25210abe375807b013a22947d38c03148909fe04891a0813b0bc4940803300f61bac272809c84b31d6c12c86f2813b155417892810c72027419182b104d502761be809d1541096614182ae83b70df404e8a3882ff3db47fa407b8dd6076c019825900f62c7416e91490baa4ad203dc0330dd6076c12c807b02fe00cc11ecc210d4d05fe3e88aac80f700cc03d837f047a05fc16e833d141646f43e38a6882ff291455685590746077c6fa932d02fe4e4211ec37f047a0e7416e833d1fbe201440587630df21dfc1e28a17011e0d5c13f82df0b21)) (q (ReplayFast.packedGroup 6 0xaa4132906e82eb055c01781dd040615842a2819321d605d444d8b5b14760e0c4068d8f1ae607b413287250e5a1ddc3dd87fd0f564e92132c04d0a7207420bac157005e077487582030ac209941c190f503d607b400a8193009a0e0c51a889513c205d43bb87250f850996518838f002a2d52101c85515310776017815704060d540ee86a71d7605b491041dd954a308454f82dd03ba27fa101c02f02ae080c13282a70a06142c5b8906b16c90a9e61082990a060b744528a3684cb2a942818c21153d080e017815704060a9c1328b71230e15042a387a314790996017826505ba0e6a132c2af0ac200bc2bd87c50efe0b748c38264855f2d5c91d87b905ea150c5aa42a7953e461c2a18a9c840700bc0ab82030ac2081c5ae90eb03b628f214cc50316ad09969358a36840f3084017420398422a920cbc6091509055e0ab8197005e099410190e1011a28c42a392d316ae140c86f87cb16aa12041038b5284cb065c0ab802f04ca22645a4426da0722d22132c8990c12157c4a08b5509122c3483a90eb1461080e8708b48832f080c3048265005e065c0ab889912950996017889904c909ae81c802e84cb00bc0cb8157162e157c1428b7909121ec483a8b7f1af228fa130c48d14d9065e0178341032d084e5298a21047a29320cbc02f02ae226430481970d4e24cc142814d030241ec83e915f06e60db406e82131fe224948098806832f1a9c0cb818108564de46e441979a2a43ac481855f149a150c24482610022065c52742618912150c510903f14aa437c2818c21149d065e281819684b3122483a424184c243620eec5032699052e28181dc815f20947a8888d029614dc057423d8abe19b20abc20302ad081e048800c84070d0401741dd8c9212f2046c7a3204e0324061808c831f1824585415783ba080c0c7802f040e055c1848930840f240410386091261081e968894e83bb063c10181dd03eb0e8c6bb802e83bb18240fa8a1f11061df43cc937f1485063e101818f10aa25520c7c60904060eb40c783b50efa1e6442a81dc840707fc11e802e83ff0eb431b41f58a8e478c6be8b1a83bb4dfc5c641db8a8e48120d3c2f905f608340a0828104da07220c8c5170ee5054617092991e0904ce17083850eee04cc3ad927c827f18a405f82a71ffd04ce3ba87770ed2365414c41278a9a1072078c00b000e0642075ccf317fe068464340d1990a31ec0cd8be4813b30c46178401184d004e00990e1013901ee25d802080f306845f74067819644e2009c06700f60e8404e8013051640ac1d28782802701ec04e8067002601e436e90b9154229fc2f68ad280f30d4c06882e900f103461a9813306ea361a050c5df0b5101e68e8869f0b4607fc7f482eb00f218cc1208fe4813b1bac0338c0300f5019e03390e100264a54009807b00ce3e9c163833501a20e94145819307420b8435380eb1596152c8e7809d041a1b2c36680a1056903ae193823324310346033801301a2438494a40d180f6019c7d3801321c20cd416380d109be2a82068c38724d21ccc39187c91595028606583d1188502760a28387239e07441068723238a0ada033c6eb002601ec2518193249632cc03a83628027004c36e807b0026300c03d80130c7202747a384a300cd027603d8fa7002618e405080f5050602745ac8b7b14a22bcc1c382e10601027603d8033013a004c03d8639014203d414191c31f4e079415780d1070210a204ec17b1572027456540a180f6004c2518074813b027455640758c721554050859b0d3601d2068c1db148902862aa86950b3501d6313911b0791004e375803300260d542724059829a016403b8fe880b303140a688dd1db616747f4401380f6028406583a10dd600cc068828b074a40ec07d8e071cb2086402c8013025a115c2308075051618ec3668e5d1cae4a32068c6eb21c2028401980d101d604fc37590e100f63e9c0788a7f0bda2a82078c07b0ace03c451c8b4f01a60a0c07ac55504d503c603d8649205e200c1398483142e2bb41c3833701e103ae37580330142034403d8fa721c203ac5378ad317260e1c2b382e1066e03d2075c07b0dd600cc05080d10fa643b4106835921c2032c0628fa700f603ac51c8aa1169e110c1c3856705c203d607a86d481d701ec0758a0b155a402c1c382e1066e03d640180f18aaa0962075d02f100620143ad86f90aaa023c03d83a10d9e1a2407586a70c1a237429e81c7198e13fc2c78b8281d70b8419b82fd20121ae2068d0e100f63e9c31d82b30d9a1b2c068813f0c3a02c40758b6914722a845a784430a96159c1c382e10daa3f444018b6f0e4a487c62140eb8c9203d4324902f100a1d8c60885f11a262bb401a8dab1fd22c140be937881a30d640478572814301ec1d086eb0066034403d86eb006603ac78b83b900f63c5c1ac82b9041a0cbc1d082bb1f4e43840568d130c1602840788127027f2b4c5b98b93118a2c1a093c64914722a845a7838709c502861d0808300ee02840d881b70d9e14d427640f1824a04bc2328cf881d701ec30e863b0d9a1b2c03d86eb006643840788ad316e62e4c2b382e1066e3e747e88b0701d62f4a078c0330dd601ec7d390e1015a0e840788a391542110c5a78567070e407417086d505063f4440182b503662dbc3ad820d24fe16ba078c07b015a438432486a701d6) (ReplayFast.packedGroup 6 0x142c0c98fdf10123aec39b816d038a0254511887f071e00421a0c93d09122cf2190c1ff04860c84341836307821a9c0178341078b05b46b98d8f01550f0612183210d060d8c2b090fb0fe21a9c0178eb10d120b945a3910f16790d8e01790390ac20d8c5968933165615147754363805e40e49738362868312bc2ab835702c2145c25681c5012a1a82190c02f03fe090c2b0868324564c0c41342e98f72363c01781ff06ae15840b0834103d5090e34f802f02c207fc1ab832122024624121837305d60ba411186190f5e0b6a1cdc1c9037e13fc94743778ac215f423f930903c10d8e2b0836312b225742d3895e86c70f1c231432da30e2c9a18ec6dd0abe15ec3dd8725222e2ad2074c1110a8e1584441879d0eea1ddc6c787251ae607b406d804d026202ec059814901d21c1c38941db8abe076a008c06d0022430a17acebb215e00460088fde856b0994036424b8ac215ec3dd838f1c3a0ad20ffc02f05ea07fc1ce816123a21a7c79e831d25e60c7c0de837305d2136c12580390f5d0b1e0368179218507fe7b883c1065a0bd401786a7029a07fc285839b12cd07fe017816103fe0cb41e086a7058e0d5427f918d0d121f441b18377022a46bc1f3437792420ddc47c43c19ee200bc0b0832d09fe0bd42ba83630782158431b839106aa190c8c68689078a0e6c11d8f2b20e90f160178545110a0f9c8b787fb0f3215f4247839b14ad0f061b1802f02c20cb427f81ff05ea1f441e0839106aa190c8c686890a160e6c9bd43c194060bfe17f8abc86c70cb40ff82f506c60f021e1c5450a8e28b21e0c02f0a161a9c591814d07374b0c06b820a865b3dc419681ff0fa20e6c1b181150ac215ec3dd8725042d0e6e49088f912220dde213891a865b3dc40ff87d1065a0d8e811802e86831a9c0b68cb0865b008c1a08561065a0d8c442907714990d8e2b0857b0f761c94510920916490d0654490d714050cb652a907716590c9e344918c863319d489a8a8c85eb00bc3538c2105e90b1e163895885ff109c55a42f5805e0bd41aa863685eb00bc6d3802f04b3145c3534217842e2562103c6790d9d067632b87a6825b092c0964197a3ae1eea0acc5a50a1e350471e8ec081930ffc6ac40878716151c0e840698b7a13f202cc28b0732428a018d12702ee363c3dc8f8505ea14ac2bb84e6802346b413240018d4e081c00080870192004402c808706aa0e4401883bc8023055c02280690dba056400885610a860acc0cb893d10b623f20cbc543056643ec39187f1222e0672034c08706aa0e440348dd706e6065c02cc14d001a020c03b808f00b1065e0cb808680d31b74008815900d2157c12c891111022a5212cc42704b224820acd039010d01a647c89fd207e283a018c373032d0006103800106aa05341c880311bae0dcc28b8161032e369c0e1808300d100c606480010326011401882070dba40e498181591b6a25b440c82b50a1641ac4b04159920e1bfc8358c5281930bfc00040c3829a056481380c301921f9c46e8077037d00c6103804502ae00c400041978a2e05840cb43178106170a018c35500620bfc36e92ed2102142c0b08479157d0bfe2ba8c210dc50bf692d81c68063004417e891b151a157c81c8a0720ee13fc36e8031159d0bf648d8acd227640e42a38a06840f081c353407ba49a1c946ca8319222e216c596405980b201ea16ec50b14950b1e008890312be109c49942b5871e158483782a90af6380413242b389121bfa157c50b01de2a2a103c2070c6d0a9e1429010853715142a38a0e83b714b40ed882e8533158453c8487061e20f2136c7f10ff6363c39581eb099e4562135c623071a0bfa0c7c357011e086c82f88f10ae503be256856f07c61274048842f07b20a3c21e80ef08e905d624383ca808b01145a6804502ea2d440c78a2f02ae219454b418f831e3844017417582ae011454b8175031e00bc7d38a2f0a8e42042858463215e2d2c23f80dd204907d6341910e831f01140c78a2f1616055c0228a97017a2d320c7c045005e09b40228b0b03ea2d449958b4c82eb011449f818f008a05d45178231a0f207767f9872282eb01140ba826b169105d60ab8045152e0dfc98b8b4c80d3237430084ba808b00bc0348355072207742a2815702ea158402281610462375c1b9831706361a9c1128689029a145c30081c31e2e05b430e8c4103d508c61aa81610722375c353837303a7145c0cbc32d1b4d01163048157005e077403481750ac215140cb9039008a24bc50e838f161e1224839836a808b05d42b08355072208c421381d309fe2514018c16106aa41d48b7847f0d12462426d85c9008a3c4401883dc83a70e342b085450af61eec3928d951f46074c36382df05361bca118d03902ea158447f88851469065e0ab802f03ba01a40ba85610a8a064c81c8197162a287443c892f071e124c2be87b90f76363c392861b040709940f64197832e109c5b593851289065e51d938511fd05d60ba83550a8a1a9c0b0908108a6147477d4175832e40e44ff8427153901a60ee885502ae00bc0ee81750406158415384ff0a160a645a9814d16aa08c4518842707862c346c786091c5e129c0488edb03d607b40b680dd00d212ca118c7c1095e250430480b1091208c2153c88f02ae00bc0ee82030ac215140c9857b0f761c948758a31071e))) (q (q (ReplayFast.packedGroup 6 0x353427b8131017622dc0a441dd83ba290a14cc52301de053c008829905524b445438f2f151d0aa60088a011e5e282214cc14f00222aac7978ac8838b071414c88a50b7e0aa41be85431446120453942a98a8600445208a1f09024c6a14cc011061e17142a38ead116e084e2858b8083bb3cbc53041c5829e004417f81c503b64b445438a8b0abe120441141db85fe28144fe848100463c820e2c14f05fe2afc54680230abe00c20bac50b08e5050e42a8a66816728045438aab084e2ac2029c50b1481000e00180b30ac2014c5298b2b174e151c88b87250f7615ec2be84ff0531014e0a180b3000604340e2805302ea2c940408b0c82eb13fc2a3856108322d5453c817501de076a029c54700a6051c58641c5842628c20a3c5610a8e15ec0298146828702cc2b08003038a151c0a184ff03ba2cac5d391170e4a1eec2be829989022e7c0778503175907760a181c50166000c2a381dd164a0946243870283bb151c1608561021a10640a3857d02ea41ac0edc5031745051e3dc8d8f00da1eec39285470716021c06d80bb028d050e00180b3038a151c2b0857b0f761c943dc82c1021a00440ed8143162d076e3dd87250f72363c2a382c1021a0e2c04380db005201b40a3c13103b5050e1c388a1059a051c0a181db9b1e080416341c58006071427f82dd0a0603bc52741c580064c74526417983061e22072cdab0ece0712059c003029e280c5448547156a1e6c12840038166000c45280e481d3077488b40e5861228aa001c0030166076c27f80e90532140c285817901ca2cba14cc1db0166000c07483810a8e4b442fe847f091a140c2b082991f4220f45b3429985322d7a074c561002216fc50f8a1d06fa20f2001c0b303b6000c07482a9002222dc58f42a98a0613fc45b85470ac200445c59325172215f424080ef170903a600180b30ac2076c27f8011148e299440f85430afa120452e80ef0a0629aa001c0b303b6064c154854701d2000c074856109fe140c2858179055e2cba0bcc09101de127459c85470ac2443c19087ba800715840088b1b090e443c79987b90f761f146c787250efe000c6b940e98702151c1608561021a064c07488830f3a1dd43bb81470286363c3928d7303da353470e81788553158400882a9144a287c157c81f221d0aa62b084ff11061df43cc910f0a06298407793268167053c00882a9155e2a4c50680b315990aa60ed814f05fe0aa4175814f151a13fc19282af151d0c960a7855d0a02443c54587bb01221274190c725063b4cbc09442eba5a213fc0a78503159203bc2858abe8553053c00882eb09fe281c40f910f0aba282428580ef1409076e00881db0552151c2a18a43144a207c441857f0eea19146c785231ae603bc0bb8a608553076c2b0857b0f8a1dfc3dd8725055241bc0c9888324da000a0edc14f03b60bfe2a38543140d076e0a781da8147145c077404d9e5e289a001c04d0022211c43d8d751a9a00a409881490146000a128ca8915762ad405f825085d72a1c55592d114010ba6048833e85cb3fc43ff927c85a30df42af918e8527427c4504047808e3d04149426d8aea4bdc972896c84870f6426d8f55008d053e44c86a70a2e12b40c08789002241f407f8e0b0382070c0a7808906b508fe25685171cc21832111d39f0af907fe0088b2527422c5a0e2c33705a1054619b815081670d2488640ab866e0b8446540238f761f14392877f11064bfa008c2f10002004401787d1004643ac055830913f902ae9b38023802200bc3e8902321d62a24501802305fd00c6285857a804700bc81190eb1406151c2ba8c21156e140c18e8324803b283c506938511f100460118309005e43ac00882230046007442a8a2c803b4744337823e80231a9c011838100220bc401790eb0326145c610801d006202ac2a385610326220c3ba87771b1e1c946b981ed1aea353488b804d026202ec05981490e26233c3764031805e145c1e28030803b088c00882f1005e145c011856121d6308400e8d7302da00c42a3819304861e2a018c08f212900761c08d8f0eea0072011c1c50022088c01790eb2046158413680311842008c0ff426d838a004411185470ac207fe341878a838b00bc00890eb204615840b08357011e07fc13680310a2e30840e28a5502da07ac3988d951ffe2932136c6a70a8e00bc008902321d60d5c04781ff044615840b08517184207140b682e51c1e15ec2858427071609b436286b10d5a348c3018b9885cb15840f587310e4a445c5d441ff8ac200bc0b08a2103fe151c28b8c21038a2cb40b681eb0c361cc46f38b2481570b94055424387862f643dc87bb0f8a363c392877f1ae6090c98c834f15b9090e2b08243101900c60188a4e815715142b080ab04864982172c02f02c21c9439687770ffa4c64172832f064d090e6c781ed04020992111c02f0aea0c920ffc031164d0076406926b145900463538011095e00bc0ff8321003a3ac401f8e850caa45a2008c6a7048618dc1219303072200bc28b82e9002207fc19083570ac205842be857b08fe0d041c690fb0fe20f9c36386890c3a462418d84db04460bac712865110b10d0601781ff0a2e0d5c121816121f61c8c1a0873710123fc21a0c06d02da071404a823b25ee0eda008c24307861584341857b0afa0bc401781ff06ae05841a083c309fe) (ReplayFast.packedGroup 6 0x492023ceaf1e863a94114822b1e1a1e4c02380070b2642aa024c5750dc60124047800306b2007481c8011072e1554732805f1d4a037c0268547071605241cd84ff0282047a026c04d148e29ac05d8a3a809b022c02680b3047a28ca06fc517095a072482584d48167013411e80e5146d022e022823d148501266528003003a158400883970aaa4014024808b2566088c57c841915e9022e024860b021a02cc285808b028e2bba059c561170a106410981468117043428585f319e2145c06f40498c1640e4024808b14324b74509848d0cf62852045d039041e37c452e85f30d4e142c28b8d0c8093182c5238a410bde32f200ec08b0a460074001801100920d64301809505023a948f5404981e201240598385000640e40a7829b038a07fc3488df30fee1fec3ae872b20f2243c1a5820f05f20da409f891a83ff071407880490166053c49093a1159d071602480b3000640e40a78f7b141d02ce0019039029e0044059415f8dba000a078c01d0006053c00880490116024429184a705d204bc078835902be004404585230122000c00e82e9094e04bc0788359046e012481c814f256602ca0afc21114ed022e024814f0022022c55480d39ef62b1a045c0032072053c024801101a6142c0019039029e012414d80110abe15ec3dd87251b2a445c04580b281a7280450783850a1604c4503404980061b7400ec0d3000640e40a7801d141a08c448f401d829e034c00e855f08321c1448d401d829e000c81c80d311f20044500801d07e2064c2af8ff11006201c3a6870f0df60124503401d81a6000c81c814f02be071424681ff053600749b8855f20f2098449041ff8006053c81c80d302be071410b848d072e142c2bf87b91b16157c7f5903b12261c144ff41c5941a247c24788c882bf071448c40d3800640e40a7801102be2834557838b0abe07fc56b839701a640ec6858aa283ff109c56640d3829e0044557800320722a041a580d282bf000c81c80110aea08241ac82390a4616040af86e31a4e0e5c2aa83a503fe017a11cc209011e000c1ac9039029e00442ba8d27074a09bc02f8ea502ee096473c42098aea0824371423784523abc7a182428413000c81c814f00220e5c2aa900504124acc4fd855f083229f2104ca0104122aaa10bc5750dc600440a780032072182c10b83970aaa401495989fb14f6088e2a3934a842f476c53b42119ef62a0a02fc08f050209e42ee8e1b00be0f4c09241ffa0964b1c36740d38abe0e14506886d1502083c1708ff101a60b944018805050e0a24349875b0ec60bdc194823701ef08e407b41dd9ef215f20edc34b216100762af801c838b2814562855f0e09069e5208b85129a2aa42b08704806329244808a411402123c018419798ba34d2078c09105fa3bea052c091094e0ba409780a501b200ec01f81c123ca03c20bbcabf01022a6a0a8cb81008a02045c241498a8e15841cd81c7028205b42378086826318a420d411f8ac2065c2bd411b866e0b840d341159436297c7ef834b0be63daa089ce1f21e104462b08543017e46fa06fc5470ac215ec3dc8d8b1fea051c5c8404d94ca29847b38a348093122405c86250fda013408f811b04220122026c4870f4a443a018c5612245008e1c2820f0045009e1df92488007000c6bc863680470ccc93e400380060374013804d0046053c06f85470222085c01881fe822348d43914031a0ce085a011c023000603740268547004e430c39887251e661584018911709020cb483583048047009c011404d804e000c0a78a03009a240c06e90c31b1e1ee49bf8a4c809b009c02640bb82ee0542013d367004d022e6f98ace804f000c06e814f004e022c2b081ed1b1e1dd444188fd144a150c6bf408b81ae045447c4027800603740458561004d022e0a78a0705fe004450082d109fe3cbc0ed80ef1411009e0f68d8f0eea0044441926d143d000e0a78011000602ec013854701162a244998b25162e03a62b084890445022e0a780030176009c06b801101be158407480b520ea30fc6e4848902262de404a808b15e208a485b40e98ac2151c10b87250f7615f42bd847f09fe3cec98486a681bf0044553891727422ad2013c0bb029e15d400181930022240c51f8a211406158406b8a4d0a86122415980b9189615f45188c3f0f761efc06f874d0f2a1c3c01386790ce6126c16c92c119164d52013c903149a02e46258a530956189410883f1023e318c01340bb829e004405d80e9022222ac54693a1150d03a605d8547000604c42b0801101d224c440f857b09fe24dc1bb86a681d3000c09880bb002222dc074894e8263053c0018011122a22ec98a40bb8006053c05d80d7022a0c24512868326fd045618c8c448177000c483814f11f202ec23f8481120a1a9c28e93088177158408a86c280f7410428586f68007000c2af8023009a151c01880bd065a145c2568d9700f60fac1f6823e8063461c5d1851701de43ec5cc87b900610136011855f149a150c8c38a4f0a2e03bc87d82dd21e1008e0a7855f15120bfc55a80230afa15ec24084ff156603bc96d40038006128c0e280910176150c026838123220c72026c52301de0044184804d143d02ee14c852301de0fc432f810d0326004418781dd0a8e3ab405d8503167102ee2a388830bfa1e743ba8777092e363c392879f1ae6)) (q (ReplayFast.packedGroup 6 0x460238087002a00342a38b631fe2202439b8011158a461c84090c3178213fc764856f0216452a008c0030abe0e4c0088dd91f3a2be203ac55f0a8e044a023c0150f9501162aa84d909a6135200ac047010e005436e8045001a151c0c9800100ea2aa45c388a3071e0bd203ac4a30abe034c7bd8b651f3a42bc57d80dd258901168708015810e0054022800d000201d40458b7710aa2e1a045c8a523be2e8203acab310aa2b1a022c087002a003425180030002022c0228b7703e601d45744045800618e40458547230e0e1c02284ff11122e6c2aa84ad0b36365c23684d681174d9c55940878a164d3400640458a8e000c2af857b0f721eec3e28d8b0e4a1dfc450926d01620ae47128fdf156a3fd42208517156d00360018045001a173c96c400d801a000c02284a7012204bc06580c500f6020605986a6801b000c022817b0946011c0068a05000229049268d952082297c0408075142502060068045008e0004520855f1f3a28ca006c003008a128c0408087142a023c0458a4d0dba00345338f7b1485022e03a8142810f157c0228047146a3e740008a42810312042a1850b21bd011e251865701f64b147484045994a000c3e58fa7008a184c7f88a6b100a202488987630e6e2834861808101ba0b8419b83290466396451d8ec9246d011604380450116011c051404580060114043c0030f96376c1d28087014a0cbc90c82331fe20b847d540a380061f2c2b08fa7072628d481782e1066e02ac7ce88051fa205b450a86f914c20d6404787d304fe0dd40d98a57264e09bc34c86ba808b028c7d38045008e02b2059c4b5051d02b6521818f201619241398a14814b000c8118fa7008e290a051c0030f963e9c0458a0d112e0044066855f14323e7451d408b80061f2c043cfa721c20bfc503848721be142c2818a0501462822040ca4704ba3084535407b815a00d47f4401d8ae2007202fc56d0a1901660658058809b01145a7400185e20002024c0c5097500c62ab87a8803b145c71c401582f6000a008c0cd02ad000e008801d0006053c81c803100920054026805f010e158403d808123be24c2040c48920e6482203dc01d0006053c81c8015009a021c2b080310092017c0088a1f11fa12240ee405f802228b454a893d01d22c82026c14f003a000c81c80490062004459e8b1b23b22a3200ac0032072053c0268523014a017c2b0804d0a4600740019039002201ec040808b071e005458f87ad01de2d02045ca1f109228aa040c07b00be158402685230122000c024801d207200c40088a2d16422d1c88784870f761c941668141038205b430d407b809a148c024801d00222cf458d87ad01de2ce2026c01d0006053c81c8049010200c403d80110326022c0268b1923be288a026c561090215f43dd8d951be600440268a1e811700740019039009200c49a58b3681030204545407b80222cf458d8a8d165e158403d408180222a1c4fe8a95151a12042af8174809300740019039029e0204043808b0092078449b848f165d022e00e8081000640e40a780870ac200c4361408780222a1c4fe8a8d27422442040c003003a40e401886dd010e024429180ef093a1edc8c380811671021e02f8561003a021c59781f51669021e00e8003207200c49a5408196820204588405f8006007481c8031029e017c54580910a4603bc24e80a5151e1edc043405f8a16017a043ca8d150a052c549405f8006007481c8031029e2a3424090de8063151c2a18a24803b00740188049a0d61a9a023c54304a100c600e85610022011c0188049010e41e483a90770e5a12243fe808b00be373c109408b808e0124018801d0ac2000c04390750dba179a043c0bd12c1017e2b0896704da41d2026c5470a16092a024c01d006215842a3850b20fd00c6023801d0ac2000c81c8049006224144428a56806301242a286bf008e00742b080032072053c008804d0f7636546f98030809b15f42478481120d012602480032072013436e8a5e809b012402380032072057c486823b0099014e62d8ca28093000c023801d2072053c0088049034e29744828385240e038451940498006011c00e850b20720124485804d891e45d2024c50b091a0a7a023c01d0ac2000c0298547008e0d64047804d08fe416402f92c4808f007402985470ac200440238049084e021c059808b0e621eec2be847f1b9e1fec39580db0162439409540b38f26145c3d68bb6810f014c0248427008e00445c04049808e000c0248011010e02cc36e92b315f502ce023801d00a6012400180110f261b745de84ff0221021e36e8b86808f014c0248011008e021a045c38b0e4a365406d829d0d8d021e00e85470ac2142c2bd87b90f76363c39280db01624cf433c811880a7000c024903900221b740298a411ef6297a029c003010e023c1ac8053070a022c34890410fee1d7437c811a8117012400186dd003a40e49818a6709021c0a043c003009240e400880871426290436e8a5f0d2241043fb875d0045021e2858003010e014c0458545003a158481c869120821fdc3fd86f90f3215e424081db1429022e00e8003207208ec08a4053800640e4008808714920e3402981311485021e00186dd0091017e05880dd01b61c8c3928d8f0f7607a42bd816d22f501362a385610afa1eec392808701b6050405881bf049a) (q (ReplayFast.packedGroup 6 0x289c0f6c3510f8d06de0db8613144d06de05289fd089a07fa052c0a5144206dc515825d144e089451681ff0a9e42e44bb8f9908fe07b447e90fb240e1f543f88a1d144a18848108fb906f640ec50840a584ba289c052822583fe42e44bb86df1842288445b8a1e814b42e44bb81ff0a42153c1d680a483db07fc25081ed217225dc9ad81fe837b14640de41ed8ad607fa0dec499276106de37081fe836b438418741b3828a493c09741b1a36600ac026419f9af6217a087cbff18a2043c637417d82fa063c13784e9053a0e548248df5028202c40d8831d0dba0bfc0cf81bf036608e4708835f1bb5067e81d819e83670e1419b82e10be2083c3a782f70c3a1d6c11687e323c106c613781b104720a141c284e907ae0a720d8c26f09d20a74708819f8e66069a0bec17d2072069a0bec26f066a13a414e816f07120b843488e7102820bec7dd88010eb105766678bff033e321a099c6310f22498a097c2e1028a49ba048c33d01220cca092cf710061024601582ea81071cdc15a4005871e42fc6df86150fe200a46c7820103d600140f640678092000435386e30946019c0c188dd02fa020a033c0490d4e004403386a680f70004373407780021b8a033c04900ee060c0d881b511ba05f47f4807b025e0494251809101f6019c712821d1db6182c0ac825b0365019e00081b111ba05f40c18fe900ce130c15c8f090b82386c783813307260d6a033c39900ce08947a7815c80ef01dc0248517038206dc1f68e0a836f145c69f41338b6e09f2048c3ed08be178a047c4550a7d01de024809100ee023c18b81b7037a12d481e85ab05da0fac35240118a2e0042098c3831fb9032e065828e801b09441b18b97001a1b7c5be400d875a0d8c5cb825102662abc00689d306a204c44a9861317220da42888b850c5e2e2c9998a4686d3144c6654131875a04c21b1c00d13a609440998aaf06d2291c9748b7d06a20e0c1b187c717210da61b48b7d06c62e440998aaf071e2e2c870895306d648ec3914369801a274c1b192fb17210d8e35f825102662abc1b18a4725d21b921b1c1cb001a1afc0998aaf04a20d8c5be885d05a61a8c27984f90a9e42a21b1c00d13a60944009d3b510961dda000c001002500ce0008032869f0004639434b800248c21a4c001266d0d060008eb6867f00046d9433380024a02196c00123050c9e000899a864b000446c43218002208218ec001128d0c660008b12861f000455043098002271a182c00116e90bfe000896e85fb00045eb42f980022f3a17ac00114e10bae000895a85d300044b442e580022efa16ec00115a10b460008a68859f00045e942cd80022f52163c00115850ace0008a0a855f000456542a980022ab2151c00115710a7e0008ad2853b000448e429b8002276a14cc00117650a4e0008ba4851f00045ce428180022ec213fc001163909ce0008b8884df00044a8426d80022742130c00116f509460008b92849b00045ca424b800227d2121c001130908f600089f6847700044f14239800224e211bc001168908c60008a908457000459d422980022ca2111c0011685085e0008aec8427000456d4211800229fa104c00115e5080e0008b0883ff000451441f9800229420fac00114b507ce0008a6283d3000452241e1800224220eec001142d076e0008afe838b000458341bf800224aa0d9c00115ed069e00088f2831f00044b8417f80022da20bdc001147105de0008b6e82eb00045b9415f80022d620adc0011799055e0008a6e82a3000456a414f80022f120a5c001178505260008bb8828f00044b1414380022e0a09fc00116c104d60008b328267003485c89d2801b1a9c0008133155e2e4c290854f032622b4256800d16fa1b7c81c8b97148e0f942a6856703f243ec3988723040607aa006c133155e0eb4006413380022e4c290854f1cda0074353400d80022e4c00690b9148e04544e9413180022df45c9813120622e42098c00117263fd47ca880b13a61dfc1a892fb21fa291c9668b1e823f0b4c67d406980d2194c8b6411b8d3e011208cc6e50002127c5d941158aa61e8c01840f180022ecc07886130a262eba089c34d0269044632f86e481e300047ea8bb281df15b474d908b0b3d03a608280f901fe3a6488386fd073e005a072c001148a469c5ca40e186da3c5206fc001147229c42168a4481b700045c7825d1559034e2b6904f26b5020e0418fe9025d00c6018881d0d4d00c66bc86a702b600c2066c00112a222dc48e40cb80022e0c45b8ac2818b000459492bb16f502f600092ae817700048e140b380022e741a48b82815b00044a88947254a25c2055c00116f62ecc5d28ab90a92476200dc2e10035000e37180032091029e1c48133076100ae000802a814b3f24372402f866e49a2001cdf5074615640534001800200bc304800281470d340bf408b873e0a8c6e94087a4d6242a040d2ef164901d62aa85fe808f0a147af401586fa0eba000c001005d00460e181c700ee382a006c8a516f900060018001009201ec0058080800300340018575002a021c00080cd008e408c89886e3074a0a2c2a3918700224a34167808b21ce01d490c848709fe380c6cb8bb681172afc243846280232b1495b8b848003021c00a800d0022022c00081770a8e05447f888030e0642bc392847f01ba0a4a045d0e1008d) (ReplayFast.packedGroup 6 0x2b40fc86dd05e902b607f803300f60eb41a38dc6806f01ec07f812f015a098c8708317006e021c11e824d094605a417a82b105f100de03d80ad04c600dc0708169094605c2070c037015a438418b807b01fe09cc0198db903e500de05690e1062e0e0c07c807b025e03fc2a48033029a128c0b4818103d20cec8948163001e33dc3bb827f0162187407280490252038401b81fa830303fc01980ad21c20c5c07c807b025e053415884a302d215243e880de82d303e46e084c702550536131800d05620b240ab40ad85d201ec13780ff034e0534175812f031e0d1c2a487d101590536097818f09d2078407f81a700f646cc137412f8002060436e801b072e01ec13780ff034e05a40f082e9029a0b842a58145070e00bc80587230e961d6440181d5052a04bc37980b11f0208e20c0c07b000209bc07f81a702d2078417582b105d105a61d18169030e441c13d4169800213a4175807b04de0df407f81a721f20c0c18e414d8fa20c7203dc14d21c201ea0a6c02b029a0e9c07f8571034e3b1c3e881f701ba233418e816d02d2063c6c386dd030105a627481e1074e05a20c0c1bf0bda006a0b4c38f1b0e06fc00f87610eca1d8c6ca8757201e05a46d482a70c3a1a240f78238829b1f4407f832d029a050401582eb03024d840f0418182ce0536015814d01fe0cb4175831d034e14440a3937905d205b40c082390732454c1a7838306360fa416f8267037d05360a6839d0dcd053607f832d00560bac18e81a7029a0b7c18d818f06921dd46b8434985be362c3af91f3201633fc1bf801b037e0dbc11c431b9de60e0c1b3414d81fe0cb417582e9029a0d84133c2eb030208e410d9153063e063c3448834830344340b181e1109e063a0a6c31b0d121f9207fc517003a03fa082ca33062a297200ec571003a4d6a07fd07d01fe0414705907b06e641f4133814d0302444c0e1903d06b6022474c4267820a03fc0c0863c829b05340c0907d1a0207020a6d07d00d6053496991bd01fe3a64961808922260bc4048802b06960d24175831d238217cc3bd8749046a099a1b1c293230205fa199c293066209ca00acdcb00290c5e03d82ea85ff187433091e10459098e87080010cbe1ba2002c38f27120012060c649205e098c6c680c1100500162b3800485db0af41fe8c34857b0274064841107f630aa064c4150826032204ec09d185e105c2018d54829702340a5425b86da0af20d4c1a9183e3754866425199322ffc0ca8c8681a3034412881950342325a128cbfb03322faa0d4cc1f035210241f98c2a8353308c1ff8d4282b7056c3098bca82b703f45d382510066056c12d8bd105fe2b3442e84e902da29941a1854f21c2006c425871d03520bb212dc15b01fa1b7c5d3417182b603f45d381710dbe2f420b8c25100660c5c07e8ba702b605b442e8acd001a1a441a6856702e2096c5dd417184a200cc07e8ba702b605b442e8acd02e206f45e54317801a03f45d3815b0dbe2f4418b8a6509d22b342b38eb8862f09448d9803281fb03f45e5825121fe00ca07ec2b514ca0944019815b05fe2b347b880fd001a2dac1be8303a29a00bc3ba42ff84a20bee85c803285db4dac5dd42b585da2f440ad82b504a200cc1a893b50eea362c36a852925221344985800c85db0ad412880330026056a15acbcb04a24bec01942a182b60a84128803321fe144c5e542a182b6407c53284a10a9e39b45668251006643ec3f4425182b60ad4150800d209a094215ac15b054200348268a650c262f2c88986df159a22745e842a185422e9c176815b174e0ad436f8bd12226477c56642eda072299215acba717960b847968acd066e056c9a2885c8543056c08a83ad04a329940ad85210a9e09445668e6d0a4a2eec00e8bcb0a0a32ea128c8a5174d07fe92c83650f8d021e00082fc80370bfc0ff891f04a225cc36f895d010e0cf415086a7208e25ac00d890b211203a429d401b8a520ecc3bb875b0eea0e849b984d10162050425b86890d3e1b2c00d800c85430bfc12889730dbe25741c0837d12163dc4006408792760bfc0ff891f04a225cc36f895d12d60a84043890a854315441d18d79211237d48b18302810f445c39287770396021a128c2510d7e1b92128c2a1001a1a4412888f5069a07fc48f84e9121605142a68fba854307fc48f82ff0a9e094447a84e912160d0c3538513054212dc3448e530a2210844b242a185fe07fc48f86a710ba061488a81691d3109460ff8899123d0896178803083ff08944b981ff21f61fc46f9854912d50896112895d116e07fa112c6df05fd07fe17f822512ba07fc36f897283ff003417f90b903fe094447a4225844a2294485422585fe003482688f526fa25cc34f822484b7144480b422585fe08940064251a09a242a112d3af0d4d07fe17f889d0d4d0236445808c815f4f142c6408d811a1f4409f408d8002053c11281f509d20a3c0578135050a188c1508143011a08ec21f8148815f00040a7822503ea13a414783831ea202bc2a081fe844b4384000814f0a9a0a3c112841d026908961478001029e0e3c2a6806703ff08ec19d8fdd0c420522002c621000906de8e884ad0fb222a2052c0a513fa1f440db8225145906de50e81b7144207fc05289fd0db60c545154225836e02944fe8a2103fe15b435f83830dca127c9ad8eb512ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1d8c182832906560e94119816d05aa03b400840bf80b2019c6eb8d1506e605442b386d51006202439287370946032405f82cc819334540a88dd706e60d541c88067229e0374962812b02c21a2a05fc2f906aa0e4411b80c305ea0e2c05f854b03aa05040e940b980b21b74000809d034e0bac6bc81e1114a032204ed0b90172000404e80c981260a7204ec09d2172032206cc04f0e82010a064c19301260a8c19d802b1b8d02d606b8c45008f011c05a822a8173027485c815105320cec00481ff0599027685c80590dba0544870834f049a10dc00482cc8127002435340879bee185a042c2a909d207a203bc0b5017213a4157405980b2092c03b90b9053d01de03b8059049610dc00482ce80ef003401580770035016603b801b00b200ac00640598dd6021416782e100b20cbc1ac81c50ac649140438f9d02da3bbc0848174810b024c81c808505fa01640498355001a01dc00d81571b9e1fec395920902b502160499113053e01641ac81c506aa00341dc85671f3a05d46bc8084812701dc00d8059065e0a04015803102ae4ccc0ad405980b2184c167408784ba0a7a02cc05902ea024c8de829f013a0a040648117044646bc0438fff0541032614091bd053e22940ab409d80b205d41d28d268127006c02c817500120a7c015800d0dd60e947f08085a56e055a02cc0590126006c07180848127021c0338223071a0a14000815b067e3ffc3fc87f10ea23d7c152800d017e030c0ab408581fe0a7a02cc009215e0a7a00cc3a500320a2c6ed8fd50a42162c042835f234a016430f812c810b3f542c580191bb60a2c1d28180803302147ca84a1074a00641b883bd1ee21fd47be835e810b128400c8291012500ee04e82bd01920bb461440198942153c7c9803b1ec6021400c809381f61b5a042ceb500760e9436f86e102e23c6c0c08f5b031600cc2ca808502ba2fcc1a69196810b3df404980850c3e008416a812b01521ed472d403b825e153c1d2803b01e61fd406c801901da086478d8f9302d503ce1d280f307a60b547b883951fc235dc80d418181f646543db4171874a03ec250812c82d302c409741599f2a00ca0a6cde5029a09fa0a9c6710dc505367ff8272825f03ec250812a8253093413f81e9084e09ca062c7770e4a474c17c4071825200c40388261018a07a2038c10d006204a403880c503ba083c14b80d701720d143bd870f15d607d4291879318a903162a5916080e30a5c086803101ae02e410480c50f263c347a0852300e20a3a062c10d052e00c406b80c501723152094c10d012102d605a82e9017e078205ac0b9016a07ca06fc29701ca42cc05a8a56804b1734202830d004a07f203cc0f90a0d010e2e98ed08083002406f8129028a48bc23b849f09322c0c2b883a7075203fc019812f02161b9408f80430686426c07c80790d960c44020803b04b6095c13c8c4725ea2b6203cc079034a0d84127825f029a06845ef414d9912320c63485d118f9010e3728033213603e40ac869f00860d740d2414581be07c49d1812f8a260022094c129001215c423e843d102d04a606f800903e23a6425a85130b5502060238081016a293207ecbbd0c4a2cda07cce21008612da072c0472165038645c83d481bf002475a80091d361164056c54f1d0d01ee2a993c122c901e6657807918f9009e2b8816502a63a642ab81d724ad002600484ad0aae009c1d1860d0b3210f403d80ad02ca383484381fb0f12419426684eb040e11da056c0092092009a03dc009004e0e8c468403782861a440a74027801213a43734009804e00dc013800904421afc03d82c101bd00de3e8817a804f03fc019802723660022013c07b03d200dc07f826d00120e3c0868027009a09cc1b580ad0e5a0d2c3fe9091217e0032056c36b016e067a013c07b006e002407f826d068607a41c78027074e0434139836b016e1c8c394875f0e1e1d4442f8861069609fc1f193790a2a0e4c0b68185030e112c10b91fb001a126c301867d1ed1009e004803700f603fc01381e904da09841c7833b075e1ddc39291d304e5009e07f8009004e090c6ee829a804f00248d9800905c607e2004c00903e60024056802705f21b740ad807b07260e9c2b8860d01c205fc084828b233903863248cc108d648f2013c00900f609cc07f87d1015a002403d838700660be4149817f0666051494883b1004e150429487750d12362c2cd8feb01f902b60048037015a02d411540ad801208ac07f80330716002403d8273028a073439182e1066a1da4923828502fd002601b810d0012035c6228047816e02e40524009808e002405681090dd600dc07f80330ae20e9c8f880e104aa05ea070c33505c203841c3936d23e61c8a070c157201639d494440ad808e15c491e86ea8013011c03d824d006e01ec0f480b701fe00cc2b880ad0686038487c81091cfe00240b6864705be39dc36940e1801a013480588070e1e0902056c07b03d203fc01980ad006d011e07f8033006e01ec02381e9049a1b74056d3bb04c1011e07f8033006e02b4070838706d6152c393871f01f203943e88037070e0dac39186dd02be011c11440f9806e03fc01980e1070e0dac39180b7015a03e414c83a10c7206cc7af820d05060ada07cc03701fe00cc070838706d61c9c38f854b0dba039619a814523de053c212921a81c3) (ReplayFast.packedGroup 6 0x1b40b684fd05a617948b48078819703140f2813506960bc4065834b01cb0144399823a818b49348ff8d951ffe03cc0728bc7018a053c07ac4a91021031607980e51b2a3ffc5e38725222e008407a86e1174222dc06240f5829e4a1c1a540f38c4a197c14b864d01cb1c9488b80e5004103b6312848b0ccd03966bc91d50065037e8188b9a81b7045401040d38e4a20fa064c3810396474c0a480d301920ed2069d1d301b6034c3bb40db9c562ef2069cbbd0292212c35340c98eee1c9401091d30eea1a9c87d8abf01fe00cc10a80b9170103167b88b8681832e7c0468956817f037c84e40bd8cbe478c01083ad0dd6045445e803281772b1c7ed8abe8173154428984ad0d3e3d248e8402183ea008452f80b9140a1b7c52580bb116e290205dc0bb017228140fa802114be159c36d86df14960cf436a9047023e2014405836506fe1d8c3bf83291446470411991a9142502ee05c8a05217225fa05cc1f50042297c36f8a4b0db61f4408240218d4e02e405d80bd120a281452e80211496481c51983a50d7e295c2a48621017e0a2c2b290b91482408c4bf40bf81ae16540728c50817b008452586e103e902ee0108a4b03ea02ec52b85490172281487d87f11ffe288c0108a4b03ea00645198df314820b2c2f68a1281771b8452e40b98042292c22681f4804307d405d8569017221c45028771067a14a478586890d2203fc2a78513015a3b4c25b80f9148202f4085843d02aa2b8c01040bd90e2281405d86bf1b6e0ea483d897f22521dd46c586d30c8e295c419912d014902ee3c68a58817307d405c8a5d09521afc6db8871140a02ec4bf91290eea362c7fa8f8c81770eb435f80d303e902e60468a05235e3f5c52b40b58aa23e6435340ab98ea0f72041c083016a02ac0bd8dcf0fe2362c7ef81b481571afc05586e6816b02d40558082816b02d418791df02f502d618e8691071202d4184822502f6153405c91131ede05da05cc17b1bba057a05ac1b102f602ac0af8f2f001205da055c4e9061e40e404ed0b90611020e0af8f570a9205fa038c17d0045014681c8067004b024c011802b004a0acc0f488b705c20cdc7ef90af03f22014071876302f60ca41d28fd304660e1490c80a4804b008c0158025055201c4028801080e30e1c6e78ddd0fe2011c1514051804a008c01582a9070e197c37580470e464db41574047866e0b846c5875f005e1da43698329061e0a0c8214025a15e008c01580e3004a01342b386d510061c949b6817e804b008c01280110cbe1bac37183970056011c85c826d0ace036c36a8803100e202439286fb0e6e01b40b6805104fe445c1394051874a0374015828b1cfe1a1c3238cc7193a0d2a023c65f0dd60e9495b402581c600ac8d786bf1b9e0134452814d0155008e0118093053a0bac45281e08047024c14e81e1004a011c028818f2172159c7f590af034e1a9c402876300460e1c170833705860f5a028c1e101260a74023865f0bad011e19080110a9a0e3c85c91d9008d0096049829d03c20c8418e83a5004a00442a6838f21723f4c023d0fb1fbe42bc39180831011009632f81e101260a74371831d074a42e495b81a70d4e008e610826e802b153413580c080230274019802300b21b7400880590046009401580471c2200540288261070207a2028c37d070e07e200ac02500b20044011802b008e384402880bb042e076c0ee8209002a0daa028c02500b20044011802b017604340238e110c7201c415c860f00a23c64123835b1a4a347c223836280e302ec31c83a1266a01c47a382b7048a0a3492e835b0f4101c631c82ab01e901461ad8c58808f00ac08680710dba00c405d8051016a035c02380b9216e3c347a0824917b502e6114822b23ba0292038c02b0426076c36e8070816b09cc038827e80a302f40fc838704c100960118011021a01640288d79004a195c08380b50c1e49dc06240258022008c0868d79016a014400880230d4e01641d0863901720044086805900460e8414b803d00a20d641d583571af24cd493b80c9017e009410e8f68804b32f45f8824f193e09f40128717196d03261ab80891ed1031631c83a10cae3d1c145826918ce0b6205fc6a70bf208fa05cc2bb05720a3410e827111ba43a496040518046004402c86dd00a1011e086804680a304340488cb2807b03fc35340238022043404e823d004600f41a7824c807b0a64178803105ea03149364023807a0544011809d047a0d6400885670daa202439b805123620c12028c3a520563f8412692b705e900f604e88990479008e00880230022027411e86e7021a014470880b905160e941c980bf007a37e460591cb055900f601e822f0b2e0de493b82ee817f0a2c1d283930e2a49dc35540b9849a014470882f5070e0b84101830519fe1d84392836b05f1014612682e1040608dc1c28051060a0a1418040518dce0e9430982cd222605441269293046d008e086834e802302e437380b9031e027411e80bf049a0044166833705c249149ba816d1b820542008c0b9013a08f4008880522263f7c0a840118172027411e818f017e0934033823700220d64101911302a20c943ae876320720bd4011869305c20cdc107838505ee159c80e832906560a1c144805101ed00468898151017e093419b82e100ce08dc1c285670daa40744028283050a)) (q (ReplayFast.packedGroup 6 0x6476487da805f009c010920726da2d948118b86804f1a9c0078037004e2e7c9b1802e808301045cc4037805e1b8401b84e9005e0e542a9802717762b144b2807b052e45948b18da116c60e9434e86df0c8e377c5e3407b89d2009c5628bbb005e3d8c59a807b16c60e9436f828b1bb62f1c2a4830b0aca2e1203dc02f0f0e009c59a80c7006e25942748ac5072a38444f2816f01c631ac03d8c92806f009c0178fc7006e2cd42748ac5018a2eea01bc6e1005f009c007828f0292016427482c7005e04fc01b800105e6053c95c8134806f003c147802f027e0e9427482c702920d2c0458549006e1db409a4037828e00ac35f80370345022e0138010805f00bc01380590292003c14784e9058e051c1a586dd029e15240dc402f82924b34007828f09d203ec16340279ee2009c0a18149011600bc007828f09d246bc163408b801e0a3c27482c70c4a039409a402f804e003c14784e9058e0524724814f0002032a013c027015202cc7b8802f011a3ffc931894d1f8e2c62017c7f11ee202cc054808b09d23d8c01780270cbe43ec48c8aa91f8e407c3488595099a33f2059c0a9011613a40178967158e2ef47e380c5166d02a604584e9005e043405480b301962b1a059c10d09d202cc9318f7101962aa2059c78701621fc43fc87970c6214bc7bf40a9804e00bc04584e9177a2afc8d7808d9ee239245c0408b822200be1d18f3f0162003c36f8b99004e197c0458b53043e0304017408b801e1b7c5cc88bf005f037c55940278aa600bc1d181df0dbe003c5cc862516463f1c4ab808b16a6481c0138ab281173f1c00788bf0083032c559402f8c3a00bc7e3839f008213a47b1808d0c42258455f920701162d7a046c4e9073e259c563920716ca022e1d2828b1bb6388c90c808b0616384480d4041801e2e643108ba0805f03f43108623165d004e2908032801f004c017912d001e2eec43780b2802702cc009800f10de2cd2017c0a9005e2d940098dc3076a1dd46c58fdf0fa22b1a017c0a9002602344b38dc3076a1dd46c791b1158e362c35386d3005e191c020402f815202344b38013166e370c1da87750d4e363c8d88ac701fe279c1a8800f178e02cc24f90470a5235f401084ef1dd9004e05d80a9002602d45634013805e02a405d8b8700260f6c0104013815202ec5de91e3002502ee05f80bb1ee2008205fc0b3017600847088033073e154c1c1802f1b222aa40ef80278d4e144c01340bb8192004a017c0b3005e04540108ddd002602cc0178115004202a41989333177900be017837d015200cc05d8d91158d02ee0178033229a1ddc6ca80bf252e2afa017c37d015202cc05d89e7229a1dd405e80210de200bc5b240bda29a1dd49af929081771a9c059856d011a153c256853f0176144c1cf91050bee041429d40138152023405989670706004c05e88ed1b7245340108775017e2464378802f128502fe8a2914c817b004c04680a912ce384405dcddd0041004e04680bb123200f400940bb816602344a68013209a22940104013811a253447686a7002624647b8835101ce0082009c08d0152259c059873d00260082054c00f011a02a40848bbb01962b12054c08d016602ec35390891bea02a46fd80e91c9d02a68448df50ada154488480d51c9e02a471a40bb81660084007808d0db625948f182b4801f003c127865f0c16476a007c08d0166003c4938af523c602f47ed802114f62bec45f831515c1003e059800f017e008406981150066036c5de83831c561dd46c58d9101761f448058b5e81b702cc08a8033017a3f6c05d8d710eea362c3e8900b16c9034e04689671fb6258205fc00f017e0324093808d12c224d4310861519ee02c4197833103c62532064c54d01a6032205fc08d12ce478c5de400f811a02d419e80db00420e0493590470eea1ddc2948d8b0e4a0324007900b0da6246405f88391285036e05985510cbe036c45f86a71d92010427a84fb1c9d036e059808d022a00cc19e80b512322afc2458d710eea1ddc3bc8d8b0f2a1be480586d50da62a6c29785290c8e0bfc22780b11e6e082c0838e0c816b02cc85c88a501b600ca046c0f3114a03cc1c080b5011a03dc9d38a9a81ef02d40468abf01e602cc19e816926e503ce059815901660084085904901e6144c80f80b281e702cc7e380b5011a0eb40b380f706fe220c0f687750eee2b045db8d8f01e5042e3a980b481eb227401040b5816a03d405941098db602ca05ac0b3094202cc0848bc7016a279487f9014816b02d405941098d7e46ea082c553095a144c07781d706da38548b140b382120d2c0598f2f020902ce084834b028e00ac0598031047645343ba8d8f23aa0b1a059c0210212051c01583ad01664ccc0a44109821204d4000814f070627843bb8d951ffe0522084c06702120024000814f07060b942b19047067608ea084c001029e0e0c16383ad065a039c1d980210eee3dc46ca81431be615240a4410580120b9207dc0c50269037e06580c50dbe037c07d82f101ee3f1c010810500661a3c1588b9a820b3e5406540fb818a032c36f80df01f609745cd40fb818a041406540df895a144c06f80fb020b22940108fc71ee22c6207dcb2316ee0e8408d40dfa1f61dd4270926d01bd03de5918b191e5e2cc2065c0cb21723f7c01986a7101214842b484ad0e6e) (q (ReplayFast.packedGroup 6 0x3a461b4145985a03246ad4135987235a40738d5c81f704c461b8c2501f630e2098c1311a9e03246a8413181fa003c6b4412f813a3542096c38106fe0292093c13517f104466b08d5710e6326a066cbfb01ca2fda053cc4d189203ec6274067828a019c66d80cb19c5019e07780db19a900060008014801303340fc802500020bd41c180a7014a019c121833b075e04443ba80091b163fd41684111814e0294012806704860acc06681f900024df417a40a7819a04b405381490565029e05380150222016406681f9024e0cec19c824306460772093c0cd03f2058c0f940a7819a07e401581e9066203340fc8691014d044606681f9067a03340fc862321fa1dd49af8130818303d406040cd824e05ec3e882b3019a07a481190b9048503360458015024e05ec3e882b3074a000417a80cd02223f4a093c12f03d20b8406680a50296049c159414b8116438400a412f825e0acc06680a50116005400082f5029343ec3f88fff03e504be16083a71b0e07744228dac819b022c00a90e100a2090c85c82b2813b03ec0668d5c8123024404e822d074a1a6c34a8619255102a615490b904d9024604e809100b20c6465f862502fd024601b804d06320e1418786dd01224a0c0af409d8d7e02a43758e11025e0274187412f845a0e8c102828b006e0e94038812f0d024e0430c91110b5101ce348838900e501de1188149029601dc6308625055d01de0868076829308c408682af00ee1894630821f0291052e178865f021a0ee400180d68293043418783a51fc2035a0a3c0bf1a65051666f8cd701a633a20a1d207061104fe716919e827703ec5fa408381060042018c01d0062009209acce901fa335a097c3a10d9646aa096c0a90dd504ae07a8368824f4a64926411ba07200ca08bc0f3022d030606086ba822f02fc335411388660412088c38f071a0292050c67f0141042e34484b6820b042c0824039807202aa085c10b01ca03ec66a410b99c2034c66c41098a9e34da082cd2d1a5e0334699400f881a003a07ec40f001d03ee205800e81ef121400740f58a22003a079c491001d03c6204800e81df101c00740ed8826003a074c405001d039e201800e81cb100400740df87fe003a06dc3fd001d03561fc800e81a70fdc00740cd87ea003a065c3f3001d032620b800e818f105400740c58822003a060c5f3001d02fe2f7800e81770594077407f851601fa027c4a310a5010e0278042817303c44af40b58db600da043c38f04c9011e154808d00a208c41c28047010d0236375807b8dce197c03d4087810e1fc43a582a90a5237cc00881510cbe0004375801500a208c404688a7055d023615487f10a5237cc008865f0dd601441188151072e158c16e833705c20a0c046828504660c3c19483a50ec6201436986471eca0de409d90e8810f1fc4154833705c2407436a88050ec60ca41198087064e023435f8dcf0dce40e4159408d85061f5400881510cbe0004375801500a208c4142830f074a0b5c32380ed055d021e19b82e10daa20143b1832b02da1f840c98087068200444349379001d021e35f869107121b9c039c2e70a521b1402387f080e30a2c1c983a506f101be037800e808b0d444ac404183920694019403b84ea182a01bc001003900be02d8455015a0fba013c073001d008e21a803b001d008621881a9001d00760158015802a3dc401140158d4e002403880cd05d5003e0078015003a2ddc01091d10c3a0a3c01b8b9f005e255c0138b9921b6087c06f8b530fa22aca010c00f002a00dc0108b9e806f0054007828f093e003c00a8811051d00860468ba0803b003c00a828f004e008400e84ff0a42144c4eb8b9b0ac605cc089401d80820054007808717420bc401b8689051e153c01386a7095a007407c8045215237fc1b685b0810f1a4401bc015001e00dc5d0828f00821a9c05c8b77010e00744eb40b38d3e0e740224087804e00841c380870a520b9a020c00f002a00bc020408d801e009c00a802f12ae2e648fd8020806f003c0138015005e255c86d82c5004100be353810d001e0054147802f15664d74060402f801e00541478569005e4d6c2548b9901be1b92017c1e5002a003c2584015811a005400cd115088a1a9a00ac0bb016a02cc0138021002a215c10a854b17790056017808d170e02fc4a68019169600bc4518037011a009c01086e1002a2e1205fc02f004e00840598b8724122e02017c037016602340178027004203140a091590dbe02fa062c6a7006e02340178027004212dc34f889d017f42e44f34037811a00dc3708ac4806f197c05d8ac7006e2afa05dc6df011902ce04686df0e5a1ff404680bb017e03140138021071e1b8405940c5a17202d205fc0bb016a42e456340bb8176204404640bb811a445422f81450d4d02d6017803281672b1455f9021158d02a632f8010811b0234017823b0dba053c013802123660d2c85c90e1058d0236046814702960b1c01790b904750236013808b821a009203dc6bf002100be013802f0dbe0004012402f804e0084017865f0dc2004403d8427029100be44c802f177a00bc371802700421a9c44e8abe805f00dc017407b80a204d201bc02700420e3c35386e3006e2b148fd902112321fc400c8d8b201900de01380f4805f053c5638bc70d4e146c8578fdf01ba200c392802f12ce) (ReplayFast.packedGroup 6 0x1252051c0770bca45a2015c015005500067318000813b027400040a1820a000201cc0390001025e084800081273bf4000409182160002009c013000100be0178000811b02ac000407980f20002045c0ad0001021e0de8000810b02bc000408387c2000203fd36b000101f618a800080f74f1c00040779c420002039ce97000101c625b800080d7108400040699d6a0002031ce45000101862b4800080bf160c000405d8a36000202cc56b000101562a7800080a31b7c000404f89320002026c58d000101262c48000808f161c00040458b0a000201ac551000100ae9ad80008047008c69580fd1825008e064813a803f03b46b4401d893e000200ac4a1000100462c580008013144c000400385a61812000c009000600043714009811a197c0088003002a128c00e80510d4e007c01183911bae0d541b980c300123e8c4018731205a430c32380dd10361b5a011c01f003a197c008802300121534001808d00a200048ec8128804740e4046401f811a0074353865f0022024c0238051012608c4001801506aa030c0048427055d007604682fb0126197c008832700e60aa47b880090d4e0abc2138231003a1a2400f802304360d4c0a540238126000c00a86a7055e0d0c32f8011094608440ce911f01b608d46568caf1bce14543f180c0803f000c00a8049095a0234049865f00220c9c03982a90722128c27f80f507c600d49bc804f02da168470c80db09b20c7c73e821b0c8e08443698e75003d007635380930686197c0088003002a36a48d18e530fe21fec07a81990ebe1cac1f190dd009e02c406d83070896084200bc7b3000e334a001c08b005640e400b800300460074015810d0d4e196430385571de21964274810d1b0a385c8cc9379253d005e01980031ee200ac27483430152008c01586a70ade007432c807d07da005c0348d1700ba466200bc02b0aae3bc40a080230d4e0fb432f8011003a005c27f84cb0a2a06ac03387210bd61fac34886b4800700cc7b8802b09d2000c154807302a100de2b78ed2805701ec0114025819234ba011c10d0dd61b8c0018024804306b409f40178d4e005c81c851502a9005e0108003021a0e542748037207200cc037849b00560cfc2ca801722c614d496a8ebf1c124ca200bc03300d60434011810f0c0e005c0c4402b821a00dc81c806b009a011401592c0808b13a47048044809b0434010803300de126c04b404580660e54274804101a20ee40909216805700cc037849b0ade008465d8023034212b463f802b019e02c402c8003072a04dc74781d900c6396429f843908ae48dc182804d026605fa01bd039004201ac001803300de499c1f1856f072a13a47418fad0c96054c8e340239976066c6494021823601bc28f934700dd000e00180231c2204e2001c6df0dba13a40868003072a008c01b8c5f209238442628e8f0d4e0154030884320924de404b811f0041008e08680030ab2034a001c10d0dbe1b742748003012231ac07180370396021402c82c1008a008c11686890146192466082dd0ab23a543ec80a0808b043436f86dd09d2000c0488059006e072c90380770109000e81c80030dbe187436e805909d20bec157848b1bda1b7c01b855909d20c3c65c8e7f00e2115c230928480071b7c01b810d09d200cc02286df006e1b7465983b9000501161a680a8804738440a183268033006448d8567008a253c02f89590046241c40c807f12da153436a880310121c9439b90b9215e021c036407f80be01fc4ac405f80be241c00c88a51235017e022894f002a413401980190799011600c891b008a22dc4ac4045808a00cc00c87331235011600a9039120e006448d86df23be25b200cc04512b2006400a40458d4e01144a7808312da017c05a4083808a253c00a8083128a46f445f80bb120d0116022803d006502d607f8032808b01147b88906808b0054022896d0d4e1a7c05a80f900360c540818944808b0eb435f804512da153400a84d10bf6050434484b70d4d02ee05e80328107005418a86db0035017e00a8db9120e154c35384ad0a26017c1b688d31e7d017e2a9805f1d3602ec953878e80631a9c018893301de239407b8c21126249b43ba90fb010503de35380ef11ca005408a80a5127a227404140ef806224cc353801501de24f436d80150ad21544256853f0a2606dc21e893712620ac40dd80a481df00c449983510326005435385690d7e0e0c37283b30eee212c0528f71094a04aa041c0ff122100c600a8031002a1a9c041844d1221020e00a86e10036159c36a88031b2a24dc93190bf12623dc4052407f8dbe0052018c6df12790076251849f0062127c251801d03ca02a4251849f002a00cc24d806f003a01fc041865f002211fc1c48033069a038c0b782e103ce0472041c65f0106013203fc4a3093e0094077849f074a195c251801d1fc20d7c08383a50aae361403f82da81df127c03d40dba1720c3a069c39522c5027604e858b01a5008e224801480430084265802281a7036c0698d5d0196358a069c0ef01a6355a06dcd511a8a036c6a5409d81ee027409780e51a8903de6a78d6901a6356a079c0f301ee056a06ac0d51a510556037803281ab2fe406a8cde829f2fd406f8cd4829b03c45ff414b844e361a082c0670b1604120a4cbf501de2ff20a2c0f119b504d609a814501ca)))) (q (q (ReplayFast.packedGroup 6 0x2035c015083d00be00e802e806f005401b4059a6da000202bc015266901369048000808b47ec000404186d6000201fc0b7000100f600a80d68073007455d400d803a0032018c01d14a5006e00e8a0c803300740ad4013803a2ed2007c01d141a3f6c507400180be1a9c00480150002005c02a8069011200fc02b845b0049000600e80150d4e0004019801b00aa002403f811f0062051a000c6a7003a005401380130036013c07f8917017e3f7c40286f9000201c419780058d6e1a2403b4001803a005400980ff122e001401a8027009e006c05f80230ace0064000862512660e848fa86891f960cdc610894a8003007402780230002116c0078039023e0272002c015003a004c07f891700320494481801b000a02e2018c4ff00d603d2009c0450d4e0eb40098029803a1b92009c015003a12b4009803306a20eb400d8041011602cc1ae4013807a0054092802911f2159c009812d2089004e00a8125005223e40478015024a00a400988f88053005400e88a500360cf400c92d100624e2c49083a1006a1a9c014807d00fe008c6e94029802a01341c0801902020ed43ba87770e4a4da402c8015003a362c6c7801b040200a202cc01d002a01341c0801b076a1dd46c5900b1225013600e801500b2049412c801b003223e447f8649205e200c6ca8fd7121a00d4026806b08fe02fc6f0408d8d363b5c11f801d023e1794050407d802a02c400c808d0202007400a8125003623e4353807d237a23fa046c015012a049406b808d00270054092833d0ace3f7c823880510160d943b1877f06560ca48e0816d046623ec0098d06812b005405881010031023600a80b10032040400a8125011a023e45b8900811b0054058812500320cf49b9803d11f1022e00e80bf01ea047c69e4029a05e00a2044c01d023d001e00e800680eb002403a407b803a01ea042c25902f1020602a909a80f3004c0e04073803a2862001c017000501c612c807080570054040802b0031018e00a806280e3004c0e34065803a00540ad800300660064353808700c1012e03486a68007000c013c027006a012a001c6a701fe2ad42b386a701fe2ad412c8fdf10121cdc0f5816d0005009e01386e4803b016400e804500e5018e070809880c30054004819300de03d405f803f023e30d202fc0550059017600b803280af01542ff4053813e005602280148097016412c804c808f3d3c15c402187262352007c1ad0025000e00981c100b2009c0018fad0d4d000e027805908aa000c260800e8027004c027801e8027004c0108ec48027009c08f82590142390c1ee82591a7e1aa2003c0070006004a00bc6a7004e005c08f8043809e01a200bc02100a2005c1aa8043008e3a7466140478d12005c02e805500d201c40d785fe808701740518112802f01740e3818300c2015425682bf0321002e02a825900d6009c01191d10dca09640b083551b4e070c02b800b012e1f743e6400b84b200540058089002e345444f404180aa01aa01fc009011900be02c8084805b0c4c035402b8846240a013c01d003f09640174007800e0352009c1270026052200bc4ad00120154030909b1a2e026a009c127018e0512003c14f019603c45fb40018002001c5ff80df19d500060008ce4800f000400881350bb200aa000c007003e0f3c07d80170002017c22a847b00f100060238065002600040c98040803f176c0158017800e005c0a68c32802f001c0788cea800f009c0038455003e022c0558e2508be11743da801704a6023c016401f800e007401380031aa1001e66e8059000e009c00f808b002e01546b1853f01da12e46b4401f9c4a001c013846908ce007c3da80171ac6094c0768d690992132c016cd0f18f235ac68e8d6d1922010c6d2802c803f11a40038027001200fc00f8d62807f00547128cd3007e0ae45f08031032e03b40294007804e309461c85bb07ba015400387b31d0e002422a8062804f009c612804b186e03146198095187a02ae02c8455097d025602586ad186d023e02c84550981012e02584f1099601e61288012809717ac3da8c091c4a132c602825317d2015426484b900b211b461e853f17c600b4233873b01b230ea013c0c700f2023c013809501561ed471284cb00aa132425c8001191e0654025400180b21154000404b818e03241ef8d191946359c088846d005a178463b873b1aca1d0402540ab811e13c42658250812b01e404780c70192358402c8455098203aa047c6a70192031c0098d6100c20154256808e80f317ac09880c70022352a001c5db0005009604a807901ce009203ccc0f01ca3052011c023008b00243534041827a02aa011c079008200bc01184ad0d4d005600a802e808338942e08edf008201e4022805107763c1c2ca404580f2011204acd33012a304a03cc679005d01162e086e50d9601e435340419e8a39cc02040238092004402290a108e1003e0118d2d1a66003c60a40ab88b60632054c0cd019202560748ce0811b018402a8ed2805f01540314021805e008404a808901520232049c06111ba13e415f402f80d2008404980950bca00ba049c05d095a024c0d68d3e804302ac010402b803a000a010c06100ba00ac02a8069095a345c84d80930042026a055c06100ba00ac0348d171e2501de0388077015312b402e806102f220ac70540298052) (ReplayFast.packedGroup 4 0x1a9c021800b0002000a005c6a70066005c12c800b005e01240148089002e002c12c84ad00ea116c04980810049000e00190b900661a9c092801700620cf42b388b7010e1b54823800d100a202c1b2812d0ec61dfc19491c1046601cc04491a88013002401b8bfa800f0e8c1d080a48007001c02f8003002e0bea001c1cb007a2294015801104b2000c2a58fdf100620243928737039e01b40a08012802301dc0088c4a802705b403c400b809e01ea003c05f003a2294003801301ea00cc35380030016011408c80688027001c00e88a5217200cc00180150017004c026872d0ffa004c6e7800b0019005685c803304b202fc0448cf0800f00740038015002e00cc0378bf0802b005c1c981cb00a60054010802d0046087403580a08047005c0e5801500460ae2016ce25008d001e00b8033072600740e580071c4a00b400a8046805b01bc03b8bf8800f0074003801703960054010806700b6008c03140218076008200ec051114a00b4001803f04b20e8400e804b004647d435384ad0d360224042808d014e313c77a80ab015100b6452801d0096072c032803f002300cc03780f5002231345fd80570245007601a802c8003000400e8060804300740104047803a011a00ac0151c6101de00e80f3000101c608b80008077007401d406f80de)) (q (ReplayFast.packedGroup 2 0x1de437d86f9001a007c02780bf067a1adc3448071140e1874312800f000e47d2006c7751b161a9c36a85290ef21be43bb8725001a04940058647070207440418141017e0cf404886b68017000400d838124d61ddc392800a801b09dc316400b80820062004c05d000701540c9805f01ea01bc00486a68003) (q (ReplayFast.packedGroup 1 0xe44c9812514062ad40228abd017e00146108aa6800b016419b87270df20012005c0030002002400380271325001e00180330c5a0004092800b0ef6) (ReplayFast.packedGroup 0 0xd4e000407f80030065000600386a70016013c00180090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31775 : (runProg 6 (evenMask 217) (s31775,get4 s31775 0) p31775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h24 h27 h60 h63 h64 h80 h88 h91 h102 h103 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u63 (R u60 (R u27 Z3006 27) 60) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u123 := (R (R (R (R (R Z7432 u16 16) u24 24) u59 59) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s31775 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5060,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1826,(R (R Z6789 u16 16) u80 80),Z1826,Z1826⟩,Z2670⟩,⟨⟨Z177,Z4347,Z177,Z177⟩,⟨(R Z1041 u88 88),Z5204,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2041,(R (R Z7191 u16 16) u80 80),Z2041,Z2041⟩,(R u113 Z2928 113)⟩,⟨⟨(R u103 Z342 103),Z4755,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1335,(R Z5386 u102 102),Z1335,Z1335⟩,⟨Z2247,Z7494,Z2247,Z2247⟩,Z3341⟩,⟨⟨Z545,(R Z4912 u102 102),Z545,Z545⟩,⟨(R u29 Z1503 29),(R Z5608 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R Z2461 u16 16) u64 64),Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4029,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z923,Z5091,Z923,Z923⟩,⟨Z1852,Z6841,Z1852,Z1852⟩,Z2748⟩,⟨⟨Z193,Z4427,Z193,Z193⟩,⟨(R Z1117 u24 24),Z5230,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2065 103),(R (R Z7400 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u106 Z2992 106)⟩,⟨⟨Z380,Z4782,Z380,Z380⟩,⟨Z1359,Z5441,Z1359,Z1359⟩,⟨(R u106 Z2281 106),(R (R Z7636 u24 24) u88 88),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3439⟩,⟨⟨Z580,Z4938,Z580,Z580⟩,⟨(R u93 Z1535 93),Z5715,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2514 113),Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4101,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z972,Z5117,Z972,Z972⟩,⟨Z1937,(R (R Z6889 u24 24) u88 88),Z1937,Z1937⟩,(R Z2784 u102 102)⟩,⟨⟨Z270,Z4567,Z270,Z270⟩,⟨Z1148,Z5271,Z1148,Z1148⟩,⟨(R u106 Z2171 106),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z459,Z4815,Z459,Z459⟩,⟨(R u60 (R u27 Z1422 27) 60),Z5495,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨Z2329,Z7734,Z2329,Z2329⟩,Z3498⟩,⟨⟨(R Z613 u80 80),Z4969,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5775,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2554 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4203,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,(R Z5159 u102 102),Z1005,Z1005⟩,⟨(R u103 Z2011 103),(R (R Z6977 u24 24) u88 88),(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z2841⟩,⟨⟨Z306,Z4734,Z306,Z306⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5330,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2189,(R (R Z7454 u16 16) u80 80),Z2189,Z2189⟩,(R u128 Z3310 128)⟩,⟨⟨(R u106 Z501 106),(R Z4859 u102 102),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R Z1464 u91 91) u124 124),Z5546,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2386 45),Z7798,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3574⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5015,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R Z1788 u39 39),(R (R Z6736 u24 24) u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2613 113),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5067,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1831,Z6813,Z1831,Z1831⟩,(R Z2678 u124 124)⟩,⟨⟨Z181,Z4352,Z181,Z181⟩,⟨(R u29 Z1051 29),Z5211,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2045,(R (R Z7198 u16 16) u80 80),Z2045,Z2045⟩,Z2946⟩,⟨⟨(R u103 Z346 103),Z4763,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1344,Z5410,Z1344,Z1344⟩,⟨(R u60 Z2252 60),(R (R Z7506 u24 24) u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3385⟩,⟨⟨(R Z559 u91 91),Z4919,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1507 29),(R Z5620 u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u128 Z2475 128),Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4051,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z930,Z5097,Z930,Z930⟩,⟨Z1861,Z6849,Z1861,Z1861⟩,Z2754⟩,⟨⟨(R u65 Z227 65),Z4447,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1121 u24 24),Z5237,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2076,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z2076,Z2076⟩,(R (R u123 (R Z3049 u91 91) 123) u124 124)⟩,⟨⟨(R Z402 u88 88),(R Z4790 u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R (R u27 Z1382 27) u31 31) u59 59),Z5459,(R (R (R u27 Z1382 27) u31 31) u59 59),(R (R (R u27 Z1382 27) u31 31) u59 59)⟩,⟨(R u45 Z2297 45),(R (R Z7644 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3455⟩,⟨⟨(R Z590 u16 16),Z4947,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5723 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2521 113),Z3722⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4123,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z985,Z5125,Z985,Z985⟩,⟨Z1945,(R (R Z6936 u16 16) u80 80),Z1945,Z1945⟩,(R u63 Z2796 63)⟩,⟨⟨Z284,(R Z4599 u102 102),Z284,Z284⟩,⟨(R (R Z1169 u24 24) u31 31),(R Z5279 u102 102),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R u106 Z2176 106),(R (R Z7436 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R Z3183 u61 61)⟩,⟨⟨(R Z483 u42 42),Z4824,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u60 Z1426 60),Z5510,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2337 45),Z7742,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3512⟩,⟨⟨(R Z617 u80 80),Z4975,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5802 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2558 113),Z3767⟩⟩,⟨⟨⟨Z139,Z4231,Z139,Z139⟩,⟨Z1017,Z5178,Z1017,Z1017⟩,⟨(R u103 Z2016 103),(R (R Z7038 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R Z323 u39 39),Z4738,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1286 93),Z5342,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2215 u59 59),(R (R Z7462 u16 16) u80 80),(R Z2215 u59 59),(R Z2215 u59 59)⟩,(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨(R u106 Z505 106),(R Z4871 u102 102),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1477 29),(R Z5554 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),Z7818,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3589⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5024 u102 102),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1800,Z6759,Z1800,Z1800⟩,(R u113 Z2617 113),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3983,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z901,Z5073,Z901,Z901⟩,⟨Z1835,(R (R Z6821 u24 24) u88 88),Z1835,Z1835⟩,(R u113 Z2708 113)⟩,⟨⟨Z185,Z4379,Z185,Z185⟩,⟨(R u93 Z1082 93),Z5217,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2049,Z7278,Z2049,Z2049⟩,(R u60 Z2959 60)⟩,⟨⟨Z357,Z4769,Z357,Z357⟩,⟨Z1349,Z5425,Z1349,Z1349⟩,⟨(R u60 Z2262 60),(R (R Z7567 u24 24) u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3397⟩,⟨⟨(R Z564 u91 91),Z4924,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1527 93),Z5639,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2505 49),Z3658⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4065,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,Z5104,Z934,Z934⟩,⟨Z1867,Z6857,Z1867,Z1867⟩,Z2764⟩,⟨⟨Z247,(R Z4519 u102 102),Z247,Z247⟩,⟨Z1139,Z5245,Z1139,Z1139⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7417 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u1 Z408 1),Z4800,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1414 27),Z5467,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7662 u24 24) u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3462⟩,⟨⟨Z599,Z4953,Z599,Z599⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z5743,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,(R u49 Z2529 49),Z3738⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4151,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z991,Z5143,Z991,Z991⟩,⟨Z1949,(R (R Z6941 u16 16) u80 80),Z1949,Z1949⟩,Z2817⟩,⟨⟨Z294,(R Z4615 u102 102),Z294,Z294⟩,⟨Z1192,Z5298,Z1192,Z1192⟩,⟨(R u106 Z2180 106),(R (R Z7440 u16 16) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z491,Z4833,Z491,Z491⟩,⟨(R u60 Z1432 60),Z5519,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2358 109),Z7754,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3531⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4986,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R Z1734 u42 42),(R Z5812 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u49 Z2587 49),Z3813⟩⟩,⟨⟨⟨Z160,Z4247,Z160,Z160⟩,⟨Z1029,Z5185,Z1029,Z1029⟩,⟨(R u103 Z2023 103),(R (R Z7107 u24 24) u88 88),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u128 Z2871 128)⟩,⟨⟨Z331,Z4745,Z331,Z331⟩,⟨Z1307,(R Z5364 u102 102),Z1307,Z1307⟩,⟨Z2224,(R (R Z7468 u16 16) u80 80),Z2224,Z2224⟩,Z3321⟩,⟨⟨Z519,Z4896,Z519,Z519⟩,⟨(R u93 Z1486 93),Z5575,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2421 109),Z3596⟩,⟨⟨Z767,Z5043,Z767,Z767⟩,⟨Z1818,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z1818,Z1818⟩,(R u60 Z2646 60),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4013 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,Z5084,Z908,Z908⟩,⟨Z1839,Z6829,Z1839,Z1839⟩,(R u113 Z2720 113)⟩,⟨⟨Z189,Z4404,Z189,Z189⟩,⟨Z1102,Z5224,Z1102,Z1102⟩,⟨(R u103 Z2061 103),(R (R Z7302 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u106 Z2982 106)⟩,⟨⟨(R Z375 u16 16),Z4774,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1355,Z5433,Z1355,Z1355⟩,⟨Z2273,Z7607,Z2273,Z2273⟩,Z3424⟩,⟨⟨Z569,Z4931,Z569,Z569⟩,⟨(R u93 Z1531 93),(R Z5708 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2510 113),Z3677⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4083,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z945 27),Z5110,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1871,Z6869,Z1871,Z1871⟩,Z2775⟩,⟨⟨Z263,Z4536,Z263,Z263⟩,⟨(R Z1144 u88 88),Z5263,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 Z2164 106),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4808,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1418 27),(R Z5475 u102 102),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2318 109),(R (R Z7674 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3467⟩,⟨⟨Z606,Z4962,Z606,Z606⟩,⟨(R u128 Z1639 128),(R Z5756 u102 102),(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R u113 Z2550 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4175,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z998,Z5151,Z998,Z998⟩,⟨(R u103 Z2007 103),(R (R Z6971 u24 24) u88 88),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u103 Z2829 103)⟩,⟨⟨(R Z298 u102 102),Z4701,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1197 u88 88),Z5317,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2185 106),(R (R Z7446 u16 16) u80 80),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩,⟨⟨Z497,(R Z4850 u102 102),Z497,Z497⟩,⟨Z1456,Z5537,Z1456,Z1456⟩,⟨(R u109 Z2365 109),Z7776,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3563⟩,⟨⟨Z715,(R Z5003 u102 102),Z715,Z715⟩,⟨(R u106 Z1753 106),(R (R Z6716 u16 16) u80 80),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u123 (R u113 Z2603 113) 123),Z3829⟩⟩,⟨⟨⟨Z173,Z4313,Z173,Z173⟩,⟨(R Z1036 u88 88),Z5197,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z2027 103),Z7158,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u128 Z2880 128)⟩,⟨⟨(R u103 Z335 103),Z4751,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1329,Z5378,Z1329,Z1329⟩,⟨(R u123 Z2231 123),(R (R Z7475 u16 16) u80 80),(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3333⟩,⟨⟨Z534,Z4907,Z534,Z534⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5599 u102 102),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R Z2456 u64 64),Z3616⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5052,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1822,(R (R Z6785 u16 16) u80 80),Z1822,Z1822⟩,Z2661,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3882,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5062,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1827,Z6799,Z1827,Z1827⟩,Z2673⟩,⟨⟨Z178,Z4349,Z178,Z178⟩,⟨Z1042,Z5206,Z1042,Z1042⟩,⟨Z2042,(R (R Z7193 u16 16) u80 80),Z2042,Z2042⟩,(R u123 (R u113 Z2933 113) 123)⟩,⟨⟨Z343,Z4757,Z343,Z343⟩,⟨Z1336,(R Z5388 u102 102),Z1336,Z1336⟩,⟨(R u60 Z2248 60),Z7496,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3352⟩,⟨⟨Z547,Z4915,Z547,Z547⟩,⟨(R u29 Z1504 29),Z5612,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2466,Z3633⟩⟩,⟨⟨⟨Z35,Z4031,Z35,Z35⟩,⟨Z924,Z5092,Z924,Z924⟩,⟨Z1856,Z6842,Z1856,Z1856⟩,Z2749⟩,⟨⟨(R u1 Z195 1),Z4429,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1118 u24 24),Z5231,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2066 103),(R (R Z7403 u16 16) u80 80),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R Z2994 u124 124)⟩,⟨⟨Z392,Z4785,Z392,Z392⟩,⟨(R u27 Z1362 27),Z5454,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u106 Z2283 106),(R (R Z7637 u24 24) u88 88),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3451⟩,⟨⟨Z581,Z4941,Z581,Z581⟩,⟨(R u93 Z1536 93),(R Z5719 u102 102),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2515 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4103,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z981,(R Z5118 u102 102),Z981,Z981⟩,⟨Z1938,Z6890,Z1938,Z1938⟩,(R Z2785 u102 102)⟩,⟨⟨Z275,Z4571,Z275,Z275⟩,⟨Z1160,Z5272,Z1160,Z1160⟩,⟨(R u106 Z2173 106),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z465,Z4816,Z465,Z465⟩,⟨(R u60 (R u27 Z1423 27) 60),Z5499,(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u45 Z2331 45),Z7735,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3505⟩,⟨⟨(R Z614 u80 80),(R Z4970 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5779,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2555 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4211,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1009,(R Z5160 u102 102),Z1009,Z1009⟩,⟨(R u103 Z2012 103),Z6994,(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2852⟩,⟨⟨Z308,Z4735,Z308,Z308⟩,⟨(R u29 Z1261 29),(R Z5331 u102 102),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2210 u59 59),(R (R Z7455 u16 16) u80 80),(R Z2210 u59 59),(R Z2210 u59 59)⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨Z502,Z4863,Z502,Z502⟩,⟨(R Z1465 u124 124),Z5547,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7803,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3575⟩,⟨⟨(R Z722 u77 77),Z5016,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u103 Z1796 103),Z6743,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2614 113),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5068,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1832,(R (R Z6818 u24 24) u88 88),Z1832,Z1832⟩,(R Z2679 u124 124)⟩,⟨⟨Z182,Z4355,Z182,Z182⟩,⟨(R u93 Z1070 93),Z5212,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2046,(R (R Z7227 u24 24) u88 88),Z2046,Z2046⟩,(R u60 Z2947 60)⟩,⟨⟨Z347,Z4764,Z347,Z347⟩,⟨Z1345,Z5418,Z1345,Z1345⟩,⟨(R u60 Z2259 60),(R (R Z7509 u24 24) u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3392⟩,⟨⟨(R Z561 u91 91),Z4921,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1508 29),(R Z5621 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u128 Z2478 128),Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4055,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z931,Z5098,Z931,Z931⟩,⟨Z1862,Z6850,Z1862,Z1862⟩,Z2755⟩,⟨⟨(R u65 Z232 65),Z4451,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1127,(R Z5238 u102 102),Z1127,Z1127⟩,⟨(R Z2082 u102 102),(R (R Z7412 u16 16) u80 80),(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R (R (R u123 (R Z3050 u91 91) 123) u124 124) u127 127)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4794,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R (R (R u27 Z1383 27) u31 31) u59 59),Z5460,(R (R (R u27 Z1383 27) u31 31) u59 59),(R (R (R u27 Z1383 27) u31 31) u59 59)⟩,⟨(R u45 Z2298 45),(R (R Z7645 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3456⟩,⟨⟨(R Z591 u16 16),Z4948,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5738,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R u49 Z2523 49),Z3733⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4135,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z986 u91 91),Z5138,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1946,(R (R Z6938 u16 16) u80 80),Z1946,Z1946⟩,(R u63 Z2802 63)⟩,⟨⟨Z285,(R Z4603 u102 102),Z285,Z285⟩,⟨(R (R Z1170 u24 24) u31 31),(R Z5280 u102 102),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u106 Z2177 106),(R (R Z7437 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u128 Z3195 128)⟩,⟨⟨Z486,Z4827,Z486,Z486⟩,⟨(R u60 Z1428 60),Z5511,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2338 45),Z7743,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3527⟩,⟨⟨Z671,Z4977,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5803 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2574,Z3774⟩⟩,⟨⟨⟨Z141,Z4235,Z141,Z141⟩,⟨Z1018,Z5179,Z1018,Z1018⟩,⟨(R u103 Z2019 103),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z328,Z4740,Z328,Z328⟩,⟨(R u93 Z1287 93),(R Z5343 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2219,(R (R Z7463 u16 16) u80 80),Z2219,Z2219⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨Z506,(R Z4872 u102 102),Z506,Z506⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R Z5555 u102 102),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7833,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3591⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R Z5025 u102 102),(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u103 Z1808 103),(R (R Z6764 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2628,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z904,Z5078,Z904,Z904⟩,⟨Z1836,(R (R Z6822 u24 24) u88 88),Z1836,Z1836⟩,(R u113 Z2713 113)⟩,⟨⟨Z186,Z4383,Z186,Z186⟩,⟨(R u93 Z1083 93),Z5218,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2050,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z2050,Z2050⟩,(R u60 Z2961 60)⟩,⟨⟨Z360,Z4770,Z360,Z360⟩,⟨Z1352,Z5426,Z1352,Z1352⟩,⟨(R u106 Z2269 106),(R (R Z7571 u24 24) u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3412⟩,⟨⟨Z565,Z4926,Z565,Z565⟩,⟨(R u93 Z1528 93),Z5643,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2506 113),Z3671⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4067,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z5105,Z936,Z936⟩,⟨Z1868,Z6858,Z1868,Z1868⟩,Z2769⟩,⟨⟨Z255,Z4531,Z255,Z255⟩,⟨Z1140,Z5258,Z1140,Z1140⟩,⟨(R u109 Z2121 109),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u1 Z420 1),Z4802,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u27 Z1415 27),Z5468,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2313 109),(R (R Z7667 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3463⟩,⟨⟨Z600,Z4955,Z600,Z600⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5745,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,(R u49 Z2531 49),Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4155 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z992,Z5144,Z992,Z992⟩,⟨Z1950,(R (R Z6943 u16 16) u80 80),Z1950,Z1950⟩,(R u103 Z2819 103)⟩,⟨⟨(R Z295 u102 102),Z4675,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1193,Z5303,Z1193,Z1193⟩,⟨(R u106 Z2182 106),(R (R Z7441 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u106 Z492 106),Z4834,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1450,Z5532,Z1450,Z1450⟩,⟨(R u109 Z2359 109),Z7769,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3534⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4987,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1735,Z5853,Z1735,Z1735⟩,(R u49 Z2588 49),Z3823⟩⟩,⟨⟨⟨Z161,Z4276,Z161,Z161⟩,⟨Z1030,Z5193,Z1030,Z1030⟩,⟨(R u103 Z2024 103),(R (R Z7110 u24 24) u88 88),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u128 Z2874 128)⟩,⟨⟨Z332,Z4746,Z332,Z332⟩,⟨Z1316,Z5368,Z1316,Z1316⟩,⟨(R u123 Z2225 123),(R (R Z7469 u16 16) u80 80),(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3323⟩,⟨⟨(R u27 Z522 27),Z4899,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u93 Z1489 93),Z5577,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 (R u103 Z2423 103) 109),Z3613⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5045,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1819,(R (R Z6782 u16 16) u80 80),Z1819,Z1819⟩,(R u60 Z2648 60),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4014 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z920,Z5086,Z920,Z920⟩,⟨Z1846,Z6830,Z1846,Z1846⟩,(R Z2731 u125 125)⟩,⟨⟨Z190,Z4405,Z190,Z190⟩,⟨Z1105,Z5225,Z1105,Z1105⟩,⟨(R u103 Z2062 103),Z7372,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u106 Z2989 106)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4775 u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1356,(R Z5434 u102 102),Z1356,Z1356⟩,⟨Z2275,Z7612,Z2275,Z2275⟩,Z3432⟩,⟨⟨Z574,Z4932,Z574,Z574⟩,⟨(R u93 Z1532 93),Z5711,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2511 113),Z3679⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4085 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z959,Z5111,Z959,Z959⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6874,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2778⟩,⟨⟨Z264,Z4539,Z264,Z264⟩,⟨(R Z1145 u88 88),Z5264,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 Z2165 106),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4809,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1419 27),(R Z5476 u102 102),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2319 109),Z7688,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3488⟩,⟨⟨Z607,Z4964,Z607,Z607⟩,⟨(R u128 Z1645 128),(R Z5757 u102 102),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u113 Z2551 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4183,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z999,Z5152,Z999,Z999⟩,⟨(R u103 Z2008 103),(R (R Z6974 u24 24) u88 88),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u103 Z2832 103)⟩,⟨⟨(R Z299 u102 102),Z4703,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1198 u88 88),Z5322,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2186 106),(R (R Z7447 u16 16) u80 80),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u106 Z498 106),Z4854,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5538,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨Z2382,Z7777,Z2382,Z2382⟩,Z3564⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5007,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1754,(R (R Z6719 u24 24) u88 88),Z1754,Z1754⟩,(R u113 Z2604 113),Z3830⟩⟩,⟨⟨⟨Z174,Z4317,Z174,Z174⟩,⟨(R Z1037 u88 88),Z5198,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z2028 103),(R (R Z7173 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u128 Z2883 128)⟩,⟨⟨(R u103 Z336 103),Z4752,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1330,Z5380,Z1330,Z1330⟩,⟨(R u123 Z2235 123),(R (R Z7476 u16 16) u80 80),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3335⟩,⟨⟨Z539,Z4908,Z539,Z539⟩,⟨Z1500,Z5603,Z1500,Z1500⟩,(R (R Z2458 u16 16) u64 64),Z3617⟩,⟨⟨(R Z776 u77 77),Z5057,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1823,(R (R Z6786 u16 16) u80 80),Z1823,Z1823⟩,Z2664,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5063,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1828,Z6801,Z1828,Z1828⟩,(R Z2675 u124 124)⟩,⟨⟨Z179,Z4350,Z179,Z179⟩,⟨(R u29 Z1044 29),Z5208,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2043,(R (R Z7195 u16 16) u80 80),Z2043,Z2043⟩,(R u123 (R u113 Z2934 113) 123)⟩,⟨⟨(R u103 Z344 103),Z4758,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1337,Z5403,Z1337,Z1337⟩,⟨(R u60 Z2250 60),(R (R Z7501 u24 24) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3372⟩,⟨⟨Z551,Z4916,Z551,Z551⟩,⟨(R u29 Z1505 29),Z5613,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u128 Z2469 128),Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4035,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R Z5093 u102 102),Z926,Z926⟩,⟨Z1857,Z6843,Z1857,Z1857⟩,Z2750⟩,⟨⟨(R u65 Z221 65),Z4431,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1119 u24 24),Z5233,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2073,(R (R Z7404 u16 16) u80 80),Z2073,Z2073⟩,(R (R (R u123 (R Z3047 u91 91) 123) u124 124) u127 127)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4788,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u27 Z1374 27),(R Z5455 u102 102),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2286,(R (R Z7638 u24 24) u88 88),Z2286,Z2286⟩,Z3452⟩,⟨⟨Z585,Z4942,Z585,Z585⟩,⟨(R u93 Z1581 93),(R Z5720 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2518 113),Z3718⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4107,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z983 u91 91),Z5122,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1940,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z1940,Z1940⟩,(R Z2786 u102 102)⟩,⟨⟨Z276,Z4575,Z276,Z276⟩,⟨Z1161,Z5273,Z1161,Z1161⟩,⟨(R u106 Z2174 106),(R (R Z7434 u16 16) u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z471,(R Z4817 u102 102),Z471,Z471⟩,⟨Z1424,Z5501,Z1424,Z1424⟩,⟨(R u45 Z2332 45),Z7736,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3506⟩,⟨⟨Z615,Z4973,Z615,Z615⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5781,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2556 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4215,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1011 u24 24),(R Z5161 u102 102),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u103 Z2013 103),Z7009,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z314,Z4736,Z314,Z314⟩,⟨(R u29 (R u27 Z1266 27) 29),Z5335,(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨Z2211,(R (R Z7456 u16 16) u80 80),Z2211,Z2211⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨(R u106 Z503 106),Z4864,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1469 29),Z5549,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2395 45),Z7808,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3577⟩,⟨⟨Z724,Z5017,Z724,Z724⟩,⟨(R u103 Z1797 103),(R (R Z6749 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u123 (R u113 Z2615 113) 123),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3975,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,Z5069,Z883,Z883⟩,⟨Z1833,(R (R Z6819 u24 24) u88 88),Z1833,Z1833⟩,(R Z2680 u124 124)⟩,⟨⟨Z183,Z4363,Z183,Z183⟩,⟨(R u93 Z1076 93),(R Z5213 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2047,(R (R Z7231 u24 24) u88 88),Z2047,Z2047⟩,(R u60 Z2950 60)⟩,⟨⟨Z353,Z4766,Z353,Z353⟩,⟨Z1347,Z5420,Z1347,Z1347⟩,⟨Z2260,Z7546,Z2260,Z2260⟩,Z3393⟩,⟨⟨(R Z562 u91 91),Z4922,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1509 29),(R Z5623 u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R Z2483 u80 80),Z3649⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4061,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,Z5100,Z932,Z932⟩,⟨Z1865,Z6851,Z1865,Z1865⟩,Z2757⟩,⟨⟨(R u65 Z233 65),Z4453,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1128,Z5242,Z1128,Z1128⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z7415 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u60 Z3066 60)⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4795,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R (R u27 Z1385 27) u31 31) u59 59),Z5462,(R (R (R u27 Z1385 27) u31 31) u59 59),(R (R (R u27 Z1385 27) u31 31) u59 59)⟩,⟨(R u45 Z2299 45),(R (R Z7646 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3458⟩,⟨⟨Z593,Z4950,Z593,Z593⟩,⟨Z1606,Z5739,Z1606,Z1606⟩,(R u49 Z2526 49),Z3735⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4139,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z988 u91 91),(R Z5139 u102 102),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1947,(R (R Z6939 u16 16) u80 80),Z1947,Z1947⟩,(R u63 Z2805 63)⟩,⟨⟨Z287,(R Z4607 u102 102),Z287,Z287⟩,⟨(R (R Z1172 u24 24) u31 31),(R Z5281 u102 102),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R u106 Z2178 106),(R (R Z7438 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u128 Z3198 128)⟩,⟨⟨Z488,Z4828,Z488,Z488⟩,⟨(R u60 Z1429 60),(R Z5512 u102 102),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2339 45),Z7748,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3528⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4980,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5807 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2578 49),Z3794⟩⟩,⟨⟨⟨Z158,Z4237,Z158,Z158⟩,⟨Z1019,Z5181,Z1019,Z1019⟩,⟨(R u103 Z2021 103),(R (R Z7075 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2867⟩,⟨⟨Z329,Z4741,Z329,Z329⟩,⟨(R u93 Z1299 93),Z5347,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2222,(R (R Z7464 u16 16) u80 80),Z2222,Z2222⟩,Z3317⟩,⟨⟨Z512,(R Z4874 u102 102),Z512,Z512⟩,⟨(R u93 Z1484 93),(R Z5557 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2412 109),Z7834,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3593⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),(R Z5027 u102 102),(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u103 Z1809 103),(R (R Z6779 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u60 Z2643 60),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z906,(R Z5079 u102 102),Z906,Z906⟩,⟨Z1837,(R (R Z6823 u24 24) u88 88),Z1837,Z1837⟩,(R u113 Z2714 113)⟩,⟨⟨Z187,(R Z4385 u102 102),Z187,Z187⟩,⟨Z1091,Z5220,Z1091,Z1091⟩,⟨(R Z2051 u39 39),(R (R Z7296 u16 16) u80 80),(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u106 Z2978 106)⟩,⟨⟨Z366,Z4771,Z366,Z366⟩,⟨Z1353,Z5427,Z1353,Z1353⟩,⟨(R u106 Z2270 106),(R (R Z7572 u24 24) u88 88),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3413⟩,⟨⟨Z567,Z4927,Z567,Z567⟩,⟨(R u93 Z1529 93),Z5645,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2507 113),Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4071,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u27 Z941 27),(R Z5106 u102 102),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1869,Z6863,Z1869,Z1869⟩,Z2771⟩,⟨⟨Z261,Z4534,Z261,Z261⟩,⟨(R Z1142 u88 88),(R Z5259 u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2122 109),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4803,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u27 Z1416 27),Z5469,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2314 109),(R (R Z7668 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3464⟩,⟨⟨Z601,(R Z4957 u102 102),Z601,Z601⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z5748,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,(R u49 Z2532 49),Z3741⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4167,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z993,Z5146,Z993,Z993⟩,⟨(R u103 Z2004 103),(R (R Z6947 u24 24) u88 88),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2820⟩,⟨⟨(R Z296 u102 102),Z4679,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1195 u88 88),Z5305,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 Z2183 106),(R (R Z7444 u16 16) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u106 Z495 106),Z4836,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1451,(R Z5533 u102 102),Z1451,Z1451⟩,⟨(R u109 (R u106 Z2361 106) 109),Z7770,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3536⟩,⟨⟨(R Z696 u13 13),Z4989,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R Z1736 u42 42),Z5855,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u49 Z2591 49),Z3826⟩⟩,⟨⟨⟨Z165,Z4290,Z165,Z165⟩,⟨Z1031,Z5194,Z1031,Z1031⟩,⟨(R u103 Z2025 103),(R (R Z7111 u24 24) u88 88),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u128 Z2877 128)⟩,⟨⟨(R u103 Z333 103),Z4747,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1327,(R Z5373 u102 102),Z1327,Z1327⟩,⟨(R u123 Z2229 123),(R (R Z7470 u16 16) u80 80),(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3327⟩,⟨⟨(R u27 Z524 27),Z4904,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u93 Z1490 93),Z5579,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2435,Z3614⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5047,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1820,(R (R Z6783 u16 16) u80 80),Z1820,Z1820⟩,Z2651,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4015 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z921,Z5088,Z921,Z921⟩,⟨Z1847,Z6839,Z1847,Z1847⟩,Z2734⟩,⟨⟨Z191,Z4407,Z191,Z191⟩,⟨Z1114,(R Z5226 u102 102),Z1114,Z1114⟩,⟨(R u103 Z2063 103),(R (R Z7398 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z2990⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4779,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1357,Z5438,Z1357,Z1357⟩,⟨Z2277,Z7618,Z2277,Z2277⟩,Z3433⟩,⟨⟨Z575,Z4933,Z575,Z575⟩,⟨(R u93 Z1533 93),Z5712,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2512 113),Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4087 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z968,Z5113,Z968,Z968⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6875,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z2781 u102 102)⟩,⟨⟨Z265,Z4547,Z265,Z265⟩,⟨Z1146,Z5266,Z1146,Z1146⟩,⟨(R u106 Z2166 106),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4811,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 (R u27 Z1420 27) 60),(R Z5479 u102 102),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u109 Z2322 109),Z7712,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3489⟩,⟨⟨Z611,Z4966,Z611,Z611⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5759 u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2552 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4190,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1003,Z5153,Z1003,Z1003⟩,⟨(R u103 Z2009 103),(R (R Z6975 u24 24) u88 88),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z2835 u127 127)⟩,⟨⟨Z300,Z4715,Z300,Z300⟩,⟨(R Z1199 u88 88),Z5325,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2187 106),(R (R Z7448 u16 16) u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u128 Z3305 128)⟩,⟨⟨Z499,Z4855,Z499,Z499⟩,⟨(R (R Z1462 u91 91) u124 124),Z5540,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u45 Z2383 45),Z7782,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3566⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5008,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R Z1761 u102 102),Z6725,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u113 Z2605 113),Z3831⟩⟩,⟨⟨⟨Z175,Z4327,Z175,Z175⟩,⟨(R Z1038 u88 88),(R Z5199 u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2029 103),(R (R Z7189 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R Z2889 u88 88)⟩,⟨⟨Z340,Z4753,Z340,Z340⟩,⟨Z1331,(R Z5384 u102 102),Z1331,Z1331⟩,⟨Z2237,(R (R Z7480 u16 16) u80 80),Z2237,Z2237⟩,Z3337⟩,⟨⟨Z542,Z4910,Z542,Z542⟩,⟨(R u29 Z1501 29),Z5604,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2459 u16 16) u64 64),Z3618⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5058,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1824,(R (R Z6787 u16 16) u80 80),Z1824,Z1824⟩,Z2666,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5064 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1830,Z6811,Z1830,Z1830⟩,(R Z2676 u124 124)⟩,⟨⟨Z180,Z4351,Z180,Z180⟩,⟨(R u29 Z1050 29),Z5209,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2044,(R (R Z7197 u16 16) u80 80),Z2044,Z2044⟩,(R u113 Z2939 113)⟩,⟨⟨(R u103 Z345 103),(R Z4759 u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1343,Z5408,Z1343,Z1343⟩,⟨Z2251,(R (R Z7505 u24 24) u88 88),Z2251,Z2251⟩,Z3382⟩,⟨⟨Z556,Z4917,Z556,Z556⟩,⟨(R u29 Z1506 29),Z5615,(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2472,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4043,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,Z5096,Z927,Z927⟩,⟨Z1858,Z6848,Z1858,Z1858⟩,Z2753⟩,⟨⟨(R u65 Z226 65),(R Z4435 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1120,Z5236,Z1120,Z1120⟩,⟨Z2075,(R (R Z7405 u16 16) u80 80),Z2075,Z2075⟩,(R (R (R u123 (R Z3048 u91 91) 123) u124 124) u127 127)⟩,⟨⟨(R Z401 u80 80),Z4789,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R u27 Z1381 27) u31 31),Z5458,(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨(R Z2293 u124 124),(R (R Z7643 u24 24) u88 88),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3454⟩,⟨⟨(R Z588 u16 16),(R Z4943 u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1582 93),(R Z5721 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2519 113),Z3719⟩⟩,⟨⟨⟨Z87,Z4115,Z87,Z87⟩,⟨(R Z984 u91 91),Z5123,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1943,(R (R Z6935 u16 16) u80 80),Z1943,Z1943⟩,Z2787⟩,⟨⟨Z281,Z4583,Z281,Z281⟩,⟨Z1167,Z5275,Z1167,Z1167⟩,⟨(R u106 Z2175 106),(R (R Z7435 u16 16) u80 80),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z476,Z4821,Z476,Z476⟩,⟨Z1425,Z5504,Z1425,Z1425⟩,⟨(R u45 Z2333 45),Z7741,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3508⟩,⟨⟨(R Z616 u80 80),Z4974,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5784,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2557 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4219 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1014 u24 24),(R Z5163 u102 102),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u103 Z2015 103),Z7017,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z317,Z4737,Z317,Z317⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5338,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R Z2212 u59 59),(R (R Z7461 u16 16) u80 80),(R Z2212 u59 59),(R Z2212 u59 59)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R u106 Z504 106),Z4866,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1470 29),(R Z5553 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7809,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3579⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z5019,(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u103 Z1798 103),(R (R Z6752 u24 24) u88 88),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u123 (R u113 Z2616 113) 123),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3979,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z5071,Z894,Z894⟩,⟨Z1834,(R (R Z6820 u24 24) u88 88),Z1834,Z1834⟩,(R u49 Z2682 49)⟩,⟨⟨Z184,Z4377,Z184,Z184⟩,⟨(R u93 Z1077 93),Z5216,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2048,Z7267,Z2048,Z2048⟩,(R u60 Z2957 60)⟩,⟨⟨Z354,Z4768,Z354,Z354⟩,⟨Z1348,(R Z5422 u102 102),Z1348,Z1348⟩,⟨(R u60 Z2261 60),Z7552,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3395⟩,⟨⟨(R Z563 u91 91),Z4923,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1510 29),Z5638,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2490 49),Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4063,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z933,Z5102,Z933,Z933⟩,⟨Z1866,Z6856,Z1866,Z1866⟩,Z2762⟩,⟨⟨(R Z244 u77 77),Z4515,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1131,Z5243,Z1131,Z1131⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z7416 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u60 Z3067 60)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4799,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1413,(R Z5464 u102 102),Z1413,Z1413⟩,⟨(R u45 Z2303 45),(R (R Z7654 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3460⟩,⟨⟨Z594,Z4952,Z594,Z594⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z5741,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,(R u49 Z2528 49),Z3737⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4147,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,Z5142,Z989,Z989⟩,⟨Z1948,(R (R Z6940 u16 16) u80 80),Z1948,Z1948⟩,(R u103 Z2816 103)⟩,⟨⟨Z290,(R Z4613 u102 102),Z290,Z290⟩,⟨Z1190,(R Z5283 u102 102),Z1190,Z1190⟩,⟨(R u106 Z2179 106),(R (R Z7439 u16 16) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u106 Z489 106),(R Z4829 u102 102),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u60 Z1431 60),Z5516,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7749,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3530⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z4982 u102 102),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1712,(R Z5809 u102 102),Z1712,Z1712⟩,(R u49 Z2579 49),Z3810⟩⟩,⟨⟨⟨Z159,Z4239,Z159,Z159⟩,⟨Z1023,Z5183,Z1023,Z1023⟩,⟨(R u103 Z2022 103),(R (R Z7077 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u128 Z2868 128)⟩,⟨⟨(R u103 Z330 103),(R Z4742 u102 102),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1304 u91 91),Z5348,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u123 Z2223 123),(R (R Z7465 u16 16) u80 80),(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3318⟩,⟨⟨(R u27 Z518 27),Z4894,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u93 Z1485 93),Z5572,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3595⟩,⟨⟨(R (R Z750 u13 13) u31 31),Z5042,(R (R Z750 u13 13) u31 31),(R (R Z750 u13 13) u31 31)⟩,⟨Z1815,(R (R Z6780 u16 16) u80 80),Z1815,Z1815⟩,(R u60 Z2645 60),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4011,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,Z5083,Z907,Z907⟩,⟨Z1838,(R (R Z6826 u24 24) u88 88),Z1838,Z1838⟩,(R u113 Z2719 113)⟩,⟨⟨Z188,(R Z4387 u102 102),Z188,Z188⟩,⟨Z1095,Z5222,Z1095,Z1095⟩,⟨(R Z2053 u39 39),(R (R Z7300 u16 16) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2979⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4773,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1354,Z5432,Z1354,Z1354⟩,⟨(R u106 Z2272 106),(R (R Z7575 u24 24) u88 88),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3417⟩,⟨⟨Z568,(R Z4928 u102 102),Z568,Z568⟩,⟨(R u93 Z1530 93),Z5648,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2508 113),Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4079,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z944 27),Z5109,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1870,Z6864,Z1870,Z1870⟩,Z2773⟩,⟨⟨Z262,Z4535,Z262,Z262⟩,⟨(R Z1143 u88 88),Z5262,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2128 109),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4804 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 (R u27 Z1417 27) 60),Z5471,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u109 Z2315 109),(R (R Z7669 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3465⟩,⟨⟨Z605,Z4961,Z605,Z605⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R Z5755 u102 102),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,(R u113 Z2549 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4171,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z997,(R Z5148 u102 102),Z997,Z997⟩,⟨(R u103 Z2006 103),(R (R Z6959 u24 24) u88 88),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u103 Z2823 103)⟩,⟨⟨(R Z297 u102 102),Z4687,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1196 u88 88),Z5308,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 Z2184 106),(R (R Z7445 u16 16) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z496,Z4849,Z496,Z496⟩,⟨Z1453,Z5536,Z1453,Z1453⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7771,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3540⟩,⟨⟨Z714,Z5002,Z714,Z714⟩,⟨(R u106 Z1752 106),Z5864,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u113 Z2602 113),Z3827⟩⟩,⟨⟨⟨Z172,Z4296,Z172,Z172⟩,⟨Z1035,Z5195,Z1035,Z1035⟩,⟨(R u103 Z2026 103),Z7147,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2878⟩,⟨⟨Z334,Z4749,Z334,Z334⟩,⟨Z1328,Z5377,Z1328,Z1328⟩,⟨Z2230,(R (R Z7471 u16 16) u80 80),Z2230,Z2230⟩,Z3331⟩,⟨⟨(R u27 Z531 27),Z4906,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u93 Z1493 93),Z5598,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2446,Z3615⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5049,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1821,(R (R Z6784 u16 16) u80 80),Z1821,Z1821⟩,Z2660,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,Z5089,Z922,Z922⟩,⟨Z1851,Z6840,Z1851,Z1851⟩,Z2747⟩,⟨⟨Z192,Z4415,Z192,Z192⟩,⟨(R Z1116 u24 24),Z5229,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2064 103),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u106 Z2991 106)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4780,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1358,Z5439,Z1358,Z1358⟩,⟨(R u106 Z2279 106),(R (R Z7633 u24 24) u88 88),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3434⟩,⟨⟨Z579,Z4935,Z579,Z579⟩,⟨(R u93 Z1534 93),Z5713,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2513 113),Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4099,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,Z5116,Z969,Z969⟩,⟨Z1936,(R (R Z6886 u16 16) u80 80),Z1936,Z1936⟩,(R Z2783 u102 102)⟩,⟨⟨Z267,(R Z4555 u102 102),Z267,Z267⟩,⟨(R Z1147 u88 88),(R Z5268 u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2170 106),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3158⟩,⟨⟨(R Z455 u77 77),Z4813,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u27 Z1421 27),Z5494,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7733,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3495⟩,⟨⟨(R Z612 u80 80),Z4968,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5774,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2553 113),Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4195,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1004,Z5155,Z1004,Z1004⟩,⟨(R u103 Z2010 103),(R (R Z6976 u24 24) u88 88),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2840⟩,⟨⟨Z305,Z4733,Z305,Z305⟩,⟨Z1254,Z5327,Z1254,Z1254⟩,⟨(R u106 Z2188 106),(R (R Z7453 u16 16) u80 80),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u106 Z500 106),Z4857,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5542 u102 102),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7797,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3572⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z5012 u102 102),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1765,(R (R Z6733 u16 16) u80 80),Z1765,Z1765⟩,(R u123 (R u113 Z2612 113) 123),Z3854⟩⟩,⟨⟨⟨Z176,Z4329,Z176,Z176⟩,⟨(R Z1040 u88 88),Z5203,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2030,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z2030,Z2030⟩,(R u123 (R u113 Z2921 113) 123)⟩,⟨⟨(R u103 Z341 103),Z4754,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1333,(R Z5385 u102 102),Z1333,Z1333⟩,⟨Z2242,(R (R Z7489 u24 24) u88 88),Z2242,Z2242⟩,Z3339⟩,⟨⟨Z543,Z4911,Z543,Z543⟩,⟨(R u29 Z1502 29),Z5606,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2460 u16 16) u64 64),Z3619⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5059,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1825,(R (R Z6788 u16 16) u80 80),Z1825,Z1825⟩,Z2667,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31775 ok31775)
