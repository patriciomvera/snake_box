import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s36573 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 7231862345302922264590) (lf 57349)) (node (lf 53330676293657) (lf 14362001475) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 7822338316140471222316) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 747682760361295894) (lf 14832804045) (lf 14832804045))) (node (node (lf 1122313) (lf 3539277) (lf 972867689532129302) (lf 1122313)) (node (lf 11611234469) (lf 918817892102406168) (lf 11611234469) (lf 11611234469)) (node (lf 44535120437257) (lf 963869282075787316) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 1130534359494672422) (lf 6778560549) (lf 6778560549))) (node (node (lf 3422724115) (lf 3441021) (lf 129756868476960) (lf 3422724115)) (node (lf 134702591025331) (lf 7379562407478526738462) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843434573) (lf 117661166649416) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135037413527748780) (lf 1130534364192292972) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7896026205551489900678) (lf 13087653934) (lf 1153052357631524902) (lf 7896026205551489900678)) (node (lf 94298575369917379513745432) (lf 900825483422728232) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 135804250415303) (lf 1098963530357309448) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007731) (lf 7674737322161552801800) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1597575) (lf 3211559) (lf 1153003977911222292) (lf 1597575)) (node (lf 125906229436549) (lf 7379409281792660979736) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 138550008840236) (lf 565315) (lf 565315)) (node (lf 12986944728738600452128) (lf 107762541953056) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1006739467) (lf 3490135) (lf 828752495148040224) (lf 1006739467)) (node (lf 25841409253391) (lf 138548666662936) (lf 25841409253391) (lf 25841409253391)) (node (lf 972888033719779464) (lf 7896125297933001785398) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986798631) (lf 1130537659237564472) (lf 7986798631) (lf 7986798631))) (node (node (lf 5704425477) (lf 918841536568459288) (lf 7305658340891777351716) (lf 5704425477)) (node (lf 9002839869819446395028) (lf 918821192918990878) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206729) (lf 13691125836) (lf 15101206729) (lf 15101206729)) (node (lf 7986913395) (lf 8781280757807751200776) (lf 7986913395) (lf 7986913395))) (node (node (lf 84122774184073) (lf 918841539252813888) (lf 8781541999571487998020) (lf 84122774184073)) (node (lf 417835) (lf 13422362664) (lf 417835) (lf 417835)) (node (lf 119311441666201) (lf 936833944040112140) (lf 119311441666201) (lf 119311441666201)) (node (lf 9445872513900345131196) (lf 6051207673089068548108) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9463472261) (lf 3506485) (lf 7674674278363839266836) (lf 9463472261)) (node (lf 127005875364007) (lf 10200875032) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840344261) (lf 7822338317239982850094) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214430691536) (lf 135248185573408) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 11610988677) (lf 3195235) (lf 1107976775717404704) (lf 11610988677)) (node (lf 16040452239) (lf 7084324430306089467934) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939109294114947140) (lf 900825483825446976) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160192310947151912) (lf 140754334285892) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 1237015) (lf 1008913529518686238) (lf 7674737337554715590692) (lf 1237015)) (node (lf 101717107859607) (lf 138549069316126) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509764628) (lf 138552827412566) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7852433461) (lf 828737101985218568) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269907) (lf 954873085252239432) (lf 1153035867104346182) (lf 1269907)) (node (lf 2056363) (lf 6641611587432091074604) (lf 2056363) (lf 2056363)) (node (lf 1007699) (lf 828747553117241358) (lf 1007699) (lf 1007699)) (node (lf 3293443) (lf 7305649320498383061004) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543626759) (lf 3178821) (lf 1153051256911921172) (lf 1543626759)) (node (lf 3154485291) (lf 7896017195049270280216) (lf 3154485291) (lf 3154485291)) (node (lf 98531217785703672605851654) (lf 7084369478396991160372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990891) (lf 138003206144036) (lf 1990891) (lf 1990891))) (node (node (lf 10671480967) (lf 3457393) (lf 1098986069003108384) (lf 10671480967)) (node (lf 16308936883) (lf 95668115193886) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 117660629778496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930605) (lf 1130533262801600592) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118207768879251) (lf 1597480) (lf 9076861023945032040484) (lf 118207768879251)) (node (lf 35737953558569) (lf 954858784151683112) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406036) (lf 747682759421771784) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798679) (lf 972868788104249352) (lf 7986798679) (lf 7986798679))) (node (node (lf 10551960982613777367054) (lf 13691805772) (lf 1153052360450097232) (lf 10551960982613777367054)) (node (lf 16980091061) (lf 7822239236948668891180) (lf 16980091061) (lf 16980091061)) (node (lf 1663131) (lf 85222083526676) (lf 1663131) (lf 1663131)) (node (lf 3293453) (lf 9076861010750892507148) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548871) (lf 3408159) (lf 8781388847497343172622) (lf 548871)) (node (lf 417827) (lf 1135030264486920288) (lf 417827) (lf 417827)) (node (lf 1441187619047702560) (lf 94565516820524) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1826911) (lf 891797948437413910) (lf 1826911) (lf 1826911))) (node (node (lf 9740205152082650513412) (lf 3490127) (lf 8781397859094644441110) (lf 9740205152082650513412)) (node (lf 130303739125901) (lf 112160387203096) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502125765) (lf 117659824472116) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547845) (lf 882806692436803640) (lf 16443547845) (lf 16443547845))) (node (node (lf 10134659219) (lf 3383707) (lf 17181638688) (lf 10134659219)) (node (lf 103916265447589) (lf 8265006123018195828766) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750395977) (lf 138551887888456) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040935654) (lf 1108015258960576620) (lf 16040935654) (lf 16040935654))) (node (node (lf 13745439023113) (lf 963869282075697204) (lf 8707800052675719594040) (lf 13745439023113)) (node (lf 106115288703129) (lf 963875879145439272) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804116066455) (lf 140747891343368) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 8781587002582412951560) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 936830091722489876) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 8264852997332330070040) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1614019) (lf 7896026214343152943150) (lf 1614019) (lf 1614019)) (node (lf 1585320401323032608) (lf 108859906113568) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 11476787339) (lf 3440987) (lf 118758261948448) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 864777994169024542) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5167996939) (lf 100063074959414) (lf 5167996939) (lf 5167996939)) (node (lf 16040911015) (lf 1130512371275055172) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108257235091) (lf 1008913529116033048) (lf 1153012775078117412) (lf 117108257235091)) (node (lf 31339772698647) (lf 963857187447881758) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309199059) (lf 117655261069390) (lf 16309199059) (lf 16309199059)) (node (lf 16443662547) (lf 7674512142180183867400) (lf 16443662547) (lf 16443662547))) (node (node (lf 119307280507017) (lf 954870336271843392) (lf 8707800059272789360708) (lf 119307280507017)) (node (lf 1548467) (lf 13690830888) (lf 1548467) (lf 1548467)) (node (lf 123709622395033) (lf 1062934733606715404) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304224555201) (lf 828739301008474124) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 9076626827968315326484) (lf 10000375941)) (node (lf 1035927981061849222) (lf 774702704026288152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840311429) (lf 954858784151945262) (lf 125907840311429) (lf 125907840311429)) (node (lf 876611) (lf 747687708499165220) (lf 876611) (lf 876611))) (node (node (lf 1171471) (lf 3211625) (lf 936849882931986464) (lf 1171471)) (node (lf 131404458746023) (lf 7822194193255813709854) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871749) (lf 7822338327135587500096) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 1062958374113345606) (lf 16040960235) (lf 16040960235))) (node (node (lf 47830433718279) (lf 10603749406) (lf 9002902910864219226148) (lf 47830433718279)) (node (lf 105015642742935) (lf 900814488306286632) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470319301) (lf 129752774959212) (lf 134704470319301) (lf 134704470319301)) (node (lf 134706483601589) (lf 118756382867464) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 6241394701) (lf 13422362691) (lf 9076861042636729712710) (lf 6241394701)) (node (lf 4362575917) (lf 7527055302971760164908) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 1130512367651176462) (lf 1810643) (lf 1810643)) (node (lf 3482023) (lf 8781388846397831544844) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 828744798566613014) (lf 4764917767)) (node (lf 11611234443) (lf 819738700300075032) (lf 11611234443) (lf 11611234443)) (node (lf 963880284776317062) (lf 864790089736650804) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990819) (lf 140754334023716) (lf 1990819) (lf 1990819))) (node (node (lf 9597722761) (lf 3359091) (lf 118760543928352) (lf 9597722761)) (node (lf 8929043885775664726162) (lf 810734799580200990) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523106831) (lf 918844280381472840) (lf 44535523106831) (lf 44535523106831)) (node (lf 110016824881924623630630988) (lf 1130538760359821392) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 100615582834823) (lf 918841537910636588) (lf 972878685722312742) (lf 100615582834823)) (node (lf 3825655849) (lf 819754091852234792) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 882790748243132424) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 7231952413996934955016) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 999903581552459926) (lf 123158389325902) (lf 140753462034542) (lf 999903581552459926)) (node (lf 4362592303) (lf 100067101294636) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 1130511268542185492) (lf 6510321741) (lf 6510321741)) (node (lf 3178773) (lf 675618011578810382) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 1153022669206519822) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 917571) (lf 1466531) (lf 1466531)) (node (lf 141300197744825) (lf 9298113870836938735660) (lf 141300197744825) (lf 141300197744825)) (node (lf 6376054863) (lf 1071941933532561430) (lf 6376054863) (lf 6376054863))) (node (node (lf 10268778631) (lf 3244369) (lf 9076680872263355498518) (lf 10268778631)) (node (lf 12684992653) (lf 10201186328) (lf 12684992653) (lf 12684992653)) (node (lf 119310502125705) (lf 7527136373262611120182) (lf 119310502125705) (lf 119310502125705)) (node (lf 909415) (lf 936849887965347896) (lf 909415) (lf 909415))) (node (node (lf 14161207443) (lf 734173610880778264) (lf 1099009158747635744) (lf 14161207443)) (node (lf 134702591025317) (lf 900806792127774750) (lf 134702591025317) (lf 134702591025317)) (node (lf 101553901350691461298487368) (lf 13690847308) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16040902830) (lf 1108016358472204398) (lf 16040902830) (lf 16040902830))) (node (node (lf 31337759301641) (lf 13087703092) (lf 1108004267937939512) (lf 31337759301641)) (node (lf 105565532897432) (lf 12885426216) (lf 105565532897432) (lf 105565532897432)) (node (lf 9076770979996205891734) (lf 698140415009931276) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 114852565098911132447113276) (lf 9076861008551869251592) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483101701) (lf 3506477) (lf 140747420729364) (lf 2483101701)) (node (lf 25841275035655) (lf 810731499300388888) (lf 25841275035655) (lf 25841275035655)) (node (lf 1613893) (lf 7379562416274619760686) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 14496784416) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 3020005387) (lf 3375457) (lf 1107975676205760544) (lf 3020005387)) (node (lf 11745452199) (lf 954849988058611742) (lf 11745452199) (lf 11745452199)) (node (lf 1053954476615417994) (lf 954863184077553718) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1108016365720617126) (lf 138003206406212) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 117110136316053) (lf 89620801191966) (lf 972878685588095012) (lf 117110136316053)) (node (lf 93696104730989123407855654) (lf 954849989938020382) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8929188018558074372242) (lf 16912449614) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 1153002877594271752) (lf 16309182643) (lf 16309182643))) (node (node (lf 119309428007061) (lf 12885426211) (lf 1071975471724216388) (lf 119309428007061)) (node (lf 1564851) (lf 1135023662652096552) (lf 1564851) (lf 1564851)) (node (lf 977398781112287384) (lf 140754333827084) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17248813248) (lf 118756651302924) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 8781532965983954173972) (lf 13221666949)) (node (lf 2751782949) (lf 94568200896536) (lf 2751782949) (lf 2751782949)) (node (lf 8412634141899923931268) (lf 7896161322331974303790) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 882795697320525860) (lf 1925349) (lf 1925349))) (node (node (lf 25840603750407) (lf 3359083) (lf 1098979471933243424) (lf 25840603750407)) (node (lf 1433773) (lf 94568603549726) (lf 1433773) (lf 1433773)) (node (lf 114912724033677) (lf 112163071557696) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772246187) (lf 1130537660177088582) (lf 15772246187) (lf 15772246187))) (node (node (lf 47832446984211) (lf 109955995164712) (lf 8781587017975575740452) (lf 47832446984211)) (node (lf 9076653869361651925142) (lf 1008900880973791272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510599237781) (lf 1130481580922486792) (lf 121510599237781) (lf 121510599237781)) (node (lf 134705544077493) (lf 140746615422984) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1279072873855746060) (lf 954875276826345507) (lf 1153056757825585222) (lf 1279072873855746060)) (node (lf 499765) (lf 7527082324569524437036) (lf 499765) (lf 499765)) (node (lf 1827027) (lf 1062934733740933134) (lf 1827027) (lf 1827027)) (node (lf 3211529) (lf 7674674273965792755724) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 1071939182068498454) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 864774698855563288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 105565196386356) (lf 1646665) (lf 1646665)) (node (lf 958565) (lf 891803996086911014) (lf 958565) (lf 958565))) (node (node (lf 14026924169) (lf 3424633) (lf 1107994367903711264) (lf 14026924169)) (node (lf 64325255864341) (lf 9297969747952281223198) (lf 64325255864341) (lf 64325255864341)) (node (lf 52232104501263) (lf 954873077803106376) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104127590605) (lf 138004682965102) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118208171532435) (lf 107213927350316) (lf 1153022670817132582) (lf 118208171532435)) (node (lf 4362543157) (lf 1135006070465789992) (lf 4362543157) (lf 4362543157)) (node (lf 12618104422856248672278) (lf 936833943771676680) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1112522164304265398) (lf 8781478916191355863048) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 4362346527) (lf 639043) (lf 9076897092324469669996) (lf 4362346527)) (node (lf 4228243487) (lf 8265006130714777223212) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 118757658886164) (lf 8389369941) (lf 8389369941)) (node (lf 3211543) (lf 828740400520101902) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 6051207677487115059220) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 6346391613663047041048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248559293) (lf 117659287601196) (lf 17248559293) (lf 17248559293)) (node (lf 15101321375) (lf 91269867290656) (lf 15101321375) (lf 15101321375))) (node (node (lf 13490004101) (lf 3539285) (lf 9076861016248450646038) (lf 13490004101)) (node (lf 130304812884133) (lf 117657945423896) (lf 130304812884133) (lf 130304812884133)) (node (lf 119311039013001) (lf 900819986267308086) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986864231) (lf 1062950677531951160) (lf 7986864231) (lf 7986864231))) (node (node (lf 5704425491) (lf 864774695634100248) (lf 140753863868448) (lf 5704425491)) (node (lf 134702322458773) (lf 9298059819944828796958) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396716473473078755400) (lf 116561923440716) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584211025) (lf 140753864188020) (lf 7584211025) (lf 7584211025))) (node (node (lf 31338296188937) (lf 12214362166) (lf 1153055657374416952) (lf 31338296188937)) (node (lf 1007677) (lf 963880277192015912) (lf 1007677) (lf 1007677)) (node (lf 119311441764553) (lf 1130504670935449612) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304224653533) (lf 1152999579327774732) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630618117) (lf 3506479) (lf 7674584206371291693076) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 83568118530072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 105564793733166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 130852286480416) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 5167751181) (lf 3490145) (lf 936839987327189024) (lf 5167751181)) (node (lf 11745419407) (lf 1134993975837786142) (lf 11745419407) (lf 11745419407)) (node (lf 59928820162629) (lf 1135007169977909302) (lf 59928820162629) (lf 59928820162629)) (node (lf 925769) (lf 1130537660042870852) (lf 925769) (lf 925769))) (node (node (lf 954862087250813074) (lf 878307491057238046) (lf 7674728330355460833316) (lf 954862087250813074)) (node (lf 135802102669491) (lf 9298122870339612098590) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 138552693194836) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679253) (lf 9076473698983914684424) (lf 7852679253) (lf 7852679253))) (node (node (lf 972878684850667668) (lf 918844288233209928) (lf 1153055658179723332) (lf 972878684850667668)) (node (lf 1466539) (lf 15033172008) (lf 1466539) (lf 1466539)) (node (lf 761939) (lf 738675560569667598) (lf 761939) (lf 761939)) (node (lf 3195139) (lf 140746883858444) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 8781587009179482718228) (lf 1006706695)) (node (lf 31338833158153) (lf 95667712540696) (lf 31338833158153) (lf 31338833158153)) (node (lf 47834058006599) (lf 117659421818926) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925351) (lf 936838892849070116) (lf 1925351) (lf 1925351))) (node (node (lf 9961593105863866925062) (lf 3162479) (lf 936856480001851424) (lf 9961593105863866925062)) (node (lf 1466419) (lf 783713201815928862) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 954868681635692608) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722712141) (lf 140750777180230) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 84023517438318590189256710) (lf 116553870016547) (lf 1071975469576732708) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 819750793317302312) (lf 1515577) (lf 1515577)) (node (lf 134705007206597) (lf 1130485978969063432) (lf 134705007206597) (lf 134705007206597)) (node (lf 1103514964915290292) (lf 972867688592605192) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1302559) (lf 1008918479804039244) (lf 9003074071839315427408) (lf 1302559)) (node (lf 1024061) (lf 98967589650476) (lf 1024061) (lf 1024061)) (node (lf 1728715) (lf 1130537656418992142) (lf 1728715) (lf 1728715)) (node (lf 3326217) (lf 8781587004781436207116) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3391821) (lf 6789140491931134230550) (lf 13355835527)) (node (lf 11068532865973856059428) (lf 7822320290746845429784) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5436416071) (lf 109963242962996) (lf 5436416071) (lf 5436416071)) (node (lf 7315693637) (lf 118758397141030) (lf 7315693637) (lf 7315693637))) (node (node (lf 1712265) (lf 3219847) (lf 1071971067906097184) (lf 1712265)) (node (lf 93091568025198314593337364) (lf 7896026205547059920926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644899552838074382) (lf 13422411848) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413930598572) (lf 138005219836022) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 6715326495144419672198) (lf 11543273516) (lf 8781587019075087368230) (lf 6715326495144419672198)) (node (lf 35737953443865) (lf 100060793061416) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311441748119) (lf 1062934733338279944) (lf 119311441748119) (lf 119311441748119)) (node (lf 974905) (lf 7674728314962298044424) (lf 974905) (lf 974905))) (node (node (lf 53330676293663) (lf 1135023667417153620) (lf 1153056760509939822) (lf 53330676293663)) (node (lf 12819292335) (lf 7527172396562072010796) (lf 12819292335) (lf 12819292335)) (node (lf 1024093) (lf 140747891441684) (lf 1024093) (lf 1024093)) (node (lf 3424537) (lf 1107963581577822222) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90117) (lf 3490077) (lf 7305649321597894688782) (lf 90117)) (node (lf 303139) (lf 14362894422) (lf 303139) (lf 303139)) (node (lf 11806208975238779568160) (lf 9298077842039919706156) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16980353237) (lf 1130494776001740822) (lf 16980353237) (lf 16980353237))) (node (node (lf 40134926082057) (lf 3359055) (lf 8707601875600417259542) (lf 40134926082057)) (node (lf 11611234445) (lf 7896125281440327368728) (lf 11611234445) (lf 11611234445)) (node (lf 4899512329) (lf 12080234548) (lf 4899512329) (lf 4899512329)) (node (lf 16443613413) (lf 1130537658029604902) (lf 16443613413) (lf 16443613413))) (node (node (lf 5570207763) (lf 3473789) (lf 130856380121120) (lf 5570207763)) (node (lf 99517816152213) (lf 7527136360068471586846) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412361) (lf 1008916275210747976) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 1099008061853302892) (lf 1957999) (lf 1957999))) (node (node (lf 7896026205551422750854) (lf 900827139937992756) (lf 1153056755678101542) (lf 7896026205551422750854)) (node (lf 106115288719541) (lf 918839882200645672) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441649815) (lf 1130537656016338952) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072827) (lf 972886380290555912) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1204363) (lf 3227943) (lf 738671705165398036) (lf 1204363)) (node (lf 810742502000967812) (lf 7526983234382605828120) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 581699) (lf 7527082325669036064814) (lf 581699) (lf 581699)) (node (lf 1585320401457348640) (lf 107760394469408) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 5033271307) (lf 3539287) (lf 882795691481792544) (lf 5033271307)) (node (lf 34637770711055) (lf 774706000279437342) (lf 34637770711055) (lf 34637770711055)) (node (lf 972891882211819656) (lf 9298077847537477845046) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 6912794663) (lf 1130538758749208632) (lf 6912794663) (lf 6912794663))) (node (node (lf 5704687637) (lf 107212584894488) (lf 7674593222366639472676) (lf 5704687637)) (node (lf 9002857884217955877012) (lf 9298077834343338311710) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329734856) (lf 138552156323916) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852679251) (lf 1152999579059339272) (lf 7852679251) (lf 7852679251))) (node (node (lf 101715094462613) (lf 105558351282211) (lf 9076689904751377694788) (lf 101715094462613)) (node (lf 1007667) (lf 954875276826345512) (lf 1007667) (lf 1007667)) (node (lf 123709622493385) (lf 1130517865075179532) (lf 123709622493385) (lf 123709622493385)) (node (lf 9445872513900345000124) (lf 9076473701182937939980) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000343173) (lf 3522869) (lf 972878684514353172) (lf 10000343173)) (node (lf 819750800901554310) (lf 6420241640352802766872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713432342661) (lf 918829989012013102) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 138005219033120) (lf 843877) (lf 843877))) (node (node (lf 13758472325) (lf 3309923) (lf 140748628738080) (lf 13758472325)) (node (lf 96218744414351) (lf 7379472335485979164702) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 900825486107148352) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 1130517868967493702) (lf 1925227) (lf 1925227))) (node (node (lf 30238247673875) (lf 89620801781790) (lf 972886382169604132) (lf 30238247673875)) (node (lf 135802102669479) (lf 810742494416699432) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530437) (lf 15033303136) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329169461) (lf 882780298318970888) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269899) (lf 109958679560227) (lf 1062968272603676742) (lf 1269899)) (node (lf 2056347) (lf 6715398563727063498796) (lf 2056347) (lf 2056347)) (node (lf 1007691) (lf 882790748645785614) (lf 1007691) (lf 1007691)) (node (lf 3326211) (lf 7674584201973245181964) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 9003083046053221351444) (lf 2617368583)) (node (lf 3154468875) (lf 98966247473176) (lf 3154468875) (lf 3154468875)) (node (lf 98531217821732469624815622) (lf 7896026217641687826484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 1062939682415673380) (lf 1925315) (lf 1925315))) (node (node (lf 11745222791) (lf 3482023) (lf 1107993268392067104) (lf 11745222791)) (node (lf 12282388627) (lf 7084360459103108497438) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 1135012667536048192) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722466349) (lf 1071971068778758224) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87421443301511) (lf 810742494416699427) (lf 9076870031144286797860) (lf 87421443301511)) (node (lf 35737953558553) (lf 1008901980485435432) (lf 35737953558553) (lf 35737953558553)) (node (lf 9002984002601856041108) (lf 1130494775062216712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986667575) (lf 8707610875103090622472) (lf 7986667575) (lf 7986667575))) (node (node (lf 105014031999119) (lf 116561319460942) (lf 1153055658985029712) (lf 105014031999119)) (node (lf 16980091053) (lf 7896026213243641315372) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956932425629850) (lf 1130494775867523092) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162383) (lf 1153051256375050252) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155659) (lf 3440927) (lf 9002749776382260445198) (lf 155659)) (node (lf 1351843) (lf 15033172035) (lf 1351843) (lf 1351843)) (node (lf 1441187619047669792) (lf 11543363628) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 6510338135) (lf 118757658902550) (lf 6510338135) (lf 6510338135))) (node (node (lf 79791760605869319544422404) (lf 3539279) (lf 8781478923887937257494) (lf 79791760605869319544422404)) (node (lf 12684992677) (lf 963853888912998424) (lf 12684992677) (lf 12684992677)) (node (lf 110514274869385) (lf 123157382692916) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 1130511270958104632) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013707411) (lf 107212584542232) (lf 1071986461069115424) (lf 12013707411)) (node (lf 103916265447573) (lf 864777997390446622) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843418185) (lf 954875276826361932) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407344877742) (lf 1130538762238869612) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 31337759301653) (lf 98966986162228) (lf 8781587028970692018232) (lf 31337759301653)) (node (lf 105565532897460) (lf 1008911876090232872) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798002144061571270) (lf 140754333794312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050675347516) (lf 1062968268442927112) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1089541) (lf 3375405) (lf 118757188173844) (lf 1089541)) (node (lf 8412526040113556504708) (lf 711652311524687896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 819750797209681966) (lf 1630403) (lf 1630403)) (node (lf 123710025179345) (lf 138001997414432) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13624270987) (lf 3473755) (lf 1062939679260966944) (lf 13624270987)) (node (lf 11142328842320922066958) (lf 900806791724859422) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15772262603) (lf 1135007169977630774) (lf 15772262603) (lf 15772262603)) (node (lf 16577781959) (lf 936856485035114564) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136283283) (lf 1135014318682636312) (lf 7231952429390097743908) (lf 117110136283283)) (node (lf 65424767508519) (lf 86868935426078) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916691) (lf 14362001486) (lf 14295916691) (lf 14295916691)) (node (lf 16443662515) (lf 972858892499451912) (lf 16443662515) (lf 16443662515))) (node (node (lf 119309428007063) (lf 963875879145439267) (lf 8781587035567761784900) (lf 119309428007063)) (node (lf 1548459) (lf 7516831784) (lf 1548459) (lf 1548459)) (node (lf 1008925627905638600) (lf 1130533258238197772) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17249042656) (lf 882782497342226444) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 11074117765) (lf 3277113) (lf 1153022669609173012) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 7895981166252251250712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377182341) (lf 963865983540903982) (lf 125908377182341) (lf 125908377182341)) (node (lf 942147) (lf 1130494776941264932) (lf 942147) (lf 942147))) (node (node (lf 25840603750411) (lf 3228009) (lf 118759604289568) (lf 25840603750411)) (node (lf 131403384938639) (lf 8264916051025648255006) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 8265060184905422045248) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 1130533262130511942) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832447000599) (lf 13087522846) (lf 9076689887159191650340) (lf 47832447000599)) (node (lf 135801968320663) (lf 918828887084204072) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112149942421) (lf 698134917183275016) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 1062924286098145288) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 4093812749) (lf 13423370312) (lf 1153051260267364422) (lf 4093812749)) (node (lf 532541) (lf 783720900679024684) (lf 532541) (lf 532541)) (node (lf 1810635) (lf 936833944174329870) (lf 1810635) (lf 1810635)) (node (lf 3514795) (lf 9002749775282748817420) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 891795194289324054) (lf 4765048839)) (node (lf 15772000427) (lf 100065759117336) (lf 15772000427) (lf 15772000427)) (node (lf 1035937878814244998) (lf 7822284277342989189172) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8929278100447367282850) (lf 828753601303609382) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171597) (lf 3252619) (lf 1062958370958917664) (lf 1171597)) (node (lf 1482805) (lf 7822230222052832739358) (lf 1482805) (lf 1482805)) (node (lf 52232238784527) (lf 918844282663174216) (lf 52232238784527) (lf 52232238784527)) (node (lf 110016382146554406048989228) (lf 140754334384208) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118207768879239) (lf 94568939372588) (lf 8707691956389057855526) (lf 118207768879239)) (node (lf 3825655833) (lf 864790088797028392) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 1130511267736879112) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805928259798) (lf 7305739390291907379208) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 999903581552459918) (lf 10939662414) (lf 1108019663248212084) (lf 999903581552459918)) (node (lf 4362592287) (lf 7527136367765052981292) (lf 4362592287) (lf 4362592287)) (node (lf 8389402717) (lf 1130512368053829652) (lf 8389402717) (lf 8389402717)) (node (lf 3195157) (lf 6051207674188580175886) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 972885281181564942) (lf 1106053)) (node (lf 1351717) (lf 16912449603) (lf 1351717) (lf 1351717)) (node (lf 17248559295) (lf 116559775957036) (lf 17248559295) (lf 17248559295)) (node (lf 6376054815) (lf 1107970730551590934) (lf 6376054815) (lf 6376054815))) (node (node (lf 13490004103) (lf 3375445) (lf 972891878788300822) (lf 13490004103)) (node (lf 15906349229) (lf 116558433779736) (lf 15906349229) (lf 15906349229)) (node (lf 119311039013061) (lf 864791189248278582) (lf 119311039013061) (lf 119311039013061)) (node (lf 974951) (lf 1130517868027969592) (lf 974951) (lf 974951))) (node (node (lf 7748434236364146507923) (lf 878288798956634136) (lf 1108016358136594464) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 7822320294045380313118) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396644407632502292552) (lf 7896161338824648720460) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 131407344877742) (lf 1130538762373087342) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 18143619751945) (lf 864791188308672547) (lf 140751985377336) (lf 18143619751945)) (node (lf 105565532881048) (lf 918844280247222312) (lf 105565532881048) (lf 105565532881048)) (node (lf 9076798002144061472918) (lf 85221546655756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224719085) (lf 6051171644292049518604) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630585349) (lf 3522861) (lf 6789140490831622602772) (lf 4630585349)) (node (lf 56628003282983) (lf 819738698689347608) (lf 56628003282983) (lf 56628003282983)) (node (lf 46734412161093) (lf 7822284274044454305838) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345474265) (lf 14496522272) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 5167489035) (lf 3408225) (lf 140748494503968) (lf 5167489035)) (node (lf 11745452175) (lf 963857187447570462) (lf 11745452175) (lf 11745452175)) (node (lf 1679437) (lf 116560447045686) (lf 1679437) (lf 1679437)) (node (lf 925799) (lf 1062957274601717828) (lf 925799) (lf 925799))) (node (node (lf 117110136283269) (lf 86865915215902) (lf 8781478931584518651940) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 9298113863140357341214) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 117661971955796) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 6789077433839769534472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119309428007049) (lf 12885450816) (lf 9076861041537218084932) (lf 119309428007049)) (node (lf 1564843) (lf 14227767336) (lf 1564843) (lf 1564843)) (node (lf 1008925627905540248) (lf 698139315632504846) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304157438144) (lf 1062926485121400844) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 1153029266679037972) (lf 13221798021)) (node (lf 31338833174537) (lf 7084333434206809341976) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670170696942895236) (lf 954858786031042606) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 891802896575283236) (lf 1990885) (lf 1990885))) (node (node (lf 43433863667727) (lf 3195245) (lf 1107986671322202144) (lf 43433863667727)) (node (lf 1581231) (lf 6641611579735509680158) (lf 1581231) (lf 1581231)) (node (lf 130306155323533) (lf 105560633098304) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 1107994370387132486) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 30238650327047) (lf 109964249595944) (lf 9002947946860493013028) (lf 30238650327047)) (node (lf 9076626847213796245654) (lf 94565516541992) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771141) (lf 698139315229851656) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513980628) (lf 6125057697579801018376) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1279072875734892564) (lf 954875284275494988) (lf 1062968273274765392) (lf 1279072875734892564)) (node (lf 8389107765) (lf 810742496161595436) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 1130533258372415502) (lf 1827019) (lf 1827019)) (node (lf 3227913) (lf 8781478918390379118604) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 1107967979624333334) (lf 13355786375)) (node (lf 1417261) (lf 9298023787849274884120) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 900818886755680308) (lf 44535120453701) (lf 44535120453701)) (node (lf 827461) (lf 1130512369261789222) (lf 827461) (lf 827461))) (node (node (lf 1712271) (lf 3449251) (lf 140750776483872) (lf 1712271)) (node (lf 64324987297813) (lf 98966650126366) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028197523471) (lf 963880277192065096) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590573) (lf 134154915373172) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100615985488007) (lf 1135001672419213347) (lf 8781532975879558823974) (lf 100615985488007)) (node (lf 31339638497305) (lf 12080021544) (lf 31339638497305) (lf 31339638497305)) (node (lf 12618104419007622332438) (lf 1130517864806744072) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 135805122822326) (lf 9076626821371245559816) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 6509830175) (lf 1597518) (lf 1153055660864077932) (lf 6509830175)) (node (lf 12953575607) (lf 864785693971841068) (lf 12953575607) (lf 12953575607)) (node (lf 761941) (lf 138003206012948) (lf 761941) (lf 761941)) (node (lf 3277079) (lf 891790796242812942) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 6789077440436839301140) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 6420178589958019465240) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17248559289) (lf 123156845821996) (lf 17248559289) (lf 17248559289)) (node (lf 14967038111) (lf 91267719807008) (lf 14967038111) (lf 14967038111))) (node (node (lf 110511187370117) (lf 3359063) (lf 1153052356557783062) (lf 110511187370117)) (node (lf 130303739076749) (lf 1008889886931681304) (lf 130303739076749) (lf 130303739076749)) (node (lf 972891882211819716) (lf 7896107283534492270646) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7449927751) (lf 1130533261190987832) (lf 7449927751) (lf 7449927751))) (node (node (lf 46732801122323) (lf 864780748853870616) (lf 140753998102560) (lf 46732801122323)) (node (lf 6936804533563976614036) (lf 109961766567966) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 9298122895628379537484) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584194641) (lf 140754334679156) (lf 7584194641) (lf 7584194641))) (node (node (lf 10330428900450345598996) (lf 13087719478) (lf 1153056756886061112) (lf 10330428900450345598996)) (node (lf 516147) (lf 1008916274136809512) (lf 516147) (lf 516147)) (node (lf 119311441764505) (lf 882790748511567884) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304224653501) (lf 6051198665889813790732) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483200005) (lf 3522863) (lf 972867689397911572) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 963853888912687128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 900815590502498350) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564942040) (lf 138004682096672) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9887797121270128132100) (lf 3514795) (lf 118758396182560) (lf 9887797121270128132100)) (node (lf 16040452263) (lf 10603528222) (lf 16040452263) (lf 16040452263)) (node (lf 44535388872717) (lf 12214730806) (lf 44535388872717) (lf 44535388872717)) (node (lf 925737) (lf 1107993268728021060) (lf 925737) (lf 925737))) (node (node (lf 7822230218758660702340) (lf 89620801503262) (lf 972885282657959972) (lf 7822230218758660702340)) (node (lf 105015777091751) (lf 117658348077086) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509879364) (lf 123159664394326) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727329415253) (lf 1153003977105915912) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 972878684850667656) (lf 109956397858851) (lf 972891882009526342) (lf 972878684850667656)) (node (lf 1466523) (lf 138546787516456) (lf 1466523) (lf 1466523)) (node (lf 761931) (lf 1130493675953225742) (lf 761931) (lf 761931)) (node (lf 3219847) (lf 6125057699778824273932) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 1153035863748902932) (lf 1543577607)) (node (lf 3825541157) (lf 6715425574329711493144) (lf 3825541157) (lf 3825541157)) (node (lf 47834057990151) (lf 123156980039726) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990887) (lf 936838890701586468) (lf 1990887) (lf 1990887))) (node (node (lf 9961593105864873598982) (lf 3285391) (lf 118760409694240) (lf 9961593105864873598982)) (node (lf 3691421747) (lf 7822203200455068467230) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 9298113881832055013440) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478765) (lf 140754334302278) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 84023517546404981246148614) (lf 116561319460904) (lf 1098997067341004836) (lf 84023517546404981246148614)) (node (lf 35737953558581) (lf 864786790262095912) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 85221278220296) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041811574325428) (lf 8781388844198808289288) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 18144022421519) (lf 112163273179212) (lf 9076861048134287851600) (lf 18144022421519)) (node (lf 12953559221) (lf 7084369473998944649260) (lf 12953559221) (lf 12953559221)) (node (lf 2056403) (lf 1130538755930636302) (lf 2056403) (lf 2056403)) (node (lf 3178765) (lf 1153035863212032012) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208417415) (lf 3440973) (lf 7231862349700968775702) (lf 11208417415)) (node (lf 11068532857727317475340) (lf 7896107267041817853976) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535120453641) (lf 918833285265195060) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693605) (lf 138003206160422) (lf 7315693605) (lf 7315693605))) (node (node (lf 114358739894408) (lf 3375485) (lf 1098992666072973344) (lf 114358739894408)) (node (lf 93091568025198314593222676) (lf 819742001116659742) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 954873079682203720) (lf 1712209) (lf 1712209)) (node (lf 1067481769849749676) (lf 17181638811) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7895918115861830975622) (lf 13087637548) (lf 1108004266729979942) (lf 7895918115861830975622)) (node (lf 4362543145) (lf 963870381587218472) (lf 4362543145) (lf 4362543145)) (node (lf 122610110881991) (lf 1130533257969762312) (lf 122610110881991) (lf 122610110881991)) (node (lf 958521) (lf 972885280778911752) (lf 958521) (lf 958521))) (node (node (lf 4362346521) (lf 14227767363) (lf 1153056760912593012) (lf 4362346521)) (node (lf 12819292319) (lf 900814490990870572) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 140754333892628) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 140747018076174) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 7674584203072756809742) (lf 155653)) (node (lf 319523) (lf 123156241973344) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 112161729380396) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353229) (lf 1130504671606538262) (lf 16980353229) (lf 16980353229))) (node (node (lf 9740061028098481635332) (lf 3408207) (lf 8781388851895389683734) (lf 9740061028098481635332)) (node (lf 15906218155) (lf 918817894384107544) (lf 15906218155) (lf 15906218155)) (node (lf 5436416009) (lf 954862084565925940) (lf 5436416009) (lf 5436416009)) (node (lf 15906676933) (lf 1130538757541249062) (lf 15906676933) (lf 15906676933))) (node (node (lf 3422740499) (lf 3506557) (lf 134154915053600) (lf 3422740499)) (node (lf 134702322573477) (lf 864777995108745246) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843434569) (lf 1135017065582559304) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856700463) (lf 1130537662727225452) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1253401) (lf 918833285130780707) (lf 7305793459875714990136) (lf 1253401)) (node (lf 101717107974297) (lf 105558351282216) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804250415255) (lf 1107970729612066824) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056435) (lf 8781541966586139164680) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597579) (lf 3260711) (lf 828743699054985236) (lf 1597579)) (node (lf 1026919682631049378) (lf 711652309242986520) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 614467) (lf 98967723868206) (lf 614467) (lf 614467)) (node (lf 12986944728738600452128) (lf 138001863180320) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 9597722763) (lf 3359067) (lf 891802890870751264) (lf 9597722763)) (node (lf 61026049777679) (lf 783713199668396062) (lf 61026049777679) (lf 61026049777679)) (node (lf 972891882211803272) (lf 112162400469046) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16577847527) (lf 140754334187576) (lf 16577847527) (lf 16577847527))) (node (node (lf 83418980840614172431630340) (lf 954870333587488792) (lf 972868789983297572) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 112160789856286) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 116555749425230) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395719213236274) (lf 6789068426640514777096) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 119307280507029) (lf 107215269249088) (lf 1153030369411907652) (lf 119307280507029)) (node (lf 11585104751533025017898) (lf 112157702848552) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 123709622493337) (lf 118757658820620) (lf 123709622493337) (lf 123709622493337)) (node (lf 9445872513899808129212) (lf 738667307118886924) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 8707691946493453205524) (lf 11074084997)) (node (lf 1035927981531652258) (lf 7084324427007554584600) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117111478853765) (lf 9298077843139431333934) (lf 117111478853765) (lf 117111478853765)) (node (lf 843843) (lf 17181138976) (lf 843843) (lf 843843))) (node (node (lf 13758734477) (lf 3342691) (lf 882806686598234144) (lf 13758734477)) (node (lf 131403384971431) (lf 7527046288075924013086) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 109964048269376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 118760544624710) (lf 7449976939) (lf 7449976939))) (node (node (lf 30238650343447) (lf 107212987826206) (lf 8707755005684329529380) (lf 30238650343447)) (node (lf 135802102669463) (lf 819749693805658152) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704738771155) (lf 138553498501216) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576213) (lf 891787497707929608) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2214764557) (lf 109964249923656) (lf 1108004268877463622) (lf 2214764557)) (node (lf 9224227824150015983770) (lf 7084333445201925619756) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12765696389844770111562) (lf 1130511268139532302) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3350935) (lf 972867688861040652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3227973) (lf 1153052356423565332) (lf 4764852231)) (node (lf 7181033515) (lf 7084369463003828371480) (lf 7181033515) (lf 7181033515)) (node (lf 98531217821735768159698950) (lf 100067638165556) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925283) (lf 1071946881670430756) (lf 1925283) (lf 1925283))) (node (node (lf 11745353871) (lf 3506545) (lf 140750642249760) (lf 11745353871)) (node (lf 16308953267) (lf 7379508364282998194206) (lf 16308953267) (lf 16308953267)) (node (lf 44535523139599) (lf 12885819456) (lf 44535523139599) (lf 44535523139599)) (node (lf 59930162339885) (lf 1130534362313244752) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 100615985504407) (lf 864785690750451747) (lf 1153052357497307172) (lf 100615985504407)) (node (lf 4362543159) (lf 95665028186152) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 828747552714588168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798700558169410289718) (lf 8781397851398063046664) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 855771350710796430) (lf 117653516173379) (lf 1071986468182671468) (lf 855771350710796430)) (node (lf 1564735) (lf 819749697698054188) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1130504671472320532) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 6051198666989325418510) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286739) (lf 3473695) (lf 9076536752677232869390) (lf 286739)) (node (lf 1368227) (lf 15033983072) (lf 1368227) (lf 1368227)) (node (lf 1441187618913452064) (lf 7896161321232462676012) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 6510338127) (lf 138003206029334) (lf 6510338127) (lf 6510338127))) (node (node (lf 9740205152083657170950) (lf 3178833) (lf 1153022669743390742) (lf 9740205152083657170950)) (node (lf 11611185293) (lf 83570400542744) (lf 11611185293) (lf 11611185293)) (node (lf 119311039013063) (lf 12080513076) (lf 119311039013063) (lf 119311039013063)) (node (lf 15369543845) (lf 891813891691561016) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161191059) (lf 112163272884259) (lf 1099008059235991584) (lf 14161191059)) (node (lf 134702859493557) (lf 9298023791147809767454) (lf 134702859493557) (lf 134702859493557)) (node (lf 62128917192781) (lf 112157702864972) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407344877742) (lf 140754334613612) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 18143619768329) (lf 12080021539) (lf 1071975470918910008) (lf 18143619768329)) (node (lf 864792845495992472) (lf 105560632983592) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8191327264458147414166) (lf 1130481581190922252) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088513050675216444) (lf 1071975467697684488) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 872488965) (lf 3391789) (lf 1062930883167911956) (lf 872488965)) (node (lf 1368103) (lf 9297870665461944008728) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 9297978763947629002798) (lf 1663171) (lf 1663171)) (node (lf 141302345490649) (lf 114359611818016) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 1071946878649925664) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 918821190502776862) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758980235) (lf 12214452278) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 1130517868833275972) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516071190661) (lf 10201096216) (lf 7305739405685070168100) (lf 99516071190661)) (node (lf 30239992635415) (lf 1134993975838097438) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 138546787516494) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 8707529810309797806088) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094446217) (lf 963875879145463872) (lf 1153035866970128452) (lf 101715094446217)) (node (lf 1548443) (lf 639016) (lf 1548443) (lf 1548443)) (node (lf 8265118743802991411352) (lf 1130537656284774412) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 17249042624) (lf 891789696731185164) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 7305793440084505690132) (lf 13221601413)) (node (lf 31338833174565) (lf 774702706307989528) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172896167502018) (lf 1135002771931119662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 828752501791981604) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43432789794827) (lf 3309929) (lf 1062950674377408544) (lf 43432789794827)) (node (lf 8781505959233624260750) (lf 774706004842872862) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 918839884616663104) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726059) (lf 1071965573368102982) (lf 15906726059) (lf 15906726059))) (node (node (lf 30238650327059) (lf 107213926793256) (lf 972891879727824932) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 954857684640038952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510599237829) (lf 1130480481410842632) (lf 121510599237829) (lf 121510599237829)) (node (lf 139104664461493) (lf 1071931485487104008) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6241296397) (lf 112161125417036) (lf 9076870049835984470086) (lf 6241296397)) (node (lf 8389140541) (lf 95669054717996) (lf 8389140541) (lf 8389140541)) (node (lf 2056413) (lf 1130517865209397262) (lf 2056413) (lf 2056413)) (node (lf 3547567) (lf 9076536751577721241612) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 936831191234117654) (lf 9597689991)) (node (lf 11745452171) (lf 864774696573861912) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 864790092018352180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 1130504672680280102) (lf 1876069) (lf 1876069))) (node (node (lf 14026924173) (lf 3309943) (lf 1071965570347876384) (lf 14026924173)) (node (lf 31339638464533) (lf 7896017198347805163550) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028331806735) (lf 9298077857433082495048) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 129756868862060) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782161559) (lf 954870334929666092) (lf 8781478932684030279718) (lf 118209782161559)) (node (lf 35737953542185) (lf 900818886352863272) (lf 35737953542185) (lf 35737953542185)) (node (lf 12618104422856248672326) (lf 891797947497889800) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 135805928259766) (lf 972878683709046792) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 8191210140077751713934) (lf 13087146062) (lf 9076870070726705397868) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 7822284272944942678060) (lf 4228309039) (lf 4228309039)) (node (lf 794717) (lf 936833944576983060) (lf 794717) (lf 794717)) (node (lf 3277077) (lf 738668406630514702) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 9076861011850404134926) (lf 1138821)) (node (lf 29140078370853) (lf 16913031292) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559225) (lf 963864885774172204) (lf 12953559225) (lf 12953559225)) (node (lf 6375989279) (lf 140754333909014) (lf 6375989279) (lf 6375989279))) (node (node (lf 110511187370119) (lf 3391829) (lf 8781587010278994346006) (lf 110511187370119)) (node (lf 15906218125) (lf 963853890657894424) (lf 15906218125) (lf 15906218125)) (node (lf 114912455598217) (lf 864791191529979958) (lf 114912455598217) (lf 114912455598217)) (node (lf 843847) (lf 118759605100600) (lf 843847) (lf 843847))) (node (node (lf 1220629) (lf 89620398538776) (lf 140753461166112) (lf 1220629)) (node (lf 134702859460773) (lf 7896107270340352737310) (lf 134702859460773) (lf 134702859460773)) (node (lf 12396716465226540220488) (lf 954875278705459276) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7584211053) (lf 140754334629998) (lf 7584211053) (lf 7584211053))) (node (node (lf 31338296188949) (lf 100060793061411) (lf 9076861034940148318264) (lf 31338296188949)) (node (lf 516157) (lf 109956397858856) (lf 516157) (lf 516157)) (node (lf 9076798001593970114710) (lf 738675560435449868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719069) (lf 972855594232954892) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 7231862348601457147924) (lf 1409392645)) (node (lf 56628540203047) (lf 864774695634141208) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943860034904130) (lf 864786793483468846) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 141302345474257) (lf 129752774836256) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 42334217674763) (lf 3440993) (lf 828753594659684384) (lf 42334217674763)) (node (lf 16040452267) (lf 1008893184392364062) (lf 16040452267) (lf 16040452267)) (node (lf 44535388921925) (lf 9298122883533751631926) (lf 44535388921925) (lf 44535388921925)) (node (lf 843817) (lf 1130533261996294212) (lf 843817) (lf 843817))) (node (node (lf 810731505810817156) (lf 107212987236382) (lf 1153022670682914852) (lf 810731505810817156)) (node (lf 101717107957927) (lf 116558836432926) (lf 101717107957927) (lf 101717107957927)) (node (lf 46734814781461) (lf 1135023662652325972) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 972859992011096072) (lf 2007157) (lf 2007157))) (node (node (lf 828746454143238280) (lf 13087801408) (lf 1153051260133146692) (lf 828746454143238280)) (node (lf 1564827) (lf 14362001448) (lf 1564827) (lf 1564827)) (node (lf 1008925627771322520) (lf 698140415144149006) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3162371) (lf 1071933684510359564) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 7674737328758622568468) (lf 7231862348606289805445)) (node (lf 3825541159) (lf 7379481339386699038744) (lf 3825541159) (lf 3825541159)) (node (lf 8412670172895966150788) (lf 116559910174766) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 891802894427799588) (lf 1876163) (lf 1876163))) (node (node (lf 9961448981879698046982) (lf 3244397) (lf 140749836845088) (lf 9961448981879698046982)) (node (lf 1581229) (lf 6715398556030482104350) (lf 1581229) (lf 1581229)) (node (lf 130306960629957) (lf 1135012667535769664) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 1107994368239648838) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 112163272884264) (lf 9076734923155465437220) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 1135001672419213352) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307415701) (lf 1130484879457419272) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513980596) (lf 6789140484234552836104) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1279072875734892556) (lf 963882483530252364) (lf 1071975472529522768) (lf 1279072875734892556)) (node (lf 499757) (lf 7822230229749414133804) (lf 499757) (lf 499757)) (node (lf 2056415) (lf 1071941932995690510) (lf 2056415) (lf 2056415)) (node (lf 3260681) (lf 1153029266142167052) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134610055) (lf 3293511) (lf 140747554947094) (lf 10134610055)) (node (lf 59926403915789) (lf 105563317338136) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899528773) (lf 7822320306140008218676) (lf 4899528773) (lf 4899528773)) (node (lf 827429) (lf 936839992360697894) (lf 827429) (lf 827429))) (node (node (lf 1155209) (lf 3539321) (lf 118761215098912) (lf 1155209)) (node (lf 93089501971846011145191444) (lf 7379517371482252951582) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644900102929465414) (lf 1008916274136858696) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127393965) (lf 138005085618292) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118208171532423) (lf 1135014320024813612) (lf 9076689888258703278118) (lf 118208171532423)) (node (lf 3825639465) (lf 864791188308672552) (lf 3825639465) (lf 3825639465)) (node (lf 12618104422856248573974) (lf 118757658787848) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 974965) (lf 1153022668803866632) (lf 974965) (lf 974965))) (node (node (lf 35736342749209) (lf 1008922877850550356) (lf 1153056760375722092) (lf 35736342749209)) (node (lf 12953575599) (lf 9298023798844391161900) (lf 12953575599) (lf 12953575599)) (node (lf 8389369933) (lf 1062934734143586324) (lf 8389369933) (lf 8389369933)) (node (lf 3293463) (lf 936826793187606542) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 972859992816402452) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 6641539518842936737816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151800) (lf 1135001672419770412) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843297) (lf 101165472088096) (lf 1843297) (lf 1843297))) (node (node (lf 13490135177) (lf 3408215) (lf 1153056754604359702) (lf 13490135177)) (node (lf 8707709974640019669132) (lf 1134990677303492632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7969930299079227113608) (lf 109963377180726) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927719) (lf 1071957876786708536) (lf 7449927719) (lf 7449927719))) (node (node (lf 3556974613) (lf 878307490654584856) (lf 6789149506826970382372) (lf 3556974613)) (node (lf 9002857885867424759972) (lf 7822338308443889827870) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 117661435084876) (lf 14027432137) (lf 14027432137)) (node (lf 1657386792662171728) (lf 140754334695542) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10330428900450345598984) (lf 900825483422728227) (lf 7674737355146901635140) (lf 10330428900450345598984)) (node (lf 516139) (lf 109958679560232) (lf 516139) (lf 516139)) (node (lf 123709622509769) (lf 1130511268005314572) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664527037) (lf 8781316788803793485836) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 6789149498030877360148) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1008889885857480728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 109962840309806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564942032) (lf 134150821412896) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11610988683) (lf 3539297) (lf 1062940778772611104) (lf 11610988683)) (node (lf 12819226767) (lf 6641602572536254922782) (lf 12819226767) (lf 12819226767)) (node (lf 59928820162573) (lf 138550679928886) (lf 59928820162573) (lf 59928820162573)) (node (lf 7583899689) (lf 1130538759554515012) (lf 7583899689) (lf 7583899689))) (node (node (lf 954862087049461892) (lf 107212987547678) (lf 8781532974780047196196) (lf 954862087049461892)) (node (lf 105015777091735) (lf 1134993975838375966) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544200348022960848916) (lf 1135024762163953750) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8389566549) (lf 738665108095631368) (lf 8389566549) (lf 8389566549))) (node (node (lf 972878684850651272) (lf 109962102161480) (lf 8707800060372300988486) (lf 972878684850651272)) (node (lf 2056371) (lf 917544) (lf 2056371) (lf 2056371)) (node (lf 778323) (lf 747682759824424974) (lf 778323) (lf 778323)) (node (lf 3227907) (lf 6789140486433576091660) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 140751985082388) (lf 2617319431)) (node (lf 2751766537) (lf 7084360455804573614104) (lf 2751766537) (lf 2751766537)) (node (lf 98531217821735768226848834) (lf 11677859886) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892547) (lf 1130517866685792292) (lf 1892547) (lf 1892547))) (node (node (lf 10671480971) (lf 3375473) (lf 1062957271447273504) (lf 10671480971)) (node (lf 12282405043) (lf 7895990176750040891422) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 116561118134336) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 59930564993069) (lf 138003206504528) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 87421443301523) (lf 13087146024) (lf 1108004266595762212) (lf 87421443301523)) (node (lf 31339772813353) (lf 900815587817930792) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834406084) (lf 137997836353544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 1153011673687425032) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613844549654) (lf 1135019269370642508) (lf 1153051260938453072) (lf 10551960982613844549654)) (node (lf 16980123837) (lf 7527091331768779194412) (lf 16980123837) (lf 16980123837)) (node (lf 1728667) (lf 140754333843470) (lf 1728667) (lf 1728667)) (node (lf 3195149) (lf 140751985016844) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355901063) (lf 3457357) (lf 7305649325995941199894) (lf 13355901063)) (node (lf 11068532865973856059404) (lf 900803495874592792) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 4899528713) (lf 7822338320538517733428) (lf 4899528713) (lf 4899528713)) (node (lf 7852564549) (lf 1062940781927301158) (lf 7852564549) (lf 7852564549))) (node (node (lf 1204243) (lf 3391869) (lf 1107999865461932064) (lf 1204243)) (node (lf 101716973740197) (lf 9297978755151535980574) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523156041) (lf 116561655005256) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135037413930401964) (lf 17181925592) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7896026205551489900690) (lf 95665028186147) (lf 9076861025044543668262) (lf 7896026205551489900690)) (node (lf 4362543129) (lf 100063074762792) (lf 4362543129) (lf 4362543129)) (node (lf 135804653084887) (lf 1071941932593037320) (lf 135804653084887) (lf 135804653084887)) (node (lf 206716105818168) (lf 8781532959386884407304) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 6509830169) (lf 14228676692) (lf 6509830169) (lf 6509830169)) (node (lf 12819226783) (lf 109962706092076) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 85222217744406) (lf 15101305037) (lf 15101305037)) (node (lf 3391773) (lf 6125057700878335901710) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 286725) (lf 3359007) (lf 972867688995258382) (lf 286725)) (node (lf 352291) (lf 123158389456992) (lf 352291) (lf 352291)) (node (lf 11806208975238779568160) (lf 963864884029276204) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1135030266232471756) (lf 882790749182656534) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 9740205143286557491204) (lf 3457359) (lf 9002749780780306956310) (lf 9740205143286557491204)) (node (lf 130303739125925) (lf 9298077831044803428376) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614661) (lf 116560312827956) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676901) (lf 140754334040102) (lf 15906676901) (lf 15906676901))) (node (node (lf 5570224147) (lf 3539325) (lf 135254426697760) (lf 5570224147)) (node (lf 134702322573461) (lf 7822284265248361283614) (lf 134702322573461) (lf 134702322573461)) (node (lf 62128917192783) (lf 13422690376) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503521126143666995278) (lf 1108015261108060268) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 18143619768341) (lf 954870335466537012) (lf 8781532985775163473976) (lf 18143619768341)) (node (lf 106115288719513) (lf 954868679756480552) (lf 106115288719513) (lf 106115288719513)) (node (lf 122609976533143) (lf 1130538755527983112) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056427) (lf 972891877848776712) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1597587) (lf 3309863) (lf 891794094777696276) (lf 1597587)) (node (lf 1026915284114751620) (lf 7895918115857467949080) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 680003) (lf 819750794927980590) (lf 680003) (lf 680003)) (node (lf 1585320401457250336) (lf 108862053597216) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 11476770955) (lf 3391835) (lf 936838887815544864) (lf 11476770955)) (node (lf 11142112669538808283150) (lf 810734797835272222) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5302231115) (lf 963870381587415094) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 891820488761327684) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190675) (lf 1008895936929988632) (lf 8781397866791225835556) (lf 99516071190675)) (node (lf 1499191) (lf 954849988058923038) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 14227767374) (lf 14430150867) (lf 14430150867)) (node (lf 16577896691) (lf 7231790284410349322248) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462601) (lf 954868679756505152) (lf 972891881875308612) (lf 101715094462601)) (node (lf 1564861) (lf 1135019264605519912) (lf 1564861) (lf 1564861)) (node (lf 119311307448473) (lf 138003205947404) (lf 119311307448473) (lf 119311307448473)) (node (lf 9335178535360133824700) (lf 747674506507845644) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 8781478922788425629716) (lf 13221568645)) (node (lf 1035923583015338118) (lf 7527046284777389129752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747289221) (lf 112161863598126) (lf 117111747289221) (lf 117111747289221)) (node (lf 843811) (lf 17181925408) (lf 843811) (lf 843811))) (node (node (lf 918828891447050372) (lf 3178857) (lf 891813885987192864) (lf 918828891447050372)) (node (lf 105015105872015) (lf 774706002561171486) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724082885) (lf 918839882334961728) (lf 114912724082885) (lf 114912724082885)) (node (lf 109412288176133265261412394) (lf 138003206422598) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 47830836387863) (lf 1135014319085289502) (lf 8781541981979301953572) (lf 47830836387863)) (node (lf 100617327796375) (lf 864785690750451752) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307530389) (lf 16912449648) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664576181) (lf 936823494652723208) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 4093911053) (lf 1135017070347386952) (lf 8781713137456840015942) (lf 4093911053)) (node (lf 4362575925) (lf 7379481350381815316524) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 891797947900542990) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 8707601870102859120652) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3260741) (lf 738672804677025814) (lf 2617434119)) (node (lf 11745468587) (lf 7379517368183718068248) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789314) (lf 7527136372163099492404) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990851) (lf 1107975676541976612) (lf 1990851) (lf 1990851))) (node (node (lf 783713206178758790) (lf 3539313) (lf 936857579513495584) (lf 783713206178758790)) (node (lf 16308920467) (lf 7527082316872943042590) (lf 16308920467) (lf 16308920467)) (node (lf 61028331806791) (lf 138551351017536) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792233005) (lf 1130537660848177232) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171548823) (lf 900827139401121836) (lf 7674674288259443916838) (lf 118208171548823)) (node (lf 31339772715033) (lf 11677319208) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002018649834291348) (lf 1130504670667014152) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805995245751) (lf 1153012773199069192) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 999886538786652302) (lf 117660831105102) (lf 1108015265201700972) (lf 999886538786652302)) (node (lf 4362592311) (lf 9297978762848117375020) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 882790749048438804) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 8781316789903305113614) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548883) (lf 3490079) (lf 1153011674090078222) (lf 548883)) (node (lf 1400995) (lf 1335408) (lf 1400995) (lf 1400995)) (node (lf 12953575609) (lf 954857686519414828) (lf 12953575609) (lf 12953575609)) (node (lf 6510338079) (lf 1062934734277804054) (lf 6510338079) (lf 6510338079))) (node (node (lf 9740205152083657170948) (lf 3211601) (lf 8781532967083465801750) (lf 9740205152083657170948)) (node (lf 15906218149) (lf 1134990677303214104) (lf 15906218149) (lf 15906218149)) (node (lf 114912455614601) (lf 138550545711156) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 1130512370469748792) (lf 1892455) (lf 1892455))) (node (node (lf 12013723795) (lf 116561319460899) (lf 1108015258624950304) (lf 12013723795)) (node (lf 101716973625493) (lf 105563719991326) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192777) (lf 1135019264605536332) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040935598) (lf 1130537662861443182) (lf 16040935598) (lf 16040935598))) (node (node (lf 31338296188951) (lf 12080144436) (lf 1098997068683182136) (lf 31338296188951)) (node (lf 101717040857240) (lf 1135012667535654952) (lf 101717040857240) (lf 101717040857240)) (node (lf 9076798002144061571222) (lf 1130484879725854732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020088513050138345532) (lf 8781713103371979554824) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 1107966880112705556) (lf 1409359877)) (node (lf 30239724216359) (lf 86871619387416) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 100067235512366) (lf 1728707) (lf 1728707)) (node (lf 141302345490641) (lf 138002668584992) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1155085) (lf 3318163) (lf 1098968476816801824) (lf 1155085)) (node (lf 11142328850567594819598) (lf 86866653413406) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15772246155) (lf 7896161326730020814902) (lf 15772246155) (lf 15772246155)) (node (lf 15503777959) (lf 118760410406980) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108257235077) (lf 13087473688) (lf 7674674287159932289060) (lf 117108257235077)) (node (lf 65424633159703) (lf 10603839518) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309182611) (lf 917582) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 8781316786604770230280) (lf 16577880243) (lf 16577880243))) (node (node (lf 119307280490633) (lf 1008913531800387648) (lf 1062968272469459012) (lf 119307280490633)) (node (lf 2056381) (lf 116555749425192) (lf 2056381) (lf 2056381)) (node (lf 1008925627905638552) (lf 1130538755796418572) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141304157438144) (lf 936825693675978764) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 7674728321559367811092) (lf 11074183301)) (node (lf 22542605918217) (lf 9297933715856727310360) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 11677581358) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 1130504672546062372) (lf 1892581) (lf 1892581))) (node (node (lf 43433863536651) (lf 3342697) (lf 1071957873766367264) (lf 43433863536651)) (node (lf 12953444525) (lf 9297933719155262193694) (lf 12953444525) (lf 12953444525)) (node (lf 130306155323589) (lf 9298077853035035983936) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 1130534361642156102) (lf 16040943787) (lf 16040943787))) (node (node (lf 47830836371475) (lf 95660598951971) (lf 8707800041680603316260) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 963864884028997672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007239381) (lf 698136016694919176) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664330421) (lf 1107960283042938888) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1279055281669701644) (lf 112163272900684) (lf 1153055658313941062) (lf 1279055281669701644)) (node (lf 4094074925) (lf 7084360466799689891884) (lf 4094074925) (lf 4094074925)) (node (lf 1810587) (lf 118757658837006) (lf 1810587) (lf 1810587)) (node (lf 3178761) (lf 1153011673955860492) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 118757322391574) (lf 10134560903)) (node (lf 15772016811) (lf 8265006119719660945432) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575395639430) (lf 9298023803242437673012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893029) (lf 1130511269750145062) (lf 893029) (lf 893029))) (node (node (lf 1171593) (lf 3375481) (lf 1098987168514752544) (lf 1171593)) (node (lf 64325255864357) (lf 810734801861902366) (lf 64325255864357) (lf 64325255864357)) (node (lf 43435743043599) (lf 112163608428616) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307900154029) (lf 138004548747372) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615985488019) (lf 1008913530458210348) (lf 9076626837863919976486) (lf 100615985488019)) (node (lf 35737953542169) (lf 954862082686615592) (lf 35737953542169) (lf 35737953542169)) (node (lf 12617996332616565440534) (lf 1130512367248523272) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 135805928128694) (lf 8707691939896383438856) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 2214846489) (lf 138551552344142) (lf 1153052362329145452) (lf 2214846489)) (node (lf 4228309023) (lf 7896071249239915102252) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 1130517865612050452) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 747675606019473422) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1153056754067488782) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 711652306692849688) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197728441) (lf 9298122878036193493036) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101321431) (lf 90170355646496) (lf 15101321431) (lf 15101321431))) (node (node (lf 10268778629) (lf 3424597) (lf 1071975468637208598) (lf 10268778629)) (node (lf 103915460010125) (lf 9298122867041077215256) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502109321) (lf 105565330604086) (lf 119310502109321) (lf 119310502109321)) (node (lf 843815) (lf 138003206307896) (lf 843815) (lf 843815))) (node (node (lf 1677893651) (lf 878296495538143256) (lf 1108019656671526944) (lf 1677893651)) (node (lf 134702859460757) (lf 900806794409476126) (lf 134702859460757) (lf 134702859460757)) (node (lf 12396716473473078771784) (lf 9298113888429124780108) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856946257) (lf 1130538762775740532) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759285257) (lf 963870381587324982) (lf 1153052358839484472) (lf 31337759285257)) (node (lf 499755) (lf 954873077803057192) (lf 499755) (lf 499755)) (node (lf 123709622509781) (lf 1130494775330652172) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304224719037) (lf 8707502790911056789516) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483134469) (lf 3408175) (lf 7305649324896429572116) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 900803493189976088) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 9298023799943902789678) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345441489) (lf 138004547862560) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 3020005381) (lf 3473761) (lf 891803990382395424) (lf 3020005381)) (node (lf 12819226791) (lf 86868935114782) (lf 12819226791) (lf 12819226791)) (node (lf 42336231399437) (lf 117659958689846) (lf 42336231399437) (lf 42336231399437)) (node (lf 925797) (lf 1130534361507938372) (lf 925797) (lf 925797))) (node (node (lf 954846693886673028) (lf 864780749256523806) (lf 7305793448880598712356) (lf 954846693886673028)) (node (lf 101717107957911) (lf 963857189192777758) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995510293) (lf 14227996756) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566579) (lf 8781325793804024987656) (lf 8389566579) (lf 8389566579))) (node (node (lf 972861642219094152) (lf 918844280247222307) (lf 1153052359644790852) (lf 972861642219094152)) (node (lf 2056383) (lf 123152819290152) (lf 2056383) (lf 2056383)) (node (lf 778333) (lf 85221680873486) (lf 778333) (lf 778333)) (node (lf 3187075) (lf 1107962482066194444) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3408193) (lf 1153030366190682132) (lf 1105927)) (node (lf 2751782921) (lf 7822203197156533583896) (lf 2751782921) (lf 2751782921)) (node (lf 1630279) (lf 9298122879135705120814) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 1130512369127571492) (lf 1876131) (lf 1876131))) (node (node (lf 9961593097067773902854) (lf 3309933) (lf 891820483057057824) (lf 9961593097067773902854)) (node (lf 12886327468) (lf 7084333437505344225310) (lf 12886327468) (lf 12886327468)) (node (lf 130305886822541) (lf 12885540928) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930667) (lf 1130538759688732742) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 84022336846697872777953286) (lf 5235040296) (lf 1153035864822644772) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 11543085096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771093) (lf 698140414741495816) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513849524) (lf 7674584199774221926408) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1279072875734794252) (lf 1008918477656555596) (lf 8781713142954398154832) (lf 1279072875734794252)) (node (lf 8389107757) (lf 7896017206044386557996) (lf 8389107757) (lf 8389107757)) (node (lf 1826971) (lf 1130534357884059662) (lf 1826971) (lf 1826971)) (node (lf 3293449) (lf 972891878117212172) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 6125057705276382412822) (lf 11208351879)) (node (lf 11068316684945203691532) (lf 900803493592891416) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 40136939708425) (lf 900818889037381684) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 1130517866820010022) (lf 7852630117) (lf 7852630117))) (node (node (lf 1712269) (lf 3187075) (lf 1062963868517138464) (lf 1712269)) (node (lf 93091568025198314593337380) (lf 7527091324072197799966) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929465358) (lf 109958679609416) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413930598604) (lf 135254426738806) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 118209782210711) (lf 11543085091) (lf 8707800042780114944038) (lf 118209782210711)) (node (lf 3825639449) (lf 900819985864507432) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 138003205914632) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913337) (lf 7305793433487435923464) (lf 7986913337) (lf 7986913337))) (node (node (lf 53328528793625) (lf 116561319690324) (lf 1153055660998295662) (lf 53328528793625)) (node (lf 12953575583) (lf 105564659515436) (lf 12953575583) (lf 12953575583)) (node (lf 761933) (lf 1130533258775068692) (lf 761933) (lf 761933)) (node (lf 3408153) (lf 1071934784021987342) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 8781325800401094754324) (lf 1204359)) (node (lf 99517413499013) (lf 7084261376612771282968) (lf 99517413499013) (lf 99517413499013)) (node (lf 1597507) (lf 11543642156) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 138001057775648) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 900803497552822404) (lf 3424599) (lf 747687700647411744) (lf 900803497552822404)) (node (lf 1433647) (lf 10201464856) (lf 1433647) (lf 1433647)) (node (lf 936859236700815496) (lf 918834384776822838) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986798663) (lf 1130534360702631992) (lf 7986798663) (lf 7986798663))) (node (node (lf 5704458261) (lf 900827138058944536) (lf 7231871364596804927524) (lf 5704458261)) (node (lf 9002857885867424759956) (lf 8265060166213724373022) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206733) (lf 1135019264605814860) (lf 15101206733) (lf 15101206733)) (node (lf 1990771) (lf 630578716770140168) (lf 1990771) (lf 1990771))) (node (node (lf 10330428900450345582600) (lf 900827140743299136) (lf 972886384317087812) (lf 10330428900450345582600)) (node (lf 1007679) (lf 1135017065582231592) (lf 1007679) (lf 1007679)) (node (lf 123709622509721) (lf 1130512367516958732) (lf 123709622509721) (lf 123709622509721)) (node (lf 9445872513900345131228) (lf 1153002877862707212) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 7305739396888977145876) (lf 4630814725)) (node (lf 100617059360903) (lf 83570400231448) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747322053) (lf 918829986730311726) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564909264) (lf 135250333057056) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 13758472331) (lf 3162467) (lf 1071947978161569824) (lf 13758472331)) (node (lf 16040583343) (lf 6715389548831227346974) (lf 16040583343) (lf 16040583343)) (node (lf 59928551661581) (lf 7527172407557188288576) (lf 59928551661581) (lf 59928551661581)) (node (lf 598057) (lf 140750642962500) (lf 598057) (lf 598057))) (node (node (lf 954862087250813060) (lf 954870333990141982) (lf 9076680879959936892964) (lf 954862087250813060)) (node (lf 135802505339063) (lf 10604118046) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544308438262509879316) (lf 14362214486) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566517) (lf 747672307484590088) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302683) (lf 109964249645128) (lf 8781587036667273412678) (lf 1302683)) (node (lf 1400987) (lf 16912449576) (lf 1400987) (lf 1400987)) (node (lf 778315) (lf 1130494775464869902) (lf 778315) (lf 778315)) (node (lf 3260675) (lf 7231862344203410636812) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 9076861015148939018260) (lf 4764803079)) (node (lf 3825541129) (lf 7379508360984463310872) (lf 3825541129) (lf 3825541129)) (node (lf 98530627489893313900199942) (lf 138550143057966) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892515) (lf 118758262923300) (lf 1892515) (lf 1892515))) (node (node (lf 11745222795) (lf 3408241) (lf 1071964470836232224) (lf 11745222795)) (node (lf 12148170899) (lf 783713204097630238) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 963875880890449984) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930637) (lf 1062963871671484496) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 100615582834835) (lf 1335336) (lf 140751985213476) (lf 100615582834835)) (node (lf 3825655861) (lf 95662746484776) (lf 3825655861) (lf 3825655861)) (node (lf 8117540287063797563540) (lf 738675560167014408) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986896951) (lf 6789149491433807593480) (lf 7986896951) (lf 7986896951))) (node (node (lf 10551960982613844549646) (lf 13690830915) (lf 9076870055333542608976) (lf 10551960982613844549646)) (node (lf 12685058221) (lf 819749695416352812) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 698140415546802196) (lf 2056395) (lf 2056395)) (node (lf 3244301) (lf 8781713105571002810380) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3490125) (lf 7674584207470803320854) (lf 13356032135)) (node (lf 11068532865973856010252) (lf 109961363914776) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5436416069) (lf 112162266251316) (lf 5436416069) (lf 5436416069)) (node (lf 7852564517) (lf 1130533259983028262) (lf 7852564517) (lf 7852564517))) (node (node (lf 1543675923) (lf 3416479) (lf 140751447654432) (lf 1543675923)) (node (lf 101716973740181) (lf 100066161770526) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750412365) (lf 963880278936961096) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298226494919463764140) (lf 1071986464089030764) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7896026202252887867526) (lf 11677491246) (lf 9076870032243798425638) (lf 7896026202252887867526)) (node (lf 3825541145) (lf 12214255656) (lf 3825541145) (lf 3825541145)) (node (lf 122610110881943) (lf 1130534357481406472) (lf 122610110881943) (lf 122610110881943)) (node (lf 1024123) (lf 1153029265873731592) (lf 1024123) (lf 1024123))) (node (node (lf 6510092321) (lf 1135024766928781398) (lf 6510092321) (lf 6510092321)) (node (lf 864796144030826654) (lf 918828887218683948) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16980386013) (lf 738675561106538518) (lf 16980386013) (lf 16980386013)) (node (lf 3440925) (lf 6789140487533087719438) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p36573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x634853537f865e4d929bec67322714d7e9af8872a6f71a7c2b58462a6f322bc3eb537783524dd6037809e86ab1aac039846c86a70d4c1d88354a6e701840ed8158a6e301840508010a59f080c967536f8ea60b843805365840a4d929b6c8eb0fcd4dae2c1846ca6d3005c0098178a6cf004c0bd46698cd2196c15c8077048d4d9634b806704754d8e2158466a6c3081407f818b065208ec0ad882526bf236c3f9432580f211aa190c32507520c829aec5fb26b7185c31c525b80fe496a9acc1670c36163a9abc58108cd4d568658181832e40aa0bec181003e05f29a9d35304ba097c85053539e82096c79e53518416012c111534f87d6183c95e534d86fe0dec52e534ba056432c0c5906ea693042409a475b8bf61d5e2d186388e031d6c32987568dfb1c0432886fc905f238c4174cdb8e7e1d0466d53478f5a18fa419c85f10654d1613082aca6871a3411553418d921c2a99fc7270ea94cf6393933b8d121d520f5c3ad074e18640f553398bfe1eb299bc33f06720f1299ac3f906994cce084817aa663193c328870aa65f462c38a9188a65b214c4674219840600dc13a82188ee71e0c3d7476f8ede196c3b952e9874a4ba447d5227837e489c2f14641885217ec2fe84548c7f19042e3863ea6571db43b5834b0b194ca61a2858c8e67186431c45298a521cca993c2ff02694c96107826900514c8e97b808ca5f7017c97d441188221ec2990c32b04754c7e14f870ca63b1a8c98c531b85761aa43865319884611828f5c42908a200542585191a3d61dec8c8531788361ec298ac6a70e114c4e211806b08c54c46160870ea61f0b741e2530d86460e4a985c051026d4c2610686a90cd54c1e11d93058e221f3a981c6a900e2091a980c089102b205497fc8f90fa14bf6970888ca5f7108c23092f981124bde43688f70f9d4bd624284791add4bce29d92f19202225e479889691bf1dfc46f52ef8852125c02384528e5b19ac3c2872d0bc54bb62118205103e21b411d876308c54bae008881311ee1ed2974c90910994b9e1f48404a5cb22cc31148f1947e1afc53e47c792021df43e388f0a5c7108421c445d88461172970c8f710d94b7e2e785e109b54b7610182188f171dfc3c5501b832606340cc901a9bbf064c0c68ddea5b70cbc51952d18f0a4b42969c6830f264b4c37c52d986020f1296bc4210ce611fc21c52d5850a0f12969c7ad059e1c3a968c7290bc54b3e17686750076086a966c74f0f454b2e0848136a41f0fec90752bda57a188a964c601087e136a963c3ef028a0772962c3f101a6077a94dc3e925354b0e3a587450cd54b061eb86e70f1d4afe31292bd88124aee45c88bb10b507a60df81e8a573179c30f52b78bea1b7c46f52b58ae24ace928880aa563173c2e381ea8f4b18143d2413f8f061e8c3d287270d0619aa09cc139002e04fa957c20b008a1a2c1888228a55b014422752ab80221eee3dd87b888df01f423747f991e61fe2237c42b0b121aac23752a98cea0862953c20d254d4a1e2159286a54f0d0412452a58a9215642f152a386964a2a950c2e5078945ee3bc917aa53f0b741a7529d80a204ea94dc3cd08114a66011817aa52f04240bf484b91b6212a944c42b25114a56214820b00a600a2949c5270bc54a4634284d508a91fae47c87ea91b323dc46c4dd59bae37542f1528f8d1a014c2284869915e21a2946c8f910294a2e3938770a513160c2468468a50f160c246846ca50b042c1e2481d8b021dc23e2c7c510394a0e01480ad838602b2940c2b705620f1293fc42b08d149f6215846aa4ef10ac93b526f8046060a403d26f100d20363e4880ca4f71a1c37d52798d921c2293bc6af08d549d63568248849708341255273821e05e2938c10902f1220e441926f921222c2936c129025e00a2935c6010abd49a6215846ea4cf494c312526588561abc2375263841a1abc12547df91d61f7a930c90911051fb646d87ec91ab23ac46a48438bfa136a3e6c7cd1085497e3c187a4a4bb23e4431525b8d5e092292cc8d511d6219292bc8b11137242444d48878ffa22ca3e4c7c9110d4956459882d91fe20b2929c8fd1165228645d88a0a4a31f1c44f4849914222ec424524f90d222bc40d524d8c0a1382925c86311f22322924c73f07a61e32923c64f0ed949163bd90caa487196c3308708a483193c3288708a47f1f2c482523d8d762e8291dd21d0dc2240c38e88e18f92238290ec3d5243948e647e922f87a248ba91bc357246b0ee41665233841e08441e252318f060f8c37a87a6a4271dfc909522f8efe17e439f878ca45b485c203522b90ae1ff647f87fca453485c2025227822207a241ec85711fe20f2912c42d085e178a911c5250a7d48862928570a43f045439a8560a43b17e4370878ea4370b74133c26707be0f1290cc5f903a5485e47e8856a42b0b6c19952138bf21e32908c1310379483e0df816503d148363448452917f204c388c8f7103d1c3e38786590e2121763e6885c90771f3441d47b78f6e22fc326520b87ea1eb241ac909106948260df81eaa40f149c2b048df8e3a1e3c46f88fd91fe23f2902c85524072424403480f9176203a900c5bb09ed47fe32688c711ee22fa401c39d04f91f2e3e58802881b141c3068624881710341ca840aa3fb17b41e581ff03a518a630783eb03b9189e31485b70c4d) (ReplayFast.packedGroup 6 0x1b642c1842928451b667ab9039005e1a4c8a6847d228211c483f80ff03124c8c2b4858122aa1b640ad87f311b620949b2938922454c8e7ab8693229a11f48a08483227211c4991915526ae01fc89193ef26fd4d5e7ab869308fa45042388483227210a4234532388521aac9ab52d19166225647f8894a5171c543604a3ba456100a349c6932299230603e92648faf4b442f181110a611ee6011813c8ebf01fc93246d9864e0cbc9f291228d273d5c34985690f7216048aa858320fe1de48978e5d1cb21dd48ab91530db2448c9bf832f103e209447b88db0f9e1fcc9c093828db3106c106807f0d5e496c123833525020c343cb83930b361c02349c7b91eae28eca0e86928d87081415282388d271a4c991907f14763d5c36191550eea454ca0381ab0aae0c4c09c46c38d261ee4991907f00fa28ec7ab834526fa4f4a349c7b9264641fc03e8a3b03563d5c3e887d90fae1a4c47c8853115e448c4608863119e209c102869704760c9c94b817f2072005c017928b22aa10ac3af877522ae454c361913909124e6a361c4210ce610e432686c109661b0c36c914f0d065012945c07d252e40e43559401251612248a99139275319c49d0c539271b108421d53239eae4c8c9c093d2a6471f5c45788270d26448c9bf941526c91a4e3ec8853119e1f4447c886314761ee42158f571cba3964106807f0d5e11b492d824709120d0c19a82bb250244e48aa9151084219cc019843b0d261b0429987150eea453c8ab91530d060a4c9c64a3b947644ba983c205047528ee51d87b8a5db081434b93ce94771de48aa86ab27511ee67ab914100be4c1c34a84230f7215a4231886d11ee1f3c51d8875115e209c976858527a645543ba915322ae106c9cf9123040a08ec19393b907194bb683f8f5722821ee42b4938125d902a636680a8a5db1a542118f5700be4c8a51dc18503624f0a3dcd141260e28ec83f81ab0f7245547ab805f0d2a1dd48ab915308364e7c89192ed11ee1f3c9e990a7032640e418981090aae16c494e849ea73f0d041c84a3b8f7245548a093071eae017c211937b0ad621b447b87cf2702022c51d802f036240e23dcd141260e1ee41a2876ea6fb4a5c9db5321840a0564152939e8f73450498387b9224641fc7ab938120fe4f4c3eb88af104e504c9b25307a25e5094891930720fe4c842c29410a6435094891912f1eae017c9d087d726fa22bc8aa882726414e868978f5727424f4e0468f56a6fb081434a84230fb21f5c42988af10ee233c4138461047608e4193877b284e454c35291510e0a4f4c360855326f94c1e7ab805f0d2a4c1aa12d12f28221a542118f5700be50942b4846310da23dc3e7912f0b0a50b483f5425a25e5044a12912ea85b0644046542b8696509aa14c2b9057640140ac9150a84f1dec3b8872722a5509635693a98ef64ea29d6c6832759506e106941aa84701f423454218aaa06c42d8541d80ba50741069122a83f15b42e2889f913e23cc454541d80ba016c891907f28370d0492d541980f249a2a0bc77522a94e8e1a293a2a82b4554a09c3270edd4ec635693b0a81f1a5421184630ad2503aa08c77922a94f4e360877b0cda19bc8a993d322ad503e3bd877922a64554a06c72728171ab43b554098d96178aa03d039005e4ed404554058f261bda996c7d9265a1b029f9c1ad27e5500e238927c8a8f151c2f15401885601f42c4846ca6c3019c9b053ff8c021582235c42b00e611aa469c8f911a54ff60ec817aa7f703bc80247e391ee1f8a9fcc0a101a94fde01180e6a7eb06bc9f9c043013d4fc62a985b0a7df207c47b87cf0109002e0058156909b242442683a4a7db1fcc46d87d494ab094c98347ef94421fbc52a53c1a7824bbc89c53eb856a1b3c38653e9a72e03ea9ebc4f327ae05623f7c3fd03c9033601780ff019a021a3dcc3430edd056634d84f3263103363e788f70fde1f6442988770fa223e43dc842308c6056422f8647019a00429f3c7270ed94f96106925a8acf068404f45638ac617242b353e3a072061c85353e1a0723f0c0e290a6a7bf10a422953dd80d603d40778fc3200a028427993db854a4f6698c93d781b24f569b68870a7a74eb48a753d191ee1fba9e7c32904754f16214804d27894f062aa8557278244e29e6c30b07254f2e18985570eb14c861029320a7931b1437553c781fe056a32fc65d0cbe00a22bfc57f10e94f1626b8450a787022c017903881530acc14280a904e14f0633e9152a77f1cac1e2438188020e0296ac8f9118219323cec6f70df61e7496a53bd841a09229ddd2ff010d4ee618993b7a0724ed60c990a6a767081402e93218d424c82047c6c90df502360468001011d4ec61a18248a75f1084019843aa52f068c94b45938b261bda9d6c7270f261d4a9d5c26f07894bfe97f8862a753454c9d3c7270ed54e9610286a304754e8e2c2876ea60f08140c88329260e02329d0c199214d4c8e9918462a73f21d42bf8238a73b004c010939b8d12154c22953998aaa04da9cbc29105060f129cad25d10dd4e4e009801f2723155c189813a8aff22bc41345798afe15e42f1538fa5c2231a9c6c79327171be42c9c6610ea516462c885d10b254e2603f9276a70f166c293858ea6bf108403484750ad64dec9af815aa70b1a242a992eea41b10a4906538380b6056c002808aa703)) (q (ReplayFast.packedGroup 6 0x55c8a647bb8b8a0e9442888ac82af0334033800500e612440ab80cd27e64f8a0abc0cd27f603340338005047645541978205019a06cc002849100e64fcc04f80f5207200ac02390a71f8603fc89c81db0842055c9b887bb0fe11f9e8a6907f224644bc0338005019a08eca08443b80e610e6353927c84931244039927684771244215858106a9001606691410492001423a914d22724e148a9877b0eea21cc8974005a29a00148978249019a10e47ab40058492050400291410d2a033472d877b0ef20dfc1b5914d22a620a49c291390a6e448c11d93a5087640e229bc86d22990926002907f04924f8a230d39526310926002818522820334021914d049211c423a9139270a15548a9877b225e4fcc00f813684930334002818522821a5472e8e590492448c11d912f0a6e45548ab841b08c20e441c982dd067e0f149ee91510d4a4faa124c0cd20fe4504106824910e223ac07a80ef0fce429c7e190050142076c06a80d7053e13cc981915084934504a078249225d236e34293c4919f0fe490d485191762142164c1db01ad0b16038820d26061aa416282c926c9118620b93cc84930334431915500e20834002818522821a54211846326f615a483f83410492090c354846122a120a606686710ce6454c9c29138800b453492d9141019a06bc00284750d7e44e49c2855522a64df43bd8775225e45548ab841b07220cfc414486380e2119a002d25b019a06bc8a08005224608ec89784390a6e45548ab841b07220cfc41486bb20fe033472c80ef200a429c0f281db145520a683f80cd1cb203bc80290a703ca076c50b46d990a620a229bc77522ae454c189841b072510e606681af008601bc084939122a61dd48aa83450b0a4a5a11dd29d0d2a108c3bd877904aa454c8aa91570aae1c9c9d6914f047641fc976882910a621dc46784630d8215a438a889f22a108ee94e80cd035e1a5403781090b0a08ec44f88f722a2231c9454005819a496c0d78043228201c429b907f000a44bc23393f522aa125c3ba913922a6155c189838f02760c9c07e935e800b14dc83f80cd00e2496c94e914108461dec3bc915322aa455c9c285572272503c43788f910c64eb48a786d9000a236c21c45378a6e44bc436c77922aa1ab42c2942a903f0954976423b840a108c40f886d0476118c193856902fd4df602192caa6d712b426f536584924d5e19a83c4a53b03343368673278149d620d8390a4b703347abc0f527c1236e06684bf01ea3f0a44fc6a50ed51e76341879c90e74e8c8aa4825808e125c9bb4537819a01c423391550eea454c0d9820d2282397472c8341048609241c783910d520f6c18083f522a20f14161900509e62a42230c29f02fa0764072900502b213cc438936d01b510ee01e8423104220a447c885310c621dc21c843b08c6118429b85350c22129c2e2889f0ae11fce106834b24e91b668a086ad214e08341248247064e0ae4a14900510e6076c46d87f302ad114e9c786c086174aac43740cd9eae114c12f912f019a017ca0e9140819b45347ab845304be44bc12b9123019a506c83f93811eae114c12b9123019a01fc357825f225e396472e9323082a1b6418581b107251b667ab845304ae448c066807f0d5e40e4a018f5708a6097c897825722460334a0d907f041a01fc35782470572401492d8327214e03fc01781db02ae4fb404340cda29a4a7481c91410d2a108c7ab847d019a15a4231887111d61f9c22982572246083412f912f03621b6483f834100f64a9c93882430d52076414f82b922a2401427980da8db33d5c9c091410d2a108c7ab847d019a15a4231887311b61fcc43688f70f9e114c12b9123104a01dc8028087000a1b62412d1410d2a108c7ab847d019a15a4231887311b61fcc43888eb0fce114c12b9123041a2094001800502b60c9c12482430d520a7c15c9151200a13cc06c529d9eae00bc9da8825a2821a542118f5708fa03342b4869308c51b669b990a6819b3d5c8a0847d08a6095c891820d04be44bc066834100f64a5c124824320721aa415c9429005e4544802886d10e213cc47b88eb0f9e1f9c36c8185010d1b667ab845304ae448c03d820d04be44bc1a082430572401417fc29f02fa076406d40cda29a3d5c83f938120fe033481c8f5708a6097c89786d903624e4c8a9801f04ae448c72e8e59104a155494e82ff06164a04a0b8a7b841a0d0c3568244904b3d5c229825f225e41fc06690390362450423e9139093e00cc53d88250ad6455236cd07f229a3d5c9c086d8a64708341248247066a4a0236ccf5708a6097c89780cd207206c48a0842308fa095c891846722aa4dec43988db0fe615ac1068a7b093e155402886d904860c9c0ad80fd026d1b668a08f5708a6095c89182b9057640148a884f3151503367ab9141005e062436c80cd104a4552066cf5708a6095c8918077200a062423e856b019920967ab847d08a6095c891820d04be44bc1a186ad048a1a4ca1446d99eae0624017914108fa108c22982572246097c897846722aa4dec349c86d11ee1f3c0434467841a4ec2229cf570d2611c4241847d227245048a6842908a6015c02e805b224641fc357936a88a73d5c3498483227210a48a6847d228211c436c855500a2114c327868922a6119c2c094168db33d5c34984832272453423e914108e2) (q (ReplayFast.packedGroup 6 0x28401c84bb271610840308cf3137626f44df80970122406458881db029e42943da87c310c221dc32147e5a6f601847df9035214644dc05080ff006a076c21184e901ae1f944dd92aaa63b4c74943539b80c23efc851913701421a540ed84e927274c649ea80d6a7234d3c9c084731f7e40d40e290a28f7b4db43de42f185e2401a9c7c0390d2a4a1c9bed39508c54c8630092838abe484e2ec84daa10f17f426d90798ba618e2230c039250e1a54230502380e24872639cfa120fa41ec34a84e900ca00e4230928685e34d3c00281cd19ea4204030914309d20bc2436c89110c90bc689d8fc521520b2401c886d250d07361788f9318e606bc0e64c73a00e0bc69908047085233d4002934f242606bc0d9938506424e0427489bd18e60244178901916224b4c0ed9022a033079c2e8928285e3406483c82f1210d408e81182f1215d4dee7d0937d20cd0c2e1859318a4274dec0d69212a71713a49c053838c32079a9c0cfc1214a071481b5213a42642a29bec1c520310b267e2908101420b229bdc005269e4c8467a937b00e248749a19365162242a40ed9080a6f700149a79321228613a45ca9371a2620954892536589da13a48a3535d8ab648329a7c07324fd4a0e0f281e707620ecc2e9811325054c86002934f00e64c829a7c00524fe4c829a1c1e5056e0fec121532b895a02b272bce531cae178a993c47920f94c8691881b308f24c8291bc3f9246d4c86918929d270a1dec8a452eda0ee076c84f52d3a0f2076c850525b89764b8a321d2e30c864c6267ad25b002e01bc00292d325da05ec0bf8cf526421fcc1a093272006487491d532789d2452c3bc912ca64307640218041008e00ac00281cb259b3e4c0e6cfe5038a3fb20e5c4e909ca13ac72a8fc1226e40dc89080a108424a1c102806310c21ed43f18103020203540e681cb05420a8c3dd4cf5a5da01bc92d801702fe05ec1fd8005008e01049668cf514ed4c763da886099eb001490485c70ba6186426d8cf519d207f485184bb1f494c0e43680d6a5db025c92d52cd80de4b32969c06f24fd4b3e92592a8a59b49fc962c47908fe44da960c06301ae4db441192b78d2e4c1a958d2a90ce600f4464925d27194ab634a9318a55319cc360529d88f244b294bc47920054a468a4877522954a3e23f9000a5174bf428b5289a24615fe2bf912ea4b7496c9bb90a8a50f12ec96b5145896612ec25e9137228a49ce3428450a4c711e4852525b80de4ddc04f81a101ea484a921d243113d4926084933302fe0fec922c619241148ee27484e7201148c623c9142a43b0aec90dc6a9048d484e81d81c51f8945ee30e85b2a2af1fb40084a6f94de07c451451558d5e11b2484c5ed0c451f5e91287d691ff1ab499548f983f24d3a47bc77f256d23ce3bf923a91d71a6c99048e98d924b4a471d17b22d123469229104819b10a406648c583624e42461c42326f522ee08593269173080c954418183320602457c77f258122b63c192cc8f231dfc3c8421d8406087210bc203042d086e101821a886b108421a4437884210da21ec421087908f6102823c846f081411b44638846118a11cc205047122ae3bf921c90bf1dfc924478d8efe1e3222fc42308bd119621184648f1f1dfc3c7481190be2042402c85f1009213e45d884e911322ec45c487f91762222429c8bb10fd1f0e42987c28fb3214c3ec47c1915e1f0243ac8af10e91fd645787f48fc322bc3f0487d91c621f241fc8f3107d1efe47f87be874b23fc1d2487991fe21e2392c9090e491b1e48486c6914b2424452484592122112448c8eb11211f7647c87dc8f6b23dc3da472591d21c92363c8d10d8d1936462864c9153230c32645c591521712453c8ab0b89229645285c4909f22b42e247bf914e17121d2c84f074900463df80108f7b1ef400847b58f6a00423e0c7c100211f0e3e18010a2a71e4c341938aa2a3198437c514f8d4601ac2749318a29b1a9c9b1415980ca05628a0c1b1272544e62cb935ca25f01ac9d2435588560d52192c42b064919ee10593428a531e1429442198cf60862891c06b26391e963c187a4a14f1854962507f84b64b3a81cc429255940161fb92b09cbb01f49444e5b88524a42138c07d250d044e0e08112841f083c1384247841a091a122c20d048912c621684b08c5307e4314422b841608aa114c20b045108961058224844f082c1134243841a090a227c429089d115621484548da71e1c36947a38f061e8a3d0c7830f411e7e3c1879e88db10ac23642e984220ba2298c42f0a61088e105822283cf06fc0f341ed837e07b20f2c1bf03c91e9e3c187a69cb30f64909445188521142226c42908991fce03d87f28a6f1aaca0040a9841e02a2234c07f24c50b1e214928e85871814918415780ca01ac7fe40cd89a21142002ce5b08d24504002806b224608340329005019a055c0378e591cba14dc89783410486039416382c324e60f147e1c38f07b60e4229bc15708d24504002806b0a6e448a7abc0290cba091a72dc46922820014035912302ae03340d38537225d21ce0ae802888d303340ab806f08564534248846890db1f8c43044698b0611a2428c0dd00510c1e18383c4905301c410682b9048d055e41480cd229a055c038907f00d21f9c8a04829819a45340ab8071000a1f9e357849124f9055e83f91230fce) (ReplayFast.packedGroup 6 0x5623e1d21d22b11eee1239081053e036a3b8c55b08a9144632c86f6882f0c3420b839289d7029c10740db80c2036a1aac1cd189603f40388471000a13ac90e80f526ca451c1aa8fc089d701c4238849119ea487407a91591f8a0d5638c8a6709760d52272c0fd00e2499206dc1db01b50b2625d815781ea3e4a07ec0fd1ffa07342388005200e124424b8697200640040ab82c901ea3e4c53384bb10c2219438892e11122448c91d84611ffe139428c861d262e403a272c6bb260e403c193927488c31de43bd8a3d20190b260d481af03663fac7f289bb1ffd072e438889110de497421a85110a6618742d740fd839a001407e81cb09d2019404e82c9224a4bb424b911f207603d47dd42c980ca001427481cd08e2453c438936d0592073424b8471000a453c438889126da21bc92e806509d2115c230867314ce03d47d08fa503b6035c001938d0a6616bc30e93830a2e1aec9448ab302961dc2232c4b925ad118683d80f527350b2685480f50591072e07e81cd000a312c0e5806308c2124472a90a520fa1f0c27284eb08ca076c03187ba8f8741f485281db000a40ec232c0f51f81118685491432102076c0398cf501ea40ec7e2435590da145207ec1cd08e2001444f80f501fa13a4032835508ca11847dd4465839a115c218849b00ca0014274842300de03d423882050d46453c437887110ee49749b686d9206a19cc64d80d701b6000c15292d7271a3f2425c85331f8e16bc9248f9b0a723f3c4748fca86ab0d548928497223d0d5603284e908ae108c03780f508e20814351914f10de21c443b936d0db20d5424b8fbf206a420a1aac9bd0f864dc207ec0fd03974484248912481fb312c2108431113e01bc238820500c632642488fc10d2e028401c8c9b06aa119481b80fd04aa072c0bf912d00860d1446292909933018c1028fc5228633d464d4c4b9896124464c4c4ba286122c89d489f88e206a40d3912526e244c43bd869700c61de48ad915d113e456447582a50e32450c11c848b0e22312c89d50838142035a83bc09d0399144e89192fd0a2540d692e8063040a07640bd817d266603f4193823d01964aac81a8fbf007a3e6a81aca67006a40d23ddc0a114ce0d544308107020a1f8c06a82a30542071c0e487ba86ab1084031820506a940ee050930314cd1f0e03781a701ea3f1405080d703b205ec99980fd207600d43e150678bfe1e7a81bc063040a0764069817b02fa03f419387c1104e08f27e1c68508a93ef619b817e80cf019c40f4cf589da49a43539158993710840508a670072326c4304cf38d4e49a264dc7e30f6a035c07e93fc9933125c89b4c4b918e4aa258ac14f255528f644f900a8fdf17f426c4465840a1fbc2328421226d119605080630d2e1fbc89b803908c926f68a191251f8a1fbe03180a109d2453c9448871064e4db40be81d901ad119653388610e221ed498380fd064e05fa1aac0a100724c720e6c4650fde01c48aa8355039a33d40028a3d013e010402189bd27012bd697e851494fb3ef4230912a94ef04ac0894a6780724a1a44fc727113d28f60389155013e011c0208c72937b13a44de8a76946728cc58a8145193528ce0a5814715e926f6679814b028e32644de8b1091e3052c23147ef8fde119667a8feb06aa073423288f1200e1aec51985b327062c5a519c14719fd23c635d88f0944315549ef47ef839a4d3c1aa8cf5000a03d451984e920fa394c89090a51f82076c2328255225a1fbc0c390372286010c9f99141228a452433886bb22f61464447925d0b6250842998435226d1fbe51087ef03ca08bc1fd8a6688cb11944de8a3c9467073407a934f06aa33d40028a7d00c2312c51992ed1f761a5405093929467001467a81cd06aa4d3c53e8b9501ea312c53b8061229e21bc438925d26da28cc7e180d7000602847d28fc5030e3e6c9f991410b6250847e58533273619c49c64fc386aa051c6794a3380c228cc06b80a11f4a063c7de4c4b80c242947e081db014229dc06b81870fc640dc8a1888d008645148bd851294fb073407a934f06aa33d4002907d20ee419c6398fa100ca453c02380a110e24db444880d7172a29f40fb85170a261c6c2599273210529f635d8a7c96ef145436084b3189528f651b8b99028e2aaa519d2d304aa4bb2232ca371732052c5bb435588ca48c40029297251e0d549c2900d0eea402a232c46500e245540e68005258a011c04f4823874e0d5a3dec7bd01b11dc650b9383147911969a78005272233d40e68a33253a1afc232472f8ba618f2232c1cd000a48c4962938519ea4c9c93181db01ea4e2c05084650a0a16cc9c18ab688cb4c9c93181db0d2e018496292c101ae0c9c197936d10e2208c11c82a50e5e11940a58a17270616ca397d14722961a947e1838f28421dc4397832294674e4412a932706524c9c931818f03b628cc4de8a16a72311e4890538b88f23f029bdc071013d48c6002934f2461073607a81cc93771a8c0348255103e1dec4dd88210e22402c92e88c7270a400401e92a90a024b5a966c3f703c9312e3368450984f13a45ca49bd87f607924ddc32925111f966258155184d0bc61718112839b0bc40d792cd19ea073417881af000a4e449a7937b0fca3f047d284e903b626f44df8b11012e024480c47e5800a33d40e682f1035e4e449a787e526f6)))) (q (q (ReplayFast.packedGroup 6 0x11c4242847d0906476c8e491e723660134268913b058e113c336864f0d124584299855504e247c4018905f21320bcc0c480ff09c6086a14bc29722c219d48f686911f820b2c26e9379119a1b0438c80f723b50b2e16591c90a8e3e4402d805d213245f48f385831181137626e8fc10a8e02247c8429789ba3f042a38f9101d6405402c808901d640542a38f9100b2012c8f687cf0e220a5c8be90a9854a117226ed1ed059647242a38f91006646cc01891610d1a44ec8ed8719005e417c01586911f8213748f88671226e1b0427688cd202a4de40528079011a443c94a818d215144ee243911ea26f00ac2a38f910062458401991b3005e417c26e91f10ce20b2c8e491ed0d223f0438c86c11196224428a84b3058e44ae24491e689bb1a342ad831908aa031411542cba3da1a447e085471f22115c02f84dd26324bec438802b006200cc017889122c246cc82f912b0d1a476c38c84530a2a0b2c33884b3094647c42ab845489bb13cc273901501da476a14bcf0b1e0e0a3411382970d1613748ca512d8aaa40e2895c5471f2200c4019916123661a3488f849323cd114e348871909ce114a890c05126b9447e02680cca15f4e3497185ef0a4a131443e88a6a153042484c50a5861e08a283ec2ef20f9428e8018fcaa1071a0497150038d3a00b4801507d8cfe086a83dc68124b541de34d8fcca07703cc8ed4fcd805a3f3281bc4ab0da540d616e8350a01f21ac3ec8088a01b00b404244e389c60492805c69d0471402603f9322a00f1a7402e9003854a022498282389fff0bac1c54feb8d363f3627392fa9f8347b47e0802b0026151c7c8825704be09748be919522c2014c027804b2366417c7f084831fd6472402f8fcd21320d04121829f0572405405093d69f9b151c7c881891f993fae33985471f22120c12e916104be465412b917d1e163c1c7f5941b0d5e405484c932300b206241458309010e08943e8868b24ba3f3e9d091f09f8347b42a38f911e163c1c7e08fe11f9e400c8b0825704be11f48be91951ffe4722801c54704ba3e427e7c5471f223f3c0c28f0b1e0e095c12f825d22fa46548b09001003e01ec84c818920be0c3c09a50019ffa4c8c3278229044e0bf41409281078a0cec1214fcf8a8e3e447858f071f9e472412b825f04ba45f48ca91611fff01fc35793231ffb0a2c18482229fd701e42a38f9104ae45f415c8fe58d5e091a7e7c5471f223f3634991db1f8e3f2e07990149f930a041e24fc7805a3efa349c69b00be00b4273869326313efe02c8fbe9f83151c7c88fc104ba45827e2c18d221d3f062a38f911f8a46547e0825722f93f162a3825f1f213f067858f07052f0a5c146822726a2193c32882fd26464a0400e8245041e0cec1e24fbf8d26056214bc309052d3eee3da87db0175114e22993189f4b00f4176821a8b8b225c2e24fa18d1608a27cdc2dd07f20d427c9c5c70b1d3956327927c9b77031420b4cf58262481a64dc1610225326603781a7013d31ce94688c90d81002e03087e327a2002c06a4c4b8ba218e23e2c86b0f8a086a14bc29704452dde9b9910e951713448ed48cfa77a091c11488cf044d29f63468228947b1a3411349bd851a089a447c41b23e9214610d91608a8f151c07a905f1033443c0e28fe08aa3011411145478086479c0d78547239201cc248809e8a8f479c077901500ca03e407a91db221e3f8427484790aa245f4811854702b247b22a8d1e701f2476c23c80ef202a13a407a8fe1221e01948a78547814221bc438925d26da035c0ed9099104a299c8d944e5a51a0d7c10d44e38fda206226ec77b23e111862388489091a46cc8ed87192551117634b82570471105e26e85cb09c50b2e34a8479263221c49708891118e2dda164c10910a24cca162c2cb243507369678a6682af15442a340fd8d5a4a8a06dc0db200e00140e680fd01b61394801907705923fac6dd8db900e211c434a81571ffe218c806856b1fda4d0c3ba900b201e105c162923b08ba2a2c0fb8b2882af036c0e6849720020014272900305923fac034847108c2402491d87190c86055a164c0db01fa01c43f9900d05921aa49de83410ef23ffa164c0db039a001407e84e5200641dc80384970fe64034038900924761c643bc8fff0682090c0be83fd2412171c2e99001000a03d416484db1a191176804923b0e324a2c22e428985121b342754643807212ec321488d8c461efc45946438a2a223c446925d25c2190a4ddc2dd06351f0e356824685cb0b94294435590ca299a17fc26f0cd5072e089802881b703f40e6800506aa036c0e584e900ca11c443190b10d3e4c64437925d2152125c8518a6701ea3e920e5c0db0f8606cc0e6849701fa218c002835509d201c4238921d01ea0bfc89f91631f9a19cc38c81590976072a17fc06509d2115c34f931910e24db417f9343118a31ca17fc34105fe090a3e1c0fd01b6218c002835509d201c48ae915f08361f0c8409343118b076c2b58b288f87069c9cf40db81fa036c85087790ef642c4a0690ae8f772bd498c40db839a03f403883550f76125c002847100ca13a422b80710d2a4c64438936d0f861ab43f98247053e036c07a8c728f87019427480f50d2a4c64437925d14fa1de489f8a671f991eee00284e908e244c43e1877902b2457443886ad0fe64db43dd489fa72a) (ReplayFast.packedGroup 6 0x479c34b855502023f842a38f91202a016434686cf0faa4f7c25984d1239211c48ed914f09d221c443b92fb0a264db43ec800301ae02340fb910e8fd713748be854704ae3e42080d1e7019e0144080935d23e219c426e917d0d2e151c7c88257202a016414b855527be193c328868d22c21fac410931f04711fae2a38f91005a4a3483e821b232a1c96175832d836204e2080c4dd22fa151c7c88257202a11c439587cf25c2479c249848923b6453c8e440cf89ba45f406791950a8e3e4480a805920be00bc1298197010a1f3c97087d1251a41fc8b081012366014c346832d23b612148a787252391040682f810123b60cb607b88188203033c8ca85471f22417c01784dd22fa094c80a8059032e02143e8925d251a41fc8b08a6702020cb47f047258ef647c48f3855309124f7a363c68d00a6089a196c7d1251a49742a38f91005e040c33684831629040e02582268203151c7c8905f005e13748be80cf232a094c80a8059032e02143e792e10fa21f74139828d1fc2028405d84b3097646cc1638471229e44ac8e440cfa0be479c26e917d0d2e151c7c8825706b200bc102901500b20a5c3818f091f8202243e887cf24ba1fac946871127a2117498382a105460c9c06791c916ee476c08080ff03120cb408191b309121b1c33686750ce245848a591f08d8f47d420d8fff0a8e3e44017821b024a458429984b58d1a3f2a081c4210ce64e3497185390a6a12d43be88ef0d8e1c943db4101a02a151c7c8802f00b213748be82571f8202243e7871108ba08141ac8697260e0a8c06791c9052e1a9c84c807d0b0649a2067c02f00b202243e792e10fa2108c97d846309e2033c95580ff0206040419988490ae12dde14b85471f221a9c246827126c642642b480ff03122dda7e0c5471f2200bc02c829708e2121423e91db23921a9c1389363213215a407f8189010a1f3c9e88b769e17186c9044b15962a3e948b0400b83b6002a467c68d00a6233a58ac66d0d1a1a2c7e791b2953701ec9534a8d951a13fc54d4a21913a15b2460c04d089d1f562448a208b0f161c93446cf8d1a014c22a464785021b3c107445fa632117c06b86471629138e019808a89bb0a5c15d83818e1e0a5e460917d052e1f5480a4297a3da3f04271838122c219d434882970d821c6481d429789ba426427182971fc247b43488fc10a8e3e4446693790e56405403a915b0a8e3e447e082971fc2138c8a148c18a8e3e448f68fc100ba138c14b8fe1200640541c091610cea44ec81d484b805a02223eac38122c219d426e909909c60a5c7f091ed1f82151c7c880590e5644ec3e791db25c205647e291c88e5700b4230c05901110e0626e909909c6151c7c882971fc200b47e08f0b1e0e23043e887d524ba212c7e691b30ce64e34299846122fa01ec851804f20be14e48f8868b070208943ac828b0cb61cac94082468703013c82f85471f223c2c78382eb043e0c4418a8305232a4a040cb824305ae0c9c1c050a3a28a47c4345914523e211848be84dd213201ec7858f0704520c5418292810486089c1a48fc888c347b4230871923b6138c14b8fe11f82151c7c8805d214545167e691b30ce6138c2a38f91052e3f8401688c10fa249749c6853323ce137484c85390ef6417c8ca81b102770424187813a9f9b47b4230871923b6479c8fa863709ba42647858f070d1a014c24982c727be133426385530af247c43bd85b303564652230d1e711824de446684e3052e3f848f686911f82151c7c892a90d8245148d9866d0ce2476c02991f11f9a154c8e4846127bd230626e909909c60a5c7f091ed0d223f042a38f911182015c8adc05d00be45f48e48fc523b61c640e691b323ce45662c1848922a93f16357827123cd230627185471f220a5c7f0802d1f82022226ec4e30a8e3e4414b8fe1005a3f0402d8fc5118245842a38f9100b6138c14b8fe123da1a447e087d126f2497446684dd23b63f3489d8a67239219b433891b323e2014c8f384610aa64f7a26ec4dd23cd452e0299146a293013c18c8fa0a28f0c44114514589c647b43488fc10d824aa43368671236647c424985531f97014c9ef44dd8f9e4b8438885471f22016c27182971fc23f048f680f3202a056480191c922fa137424692769183151c7c8805b09c60a5c7f091ed1f8219d489d91db118247248a287cf25c205647e551459f82138c2a38f91052e3f8402d802d1f8b3f140455143805a44fe4669379011144ee01686910e3244de99680889183479c24685471f22016c27182971fc200b47e080890f9e1c4426e84e3052e3f847e091ed0a8e3e4493e86af01e645f4801901489c7230484c913722c219d427151378a8e3e44460909900b60a5c7f08471090a476c23e91c923ce120c8d9802d1f823c2c783868d058e014c26384cd27be0b2c2aa905f0312021493f87cf0e221372460c5471f2212148ed847d239239748f344e3852e3f842a38f91005a3f0402d84e31f8a02122bbc4c7099a0b2a271c5471f22120c8d991e708fa472424291db08e20a5c7f0802d1f823c2c78387d10f9e4a34388821b09ba138c2bb82cb098e49f4327865923d515de266854d089a40e4344905f05e647c226ed1ed0a8e3e4403f807909b9138e2a38f9108fa4724238927e89bb45f48549014859715ec2bb85e2852f3f042a38f91052e)) (q (ReplayFast.packedGroup 6 0x8aa41fc5e9200a22ba3c5c16b03750bde39f83d70dc21e2c4808903107e20bc17b53338a3e4d1a996c6170b3e18e2993d23d1a0d4a5e2ff9296a63f1ab4122531d842a2e82982c5eb10bd4c0e1ee87a910314bb61ee925ea5a70f6c1c4841ca59f01dc12152c584c21b8c960c0b904f90ab613080d305594ade29b9155069d486e90d890085f70f3c10a837505f54a9e3438226981f0fc43828615094e034c6074fcf855a3f3c27b5143822a450a951c7a90f46497c94ec683105720ac37d52978f52497a948c5f50f1d4a3e3e38e58a50f203c156527580f6090a7ffc6870449203e40788388b7f17ec7ff43a1898a16fc30f42f7842a09e41d082f6a4c7089434586870f4d496e130827ca4931b9c2fa8790a47717d44575231894e1312914c6170c79486e44b853ea3eb08fc99a4837920e20da8f8c0ef015947b628f85fd0c7147ae06080bd0051479e16e831ea3b7147c06286f5213147362e984dea393136c8d9c68527bd468e914878ca32b1f3444c514b8e86452a7e2cfc5098145f625384c0a2970f4c8a5517b8d1211428b1c6a9048945869148fe0a2bf14ac089515d91321f3417d515b900a226247ac85d11e9453e30a80d303c1452e17c883f12021e328a2c5270b19450e39a831ea25708bc198510f898618fa851c4a709ed426683c84dea02304c418f5005920a222430f4fe18be2217a769c80d09ed34d630c920e9a5b0ff48084c3b8d564d8a261c2d50985303e7f084f697f704740e94b6591fa217a545d36926ed130e28f84fb09861ea46a38a8b1a412c562f8873d0f192a2e2fa8c1f115e240c43e8d2f0dce17d42538a8a906f1cf472c44c3962a0f6c28f84c30bf622b46908d47106e21261fb80f3248920de079851f098617ec58a83db115a1bf416980f71091130e28f82d3098617fc61d883701e603dc37e88491a8d20de07990048987147c69084fb0a4220dc28f8b151da62d9426185f50efe1bf45fd80f71a592fee5f28bfb1812305460784a70c221d8c22c8525283d34b637380b91fc5130e6968d051972307469a8d3d094e10cc2f786110ec61164292856d09862272424cb3f1a5e307c62e80d310912d9627d85210a3e20dc58a8ed31a8e34dc27d85210a3e185c31d859f18761cf45b29098898721e405c84c29da70f6c3d1925f0e8e1d3439a86d50df6113432c876d1da6185c31d859f2133341c6978d211a6e2a7c43dc4a70bde10cc260887b112e150608f85409da74d8c6838cbb1a5e348469b8d3f08661d8c22c91a2962b20dc65d85210a3e20dc58a85ff0f520f743d1925f0d061bec33086cb0cb21e0c3ac876d1ffe34bc6838d3f26c61d8c769505f88b24732769c4591da6417c31591c4a0bf18ec2a2c5450bc52c5628f8d21162a351a199c14b06652c566978c1f191a0f5c37385f5094e13ec39f8b150f2140ee16d884c9fff185c7ff5015879e17bc05c81d78246075a808c0e52489400e2d285fb0c753ffe2cb863a9fc320340f04fcf9076222a7e6c87d10013f2e355846a9f8b214c4824fc18d1608927d2c4b10bc53e66481887d09891fde3fe87f69f2f15842ae8f9580a249ca7c8c6830eaa198437b4f238aae1c02784c04f044530ee28f8d2096ef02e45664b658dce307a58ac90310fa2a2e05c84c4906f0fcc29080f3248a20dc447cb170d7e2ada41bc0f705a60b54079851f0a42223c31b8837162a2a2c67586bf17492c565a986bf17f52a2e05c8f94911f03dc16982d501f203cc28f8521106e223a477c6e71fc5223e7fd8f231f3207bc47780b916a6223c52648ef974a2a14447c25f070e4042428cc0901723432424c0b90dce3e5a41bc8371756034c5b24837906e034c35f8cf6906f1afc61d481f80fa49fa40cc3f3070e10723f5c1a12665151e022822689bb065c7d2881501190e3608582e8870301d49fb8182852f19d401887d10f9e4a3438888b9043611741e782610719000e001829705820e021c6c69700ba117498382db07da0b161d288370559040603c8438819f01dc16240038fd6033c40c80030362479a001c8190202151c7c8901500b2000c8d9803301121f3c38884dd22fa207c98383270ce62124447838c9093206408085471f22405402c8003236600cc04487d1251a033c175830f10a1207e26e869722f9206608085471f22405402c8003236600cc04487cf0e2213748be8819064e4ada40cc8ef103e212440c92091032033c08481010a8e3e4480a8059000646cc01980890f9e1c4426e917d052e186c0bf807d23921a8c5458238903f465408085471f22405402c8003236600cc04487cf0e22137440f917c91df465408085471f22405402c8003236600cc04487cf0e2213748be829711de4264194823715170a7c38748ef909223bc40c83fd070123be14b83f90e1d21268ca81010a8e3e4480a8059000646cc01980890f9e1c4426e917d1092207e40f90989093033c0d291e6905719843ac4819819e042408085471f22405402c8003236600cc04487cf25c213748be817902fa01f42b491c90d46118a080c5471f22000c24191b28007033c26e917d0a8e3e4480a80591e1204047f087eb23ce155400191610062144c0448471090a2a2c81c45138cea00c434b80590fa21f3c94687111172086c22e930705b60f3c15082a3109a20ac13e400389ba45f406780510fd6) (q (ReplayFast.packedGroup 6 0x22497d87d10f9e13c4277925d25c242bc9f641c780923b7c06684931dd904162ad93ea819b144c99380cd1ba201e40368aae819b4c9c28980cd1c1e01bc03e8aae819b25ac75985130026012476f8105117e35e4018802d1cc636a434680cc820b012476f810501f235e2082cb5f28722d7c73e820512d63acc289805700923b7c6a483ad0b9e06fc07b8e351b5206340ed80a1010a24cc3e887cf038e07140e492ab01aa37d408282a30542448442687a711f61e3c55c4b5fa64e144c03f8071155f3b2423e8d7892d74c9c45f84831af122fe02480f91dbd1f4e3ef87d2902b205483f45138a2636a40248edf01f235e471a932708fa120c7648eb3287e0144a24469f8d124ff2289c04901ee3b7a22fc8bf25b908de23b93188167154c3ac4049816636a407a80b31b520124026842912d6374411b8e631a9235e4018805908be4c04a168e7d2882144c044445f92d637446bc82371cc600c476484e908f6117c74c869f04ba4bea34fc69b0d461a7c77f8e7d1e0e0aec53d445f9af23b2423d896b1ba213a411b8e63006206fc12c92fb0d361a8c77f8e7d05762abc5af80cb08bd50b60e081c3041a01fc0144049846e398c7598681007e13ec2e785e109b225ac6e880b31b52070c07a8d79090201649808089147a1f44139925d251a031c9c6821b0092048c6fa5301846e09747314a3d8d0200fc98092dc92d702cc0758da8846f02cc6d484fb051a012c2f085cf0386031c51e84d882a3097ca1640b3846e3744a2580b3285e39f2059c96b1af208b4a1c944f041625ac6bc82371ba213ec2f085cf015e137c0e081c301664a5475984bb12aa00a402794491c6902ce016805d01121f3c97087110fa208142f085cf015e137c0df807900ea3b2470784230d4644bc231815502a22ab405992aaa89f25ac6bc802d046e3524731848504ba19d4a278e7d00ba44ec14b8088a89f08dca26cdd1285f0ae4a17544b92d651062428d78a823093c044496b846e03bc6e849158382070ca0842378382070c11b8d79289a39f44b584ed09d23bfc764842b0d4e01cc93e80990052082c731944104a2245471a4c7d85e614e463e496b846e35e44b580731d92024c4e6c479264d25ae11b8d7909f617842e780af09be07040e1896b1d6612ec4e6944a92d702bc1df81c1075a070ca0a9295139a0a7405c896aa89b08dc6bc84fb0bc2173c05784df0382070c1068071282a3acc81184bb1dfe13b4a25c9cf005238d40219449838a37d222fc2bb00b248747f2807b1d92383c21184e90322021c3e887cf25c21f8c22f544780f651161a08242a887451c114830f0ac108de04080c9015e13ec07d40d5840a1f8c3888239046e0354322814d0f69510604b809d287f197c93e543d837e50eea1d8b0503de29b2a1dc1fb03e22892a1cc2571cf950de00980e6a86b3aac993486d90da4b8aa19c1f3160550c633782570d8150be0e181bf171701dc0734ab5971607c455a542b84a20012a14c3cb0bda23e2a13c5f907b21e3a9edd0a724934814203522d89063aba766cdc71b8713b42748ecc9b6f11fc6e149378382070c9938099013a2444014491b9b6e364c7138e391c320284273869b00ca4f6a488c1bf1222246c0f78936922307ec4884931837e24c40fd92489fcb01fc7f24e65890a19d412e913a9bab17e49164dcb84ba39926e3c5e10bae173c2ee8dcb1baa139c6e3542586ae0e42a11c1c1273141de23d9076a84335b423c94031ae24f4c6ba4b5986522d628abd1570249507e0ed8d5aa83b3abc23a8ec48caf195432b8028a79f1a140238495279d4f0e9e18e20a82f198c32a851d0df531ce33a8c72a7b311e423f8ea693431a5403280a109d24f62498c1bf134224e44d289af03e613fc7164915837e24c40f78914a82b07040e18429008e00a2a09c92903de2502a08c20b008a00a26cdc1c10386501494a8d9a842f205410b540fa5fe10daa06c1c1009e0c3c0d88134a7fb124c9fe4d9b805a00cc6cd4bf197e207cc5605407a75237c2a02c031005a3652115c04f0455500e6b684751ad13aaea018483090a3aaaa01cd7108fe35a297cc05f25f24fb29f7c68527dd500624984cf27fb154c22653fb80ca4f629fbc05126914fbe267808ea7db017c23153eb863204f29f1c429085612829f0c685279d4f761a1876ca7ab07040df858302f54f4e3428493279f133c228465f8382070c32f4c3f854a30fa415c4b30a660bac415432b86562da29e6c1c1076a0eec0df817b030606ac1a753c7891a10e29e2c05b031202129e1c4751c4d4f0631b8522a01f403c97153b9a772014c0238d5ea77335a40228e50a6d30d049b453b78c1e4d729dac569064e016c0c493c6a76316041a853ad87d6101a456c60307c222b2467c6af00fe233a9d2c31104493f3605c81d49f3313fc2f480b903aa3f347cc53a38d0a1a0c2ae522da45a1e3a9d0c5ed17f505d60b88175005108ae18c822aa73710a421684d89f3317a491846e58e8e1d3433546dd8dca1b747cc539387f6186c0bb81e8a723196c3278758a7170fec0b281e4a703186c0b381e6a6e7186c0b381e8a6e30fec0b981e4a6cb201c313535d83be09fe403862284f709fc1cb827aa687183c58752499252249e0fc8912922324440fc8926a3ff46b42428f7e9f3347fc36048af8bea3e64924422b8d16) (ReplayFast.packedGroup 6 0x4c9c0e3820d282a13c49de87e5105303e412d93d900091f9603883b50776224c93241c7841a01c4a0a92772839046e0b681b8819b010400c811b00e211c42788041019a071c41485d70b9e03e43f241c7a85e20a40388471038e12642ce825b01b513c606680190fce408c74e84f1264e20a445f8e8d01f23a44273809d287922fe2158099285913c6038820d282a0ed41dd84f127ca499474a88938b064ec2414c07105a6026432f82468fcf0064020811a8fcb18e40e344f19d1a11d474444ef8d0e0a6c11341c7926e071c25bc1f103e626ba0e3c1bf02f324e40ff89408237046c12d82551c91046e72682511cd5033600c8e1d04b6046a00cc5d70bba00640d981a702f203341068467282a163c04e915509dd03360bc81c70856245400c81b30199072635f9326838f03bc00c809d0032069c2eb85dd036616340bc81c103864c9ca0e93cf252a071c06d41798122006208dc0411c2d03b615284f30fca2b6200cc019038206fc02080ed1bfe01bc0bd8179068a0d0407a8e491b2a03e4002811b27aa397a08dc5690bc2175c2e785dd1cae162c23c806b104a4e3c72840ed81da0064038806f04a23802076c11b003217842eb85cf0bba03d425b84f10fce0d141a088290b16209407684990b3a136c23880990a26195c37d82d5126224da076d32701f207240764829803212dc27887e706824f540e347e78bae17741288e0108ce16543f3858e89e307042eb85dd037e05e41288e0108ce4f942ca44b781ea07040df817b1b220944700902308ce3844709869924ca0834a0a8e07204638447048475264e12dc41482471b6a0a7c05084f327f512de04c865e8237010400c81c1037e37f403781790682046a020c0450169006625b802b008e0114020804300321964364889304e61bbc37684f11b26385c710868101f238b445f821d103621a453348bf9bc20bac1798f911c7913c607c80130082010c0238099264e03bc16a927d287a371c2788dc3117d224e25b891101f201040218045008e246c04c80ef1125244625b80410086011402380f90bc2173c26d86fd075a0eec2ee8d931c2e38846f08e2d097639143c983230aca31f471e4019896e00642f080470b9e010402180f909b601141d683bb1222199248dc5e1075a175c2e783bb09b618f4488c41b0dfa0e4c3c98322912717842e784db264e13c40c38893117f07146d04893837e36dc0ed8a290a12288a278cde708fe37b200cc4b7002601040218045008e17842eb85cf01f2026416a84db0032193c37b88930f2618f41c98391115a16d42788467019913c60a083b5077613c2449c3ad07764c32278c3570d5e13bea0e9326803312dc0218045075a0eec00c8683261903360668e7880330eb41dd86f7261a006400d86e5072512de0a085e10b9e03e405a80ef096e027c07a865f0a2613bc44984db0cae1bec16881c30382027c32f85cf1126091c45f80290bae13c424886391222046e08d8e1689e3197c12385130cae17842e784db0dee027c23881c1075a175c1dd9341072613c449b863d0eb61e4c09b8322917f11c4215934109e250f46e38dc301da001232bc1c10386195a449c5d70b9e177424b94150916163431c820d01b6244408d44ef8282175c2ee81bf05a60b5420d82470cca4b7c24b94150916163406d934101da046c27781db1b8624ea332c3ad0b9e1bf437d86830f45144e0e081c30cc6199401444f1923638b2277c2511b7912de0398071016a03e42f085d70b9e177404984b7000a273472b44b781da4c9c0e4c25108f239c20e3c2511cf1046e1288e1881db094473a40cd84a2397a05ac28f254d012606680491dbe13c40e38eb301da398c340803f040610840668471009235240e48ec900be12dc3e887cf24ba4a34970938d25c617bc34a825d25f6118c51e821b0c22129c2928741114a42bc44980b50a7e046c95544b783923b2402f81c71d6603b4731803f019a11c412e80888393033402481c91dbd03b606680491dbe13bc076804f1bea01146bc804b1b5200ac0e38eb3019a11c40248edf1a920eb42e7805f1dda19cc34a851327524e349718f030a6617bc29a84b70d1622fc3e792e1046e4fb430888a5116225ac4618f070e4e1d643a9821f0622497c74c86370172097c30f8b5092d73524076804f1bea071c75980cd1dda19cc01584710a264e3429a92e30bde012c6d484b7008a35e434a88bf0f9e4b849f6805f046e18443df889d0ad2004c0e081bf1c1e15c40bd81ab0ef23a6245fc0cd01da01146bc805f009e37d40158471037e0224043943904be06140c48e9926d2383a289c0cd0d2a03b40228d7900be013c6fa802b002611c40e081bf10c221ac97087d927da15a40438185031205ec70740ed80923b7c06680ed09e335e424c8eec81db03340248edf01da13be76481c9891a3bb2076c1c71d6600cc04080cd08e2115c25080ed2872097c74c940d1bea072477f82a31e064ea443092e102b25132151c68b228d07260e38eb3243a1aa415d807b048a29ec7078327000603fc0c4935e81db1a540e38eb3006619cc06684711a9203b40e4872b25f61f443e7937909e213bc279925d25c223349c692e327da1b042f78525114a2374024871c8393012476f80f31ba103b60248edf1b5207240768dd08393071c75980cd08e201246a4805f0066))))) (q (q (q (ReplayFast.packedGroup 6 0x49f23ddc7791b12195c6b247258092144c6c08685099e4ff46ba4513803211c402488db1a96144c02880cd819a354a336c46d0eea2502289c01908e2012446d8d4b085224446be8691001650848d987e71ae21c646ba85551aa600d40478d53285a358439a81c1075a0eec0e18d5f06460bcc4c5821b0052204c02b80790e2224ea00cc9111afa1a4400580490382070c0df80191ae21c6442887bb1b0219c436088c911964a3444887251ad210a4342882b1abe27ac6a480290a26250c37d866d03e6356a4f5c7190d221b0446387110026015c2298d6d285a01e46b0893b8d86353a415c08f00911c9600587190d2219c436088cb1122232492e885103861c940e68d5f1a962d7c06384b301d614542768d4e8f7735f43488d710e32214400587bb1ad207349548d4b11924974946893b1056357a49dc1c30456012c6a980c7007a12cc96b482b8ce60124341800b007e4b5c9c6882b04351eee6ba80490d0635f43488d710e32214400585530f762e72428c00b00920a3c56a8c731abd1eee2148d711afa07040e184891ada139c4f588510966110c01480570f75214622a8851009a352a336c4b30a3100664888d7d00322b5440992e1127500664888d7d0cda002c0248ccb24ba2bd437e8d75003236043389327092635a43928d5f16be089a00cc01900912d7e015804f16bd3526015805104360bcc6a94af5899e2bd2336c00b009219b434286870d0635a46af8d810e4a332e437893b9aea4c9c24680f31ada05646a74725807e24ec6a9925d251a4e3483e821b1aea14cc3928d6498fb160c9e64b5fa752354a5a8c77511d2360257acd690966134c41480391a952b56005804904e60a541478d4b1abe00dc45c4aaf80ea039a53dd41f15a928a60f88cca922b1a0448a496b8d0200fc49d49418b02361248ac03f122923ae03588ea92774ea417987c4926f006437c4931807e1a0496e4915a5c6493c96e4911a4f2012226ec68109b922fe40993d102b5224e27492fa905319cc97147e7890e4f823f2d2670f1d13be02584ee8caf1e4c278c41b0f59076e02780b4811f014c05a40198f263622005c049001600640478d7504ae39e2047c04903b61a1c147808f274a002c05a8053009e00ac00c84f1285e35d47058dcf00b23abc6f88ef3245a06249dd940683b700640ed800b1ae913c60e085d70bba06fc03d87f30682506c2c5818283b7002c12e8e5e811f0064005808f1ae903360e28d5a811f097c74a400b8032002c066942f011d03362788d6104aa3592047c08f019a02d4025801901f50336005801903b603346b241db8016097c3f3400b8cae0a540058013016a023c00c81da8caf002c00980b5011e006432b84b3038e01fc03b88c51052372c48888930fca097400247e589e611ec3f248299ae2353c6be8d6d28423b343f2c1590e322bd232bc00b002602d404780190386031c0edc1c701af01dc07d400b811e00640e083ad076a173c1dd81c301ae002c05a828f00964a549d281db0df61bf432c87a3083603eca17865724fa49a42d085830b025092332c0e701f5002e0478019038e002c1238fe50cbe00640e3942f01f61994026849e8017023c00c81c7285e035c168800b0cb2197c37d80c301f5002e1698019038e023ca1783ad0776002c07d87b10f5a1e4c33285a90b3a0e4c9348323093e0144a1146658032236ca1a400b8032071c047942f041a07040e1800b085200a402680fa801700640e3820d011e07040e1800b005210ac32bc49f2869002e00c81c7277a0c9c54d82d105a60a7c90e808f285e035c1d685cf0056076c37d86fd0cc21e8c9e5943508e2127c93485690b42195c41488bf1bbe016c04387cf27a2002c0ad80ff1b65195e6b88d5b1a9e35f4276943c81af023c00c864f0ca21a14343865703b6071c12380d705a219920e3c7e5038d076e2f085cf0186136a06bc2d3286a127c3d8859d24d1023e06b891503921474290808f0fca076c3278651048e0b4c16887b10cc9076e48a81c901ae023c3f2801904be1f9c290851d092603dc1d685cf03b60b4416a82470cb6196432f86f700aa4f2c48dc7b10f45076e48a81c901ae023c3f2801904be1f9c10685210a3a124c07b81c1075a173c0e194170df61bf401486610cb201549e582470f460b4c3d8408f8392148428e848d08e2245406b80f301ee0eb42e78687051e023c37d86fd0cb2076c9d293170f45076e6cd84f1048e0a7c169825f1d1a3a746e0805f03b5245606b8013016a24543f2807f264e11f4449491581ae03dc00980b5280a03cc238848d0fca01ec4498829117e06344628dcb1f7e244612e8db8918b1aa415d9340917f09746ff489384ba394a0edc4f31f7e4f5c0c280a1287a364a06bc0f301ee00646ad8d4b1a9e02840e48471091a14746b680651126357c06682511aca358406b807b03b60a7c15d93d71af9076e00c8d571ada175c2ee81bf14f636142ca88c509e635f4354934081af019490e8d7d09e605649eb8871053e4db412180d70682076c6ab489380ca006434380b5051e004c04786fb1afa19649eb829f054a091c6b044f184be13c2414c25d1c2d1f9e12e8e4c8fcb095c12e8e4889e3095c73541c79ac209446af40cd84b6097c6af4019808213c406693270fce0834038941500321abc4144019808200643f38071019a) (ReplayFast.packedGroup 6 0x9648944e9984b6427a1b3c22f06ce3d7a74ac07700f63fa2748c06f02fd3a3603893bc9d130da485a426787fa099a73ec5650ac6149c2d94e79828207a273ac5f5097a1e3a738c0130485164698f8469048601ec2c84e6b84a23d72729c1151ca5398e16f81090635397e1e6878c9caf1dcc7234e53815e073a728c131064135e61ef8d790635046e1c2811a827f489409f42798daa1e4c13c8213063923661d9829c8e0f23643834e4d835607a2724c37b081508461088dd09c7b1e3c91f87a49c6b171c8e64e198f0e09ac1e2487382c621ca70bd20503b938462fc83d91c22074a709c5a10375384691f8e58900320bc4004e0f80f6091a705c753063d382692c86ea9c0f48ac2044da18c023682700d205081137fe90281de9beb14e49584df182ea07a26f6c3b907560efc17f4de7824e00a26f0c1e9244e05fa6efc73d2231281e18e831f009e089a502ca05140e19aa6e8c2df0051373e12689149b97429c1f892869b8f23f43c84dc3895612b41074dc184da0b326decfef04a23fb217fd23305fe0f126dcc8fd0f7536de915840a9b6b35e41914db3a85645da6d4c3df05fa3f226d3c04d08a9369603882429b4310fc26c4d9b85fa0f126cac26b206d364e72c81150e6a158a6c8c3fb078926f602589bc9b0b055430981dc9277217449d4d818dbe4a421bcc379081535e61dc829c9aeb0c0c14e473b8e764b526b8c4852275190e239864283b711e40ed4d6d8d2e50c26b4c3d51f3135962ff91da9ac31abc8044a5580ca4f5a229c47908a5073623f81cc8cff017452a44d38cfe134a6afc4fb1d9908de02f82369ab707f49d04d57805e4f1217bc37505ed144e289940297f70f445fd469388f61a4a6a9c05d2151353e01b907a9a97043c7de4d4987aa29ea3d2c3d90f4933c601f9082999701f49ea4cb18d164e9263ec03d2751161e35385868fd701bc3f540fd8b0a03f23eac0510fa931ce03e9158918701a44614b5f87ee49125acd1910eea1de48c746c38d121b0a5a8c3dd252d2d3603f91548cf7014c33d4af587ee4dca56ac5e90a1a189253dc5f71f9927ae30c85a50c75262e2fb840724563f324acc5ed07a207f431188872741250e1ec85f90ffa23f40e991431cb11b7637186dc9283182c484493b86fa102a49bcda71b4a178a488d2b503b9232e050803522ad2146309814703b920ae0b283fb06991eee1e68b148f4b17e40ea47718dea1e92392c7731dd5135626484d50bc5117602e845c8d8701443b846b7807e1a049c645938d06164a336c7930cbf18dc3d5451388fa120c75344d385e6086a194c6852801076e0358452819b139c891401983b6012406680132842006432c864f0d1e0ca433886b71b02214449b432983b601240668013284235b400c865d00160ca42698d7113d635f43528d8516a23622194c0570d1e208443788c92632118c360866d1afa13cc3828d4f047201dc6b040cd83b6006432f83292806013402880cd1a950ca600c832903b635b4289868f0016134c410886f2632118c33680f31afa13cc6a7466d8d521a946b08d850ec644ba269c0190cb2193c024925d251a2bd456a86fa865335c40ed8d6d08f2144c00c865f0652134a289c06b00ca3584a178d4e8653070c0df84e709d235f41948d4e89a700ac0ed8d6d00321964327868f0016012498c886f24ba4a3456a86fb096620a46b493b900a2110c22386750436354c0918cf086530b0407341db8032076c3538d7d076a1aac6c286af1ac20efc1dd807900fa353c1668d5706ae09c6152832f185d076e00c86ab0d5e076c63e8d7483b7006432f802b0d4e35f41da86ab1b0a1abc6b086590c9e002c02483bb1aae0d5c197937f104249749468ad50df612cc0ed8d4f01e635c438c92d71ad24ee402884470cea086c6a981231961076e6b0832f1afa0efc1da81bf01920a941668a7a803324446be801908e2144c6b48eab280610841928d751a9e09c46ab81db1abe080c01f83290cda134c23685810e4a3612269c0610d22002c02481c3002601fc8a08d611aa60a9407f823910424a349558ad50142352c26980c68cdb006428994031d5635d41388d5708e20c946a789111afa002c1df83b507763594336807f1ac20b341a682a516b119b66b285130032500c6ba847108da16043bc8d8486533604194877b1ac90ca66c085131ad2076c6af803f003211c47559403064a353c6ba82711aae018433989111afa1a4400581c1065206c43dd86c30cda04d2361c42b05d604cc10d942d1026358438886c28f77070409b866d802619b2194cd811abe35a41d685cf077617746a98565064614e41798b6e83b7006423885131d56500c1928d4f1ad235d41388d5700c219cc210800b0092173c2ee828f065236040ed940d016a13bc6a985650056352c29c80ff01422d344ac87b50172218421e41db865201241478687075a0eec0ed831f04490ca6024828f0d0e006428994031d5635d41388d5708e224446be869100160ed41dd822b1aa60ca423685690b024e946b2835126c24f946b047258f760122194c0190a26500c7558d7504e2355c23883251a9e24446be83bf076a0eec009807f054635841668d65069a0a9419486b91855144e00c84710382070c28986750ce2357c6c09295273a35d2289c01908e2144c6c087251ae211e46b68d75273a)) (q (ReplayFast.packedGroup 6 0x52961b292d6a947047c0fe8f03110e2502a50c61907ee07a29b0c0330cf24e322b3c31126c101be03780430acd3a7674e8253049a3d72a08c03128214c4e14686c6a3a71a8c9894fd781f203d400291d304323f5aa4fd0a1216a093c7a0421d807e0872a4ed1fd03fe381aa4dc60109c152662fd855ca92f17642e5855ca92b185c8a2549380e2091a9a0c01f268151461ed9451083952463718b549be30fdc6f8548f828a0fbc13f548d8f521e8a903c5fb0b2e481aa04c5f90c3e494c72c53a3a7461bdc3c39408a0230b741c29010a9171f1c72f54898e3a521e47088b6a90b101c95d8626a9070d6c2025481842a0012a3fc61d0f6151f6378874b0f4d3b4e0698ed2a8f718743d887709b97034c6e5521b9fc21d0c90d547987a2074a7afc6131ebd29de1e58a76a8c707d4a3153e187de4f824f5c5fb13d5134e01d84d29ab70f446ad458780fa161a14bc257052d4a8e2ff92a281ab018406a42c980ea0b223f2c5eb0fc94ade03e92b6a8cf0f2ca33547783e607f4489547583fa28baa39c58328b951c61f483e7185d51be0fb89389ef711fc7bd546d87ae1e32a35c3d503a929de1ea8a76a8d3007400980c69eaf08347ab546794760752296c1270a5951963448454a47f48fc91d546387d62142a30c4890b65517e1ff83c4a8bb01f4236545b8d5e19aa6d3c4d71b4d1fce3f9858aa8b30f3495f4f699ed211d47b550bba176113aa2bc3cb257d50bea178564a8ab0f540e9545387c21e9aa28c3b1074e0c72a27c6272576102aa26c4bf1f5d512e2d384a2a893127c21484410cd529de1ec8bf48a5714ac53b452985c214a2a20c483234d36460df8d90a87f12d41468416a87b10bc333865d0eda1652705c3cb03a9326e64d8f7b08ea3e0a64dc47d0906467a620c5e90bce3102296c52d193514be2978e0aa8730b1c22690390d120c82a1ac051064142ee02990ba93170f544c546e587c21b943d3543387964eb2a18c14104fd50be1638320a85b030c0144a7785be29daa15c6870a8d326e16f8c9aa4670fac2044fc9861e48ca294c7490a51153e7e490a08a8b153c2a2542383fe508aa12c8950a75508e0f98aa8a8431ff46a4541fa37611f47c3541d83fe50caa0bc1f303fe07f450f54158d0a11326d3c6851b4d379e0218de7013d5036096805484ff183c13f81dc9bff0fac6ff4d9b8612366a88ec60b0c453d560db830f03753d4e88e8f5504a209747a9511d84be09547a94f559eaa095c88e5101a202094412e8f60a2033d6412b9124a1770f7c02680511b6935c67d890f5220642ec8808f490cde01746b8540787720eac191540585be5012947c73d251d50160938112a4670b1c18885629ba348cc6e883c4a807485c20554018cb6193c3a948078c4a201c0ef512b87da44aa9aec60f07d64d72705d18f1c154ff64448626a7f7182c2b648af8dce0f5c45753eb803e004c09e53e18c2605540f053d99a9248ac91353d78cce19543ac4a7b81721b8c53d42a984c20aa2976c6c71ffe4d4420b400b8b9e4bb400553d5828e486442853cf8d724c9a3aac68b0ea9075e1e885f303ad4f361218da500f606d26f8c61b1be10be61e382f8a7970f1c20453c5879a1e3a396c6ab0e594eee13083cf07491dc61f18770a7730f8c1e24eb387a23aca9d8c6870ded4eae2238054a0770fb481d53a9827240929d2d37f247e3f829d0c36f14762fea976c6d525d948e6091874105f142be1fd90ae94f7496c4008a7aa3eb47d43ff4eb3a472215c415c371080d0abe9c581651d6620aa155c2af073a0aaa9c7d26b0bb24b229bfc3d10be6048c0e9514b8bf2048c8a54d8587de36129b6c64f0ea94da63fe81d294fb014c53e536180963e8213ec3c904f94d7e3b19220a683004c09b531f87c2281c3d35293a5964a4a98bc3e10e9e180c3d3530d8c021384980c5d90ac94b7e40288a2a5bb4a4c022831a9b8319743528dc100513d9e12a8f66a5af0f9c20152b58b32149c935c43f24d54a5e34186f88443088419052938636463c11352918d0e1be2943c7872755239e41988e6a4ef149c2cc8601087e1572933c6590df149960b9816f00513cfe30092929e7b3cfc1288f3ca48f1b543d0522d8e6e1eda393c727248e1d4a199c7630665489e1e48408a433202c8fac7f90335275e4eb89d90051476e1bf819ea39b463c081831aa32323f458a518f86361a2c18f4d9185ba36428bbc2611b9545662fa86df0f21281e18e8687140d455e1eb8b149b87370c1e25155900209f28a3c61b03d9450e90b84088a8317cc2a05141897233c289dc11f106d42be30d817703d942a6355876c9b971c146e54f5f8ec614940aa85709d673acc1a84f539ebe096c7a94eed9dda1f0c1a850838bb617342af4eab9d563d0412b90b4a0f71ec445650378ec6402629289118c2624427f6c7b124bd1fde3fb819e9f9b17cc7e64fe98be60f2c7e6c11f03a53f2612890b49f7b05a48fa4f99823e488a7c8c65d0cc61c227c0c3f708393c1e00e82429e070f6490c4eff845e430a779c4751f013bb616e834c9c7b0f642fc8e3c9dbf07a403a920885b30b641d24e6b9cd63d9a766cea504b639a2764cea504be362a759c6ad00ee091a41bc3d92432201441b4eaf9d5e0964129909e9d5f3cfc1268f3c9d57095412f8f3e9d4f1eac20e4e89845e3a2274ed1711ece) (q (ReplayFast.packedGroup 6 0x3814751c77b1d2d381607e806b1c0750043bd8ea48cdb09c499340fd81fa19cc33794af1d623ad43368ec09bcb017c017819701151c2e2ef85d50b9a176ca6994fe81fb543403582710f0a1e0c385868b229203f4a0087530a663b047528dfb007a4e3443587d91bca380c6c54de580be539207ed1490d161a5403594dd04e21e143c18d591d463a2c6f2803d0ea614cc9c6886125c2474c07e940b1c0a15a40348462a3a71a5422b8271076e0ef4a5e8e6d08c6095c2b48d670ede544c1a64d5984e2097c12a8d591ac6380e24c93269ab3452434582710f0e1e143c1820b01f2361c6aa80fd0d5a1d4ca058d590cd616642cd818b123d01ae99494e900d61c2ea008f1a80d74ca4a6e806b0db3500478e438f8f0a1ab49ee406ba65209c43c3878528020e3c34a950b0ed61db42b48585064e0d0c701806b2a2e474c3858877053e1b62701ce6f1bc6380c63e806926f9542e99494010d5a3a1c35286ad265253a41389401071e545c193876f0ad2542c8e95517a65253a4a00951900d609c4a8b92ad2a17542c4375519aa162082a8bc06b265253a4a578695280209c411e95192a2e2324a85d25d2a1554663828f14aa2f544424c94fd1e290e3e13890a5061e06c4327838f068603e46c58e8704ae15faa88d5110d814ca6a6e845704e21e142ea85cd0bb63ac477c869529d2157477a95171be64294327876b26521db2a8bc4570f0a176c2ea88ff1cf601ac63e853910c21c44970912323a615a4921876f1de20c9c11e87051a6d1d0e5cf8b970e862db2a7fceef137a53faa86cef529f31a2ca7c54ddaa1a5374a84c77528025422a8ac7872635544e022849926ed54466c5950f84ae3a1aa86c75d2a0253a4a62550b9e363b04a798dfaa14b013c8525509a9d23bd2a83c77529f23bd2a82ce9b04be35eaa6ec75d29ba5312a81d4011e1954063ba8f1aa767094c9d954f98f0a1e0c8a494f8a9ff12fc49b54fd99f21c1468354fb8f56362aa7cd0830ea553de76d94018c6e3b5e3c187aa9abb177c2e684db09de1362138d40104e211c41d794d114fa12d46ae94f708fa3b1c2a9859b1da240443b78ed6a9ef53441d78d770aa6166c6c190110ede53be3ba8d86a9a353446b784751ad54bd697a8d7308fa3b0a6aec27128024bd423885d5076e53bc23e84751ad635cc36382c70a3e03cc16a8d5d241229baa77c27128024bd423885d5076e35bc76184831d521b1c163851f01e60b549048a6f1c55533632f82c6a80303e413894010d1a5302a00c271008203e402284710bbe1734113828d09be0b1ca604b7d81f25302138c4710782177c2e683bd0bb6082c215827116fa0114039804101f203d407784df015a0b1c01494cd26ee4fd4089465f8bbe1734047931309bd09c613884850f065354a5b94ef0ef21dd4a0094e91dce3bd432f8f1aa9df1754215820b0b9a1e1c2ef83c30d1a1cb43c18ef91dd2197c78e54d58f0a3ac48f894ef1d7947c63bc87751d1653a475c4e558d8a1c543754b7d841609c46b5868d0baa10ac2e687870bbe0f0c3968d8708e212d46bb85530eea360a138c42b0f0e0f042ef8785078617541db85cd077a082c2418e5511a61cb433586a716fa01f403c80731ab20d5c1668d511ac6361c1388d7e96fb120c1058e5511a611c423f91f11ac61e143c3842b0cd61a9c6bf85d50b9a177c1e1872d1b0e35cc6bb83b7077a39746ac8357065e535435f8b7ca3e3082c21583c10bbe0ef42ed8045044e47c407c8edc9cab120c238864c8e431dec749464d8d161a1c327867308420c9472a805700fa01fc0398d591ac635dc6bd8d831aa21a5ca6b8d7f0d8a0a9432694f51b0d19361028721065e193436cc6d9047947c69bb93f5022600a48f591f0903b1e14355881c9d43538474b4df59d163a846f2871b1be9516e019846491a71e1c3c2842b28b51cee469873b0dd1502e3c2940a8277013c09d4e859cf653a474194f50eea3a12a7ac78529dd42a63c290a8a9e711d463e54f1a9d2360aa77c6ab0b021daa14dc7870f06000c6d7829b25214ebe3398483275d53b63ba80029daf1dd476b4f138eea3c4a0a1c143255553a63c2878329d153ae3c287831dae1dd476894e986221d522bfc7850ed61db42b483270afe474aa73c109034a05faa72c19709c5538e3c385df078617542e68ebd1d5210ac39654e18ef63bd2a6fc1971be504160298104a9771de400154018f061dd4a5d8ea10aa65002a6ec7830cbe52eaa6dc4bf25c553662a98752a9a71e1c3c194d2a9af1e1c98a54d58f0e1e0c38a8d7b29a70a3c94844e38906138aa68c47d09063aa2a67cec108ee362aa66ceb108fe3b72a65c5570ea552cea598ea30ef63c5aa59c7792965532677494c78ef23a4a584c7791d1529bea0b8a6f03de07ec58454c59d4a1de478e54c38b06207aa60d4c108f211fc75454c19d8611d475654b1a9623a5aa5fc68b0ea552f6747806b1cd952ee3bc8e96a973193c3b554b78f0e1e1410584290d1a19aaa5ac77b1e0952ce3ba8ea0a9631de477c54af8ce619c475c486d896a146c3674519897219e44368518a91b0f74a4652d3826e4b4c09e53198a1a1b7c3f2400188e612e433c931900024b8a909c60124261592a56c30f26a13cf679e825d04ae427aa55c11f23ea3f32a54c3eb0c1e4afa8bbc0d322ed529e1eb86e10fc9) (ReplayFast.packedGroup 6 0x3f4a6b8f1528023bc2196c0fd06861c8407c8691065a1c5432686d924ba1dcc385848d0cd91c2e196866f00d609c41058e9704be1b0446387110e163ae434588d329c64ecc737470b84e200cc4148ef50d161c2a3b9c0fd06863a8c07e83431c051b6634887150cde09c446486c11ada097c7369389091a3a5a326c32d0cde09c46b3864d11921b043bd87791b0635646bb464d9ad60cb4337827124ba38146a6864d13790d0e39080f9065a1c5433782710db22324463925d0e2253a41a187731ad6360c7028c7d1a9a218c6aa4773a9d24974196866f04e21dcc6a98e6f1d06381463e8d971bc6218e14694ac8ee70cb492e86910d8a19bc1388863040a095c02e9307064e1dca431ce6f1b7e38140758d968ee74974196866f04e21dcca7490a91d7a3c5c21093610e724b5236cc42b065a09c43c385df078617542e6820b0ee61b6439694f5071e39ec6b6864d29a91dcea7495092a011b6636c8ef88e4303e419687150cde01ac1388ea91ade1c843b9925d119235b4739838f29d51dce1388e051b3e0a342b393511da20c3c63e8dea8e431a4438a866f04e23a3c12f92a91192233492e93791c0a367c0758dc900b238ac0cc84e2868717542ed86af27ca01fca0d834324fa49a4246858e8c9b35dc246864c865b534c1968eee88cf3c143ba94f500050cb6a699502859f47c4a7140fd80d63b0c07e806b1d8610ac3c385df078617542e6820b0d161cb4a7494c881fb3b9c3ba8ee929ea3b72035c06b1aba03f419682cf08ce3b9c6cc87730e42368c0259351044e218c1878def29e62184970827101d637340ac92411dc9218e749825f01ea35ca390c06b1aba03f419682cf08ce3b9c6cc87731dc21a54211827110c63c24187872090c719cc7028869097e3b9c2e687830bb637bc2b285391802274468b86db0e6e22a23b9c273065a01ac167867304e23b843b98ee50d8a1c541468da3097e38247024773859e01ac3b9828d1b451dce167806b1dc209cc196867301fa09c43c38039097e3814432931b0fbe39dc12b8d7301de1d0c6e644678ce609c43c3868b1b3226f47708da3097e381443288d50ee609cc72a8ee5263639dc12b825508cd1dce345822719620114749825f1ae5119e6b992af1d250b3e233832d059e12e425d806b1aba36646d5924113790b3e0358d5d08ae09c44318ceb093e03bc035845704e235744318ceb093e011423387830e1e490468689bd044e13a41678d8d0f5a1dca431c4672a2a01ac6ae8d9901fa1e0c38d8e7f1e1a09542788e9a8ee71e1c233931b065a0194533925d11920cb4339869504e2377407795108c8735746cc406580ca13a43214743814202ea233c32d08ce01ac6ae8d991e0212e422b82710e36343467584e9093e03bc6eb446780d6357427387191a1a01ac6ae832d08ae139c13884671b321c6467b849f097603d46d5446789721c5c686432d80d63ab407e8d5d04e2218c1968dc5053621c44488d991d6a1c6c8f88ebd0a2e36744de868b1d721dec7458467071e35ac12b8e6e8a2f12f428a446784e2010475a871b1d82106c3b9861d0a2d0cb607e832d1d16097c3a1432d81fa03bc6b582571cde01dc233832c90c701ac75680fd09ce13a475b8dc5019e39bc12b874381de35aa14dc06509d24ab207ec0fd0536367427793291d690a6e07e829b1bd2013c0358ead1aba02d475a84bd0e850a6e03580fd1aba1e1c3c1829b27623ad214dc271174203f434a827100d63ab422b849f0536193c34589551d7a218c2bf8e6e90c73ae408a88630ef637d24aac0fd23e10a6e07e829b065b47c475e429b81fa19bc0358ead0f0e1e14105829b0cd61ab43528e6f03b63ada14dc06b01fa3ab46ae8955097a26f46ce40fd853603f401e811500d6357413885cd0f06176c196868b0aca1a546d68ee70a722ec45d186df256136b6232924b27190cb614d806b1aba4df419647438e362e92196c29b00d635744de8da3097e2ea214dc06b1aba1e1c3c1829b27623b8214dc29b29f203f408a829b210601ac22b827109362e5c29c8ef4853701ac6ae832d0e8603f414d84bb174614e4a698f04853703f40358d5d065a1d0c34a811508ae09c41d78783077a36b463e85390eea21845cb8bb117464ac4970849f0e7e14045b7829b22460c7c1c780f51b2d1d0e3c28783297d0cb60358d5d04e22ea45d085a3177213fc5d640fd80d6357419680fd09762ea207ec32d01fa01ac6ae937d0e854e3634a871b25511d0e3a190a5061e1a1c784828d1b551d0e8a48dad271a13bc3a1538d8ef63a6a6d6cf0509de36b29bec4b917511c962d187ab1dd50cb607e914900d63b9c2ed85cd065a15746ae82711b323b843928da3265303d49be4725897e2e4c2d187251dd61dec20d8e92865b03f48a4806b08ae09c43c1832d1dce4ca424f8b970e7a2e7a9bec06b1aba115c1388783051a127c5cf8b930dce2d22994c32d00d64ca407a8da2a6530cb40358d5d01fa366477091491dce1e0c25f8ba70e7a2e8a8e9c30f035a04e2702c03929b536663c3878327610cb607e8e05097612e48a4832d0e86452427794b51d351d0e6cc877b1b590cb68a4806b08ae09c43c190a5061e1a1c7828743065a126a2e2c5250b8a488a702c06b1c0903f60358def01fa38166ae8ba881fb12e425d8df709de363a035c06b01fa)))) (q (q (ReplayFast.packedGroup 6 0x168c6a889d2956b27d44ec86011569357661f89cb180222cc6accd591aaa17e489d8d5d0b4224a4311860d124535762fc8a0d1a2b34543114d599aaa13ec2d48d51227624826aac4fb085210ac24d4d518bfa2ad26a6c4bd21b9347e39e89d29a2b183430589e69a070f643fe88fd1cea1e92676cced139e14344f64ced89fe141c4ed4ce98ffa23f46c98f02987f12ec25c8e3c98031ff447e8f030a7239625d2c429085e17ec5d2855f176f1cd408a8e10974b10a42179498973718dc7228b9a974718344df4b9b8c6e18ac3188e4724492ad621684292736136c36a80af1c79274621490e4887b14e421e49b7890a19cc01992e325fe218a4aac33b26ad23c632786590df5234e5b7811f146121b603893f290c7016424280888e4b016c39247738e224b8447893068eaf1c6c5ce472d8cea1b02392c0310322096404547218142295238bc74f20211c2e1eb86e10bd61e3a381c1fd0c4d1a4e0f881fb142d19e633c8e048d1743d423c90e88cdb1afc35c8ab68cbf157c8bd85608c8714342838ce88ab303fc97545498a12143c2818d0c896f17ec31c4495a8462ad20bcc4b702f1122e4448622859f133c341844d0ab215243c993a30c5e148a138c271176e1ae45cd42718d761afc68140fd8bfe5232035c2cf01fa3b74321851f091645241678df300d629f41888e97296e1a3c13882c7092a121c6bb8ec71b32537c017825f00be3bbc045866f26f22334a5886c10d4a1c547784643859e3b5c77e448b859e01ac34685cd0f06176c24590a50ac221b43d58efc89170b3c74b94e1059f0b3c03584930cd90b3e03580fd0f06533432f87250d9d03f603584fb059e03f424b94cc81fb01ac07e808f1ddd119e1ec8dd48687122c9a742cf80d60b3c07e8343011e3b2a1a1c46709f601aca66865f09120d0c3674467859e03f4035868d08521e1c2ef83c30baa1734105808f1d963a6c39694ba859f03f403594b72626023c6bd8dab059e119c780950520ed119e74d86a529750b3e07e806b011e52dc02982a31e0a0b3c78086a529d90b3e035808f01fa1a348528df7262636ac34981931c6d03f603584fb0cbe1b3ca6685d50b9a1d5c03584fb0cbe1b3c07e94cd2626190c1a18467296e1e0c3d5871b059e1a94a6246438f06125ca7d446780d613eca6680fd0912122c6bb40fd81fa13ec2ea85cd0c7201ac989806b0b9a177c04084fb01fa1c6c36a878309be1b3c1a187ab1d92119a1a1c06b0d1a014c2e685db288503f627d806b296e1e0c07e83430d524c4c32f86cf0b461eac38d950f08cf2e9425e8db0868701ac07e848909f64c4c32f86cf0b461c6c167c7830f5636c416784bd1a190b3e78a84e71db503f627d94cd00d709c410580fd09f60b3c040806b0686119c7f286af00fe234c345921d05724e2493484a50b02535438d84b928b6219444885150c863c3c2768dd88c87190c2768f128c871dd46ed446788ce5354035446781fa0d0c38d806b059e09c4a2d925d119235b4233825f1d0a39b2233c34301fa1c6c25c84fb1aba2e921a1c06b08560b3c07e82710f0e1e14105846706863ad401984bb1b56012c3218f010d4e19ac3458f050e0639fc12b805d051a088c04487d124ba31f43bd8df7061e3a6a381c34300d6190c780864d80fe4872321c34300d6082c3218e7f11a61a2c7828eef00fe1abc934858129d9190e1a180fd08ce3ad425d8dab059e00cc1388257200e03ac6e94467859e020407e84fb0c8612946ae8ba900d60b3c07e84fb1aba097c6cc8e9b29d2119a321c06b059e03f427d8d5d04e22e4c6cc8257271239fa035c0fd09f6357403586431b323b2a321c06b1d5219cc07e84fb059e020424f84211aba09c43c387830972516c67689b71726218412f82571d1e39cca74931b1da23b3c3628691245913c638b93c8859f03f427d8d5d00d609c41678ea91ade0d0c765871b01ea367c01c84b91c561464993809d03fa2a121a1c0fd09f6190a167c0fd09f6357416783431b3235ea1a1c34329f210ac3c385df078617542e6820b1dde3bd434387750e5a3be21a1c2710c990b3e167834304e213c43268eb089e301cc02283b7077a13c49f28703243a3bc2381c073092208ec04f937703660d42278c0fd0972011427d8d5d04e213c47408ef100e612445c9809f04aa06cc74f44f181fa12e438d827109e2193473d44f181fa13ec6ae84f104aa2e92278c20b0f0a1e1c21586a70cd61a2c13884f10c9b124499344f181fa13ec6ae85cd0bb615742788ef50a723452278ce9723a637ca1a1c2cf08561e1c3c2820b1afe1a9c335868b1b061dd46c394f51aed0b3e07e82710d8a1c5c1678d6b0cde1a4425c83431a9a0734533886110ca235444886e909e235443268d630db30ae47f2464d9ad6108410282550f6e359c39b94f089e31c5c278434381fa35ac25c870309f635741e083b7137a03ac327868b1aa2360c2768d77068649a403f8d63059a30fa1a1c58129dd0b3e167864f08d612441a18eb089e313b428b4343859e1a2c2ed85cd0922157407e84b909f6357438b87831a3e345439e8ef4859f0114113828d00d6082c1678045044e09cc2ea842b041617343c385df07861cb4337807301fa12e472a88d710d2299c2328daf007a541c6c7849127e90cb63c184f081fb03f4196806b1db65004763432d865a) (q (ReplayFast.packedGroup 6 0x50f249cc5f30e82488a494d37f22b614fa492c5012461248621990d8922f1d8c8b7415787b6055a489c3e1063d242e7b4847d09064612217c429085e1d3c301856491df431c23e8f408bcb1cf429c45cf86d208bc8b74539879a468a254c3d322c1048604e81bc823305e40908118861746b425f8fda82af0b741c1831e824317ec30186010b9a173c21681571a2a198c32a801b004a048418581c50952031c37f8fe30a7207f448b86e7125514e650486e712dd107e27f883e8617048400d80250952179406381fd06163e7a090c9d903fa248208cc179004e006c09b81190242107c25486310a720b54389cd55127207ec4894539a0b612a421590570cc6197416a8d2d134a139c3899064895312a449481fb05aa26ba254c1ff03fa0b5448e441f8242009c00d8137004a107c25488ef122e1cf449586050a722482477c1fd0bca181439e8a088bcb25bc00d802513b214e606380b91f3d12a621490530cc6195431885ff0bfa416c37f906109721cf44ee441f8852414c3318655124a07f44fa86310bfe17f482d86ff13a612e483041218cc6195400d80250242071420f8539124a25b40fe89f50bfe17f437f89f913a6031c477441f838a006c21480251faa031c2fe8605095207f420f89248243048408f82d5123a07fc49485ff083f1cf44954121924a07ec16a89a88233046409089d10a7227041ddc42b08ea43ca185c0b9122d0bce44386268243009c00d8137206104661798027003604dc81881790c0a17fc2f2841f09520eec27d862711661ff46a4895b0232048408f85391216245c18583e3248d0eee0bc85ff0952181420f8429077646b429c895b92b61aec4fb44a993ea047c49443bb89fe0eea20fc9d3023e24821ddc923023e278a185c42908564694238841f09f612643138f7f11661a5402f88790982129c254830a85e710a48728027003604dc05189f90a7240c20bcc2f3244a3bec0bc8e4508523afc2158ed9037e275c1dd85a3127f11d499343bb88523afc0df8027003604dc6fc8539127e07bc492417988520bcc9128ebf08563b641d683b5037e261c1dd81af0362362420e8e4508ee05e42d49326877710a475f83ad077606fc217831f1bf215941c485391c8a26a40f8893e930f0bcc91283ad0f4610a475f842f1ace37e42b2853913f21cfc4c34d6788523afc2158ed9004e006c0d7813d1b12169c23b932685e70ef41d7806b1dfa359c6b58d6d00d639a42148ec1085e37ec2b282f29adb01ac73481b11d4a0bbc4c84d6b864606c418e4d679ace1e0c39e8a149acf3bf44fe865d0cce358c2cc876b2a023c726b1c9cb08563b6c21480210036027ca674d5d885a10bc78c8f1b0bc53566757949e9aa3354404e8d5583e207bc48e4d51927207ec04e89129a2b028c50a4c01937227143318655085a10bc4e386f70dbe012478685e2940b17fc3c1842d085e28124d2c9a503f6248a502c1bf14090526215842902923002681ca151a06276c37389709a071b7c370896899d30b6c8a54c01921a272a5d2c3f71e152e6e3c187ac940b18642f149e987fa4dca4ebd47728252436486842b0852275c8cf80f908fe46ea4ebc0f908f211d48d349d5a5a214f2487c991024651e2486c4290856326a179c53905e6261a41bc3fd24111ede2fe939a8db7139c4f94607939615f6215857d0db6181c7188e2708e61b5a36dc42b0c6b11d471546078c0e10b421786350db618b431985e28db710ac3454635885a10bc31786350bc5181e30386d7221115f62148e2521ca388461f90da814715f4214842b21ae028c36d847d1e8603e486c457d814611d405186db0856439c24180f91e8915d62be85748db7028c359c42b085211fc23c90d68c0f10ac21490e508e643ca29ac4831de5116e91f8d48822f17e47e294268147045c05186b313ea1b6c22d87890a6a20dc4fa86550cce14e43a990fa8a6b028c359811713ea1b6c4e583d90bf21e243bf86630cba195401380210036199c012851d13ae181c4f48a050dee129c6c086df11f624140248e370f96489478186090a6a2292359c45b0d661b5e5cd8e2d1c5e30fc87f46b3939610ac21481498a42126a08bc9cb022e168c5d24117941a028e22d8627022e028c36d842911661ff447e8c011e061e9472c9427022a02bc33c87350cfa1b54430930d13ee1b5c4fb890f083e1cdc35987b6822f1b6c08b88b30ffa23f43d284bf284d045e22d86268147116c313890d0db6116c4e5841f085222c4459926111361ff447e8c011e061e9472c942713a600f433c867d19d2218443285a70b3223543ef87371242275408b860b139e052405d80a10146395427b46db88b61b6c3c487ab13a12ad639e94088db71b6c4e884290c5e18d47128e2124491b6e21490d88aeb1974333876a88b7272c22d85751aaa10a436d8ab513ea38948728e21187f18cc3169224956b35542ba85a314191b6e3c486550cce14cc3a986da8ec31ffc44b853c8db710a439e90e08aeb35542fc857509fe340c4598d150b4216644f1913b124515d66aa85f90aea22cc6ac8d628aeb13ec21487fd0f4a02bc47e94270daa105c4f0445b9396355427d85f9085230fc6ae8d51156a358c45987fd11fa1e94a1380af0daa105c676414981621b6c3da87b70292116c3b085749ac7188c68a860d0b32278a6a8cd5509f6) (ReplayFast.packedGroup 6 0x1eb2010c025004e00840df817b0e26249c0518947125637f208cc027004205ec87f9075085a248c49e40e99f22009432a842b0cce168c30c8a050ea6269408c91f7239e139c8f1401b804a0e441c9842b0852127c2508521141a188400d93930b5e22b4074401b885610a424f85210c4200945068021003624742798e451c8e3d4412e825721664004861446380be1a6c0128a0d085202243e887cf24ba4b8423185690b5e1bfc6c990e48dff14cc9d7466389ce27b2279c471004a3e442158429123a445487290f31ea21a6c0198feb25f643fc27980f31ff518863d8802585aa0092179ce4d1f010a961f9879481db430488982a51ff103a62898d14804b03a40768a0d03fa009449740e992f603b450685ed0c4203a427d802505e6198c45987fd07aa074c08a842f09f6261a331c0e909f603b43138a0c85e717b433186550df2028c4ba82f31a9251ac4ee80af1ae51886076802501d21bfc28e890d0c4227644e0490d81da00944ec891e8c4303b450685ed01d213ec37f8d97004a147431088b30ffa27644b387b787aa3f3237fc0ed141a365c2f680e909f6188445987fd0dfd1e561c190348db7097473544159a960f121dac25f04b63d72174c5eb135d00960108027003600941698f5701d203e432a8227082a258401386671ea6071c1c3838905d20ed2185d0050e1503a6074830b013a15d6214842b093d0c2e4bd80ed141a0c2c289c1fd125d10b67c8842b21e6139c88a430b861610b405780ed141a17b41ea81d50ffa22cc24dcd970c4503a64e580e90936278a074c30b085a03a4486801b26ee144a216c42d0852136c5b284168a271acc0768a0d259a15d224dc0ed141a140c28789ec882707f47e6430b81da283424d89bf0cc6195437d830b093610ac8de8429235211d432a80270042006c01282d31eae089c6d989528617126c36a85130036195411380050616104c0768a0d003624344f186b326ee03bc0f28575926a1af44a2451392ce26e437189c48937195400d85130936089c002449b8cc6195437d85130616126c2158429093e198c32a86fb0a263e4436d841b0aea4cbc12d894d04ea03d47ec46db89361c542bac49b12e209d4214842b093e144c20d80f51fa2096c4ae449b8852198c32a86fb0a2610ac02487b70936105436d91d90f2a489420d91890ef215d400147b78a2603b43d587b68db71dec20d91888617006c214802523ba031c18586db1fb51ede33186550df635ea37fc9e11a9225ea289c0ed19da283220ac0ed141a144c2e687830cc6195437c939b0829144e289890d139603e49f145138dfe03cc28946ff8a261bfc21594f68dff144c37f94011bb91bfe4f98f9109e6144ca008f148a271e0c33186550b9a10a421685130df2136236dc27512d1144e0768a0d082b198c3c186550dfe17344fc8d031dc103b67c886630caa10ac0a480ed0f5218cc316863705aa1be43db8d03009248947658f010db63b82076c2d501da17fc2fd86550cce1d4c7c8842b029217f4331801b0852009437f80c71a06360c8e58fe323de46d48f984e70976347c4f743b5881e105416989f681db300430b85131406009c1da8a050042060c32e86670ed60b4c07645138292144c1da80fd07ba008400d930307e610741c193d70b464c9c04f8d5c9acf11e42428f76980318f4289c3b50f06052431592250a424c9c07c842b0852144a1dac149076a18ac0bc86550cce1d4c2d18d670856008400d84290a3e300404f94d10a2648921dac3b50cc6195400d80251a2a361c37b82d5018e340c7f181c520c1361e3318655085a10a43db84db018a1be26b3c1490cba1954333859f0b4a16a43b5875302f218ac6b393269ad3031426d43b58292198c32e8655004e006c33382d50df235a42cf85a50ed64b4c1da83b707e64894501862b00061edc6814d698cc6195416a86f91ad2052432e80270036199c09b81350b2e1dac11394510706280c0018d030a3e1eda6b4c1490caa199ca65424b849e28f2076c0210cba092c01280e71f2210ac8fc91d1213a405c07691829abb10a46b4417982f235726b3c4291ad6359c0d98d86939f039485749bf9b32273c28489be9b3313fc28189b89b2f18344f94d93925e08044da4d8f83fa0bcc6ad498793e624bc4c8860d130d243e48789fc906f039441b4d8d897612e47d94d8987d6489a6c3cd870eea1dec8cd4d87a3321de48fd4b658cc619545b286fa9b07198c32a86f90bfa18c46bdcd0323b935ce2168429293524d60f989349adf4364a2690f69adb52243134a0393361d8c5014d6b885610a48d68475238135a64f18d6788fe47fa31ac42b085218d47124a7b87aa29ea6aac6e31ad12d9630286f894130f3495e49ffa8c648149d6492b828e27fa359c6b3085610a486c847521cd249e051892a923b2824493891c94130804a3749f9885a10a427d84d919d927de3318025078a0b5410749f58bda0f2ca5443bb88520eec872494583e625124f1c42913c611d44f3c47d1ef1278e21584290a6a46723fbcfcd023e1fda43ec87d116d248e4f381471245276623885b51219220e441861e93af4aec20349d3a84222ca4e8c4ff0c49261e0fe8986935f187c5b288b293531834307893c930f18844438d5a92df0e0c20e49478146251a0cdc11d033525b6057946a92b710ac30d81672726))) (q (ReplayFast.packedGroup 6 0x20945be43c397822f4c0698abc839708ec1679389041a0f042ef83bd0bb60ae4a0083c300e203d49fa9327015a072ca6043c3a5ea4c9a0e5c01b104a011c0e543af8a4a0d462f8921a8657011c22742ef8f860d4412142ed8062016c04542cf859e0cb417687850baa176c47f94b085db4e24167c32d0476195432e869b0ad639ec74b82ef1aee01ac1e085df07860ebc2ea85cd077a176c2418e611dea3ac43449121059e447c18d8df31dde0a7449b82ed04ea2d0a177cd7700d60ef41d78735063a195423e8e611d8e00c4177907d0656204c29b871100ce383234dc23b0f061eac1968655173a1e0c5cf87870baa173431c851f17261b7c77786f70d063a82333cba10cab01ac33386551c9d199e035825b04aa392a331cfcb0b191976196806b075e17343c183bd0bb61974331806f063652c4380933d0abd198e331865500d61e1c3c18e971cf63834033882124ba4a3483f8df322423ac401f893104e64a5c77784651fad198e0358e608cbb0cb4750465584b6094473642ef9d2e0bbc77a432b877a0edc1a78e971cf63be4126832a8c8701c49fa46359a9e4bfc425462180ba50422cac2b9288915fe3c287830d1253622b5cd77090a3b72196c32d047511ae3a0821a871f34ac62c87051a7d0d2ea7e8c3c84773bf41a58edb0b2a362c11d84790c6908ee2ca8d8b047615ac1c78e8708d60d2c76d857f0d4a3c5447580ef1bb915ae2b58d8b0b2b11ac1a586431db515ae235823b036615ac1a58edb01de03e44128ddd1dd65304613456b9e3a0d2c76d85d5076e0ef42ed8e150b2a15ac3108e8706ae0cbc5bd462186963b6c0388b99013e11d40238ec088d70d2c76d806b1cd209746c580f9139a3baa1a5c06b1cd211ac128834a88d7195477e86211e3a4c9c2358eeb090a362c9c2950088d73bf432a806b1cd219d42358dfb0cba205c46a86211e3a535c78a866709a2198c6d846678d3e5402331c06b1cd219d425984cf1e1a09d472a446b80d639a433a86551dfa1f542aa868520723c34259846b1b6209d410c881711aa3954a6b8f1488d7195477e855520721f54327932709a23bac242846a8cbb01ac734803b0f0a1e0c10d84d305d64cec78d4655a64e3b04241847f1b1618d607c8eea88d711ac6c54621a9ea3bf21a5d3891d0d08ee11d8ea500d61e141d78783077a1deca628efd1e361db4393864f0c6908ee32a823b1db62d34a6285811df908ee22b86551d4a01ac734823b1b16096401887850baa0edc1de85db08fa19d41a58e1506a21c943e8928d11fe188410d434b8caa0d2ca624655864e3a940358e690476362c12c8031076e0ef4743834f069a14dc76d912f10424a3477e86210cea086a321c47d174118d699f8557063518860358e690f060bac17782ed1e363c8c6fd44bd8d5e51ca11dc0f900d6188476694c500363bac3c3878504763a1c10680f520461ab43358db1097a3c5434286910e320734760423b9dfa01ac734867504763b6c0ed8f150d4a15fa310ceeb08f23b6c77e823b298912f67868eeb00d639a41e085df075e173426f8db1053a12f413a8bf88c0f381c0ea457d8a4e165c2ae41d1823e07422bac3b907560c6a0a4c14917e207c45654549803602fca1645138a2641a47a081892049144e80d8f25030e3cca284c509146a0dc4518450986ee0df45b544fd823a234a279ca1703e228d2250c033281e022224dc01726cd118e2a4864319d510be259850909fe190c67b4429837a0cdc0db43bba83a28a458f414983e607fc560411983e607f450c40a3870a3e6a00dc4630796028c50685ed0036252c1f589a907764af2051c1190776181a00dc01b0852028c50685a50291028e1dd80a3142a10a423185ed0776126c45987fd23fa045421783cb117a2174a52801b1322266c1b8938b080e03941f48980885b2174215c3cb294910a62148a0d0bda006c4ad83bb08c61974333876b093622cc45e87fd10ba243c1e594a513360fec0b28385206910a61dd8119014628142be89c687770eec5068149003616942cf846313fa07c44a58d35140a266c5018a1506ca4a3a1ddc1ff08c5046608c801a82f303949c541198b520522074c5eb1411009e1e3836f080d00961e688f88043186c41b401b8036272c08c8a0d029210ac21480210c6a1acc9e186310c564892010c119141a00940108a050e25008600d86550232283401381490cce00842d887530c2e05240bc85fd0c6235ac07485050775008608c8a0d003600943d680210c321c4a1ddc4fd13b500860a48597004217ec6b192248233187408c8513004a1ec41dd4119804a006c4cf8ba3123e080408c85ed07962564311898311661ff48fe8fcd022a10bc4e04119938a00944cf861d1f221ecc4e39115079a1c6438a87e481d300944d2401b803612840a48f91004a10ac07481190dae1eb43c18c3f01de38e46af871913d9046607484a10232052405186d7085a27ba08cc0e909420524290859d140a0462074c4a10a42006c07480250f5a00945028d50894300943d88a0d00363e442158513222a43cc25091090932198c87f44a18e3203e487f401b89e62834289801a88c700944da401b885610a4250802509e6006c2388f91085610a43d8911521ca43cc7a890d504be00cc23144f38a4215d2074c149004a03a4389417b8b9a175431e4027804a) (q (ReplayFast.packedGroup 6 0x9cc232925913c5283e0388045137d28362e985d12592394c9354a09802649fa3e3c5eb0e7e1f1c42f4a0588a24f7c26684c70a86178a2d6c5e3059618ac2d64a03802e004c0bf49ff808a4dea4fecb7317722ed452086939ab6221c4f641178866045a279c4f303de1a4c55449f987964af24fbc623232222ca4f9c09d037527be1b889a8813701ac04d49ed83fa250248ec59b1239252e1f7894a88c710bc23148cf80d6233a0e8c5f303a124e6091893884cf06fc133443d807a10f24f1c66f1ca914d623f853493c307ec7f4457d8bf615f238bc3e10e2d04ee0d1813a853711e414d49dd8c0a51f210ec68104390f061d983c08ddf1bbc6ca443b891e10ea4edcedf1bc104fe3c1813e852f017414b49d98d5a37024ebc3dd2545272ea0a90ba938f0a3ca1f49c583f24d72199c36b066527060358da889bb096426e49bf80d64002278c06b1b350f061e084f093731ae45de49b58bd62efa4d4c9d70c451dae3b588b0934b0b8c0af9334933f1e0c9dc49218a4216a439946f79ca606da285c6810ded0d6e285892085f30d6c16d82f89337183495f49918f6244524c3c3cb2939260e2988fa486df0f2c1b749818bda10324bdc50713e925d61e585f703a523d639a88f492bf257c35d8a0e81af13a406b4971a80622aa4b4c0f90c7d259e28f892892c304549b4495d8c3207a24adc7ad13d5255e1ef829c92a717c439e948a929b494c88e494b82aa40da4a3c3cb14763fa24a2c60f127b17ac31148f5822a481a3bec77d11ea102a49bc3d7263124d613092e8926714843ad492f83e6188c443946a830306047b681951e5506060c08193208524ae495818d03264072495cf2b030e3cd2494c5fd21311f6e30981470fb5249e1e881fb2741146e28d863e924737fc205491f8a02428a48ec74f19e9243e30e890f151a2a12487c5070a1a2a0220ac3f70c323b7ca508b5f037e1e0c1ee8b510f5210740548414921b05541af876307de485247fd24903b921f600e801310f923ae16e8385063d238e22c91c491af1dfc2f887be91a7186433548cb828e09fa448c3fd01ca079243ec6190a2a03840f348738c161a6a31ad2230c6a2142438c37d2955207636a93168fcb15849fb855c8fc3480c31444c190fa13023edc1f507d61f0e90c81dc8f2b07d44ff47878ffa23f4781921f0f191dae90190a68e933b4c853472787960df451d84128e2717cc38947258a4218fa389c12312511bfe0a390088c6b225c405445f890218d214cc3411b490a1e018824f00ba117c983409b850e0a641e240958136025401446f78066120402e900e8dd71b1ca1584168dcb0c84363930c86df04741b78db7039d0bb60c482ec8daf01e493f46b380b24032352c3cd24651a6e2f386228cef3c0c46587a48cd717f428f863c8ccf057c0b485488cbb1aa415d8955048919560268da708aa192634487a68037006c6f845db80361b92108c01b0421173600d8dd08ad7006c6f345178036499228ac01b10e50bfe00d82fe89e3006c6f64175803605d2272c01b24d9132e00d91ea8593006c16444c9803640621dec01b26490b3e00d92c28543006c3354029803600a211dc69700ba0964018823b260e0a841b5808a854319d427287d08477017433a825900622084413928d26f2086c1bb808a8417017414b862081af11e4945829a81ab0b1c25684c90996174c25986c704e612d453e80d70aa6155411d820b104a14ac94a805700e201cc03690b71f5a43ac877902720d6079c7f982050cee00d407f80a101761f6c3f080d50f6a235c150864912ae24cc6e586ea8417035c11d82c7098e132410590e721d63d142428756841712d416384ad098e132c1de8a7c81af13c416384ad096a29f406b812b252a43a416384c709960b3a06bc01b09e212d416384c70956132426585e10bb2014c53e868d00d6082c9ff83110e92484433580d7119e1a9c7558d7081af3d1434580d726aa28da278c01b058e12b425a8a7d00a6082c278809f005214ac296881f21d113c603990e884770b1c25684c70992132c2ec84b3096a1b1c1398a7d0aa6155428a88250a564a54039806d21ce3eb487590ef204e3fcc33b8035014202ec3f088d709e208ec8764515896a0b1c25684c70996178453e805301ae0ef6a61852b252a0b3e03c80fa81af01ac7a2825f04ae431c85b80d7200108ee11d8205058e12b426484cb0bc212cc3638273096a29f441285550a564a5402b807300da0b3c8738fad21d6409c8358ff3014219bc38d803501fe02ec3ed87e10f6a235c32486ea859f108c10284b304e609541de8479059d0ef67fa8faf205241b4050832d806a03fc7dd42cf896601ac1678ff11b520afc38742cf89d20a6c43888910d76145211dc2c7095a132426584b514fa08ec412852b252a01cc038806d216e42e485e8fa71fde11e438d84e905364bf428b423b858e12ac25a8a7d0d1a08ec89090a511a108ee00d820b27fe4abc3a4866b26121a9447141cb84760cb416781cb0ad650042e694c30b9a0edc1de834d103a176c2bf86551dd211fc75e46558caa11fca6346558afe2c222edc5cd076e0ef41a6881d296517361de92f529824e1402383b726ee0d34a5987850f061eac3b6876f0c9e44e4977456b865a199c0e5d327039608ec19682cf271215aca0092f48ad70edc1de807105de) (ReplayFast.packedGroup 6 0x11c4425406d80fe01b206ac03b00a238fc06a825f04ba434c4df90b081ab035490e911281ab01b4878910700be00dc01d8555092643f422990770cde3edc6d3800280db00dc2388e3f090e43f490e91130d221c6446790b104ba00c439688cd26f2218c36c8ff8806f00ec89091170ef600ec01b90b1096a15548834037a1a600dc7a7806d2182035423e8a1681ab01b4860820d01aa00ec890911700a20434883855520724f7c8d98b970c9e19442da85fd0e7a1d045cf85db16d901b601d806d021b06c4883406da20e050c01b8f4f0076014471f8e430aaa40e49ef864f00da11f424290f121fa15dc236406d807601442aa91b3000640e401b8f4f00ba1a5c06a8e3f1c8628dc101806d09a2131c266810d1f6e16b410c90f110261dcc084907284073d3c02e86970062035401d9121222e19c487e871b226d050e01d8051003e4e64883406d80a24e6202bc69700621f4a01bc20301aa00ec028886d19324fcc0d690c120e6015c03680731ff243c421180f901ea43f47db8479053613a40508037146e21bc0a1928881ab00ec06a90d3040a42c412e82511e9e21b486042058d1a429206ac03b00a2097c12d82551e9e42c486089ff0d1a12d409882288077441c01d90d301aa081412f825b04aa3d3c85890c1008e4e144ff868d096a089c114828b05a240446d242058076434c12480d5040a43c401d90d3220e40bc9c285531e9e12d423e8de5102a42c206ac20521e2035401d90d3220e40bc238849709263d3c87e825f00be37943e887cf26f24a3497088cd20fe4ab43bd90b109ce445c88d91130aa609d43378003051e454a13ac6c111d21c6c00142058076434c8838489040a42c425a855304910816883803b21a6081421a8f4e840b035401d90d3040a430413a823a840b441c244938881ab00ec8699107205e38fc34a86970d2243c486091130912233c6398b4d20460aec85890730ad23d3c234907f00b6062407f8327117d00ee01d808d8d2a1934878403ba20e40bc71f8e4301aa430414b8f4f007600bc85880530d1a3ff446789bf044e43c403b807b050211f47fc90730cba0624449403ba20e035486082971e9e19d412e808d1f6e0bb490e9113040a00ec244849321e243f402f8452840b441c14b8f4f04ba40bc10284850fe243f494684d109a61a7c88b403b81aa430488382971e9e0bb490e911304ba02347db88db00061b1438a8675205e00ec10189510e5a232494692d509a6086c38f911705d61a2405942ed84ba40bc01d910700ee01fc03d8ff921e241cc23e873b05da43f43e88493251a4e743834297808e125c0d9937a811b03548609107205e023488b93851e9e0a5c3f382ed0e5641cc7fc8e950b290a5e8178205090a1fc487e928d0651023606a90c1220e40bc269881327a20234208820588e211f4878941b27ca2d349da9072811b40bc269881b26f2080c06a90c10ab23d3c176808d223641cc0c2841b273d0356817820501aa42c4128870d0ab23d3c4de8297009a3edc10280d52162094438685591e9e017442587e7a20e154c817803b0fa24a3445c821904e6000c8a9911a852f081406a90b104a21c342ac8f4f00ba40bc01d91071c821f9c7db8817222e1a242a993df0912124c87890fd20ee1cec14b884a902f094440b902e8fcf081406a90b104a21c342ac8f4f205e1f9c4ded117102f134c40d93790c411f9e128902f0076441c344855308aa4f7c268848921fa43c43e9c20b0e763fe22acd02f0076441c0238497270a03bc0d98825013e03d44a891171ff241cc02b8fb709a602842ac470d81aa42c4883827508233d3c0238b0884eb11c4128822d220e017423e848521e243f413a8013009a4f1c7db832910261c4411c80f301d90ca6883902f09a6086488b8329000509d63f38003082209d42bdc0f71f6d0b2e165846c88231f9c0018251205e00ec11691071c7e390c45c8813102e1c4446a8239053e104488980ed13c628a4259864f08a11046353870d26c619442bd8a0481ab441c8178e3f1c86014c34689bd044e3edc1398035082211c425a82c70a9a12cc5848f4f04ae11f487880d505961b5c7fc94c3014241cc6ab87d301752c2623881b3013e03e403990fd08f243c2208c053016a000c883841104ae3d3c24b80ef0366027c07c8ff900e643f4878871b09d233da208c0530d1a089c71f82291382103c05a80030546445c883902f08223d3c24b80f90eae43f2208c67122362c240469379119a1b0438d90fd0c6e1042584c18503120e4419e90728c9b1a5c34890c10c9a444a565c0ef21fa0a6c7fc4a8da712430251ac0f921f928c6474911a9453121c1924a17a71243c2449cfbf22251cee23d88928e6f03cc87e470789a6445a105c20b01d63eda105c0c91c8203bc7a7805d090a39941054435a70a09263bd9116801b43f421d9112800f001c817800d222e32c47e08315060a434c96e803d84be3d3a006c03d0d2219cc210873d0e6e1cfc3bd88a9220e434c102800d21820494a0d9073031209247a74007a2923c2488b830f0ef6434a000c4b90d8a1c64348847f0ce61084273870700021194678843510de001c01e90b10e7640bc8a491168e0f139c362870710c12856811911321a6096c85880450082000c88384970932438c87e84b90ef6445c8a48fa1062a0c1481792dd007a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40018007222600f47a7804b00c71c6487e8499220d00f601e90c11c7e390c12f825d21a6018c858404b8002000c01e90c1001a001c889803721c6012c858825b21a6441c248849921e243f407a84e71f6e353c03288611ff24b8415c92ad053201a4839404b8002019a003c007218200f612b82511e9e010485840079c7e390c01e8063204642c412e8f4e8003003401b90e30ce60004860825704a209547a790b121a6441c9578491093203bc88b90f121fa3fe438d84b9053601944378fb724ba0a349a8843d061e40ba000c00d006e438c00390b104ba3d3c88390230922126488990f1000243f2003c00d007a00dc87186731c7e01b490e91130d221c543628a0f137e3d3c0258fb70cf212fc430886510ce21a497088d50fda4f243748273000e43c40a88236807b434c50a803c80db00dc8718e3f1c860074009807700e201fc7fc8f4f21e2097c8698ffd00da0a341408fb70cba041433c406d9ffa088c11382fd0c9e19449408245041e2552031c687051e02d4112801500260c2417e932325021964107895504850036067911b001a3d3c01b90e30066018c92e882921fa12ec7db84650006083410d867300da444c34886c1119a4de443180ec80db00dc871800d1e9e00cc031925d21fa1194001821b00da43c49d786731c7e390c08088e91ff2445c02c877b18fa1cf43a090d3205e341463b808d0f360c3c89b8d611e79086e01b90e3001a3d3c019806324ba20a425993af251a19cc35d80cf21fa12ec38c84651f6e444c001911b052a1b2447486fb222e1a1c3a0821b2161033e883800d1e9e018c01b90e30066497441484b3045101b601b90e3001a3d3c019806324ba20a425993af0a661a5403690c104ae441c06792a9045608a487e422b8066140497d4229a782446a067c69500be231c46692e126f24fb42718569030a16c2036c03721c600347a7803300c6497441484b3275e14cc06790d30ef6445c88d80d50006516c03690fc81ab1e4c2c940cf801a3d3c02f803721c600cc031925d105219cc067911301aa43f422984bb08ca08a206ac0cf22261a5401b90e3001a3d3c019806324ba20a425993af0a664a3406a80f71f6e080c47880f315363fe483987211f8e0a7c0c4824705ae40bc00f80130836103c9694203806e438c139828f2162097449840d5806e438c031925d00061c5436286791f6e00347a7803721c6018c92e93af0ce610845ce89c304ba4b5485887390ace445a067c00d1e9e017c01b90e30066018c92e882909664ebc94686a9019e487415d82451ff2004c19a833b04064ab443b87d9045643f406a803721c600cc3398e3f1c861b2405a879d2162445c12e846a845700dc87180330976119443182299f6e000c106c25d09de42c2101c03721c613a446280d521f9018e0068f4f006e438c71f8e43104221bc031825f04ae097435a90d3218242c49c490f1046e0544889921d0286007400991631ffa191c4aa415182b2139c39b8ff880c7018c883408b80ba016c860941b20e5018e3e8803721c600347a780332236018c0c2808b00ba016c02f90c120e612f48784143853e0aec22e90c080c723243e8803721c619cc03186c10d2a1a4487881432225018e3e8803721c600347a7803300c643c40a191130e3243f431b85b30b0641cc02d8088828700dc871800d1e9e00cc08084611ff1018e3e8803721c600347a7803300be022201dc1590075003603190f1001a430401b90e3204603d407780f922263edc7fc90fd0e320192031ca8d001b0034858804500c60954869814321e201cc04f81b3220d050e01b90e3001a42c4020800301ea3edc33c886125c20542031c00d2162018c033c0410005018e01b90e30d2e19cc03186c11192497433c810c80c71c6c51a400d8d2e00dc8718251028643c410188c92552018c001871b0e2a0032031c251028643c40398203041a445c410822d01de3fe40318a3100cd083601b90e312d6441c9fa902e8407050c878803721c600fc128867324ba4a3441486b71172086c25982730406231c388820d000623c411490fd14ce0432114c22d08760c947fc806300cd083601b90e3007e49742328a3484070bac139853309661a5c01b90e325521b8c101420b806e438c01f82510d2e19cc437887524ba4a3446688290d6e22e410d92a9096614cc13986e305d6080e3a08003253a445a0d8c6610df5054607c8aca828728d401b90e301ea03bc7db8ff914ce4e5414d410d81ea3eda082c89f222503b60758ff881ab000c036c6790af5019e860911301da402a02bd023222500ee0778ff8806f00dc01d8f4f092e441a01dc03700ce035402b90c100da00dc040803b21fa128c08685550d9e42c206ac057218201b4878803708e200ec220810521fa043485880d5214a01dc03d90d31ff241cc14d92f702a1043602b90c100da43c434a825d00621cec7fc807701a90416033803680af00dc02b80678926441a02bc03700ae1104033803b020a42948584105a1fa015c0829379119a095c34b803708e20204396820b0e36000c26b80fa80af095c01b803b220e155424484930d9e43c487e80572161041601b8471020a1884858410580ce081401d406784ae00dc238803b21a608ec8588067021a3edc146822b0491019e01d87cf0e22019c3bd9073222e0424082410d80ba) (ReplayFast.packedGroup 6 0x3b54353848926c51cb621384e48e57169c04e843f0a3a1292390c3cb03e2055430988fe8e3f07c485347138d96497a156c70507e20ab2386c51d271d07b630d817503d90be641e82f88e0f0f1ca5244c1884210942f4850d09822b52374c43f0a3a525c26d46c58c161b1236dc421084e179c4ea869a8db3109c212860f11191b262cc8560883f183420f46c58c1a2792360c60d13e11ade283861e89f3108c21284f90a0e220a357c0e10d5d1ad69c586a90d5f0374014456d884e108c2b6466f93f6182c21084270bce1a6c337867111661ddca1246a981c24dc2338c427084a188c33888b107322292348c4890dad1a1e2f5894d10bd1a0639a82c28ce3109c21289a9073e2232337c42708464fec92b88728ccf121c5054465884e108c232465d83de2142326c51f0e65191e08a81568bb7110434f879e8b5b17fc3d4863a897b12f4500456b8ad607722cac8fd0ffa3c0c47a8e588af708dc01484470abd15de3a782c28adb05546c2856ba56615ba2a0d36324fe193c00984508a731634355832488cb1194510451583e2252a271c73f06e217d429c44879422121c35c89c8891b0f342808540890f148424386190eb6123428a8521090e18643ad848d0bfe24844fd84e31259159e2ce803b0ab34ce431f45499142216a2a0c70511ed145e0fd89468a2b284c24c89fa89cb1d0438944e38842109c2f9811f0ec2278225ec999091f1dbc0a8448d891a1484247448d897a26cc243848d1425135e979879089971cf4979448f890e18643ad89fa890f121c4a4448d8f520f742ff83f72942186420e863b0356167420a4487890e123c246852113661ea431f44878a42123c24685ff00762804243892d142218e44f884cb07d6135c04e83cb09c6277c6b289791b12215442b92030ffa22540ee8d85141a05044cc89fb03760e1449c898e89c7140487a44d789ae07c44d944d7891e1234268c7a90e49123e2478a12890f184ca31880b24a2121a247c4cb091e1dfc213842503de17e41ec88a50f7e1fec42a88fb10123c0c7e68bfb0f1a4b1c08a873509a2135c0a3818b275a269c90389ac89af07741f589b289a304544c784cd82ae2662264c09d036d123e509848f0992148489c8a00899718544f844c9897a27ea263c6df284d12f621084270e7a17c429d88971202396224cc421084e1cf42f892f30f75123e24c84270c26108c3b1856d113a12f42478464897b1dfc5094499933224b43098427084610942478a130efe1efc44e856f0ada050421284270efe213c48287bf10ae12641e683eb1cbe1ddc0f88406893312344d9838713e5123e2fc8a12891b16a4496859d091a22545008613090e228c4089463091e126421089b301fa1cd42a044998b4627ea247c59d0b461234500861313f6109c21288d7142512362ce848d0c2a184c4f2448d913a2804243c4270846051c2b7446b865e0a1a081c2dd02060c8a234c2dd1225119621284270f7d11861b2836b06be297222ed0c508ea431a067c5ff0f4d022e04580ce88a7186412481e88883133ca0a443d87921012106c03f041910ee3078b34886b05949c581b501ba038411b441191220d2a19ac0f5065309b4056424d849a3db41279130849b09341298f5885fb449412c916885db0ec491a42cf859e04740918a78859f297c08f8c7480af257c02b42c992be21f204ac95f01290a8e4af86668543257c2a4401b92be006a14dc95f0bb50a664af944884eb257c2b5424992be145a122c95f0a2908ee4af89d8827f257c09f417592be05d211bc95f09c908b64af84ca8457257c164422992be1322111c95f059d086e4af82a08053257c014420f83ee523a106c6b70d021f12105d3bf0f45080e02982a2839b47244b341598bd6183428189ae82a31d8c0004143845e45fa086c3e10eb104063708100820b183428392be8203141c2f588de81db169c8f440cf9b1a3eaa046c36d1315022e6b78d8d1a9901fe74e9171226a093c7ba407784a2430a038d17104a244d2036c6db1cd6095c89440678bd640147f0406586f61792031c3710a71016e027856280af1394938404ba7ca1fca01ec6050f4d00ee2ce935a806f0d241a383c4801b12ec2398cf1272a230a003c06101421ef2000c03721c600042418f4f08fe28d2000c03721c6001c7a78033007a43f402b90d300021f4492e882928b6299c25980031f6e446c14a86fd0f260922000c037000e003401e84a5093e43f48718f4f006600044318ff900f2012c02e90c10d5e00ea02bc00d006e001c01e849f21c63d3c0198001011644fc0038f4f001a00dc01e849f0116023487e90e300024aa438c871b2226000c88d841b00961f443e7928d0e22080c0a182d6809700dc00390e31e9e00cc0008088807b00dc87180071e9e00cc000804b21e2017c044804b21e21a5401b800709f6438c7a78033000239043e887cf26f2497497088cd275e20a401e93ed255217bc25385250c22229c47080f301ee3fe47db81590cf21c72025c00d091a441a01ec695046d00ee02d92690b0641ca003c001006e438c003800301f243f438d803d0d2e1a4402b90c0800f28d402090b1000e444c81190c104160034883849121e20a6c9888ff8800f00dc87180010ce61a4400386c1118e4b8401d90fd007b0734086403b801a123c01d90f0800f018c0064001801a)) (q (ReplayFast.packedGroup 6 0x237e0ff81fd14e9235e60f86df18412356690870b1a45233e2328a80919b119454848c9a37e11d48d541eda59e07b2463c1a71e7923161f9896e8d43011c22a41eda15e3c1c0f6446b8d4211aa39bc737211919be1f9866e918717741e247998f321bb47d241eda15e39c40f648bf86d60ddc5b4474b8e96157a454c6ab27cd1d2e3a58450911b09a405646d3a4e644843d342fd8c061b6c3d386d304450936446824d05f9153e2a782551d31229e023946480e301c412a825b22511a463488f7504ae45c2452c00504b609448b340ab87ee186c0df81e9003602ac2bc48a3a192095485c48a1a6aa3d22288c64f0a21227e8648f4704a642e20e0c1c12509224e2f585e9150d22361268f6085eb0bd43e688bc9107034c3e9476b8ed6103243ec603123921de49d88bc90eb1aac251486f889a1a244e5486d87ce2bfa2dec5bd0d35219e1f48c4e90cb346408f8a888b6b16d487a47138c0a0a6a09fc713027d218e93b8bb72569162e2c7858b02d610e242fc8b30ffa213e66e937f18e120f6647937f1a7114e60b3861b0a724d62415c3f10fa520a6873847508fa43640238f46902f183c3114815902a11d42418f44902b435c23e8f429017011c02881b6900f014409e480198f2048c67e47f5879610923f9c4b523660a723f3c3eb27951f4e307880688c31f9c23087d28fcf11841be837114b51f4e532837718c11f1666d8c6f0e7a31aa3e0c36b16e91ef62e48f928f6b16d48844675877235d20edc67503b514fe39e853e8f2314d44f3919c8f1729f47d0855c8ef709ac14e475b82d61d6a3b2c3b31dbe0ef23b0c36922551d6e0b08028812b168401480950f151ce63828a908363194c0d847378312412a396c37d1b6e278224ec43f0b461272303c3cb0c0d09be166826f0df51b763d890fe8db71bcc376821a8db31c1448f46c58ca64542360c5a5096d1a9e2f885f51a251606221841689f30fa427c456d8ada1602348c25f1ecd19de140828b078919c61f38cb68cdf1e149504667822600a225ec3eb167500261f584bc800f0024003464b801219da322c0090db9004600480108b5b00243da4581801222a22b6c0090f8115ae00492aa8117022c6b7453b87d2266a27cc3e7185113561f48c58899b0b6c895410187ae0402260c60d1a5512f61f38af880c71cfc031449985ba0aba243d2cf048601ec96640a587f6114c052924488d3185438280d3214e203448f427da7b21b8c05c8d49073a200413e44158b5e4422179c61907ee0f743d4841505e616b2232c37d289d10b61be89a8884f2c54929869a884b0fa495f44238a0e529a210c06101960cb63fe88fd06590e8e458893c865b00241ec85f91e0607546c0832c8733274c56a432f88861292007c6010542111c94140098cce1b04004832f136627ec24c8a1308ca1cb44c786670bda1084213869b0db619c4459811506b20d9444a899908d214ea004c42d1402149c004861b07460e6419789b30796119433385ed084e109444686230ce2003c1cf8423117910b61d18399065e26cc1e584650cce17b42138425223a223433888bd073e0df4211c36510ba15ac49643a38d82199a1ccca130cce1b043bf84650cce17b42138425111900260048948866710b445e432f865e00244a48af50d8a119433385ed0842109c2118425097a22349c58e331c461a44714432f8cce17b42138425065e284c3bf84650d822232197c4650cce24b419789fb023e1b0436d432f80122524333832f0c36149c360800f8c0600244a481bf0f06119433385ed084e1094311888d12b222cc1cc898f0ffa074c98b874f022a003c2b284d513bd0cbe23286670bda109c21286c51402188c4468959116222cc1cf83990746263c42287fd03a61d3c199811509990026004866708ca17b4509877f0db10026333860f08ca17b427c80090db2188c1cf8399116222cc13f92030ffa074c08a832f0b3624b45fd92c70316263c4cc86710e9e055c4d9432f88ca199c2f68e330db1003e23286670daa130450840098012119433385ed073e1b62004c4f90cce11942f684870842108c36c827f1c66388c7148581091216d423285691c82108c714800f001206142b6815b065e4e2470d456d88461194714864b0c8a1fd44768765064e0cbc9f28e1a89f313e42b6866e88d31cd4234466f8cce11944d9866f140115b6333860f09f211942f686d9073e09fc0a086231162226c2138423140215b49fd875d08ca27ec4cc872d054a263a27cc4650cce17b427c86d908ca121c21084231c66388ca308e2889f3199c30784650bda13e435389ad0ce20d941b889970e2e2622353c4f90cce183c232856d0bda1b641cf8399223a22f442e856b88ca26cc4cc882b0ad513e6333860f08ca28042b6899909f215ae38b898e89f30f44333860f08ca17b421384231402447436c88b111660e7c901889b0ffa15ac0ef93fb28f20754064875d022a02bc0a0838706a613e407c81b489f311942118e2901f606e42488b4c88cb199c0ff89b30e6e199c0fe85ed0842108c1fb892d26e6280436284f90ede26643b184650d4e3bdc75d8ed51e221224508881f0d72104227cc6670e6e0fdc0fe892d26e627c436285ed271605e4064897f14221c1427c47378cce07cc4a446c58d8a199a2b5c6670c1e109c211856a8d4f10842118ef71d76) (q (ReplayFast.packedGroup 6 0x148c14f89ca8a47143430e898f0e1e276438290f90a4603dc44f49d985aa302a4eacd4905aa307a4d3c0ab1a7e33840fe8d2b1aaa269a4e8c48f15fd272e1cc82d3131d269e16a8c18919f182c260470387e2232a055c70301562a2245ac855244d214e1f38ca48d930f9c1f58af68777080447b40ab8bda02ac381861d10a60eec4e580e5215e274445a89a706fa0f2c205885b1112215c3fe89d5081a327c1f3872717f647f408a80ab01ca42bc38189d5081a342c4678c7b0a4e180c231874f0d912756686896f1275269e3c183fd228e0504857861b037e2fac64883d50bda0daca558cc90a4e180c2f189a70ffa22cc4988626934f180c5f583d517f6074c63381150e9e4c5c4d3856493a3272c05580e5215e18743818853077617b416889d106fa2754205885b1112188c3068d0d12e2343a4eacbff18062f7430683e701d127466678beb199a108c66349cb8c3a02ac38188530776214c3818cd1164a252e1f5837d0bda252a1ddc021077527260fb92530e15270e08a874f02ad26f63718ce29367183466b47038e06186c41b80aa934f1a1436586fa83a30f9c0e84703934e1c0c51749a7934e07e438180ab135b0b4c53a49a790a6183c38180ab14ea2a7c56a88bd10ba36241688a50933735245264999959a1b9c59e48dd87f24c3a45bc0df01c600a2457cce511431aec5c84703916a214c45788a1167e143438148a1a82e22cc3fe88a0915f22d442988ae916b0b4405548af8c1e505c2f48623116222cc45e92030ffa217443388f50c51221e1c990d506e714241b9934c90a70b4c05541d191661ff40e8483f8bd2188a418c50d107d040638281008f93521c30f43a187aa02e437183a0885b02e425384ff0e7e22ba1d0c50d074220c492d42a987da0aa2055c42d015607f454442a9845e0aa2216c0ab085a07f452c43a18bd2222442983a0885b02ac21681fd0e922a7c54887050c1a2e94064891f24c2237428688e905aa29423a4c1fd03e628ba2ddc6e71a8d16de6a480b922a913de44387b6815702ac62380ab085a22d46908749174a03242db85bb1a22141c38284f70f9222dc31347498b6e16ec68885070e0a1d2459248b58156344445a89978a0e348245ac42d015620ac45a8d11174a3484387870511ff03cc87c48b581562c92415c3f1128e3442055c94901551d4644386a2815720ac055842d0c3a1eac47f8750905710b416a88b503b220aa45ac60f0bd218944589203214e22cc47e80ab085a0b5445a85e9133248ec4cb48b58c1e17a431288b12406429c30e83f3116a0f6c1c18ea6916b22cc47e88b4933332ac1078a8e932f2f7c1078a48931f0b545e648b599064c1469847518c4e22cc47e8b41098e2cfa368c6d1096108863a88133044120a6526923b153916d636f86e3159d10be29190fe83a335245f440ab83a210bc31388b124061c3c30e85230f0610b42da86030156265c87c86b9069502ae38783f70c362e940f490f5015643e42c18829069516d6217861d0b69066e1bb819a91433524568482b98ba2b845e6860f073107464a4842d03a223fc45090fe83a310b40e8882b1143266438782d501ee227c4508c4f1aaa2f32450c70514f6302a44fd1031ada3ed424984bf21bd20ae0e888a108591b4636883c48fa7183435141d183a2166487a41d1913e189c458894511661c3c87c81d1019226643fe85e910562b843e98c55072a3f320e8c9990e1e43e431388b30ffa22d407d80af131e0742415c70510562cba4ccc6271162480c4cbcc5d167e429c69741d183a231524c7c70503a2349a45ac627116a1fe4040899718aa263c5b349978e0a349c5d6898f823e476a4a2d20314b22a448538a2e913f10b4387847107ee186c87c8ba503d24e4c06e8175005602647a3889f21ea15a42c285830002439c34c92f8913f4b3c20d889e91ff43fc450c0f317491b4e02886d28e5b07ec396472187de1c82374c6010dd1142e127850a8d4717a44e8436f83f60dba034c0690d4506060c088a0917f0dfc45f467587be19d2211c60d08451196100846488a70fec22941f783ee2512436c3eb10d91dce1f588fe8d471a8c3b948cb83ee232a393c1fd0e4d13f60c284fc931307cc4fa497f87d20fac570497987d20fac56f496f87ce32ea4b5c5eb079a26a24a5c60f129524ee30692bc8a77221c34d442d927607fc29d8d1112762a24216895f87d2311a216c60d079617b421649518bda252e1e589a88a7714ec4a4c50d09fe34ba4a3c0d3276d24ee668853b09fe143466949319262333427f8cd29263141c2868cc6925b1b7c9e249138c1a2cba47ac3cb23fa062c9d647ed8c1a2caa135c26904d612c2008c7ed0021220e1f8888280b70b1c02d48679a922fda29dc53b11ea237c4338c4707d22a2449689131a1d24b630685ed0c4a247645e885d06f22ea2433c53b11ea237c43348cd91661ff44664867923a2964496886712263132496c60d0796317c98c8c5c923b24741f483cb11ed247654883e90bd21834a2c8aa092270f3447bc37d29091fd61f492268a7723d446f87f5188e34441e585ed0a7523366a48bcc8feb23d446f88cd11ea237c2f4860d13a218743d887f514b222cc3fe8d8f13c230944568c548feb17a430687f491eb30e4387861d0f62237c88a88ed99ae1c1467248e98dc61c72470c3c925cd) (ReplayFast.packedGroup 6 0x74c08a8bc117a734dc35d8bb297831c3c302874f262e22b40ab8487178243e428e84cf1cf92f063828bbd19760dfc117841b21692ee660f8ba38d762d5a457cb1f020a22bc5d18a74976f1834281861e8bbf177c6e14ba395422a7c16a810114a11b9647e87fd07b21e94781878f015e045436a86e4915f22bc0fe861d07b60fdc3d5870f083a44541c18705090e2ef477f8cba973307f41ea87b729561ff40a088b303d2182434d4b1f975a1aec69742d987da0b6249dc7051ad9041649d81051849254e1b2895292770f2c0ff85ed07d224ec0828c8290ef18341e581ff0bda2c7a082c10503fe21dc24c9471172e059c51a8097025a313c0da860d06b225425cbc76f000230bc3b18c5896fb166c5b24a5794ae314c5848c4890ef29640ff85ed10ee313a544c70523f11046437940c820b041424c83e90bda07fc1e5841111ee34fc65b842b10b622242068d2a91ef07fc393c3e90c1627e2208c4010c3a1ec451a816716ca025c096870f0b4206d488a8359082226a430686b91a5d130668e8763194912661fd8498880f13fc30f43bb8bce4af2082ca8903fe04141e581ff0bda0fa41be872711ee4af4203860b0c1a215c3fe91fd022a349c1dd8d2f256a143c67c43bb898207fc2f683ba8b03147407086af05421602544c3e9013602ac5448a99153e17a4286860b16f707fca2b4b6d81362a825b4cd310e0a351a082c3cb0bda0fa454f810515212d9651a812d146a059c04b81b69687026c52c49538ec6254a58fc50708492c26283846495ef181437a888a90ef183443b4acd8c3a16cc88449f98bda27e2565c3f1229d15ee300857a953b0a8c42382a083c30fac0f04667812e06b43334a9ba6a22212547c43f151e4b22210c3eb03e24a6c42a88572406077c21081dc951f12ac20b92970dd1285e9078a1727152a367c284751ef9208e1d4882294f3005c00981828e773dbc866819320891a5634a873a84ab29e412a825f1ec52a1e03a9299155d29e67b7825722d529b67bd8f8694d30054009866494cf0054a1b4a658132024c0144a5f82124c2a52ed2cf1b4a03ea177c2ef06992356a0a88d494b709ac2f141b9837206d404e85aa949b06ec18981b6947705a40af822c946f01ec0dd4a35a70214b43574a319c021c7a514d2dd036909e61f0827883c307c40f0484785c604a48af43a5874a211c3b04a2183e227fa50bc0eb1c690d5e3b483568edb02742d381bc836306c43b64a15942a06640c78f36942b3dc40c6908a940f048c3a0915d127127961ea92c4924f05cc0b782a0923f0f5416e81d328d6045405789bb25ba06f436385ab0a3a105a407c80f1a85222e1f08fec910b19ec7ff84e09077027428e80fa89330e1424c481192724654509480f8d762ee23edc241274d1efe069870527c2203c9a2471386fa1f6a378c6f10e251c8e0fd827c8c0f17dc493456d9ebe4acc9f04539813a384a1cbc53927010aae09381b484cb07c44c54263817a08b43ad8091037508ce3c98a06846317dc30341e187962792083c7050a02129c36f85f50efe18541f8891f1f9e2214445839704c6099443c88fd0f7e204441d892522fa45640f082ab007219f43918107046208cc2b64a1387a248e2508c0910051283e2d581b88db3034c36c4a0b90ba10f61b8843c940b0dc49734127824e04b40144a0186421e4c6bc472186ca1c824ffc52509c908260088124840f081c104884c93f724e48ad901493eb17fc3d4863c8a7f149429f49f3912a24e24f8c521279d27b61c8854e8f0f0f643c349e5a6fe0db451d49d985ba0c8a4e1ca9f0d76290248ec5210acd1dd6000877522092356367829c90cb1bcc06747c794d20d94536464b81fe192a247cc43188a1c2c5e4439593b22fea133c9e517f508063b187c68137099c0558d1d01363344100891d13d9026e0fe80ab04ce026c652848f1a39026e13380ab11aa0e5459281bf07ba1e0c1f98d1d0bda27b445987fd112a2fec63f838305ba364404d8d1910ca1edc9118c050e6a0a0418e4395872a3472465c2d3188d0e562f689ed119622cc1ca87fd1f9a2fec0e98d19138631fa46ac0ab04ce347469185eb223a22cc47e88d505aa301204dd3170e9e1b3418e809b24f5279e3a7931e92230fbc3b1891093bf277c3fd49e5823a0ddc8fa49e387f632ea4f0cd491815277e44d922093b304748fa402787d2009a20ac61d082915d61408574910713fc44149a784da23724c8cbe90fea30ba291c6a31a55099e055852304ce08042f489910c1621de43b86229323080460c84c1107f35241b1c7fd116620fa133c5e904ce0d8c30583cb13220b44a38499184024af21ddc3e925790d8e1008cb707960d8c96b885b1112269a133c99104ce0eea1bcc2d115c1099e2f4860b0402188c458920328c6276416e84010c3a0de455d8b671cae099a1bcc2010bd2182c31188bd10ba0de24ecc3e9040227e21ddc3bb13ab0b4462c43bb8776272e27f8d2a87770fa41e583ba932308042f489911396182c31188b30ffa0b446ad8c24939708042f48c8917f61ff445989a78fa634aa4c8c2010bd20fa44c8860b13f126464938c88931f1d8c5bf457182961d8c2b848ed8d762aea44fc6bb1769148e4d3860b0a4633940fe839917ee0b4461c861d0e1e23b44c8452383fa17a4305862311661ff44ea860b0732)))) (q (q (ReplayFast.packedGroup 6 0x3a245aa40958eda023c119810505aa2b4453d8b3e811f023c0f9809483ef109c60940958eda0254047823303ee17b441541f785aa17b40fb83f10c1e4edc31180d3023230220fbc5ed0ed60fc430786231816046645987fd1162480c1ea946b03a602bc0fb4095811e07cc3b6808f046602542f583f10c1e4edc31180d311660da429d811886d30f6c4cd409585aa02540698d310bda0da4456931709ee14ee1078a9089ef183c31188b3105a302c656826107aa22ba1b4c60f0bda188c126c8b30ffa2a4469387b7181502561f88094823332a44ca832c812b17b49db408f8eda08cc0828119164a0e241ed861d011e1eac40c82d50c3a1eac3878413232e13dc57e83691571023e30282ab071214b429d851d0b42027409681bb012a05b42c880bf095a137c26d808f049a2aea47ac097142113de59f8ad102022cba209cb2f0e0a2cfa155c66d163504663b68233020a104c1558a2b09ee0b5408c44f783fa28b40808a248827104c1558b3f0bda02ac52184f711ea2cb43858863120a143c9fe48f587aa09cc20688b30ffa23f40e981150d724ad447a4a43944a108c51644f789ee2cb489d8b2689ef108c20684f716650aaea3a82aa945707f451542ab8556104e16a8ad085572cfc20993170daa0aac5974413922617b41ea8623166a22cc3fe8413145d28d63858ab8884f0f64213411b8262166c08d4a2781a6302a50dd3b713f3034c66b49a38bda0fc430793b70c4609fc06988b319aa268c3fe8a7708c925f61eb9343084d10c6218924c927b026c54a493b8136289a48fc097005123d656188ab16311db6082876d092b07fc24a81f31615041e0698106892b187435d8494865b17b41f8860f04fe4edc3118061019622cc47e88ab06591db63b6891f04660fc447a491f8eda08cc48f85ed07e24edc0698cd2923f08cc3b68cd7214e141c9b2476d820a08cc3b683e90f4b244c4fc476d820a2c3a287c5070a1e2c42325c0e91a79123e5858507160908ce0128c2483ef04544e4415387de183c2f5862304fe4edc45981530ffa0cb405087a4804b041448f81f7004a08cc0828ae10c1e192c16a83d9071204c43b685eb091e2f2c5e393190a1e2f243129409127622ca247c3890bd64b9422d85eb0f1223f4a36848f12771cd4372464b8c1e0f642138c5489171c2c24589048a7716840904025820a24ec08281f704662b8430785eb030a00944be8c3507d60f341d18427240618a40ef84650ffa22cc49e446580c2192c0e94025820a08cc57085eb004a14ea119c1f7020a1194119891f83e62b82119cae118be286c307838907b618745cb881905ba1c5c16a82330bda188c45987fd179a352448f8c46943717b416a860f0c4622cc3fe88b124060e241ed8bcd07aa3524a3581d3188e02bc08a89c907de30bc16e816d145127261c483db03ba077c0a080c9036a28a4048809707724cac1084465820a119449dc1f303fe2b5a104c0350411119608284651276183c61c85ed0c4622f442e8e4916cd253e0aa891092772b5c56e8941117a21747248aa488cb04145708465186e0fac47ac60f13f111960fb84650c1e21f46208623117a217445987fd1162480c2b48185187227143148e4900c247f4705842b01fe00d4050815b0fe2253c2b544658c3a2bdc61c860f121222f442e8d89179907de612810508ca29640fe8ae111ea0b540fb8c5e91eb0b5430788f50e9e24ec0ab81150bda188c45987fd28aa2f3249dc5ed127523d630785ed0c4622cc3fe8bcd0f6e31520fbc1f7116617ac10783db11ea266e16e8383128524ee1078c2e91eb30b45e189c918551196082861d08ca29bc47a8ae10c1e0fac0748c5e88cb2d0c30e8a6f08ca15dc47a893b2852286a49dc94b0e5a2b6a47acc350a771aec5ad44658c3a41ec232853b1336295c307869b117a21744a5893a8a772b5c6198a350c1e14ea232c627116222cc45e92030ffa217451a84650c5223d449d4a3594a62f143db8c3293372b7c2838ad892773624521446588ca286a082c105122d0c2e3058bcd0616317a48bcb670d763172457c2dd070609e241cc65b26d904160828737991a126635d8b72858b1cdc0cb81912041062e79d8f7503163cc2155c50712750aa67e785c305890a9e4cd8a84820b041430e88af09320a9c1fb83db15ea0e2420e82d5090e0aac0a0876f0f5620e42f682a90f932dfc35d8cba8553182c51a89170e0a141c15493170daa1f2438e42a98c16187c458883511362ee4154935f1765245e48b8bbc946b245c5d648398e1e32dc1c78bb506d208bc8b645038e0a04041548bbe882334ac69f8c1902023502155c389259a037407080ef05550a9e24c8c970c3a335c153876f19c21d8c3d88ce50e1e2a22153ccd713660fb430e8b65146a2df49c085a1012e33740648cc50a062e4455a822f19ce0a9c5fb8af70182087c20842a78bda0984153883911122eda43fc88910fe480430f491786d208bc48b4b99a84a2272540c09b13852926540923b14912c7e3828cd6915f041458f88af1386026c0fe860d0bda18745cc907b0c4622cc3fe8cdd0f6e2bdc5fb4b9985aa0fdc04d860503fa18342f68bc109f6141c2818bbd183e341c1bf83d50c462e644598d370ffa1d3c21f946b03a602bc08a930125912f0604d81fd0c1a17b430e862511661ff45dc83d50f6e) (ReplayFast.packedGroup 6 0xed412e9134849b0b747de823d024d092643e8131262e1d3c0da832114f24a9a11fc60f122508f60e189a6805f01dc0178085912220dc2e980e5012e0cd4122402f80ee2244169861d005e06ac3d89108805f00bc1f080771122058c41b85d50b8e0b4c1fe81bf0c3a02140de812704da08f448d4085805e0f8403b88370baa171c44883fd26e6039416981bf0c3a06943d8888b115a3d4486a87a3206209242d590b308e2137487284931b4e03ea017c2d30c3a1ebc884807705a618743d78f5101ca3fec02c90d502f20ff49b9876f000220dc2ea88cf112207640df829f030a0694818802f047e09248598259136a2d5c04286230f9e22cc3f187fd12da191a124cffb053e0c5418286c7078a473407d8fb9056a39740509115102a2954879423fa1aa1ddc88c423d862e0c1a107c86719a1062e5a3842b168901de175820f05a201da0b9cac112fa2c1a05acb3522ae2b42055c60d158d026e4c08c92812b04cc5ed4077816a01dc04a809b112602ac305911d116622f447e885d02e616bc152848b1b12293c4968a4682e7288c516923b143102ae04d80ab12762a0c49e8a4b152e183c49b409580ee02ac2d78094819b216c444911c810f0f548aa946a80ef16dc04382eb041e0b4c5668e451c8e02d430e91090f6a18044568527019a062c7a880f901ea05cc37590d521660e4403b82dd0c860a5c940830d0ac903364da80cd120a222440b82b08317391412f825704ba435486190b3056e062a066c59104920b144a58b85168e2e342118b8e818710fc25240878b6e147487f847105d6083c14f9109010e03d407784911f723fec4d090f2810f16dc884851d21fe11c425980b505d6083c7a8823d0a6622b421f859921ca00cc21b886125c2021c07180eb05720b0414c90c3222a033487940879ea200cc23884b3086e21ac3ec82d30a3a3fec07d805901861284043823f072205f486a819120e908f62db8f5105d6083c169851d21fe11c47228e47016a0a7c15d80eb05720acc1608fb92186445402e869d049a0c9c46e823d104e4de4310884b2166094c18490d4849b0e44126867f21a90aee7a8910905a6147487f84b31ff603ec06182bb082a08fe722817304ae097486a90c3216608fc4df4415936e43943638489216643cc018869485773d441c8824d21aa06443e384ed0a0e445451f82bb0d210b1635c8a3e849b17b4162860f04fe188c1f7824d0a0e32ea162c913167e188c283824c817f09b406f84ad017e02b2158c6270bda143c3f68622854f193c32886f084932adc51a8aa284434da4459420d8d9e50d20c5c2b109e105ce12d825f21663d4407a86ea82330b140c540b585d6083c07285b7082a22b405a81190c160bac10782d1054d02d6175820f07fa02d40f2413387aa17b40e9412b8b8e17441fe81bf026608842b280550df20c1494340b58b6e04642b482eb041e187420a88ad016a05cc0b782d1054215c41248133088e04ac28e8acc825704ac2d99320816b105430085330b6e04642b482eb041e0ff450182d30722482456690d50ba611c421f851d2592136487280f5016a3d448598259041904ae095807d0531191e7fd8f5100b24fe47dc44158b6e04642b48414854f0a9c1ec8b6c854f026c449890f0c4a22cc3fe88fd054e2db45248d810846291a2dbc61d0b5e1ec208cc1190b5f0bac169820e8b232e7c5ce88ab1691046632381190b2218743d9910905d6083c2c886470c3a1ecc2d785b30c02147421f8837112243fc69585d30b6e249c26d4299887e4b2420b92690956193c37c412b887e15c4964841709561b1494b86f92426193c099812b05320924748464785d6008410745b78c1a141c66f896f0c951646175820f004202522bbca9f0a0e2a422b8c26d265515b60828749041d14ee069856c89ef0f542db420f841e023c082894511622502245c82915090e666c28155240622c488e85b912210d8e1ed88c4841f023c1078233020a0d8a1c1cafb0e162afa1b1c3630bda1c0a1b1c36301360f6c30e839907e60e0c24585771d4d122e1cc838307e60d8c04d83db0c3a3a9c1c182dd0c02279a1ccc56902fa2bfc0a5836b20ea106c83443638ad218742d7836307060e643c487ab23260dfc55d4399813617b488e8b4111661ff444a8b350f6e3e643408ad086c72cd430588730a4a22c444d857115fd083e0478233020a083c1cc872706c50e66393809b0bda1c0c88e8b0d161622cca5183d90ffa23f458381d303aa1e3c3c68115015e1b5439a930d155210fc35e8b0086c7287c5388919065a29ca152ca71148a29cc2f5848a841f023c2b480958c3a1ec404a411981362a62047c08f020a2cec0f9876d05aa04140478b3b023234fc30783991831046608282330eda023c59d820f1a3a046460a85ed054904661f8860f0bda0464311420f820a08cc3b6808f167617b41078c15054b1dac603420f8bda0a941c18a99041e32da152c3d507e217b43078a990c4609fc10788b3028232dc3fe83f305ba0d3415281d30d5a4e9c3234095915a1052047c76d04660414047809503e60b5459f83a115a107de0fb8c20812b08cc04a876d011e0b5427b83631a92307a1b1c60f06c513de2f488830c1e2b5445987fd13c10da61b484f708b62f947448b5289ef32e47448bba86d3183c56a88b30ffa23f46a484c717ce)) (q (ReplayFast.packedGroup 6 0x11430e80b7017e0a841228127107603ec3d880cb019a18742d58fdd038a4172066c163024e09140ae85d30b8e17442bd844703561594270940d062a04aa065c7b107c241ec44587a30b56133c0de8311281902de1758025020a001c0bc83fd26e622440b188370b8e233c07280450c3a02dc06680d1019607fc66840d183fe2fda066c1ff19cd032e20f88311a5d02de3d883e111161e8c47892790e8e1d341e093bd059902d60ff8b06816307fc582409b83fe2c3a04aca7928d249bc063404585d600bc012c025167e0094476402f85a60412012c1f3000f026c1758007020a025401785ed011e009488e88b3117a23f442e87f5008a2c343858b0a808b0bac003808f020a025401785ed223a22cc47e8077008a04c405881570e6a39645a040b181360f54175807707120f6c003808f020a025401785ed223a22cc47e802504c22d043bf894305b20e0a04dc02f019902561758007020a00bc03b80450e2e023c2b489d0805f17b41758007011e182c31188bd10ba22cc3fe802507e209fc0a788b1276e03440658095005e01142998077030a026c1f882eb00ee061453b820703a607544b9820881371fd44d140958bda0bac03b838907b601140178007004a0fc4098808f0c164edc311827f01a622c40a081552406056c51482dd279a03d41b489c9193d00be2f682eb00ee01140588717000e00941f88533011e182c2b48185276e188c13f80cb116222cc45e815524061ff442e802f0fea0254a3580b7013500be03b80450e2e00ba058c2eb00ee011438b93170e9e001c08283891ca20104124404585d6001c0478105008a250445988fd016202d45a040b185d6001c0478105008a250445e885d004a03343fa8b0f05d6001c0478569020a01144a088b30ffa17b40669455022a51ac0578d4907aa009413083e1105a22c444d860b00ee18741c480b102822cd459292210ec62bfc16e881907e626ec13c86c7249a03662f085de819b0bac003810515a101161758077008a17b4003808f128222cc3fe9455022a18742b4802507e209fc0a080b1117a21743fa8a1a81630e240dc404585d6001c01283f10bda289c9db402f85d6001c047802507e217b413f8155276e034c5ef400780ee01140c5811b070a02c40a985ed01b2001c01780cd08b6077c14b88b3223a0ac20efcb21155a0dec4b840cd9672033455c418b8162054c06c8007005e062c2f681df15fa2be44a6838283bf17b4215885b111244741588b388317011429380770b3602c40a980d90bda001c0178aff07ce10ac1b2898b10ae2d043c386011649036600382b48163001c12f40a391f6241490187cb05fd001e02282eb00ee028c00387170162183c299829f030a17b406c8623079622cc45e87fd10ba0904a19837b177503360668e48816317b430782eb00ee14cc0c286230bda0f2c45888b3117a480c3fe885d0c52062ca19837b16a9001e05183eb000e0bac03b80450a660a7c0c28153079602c491388570ffa03641208cb90e4234f2058c0a305a602c20c5c3eb0c1e081c1d14153808a0b4c11e40b18c1e242445e885d1c92062a051c60f0bda188c022807705a602c438b8bf7116623f405140b18bda0b4c02280070576183c31188b30ffa22c4901860f0a660bac03b818507aa07540e980b70162026c1f78b750d76325204dc1df03ba018407f81250fd216b44c981551355001e1758077008a0a7c0c2887d0236026c0a98006848317ac1f5860f116a081c3f0415387d6489c42d88890bda205a003c3cb0c1e17b415b8629000e183c1f585330d4a053642a88570ffa081a003c60f07d60adc0ef86290bda2f9c1208c1d12e62d541b0814d10b6519c4448987006a1034003409b85d601dc02282d310fa17b4293859b0c1e04c4299818502a60b041eb82c511f6241490187cb1112026c64a83ef05fd026e175807705a617b43079203030a026c17fc20703b9026e1f7809a840f480c3bf81df040e1192162d46d24761c2c39a93ff19990b0667186bb171d054e5ed8bf317ea25940a942bb97b60e645f742b7a40621541d1824188562f9a051c2d3014508f6a3f88ac83ef0f9c57e415ba86206d2055c8d71809028e672870b19cd0116017804515a2011405583e103ee0f2c30785ed0c4622f442e93ad06b222cc3fe91fd1c1600d44e280a11162480c31480ff022a05040308077030a0ccc0ad856901462fa20adc15b0fe225dc2b541f7808a0b4c5fb4045856e100401781f701560f843c180770c3a1ec415d8aff05ba0e141fc824d11d608f44dd918f0e8e01141208e4505fd011603b82dd070a3ef44d28029008a1a4455d42bb87ce1e9215bc1f7056b00bc1698b0e81470b741fc88eb01461f6c1a640d98bda0fac307922712f6261c42a885724061ff431481df28d6018407f80b70162049406c87e30fd107de0fb85ed056d07de0b982d319c905ce16988a0815700bc0b981f7159200bc56780ab084d07de0fb8173856a00bc15d8173166a36e445989130d3505ce16982bb056a00bc0b942bb856a00bc5a042b5856a17b41698ce7056f0f5447c42b58bda183c31188b311fa0f5c38588f9056a0b4c66c42b587ae183c4fb42b1966e108c59442a58ea2352214cc86d08110a5e47e86e50e6a396212fc02f15a1096618e806b049907de30781f684af095c1da8f7484af) (q (ReplayFast.packedGroup 6 0x216080808502860412042c0d1008a0b4c5fb808519a104060128067020204ac09f814f996e0544670413f808a0094033812b0bda04041e5813f271605e43548165119e037426a88470052025c21a835903fe26a209fc0071942318c5f1867106e207fc4c5412b82020114012812b027e053c0a88ca517d230bc1d08cba82a34e2c3548165070e0374423891f0869053e080812b027e04141e885ed0c1601145fb8cd1187202e41308cd7172213fc10a861f24aa09da09fc17905a6325a095c60b0202011401281ff02564e2c0bc86a902ca03744238029012e10d41ac895112820fa4466895e825717b46528be913a64472080c12b008a009403381011832347467082d3071e34fc4e5814f11d2239c4f24067a702038406e823700cd04060958045004a001c08d81ff0202215c42d87fd111247f408a8067119e148c68e406782ce166c264806682570344003812b17b230845fb83d105a6058a095c0d1008a04ac0a880b9020a0b6c1ea85ed0c16055c0b18c5f1a6213fc3b1861f027e22c20b1c1050bda0c9c2b4876f004a001c30183dd0e1e245c24392630371055e16d860b1362335c61c835f0ec613fc25383ed04c2187c45888b3108a226c426887922560cc42e08781098a08d49fd84590c89054608280d10bda0c9c2b4876f008a334462384c11a421c3c6888487031504ae09582d3010b17b43058cd709fe187c4598879010904ae1698cd081a30c9c2b4876f01a1046e0828021191104060ff8706810b334467280b90dc62492022c025000e0114082812b010a05440808c5907a61dfc65b8c1902364c12080c025000e0114082812b010a055c0a18cad17d2040465d4157828630ba095c601241e4e2c35481650ba6037454e8847153600a411b8097275502160128085025635040a8c61b02ce166c293858d26b2019c4549276825700940038045010a317c30585ed025504fe4228761177d04ae0958d46810b021409f40d183fe0542042c007004a0114082861d02c6055c022870f010a2bd41ee838f196e30644ee8bb5090e089406840858f62021467041578ad21dbc0b18007004a011438781050c3a055c1ee89dd090e08942f683d10f9206e616d83ed0ec607440c58c1f03722ef20e8c3ed05b6302c5d681b984c2085473383a483170fb416d860b0a0e1c1430f8f1122fe22cc11793bb16ad055e2b4876f0f62339466b8157192d058e0038025008a1c3c30e84010f6223dc042838f03fe4452042c7830c0206fc04241578e0a1d8c8fc414f98722bd462c413f804a001c022891681cb1aec5b340858c364dcc0b3859b0a4e16349ac8f3f074e1aac09f40458c0220dc4488085017e01142e9816302ba09140d282a1088e221402a40cb9a8e21dc69840b79a5621dc69f40678a4e0e5a022c837112202fc2e8816302ba15ea017d37f0ffa22cc2de84e4804b2f4c01785e7004a04149bf87fd10ae22cc033804501962bd4072404590e604142f38157008a483c304862280cf00bc012810526fe1ff445985e7016e2bd403340b7820a4dfc3fe8857274a179c0a78157016e339a0abd393020a1c1c4c8414f820a4dfc3fe88b301cb179c033c8cf0c4501163838c290fea2f8a012c2d3112205740b189e9119e05e407280850bce00bc01280cb00ce01140a7937f0ffa215c45987070d46329a0a7c00717ae0a94640404590e60744022406790a601161e583ba804b233c2f38007054203ec27d8625004a22cc5bd87fd07ce4dfc632402f97a601142f681ff019600bc0a78af5119e306468e8d2b00ce40520a7caf5000e3222017c02f15ea233c4f988b30c3e25244cb8d108197001c6688bf718e240544d98cd700cf1ff427f88b30c3d01162f680450196019a0a1c35f0401019e0a780671826349c69b81011a71019e0a782d3020a2bd4091806727162bd4208852506a2032457a88cf16d2351c698850710fe239438e86d501e6285a033c12300ce351c1d78d3e80cf233c095835100ce14942838d2a825732f46988c210a0e187c45888350a05032e57a814f05a6041430e812b0e1e121c065876f1a6632cc6938d3717661d8c38281428197233c0658153913e34fa065c15702a62eb4656835d0195055e0668cba82a7141c30f89f31165053e0a782d315ea316462e8c4f0a0e0c2a0a7c2d3020a2bd430e812b18aa31640668c2e825718141698af507ee483c9c5838702ca174c07980ef01d60abc0dd84db05c616ac22186b481a308541179126808b0114068810503fe30e40958cdd272607fc0918ce7075e3382095c10507a207fc66e8ce7192e2fdc3bf8fe102370fb416d893481a301140ff80b6819b0b6c1af881081970b6c40840b7820a02dc907938b2726174c0648c391366335c66e8ce519c2141c09187050a4a187c43f88b311ca1ff444a871d03ae14f436a80af086102de08283d1187202dc9c0937301920f944d98cd7192e33945fb850705b61c1413082a8816f30e438789b307a2335c66e8c9719ca2fdc670812307da0b6c283870504c2149430f88b11166498442688950b863b8c29e84f50a3a11d4662404593d2021444880e502f2058c0ae82a101f613ec0ff8cdd004b233c0038c711722325c5fb82db02460f3c10a835d05ea4ae2003c025000e011446f4025804a001c1758105112205740b188370b8e039404283fd26e6) (ReplayFast.packedGroup 6 0x4dcc67040b787ca25fc9b984d4804b019c13c80110c3a1ec43b8802f0c3a1ec401280ed004a0fa40eb8c5480cf009430e87b100221dc413c814f016e2c3c03380fe816f0f4404e85ed2796215c42d87fd1112074c08a82a5016e1684158811b165d0ac60b381b6854b313c3e98c46829f0f442f6814f01d909e6008861d0f621dc4012827903fe18743d880250e1e30e466b8ce519c21c142d091e884f307fc076c60b0bda1c3c498861f1166225466b893918723374672870501d909de05893b713f230e20acc245155d03a60fc87a6804b0044168801105aa00946628c3d1a0e21dc67c402580220b4413b80248137180c2b086d30ab90096152809b004a03a461c8ce519ce26c41968b0e81d317b41e5815911f203a20acc97f06e209e44a8860f16810096008802502b2339c07f868700cf019c6704159802200940ac80cb07d23aca0accc5f02b2313a04dc01103fe07cc04d8ce7004a056466b42af879625fc20442a5802218743d8877108c610bc0ff82978d723392074caf301d2182c04740e9961e2d044bf80e884ff48bc6734279a796485c982427785aa0042126c3850499097e495902a84930f4450342419182235211ec5f10a7d003e009800e846b17cc7cc422180d619da105c3c7140908260f89432840f07cc4a540b187d602c20eac27303a90806175856c811f0bac04741f98f061e620efc3e305f9040624985da801f005c00740458f0a082a012c2d10209004600881d5008a009408085ed1816301444182d31799011602281d5183d0116022872b03aa1ae45fe402583aa00940f98ad083ab004402281d50e5604040f9860f107e344469091771195075e2d3910882571b8c09541d5839226e45d041438d7e341a080c025167e009447640458202304c080814302f201120a1c101028507466438215176506e62098ae083173c242a881bc82b729e40da41338c1e07cc11086228203001c012815b0c3a1eac09981010e0207cc01791190e7e34e2080c60f0bda323c646870b120a222405a81010c4505e60f9802e82cb1afc5d4415b8266056c0b281f3005e34da0b2c13302ca04cc0ad801107ba001c0f9802f1a3205e41e785ed03e6183c31188b30ffa074c0ea80af005e32cc1f793b7019220ec35c880082b7001c39b4133804a0044099815b070e05b429c82aa82b7001c01285ed15e62cd457f835f05b62cfc5098841111202d459741338266056c0b2c60f0bd202e44974133800e04cc2f6802502ca062c30781f30c4622cc3fe88fd245e20f20c5c18b16662cc417b8ab08317062c59c8b3705ee2aca0c5c74102460ebc49c88990f9a0bec55c41658bda059430783d503e6188c45988fd191e2c544558c8482cb2bbc5788aed15d6182c55a850715d104ce00883dd000e04cc0ad81f3005e05940bcc3871a322ecc3028375042a498c85041658bda183c0f98623116221140178d33121a32ca0adc133004a2cd459d8741024624e444c87cd05f62aea099c011004a001c579860f0bda07cc31188b30ffa04cc08a815b070e05920adc61d05a608cc1f8827f02b6050404e8a0e82cb001c0f98c89073231920b1d3eb037604240c141578dce26f209fc2f9027d053e30589ee8293200c21e413f87ce520a095cd210dc2348a092c09d094503fe0178cdc81630fc461c408d821204f2030c15f108d00462f6808d00c2183c31188b30ffa004410780b1002201840468ce517ee17b4307862311661ff4099946b022a02bc0a486b9198902360f980618022009458740359a4202345de4011827e02c409585ed0a66183c31188bd10ba22cc3fe83eb04fe27140c28d8902c60184003896323fa382c01a80ff024a0284008412b827e009459f812b0a0e009459741498b4e1c320a1c02515a104ae31388bd10ba102c1b88025000e053a08dc7d3081a2c8205ac60d0d6d02c60128007023617b40a180b10256183c31188b30ffa02d2095cae3005e2c1a05ac0b517da4dfc5e740b59a9204cc664812318cd02c608d8025000e18740a4812b03e650742f680b5202a1ff445980b08287046c2f6813f0286183c1f58623117a21749e585ed0c1e188c45987fd000e2f646a48c7e828704fc08d8025028617b4012802f08762c7431188bd100a352456440b181621834203415186e225420a7c8bd10ba102c1bd8aa6827f009409f411b82360094003814f02a2055c2f6934310be188a0abd42902ad058e1e388f882af00940178b3482a3001c08d815118da141c6344151804a17b41e588f90285053e09f81f3091d050e0038af28237046c0a1861d0db9050e0128007025618740a492ed2902508a08dc025092a189c45e885d11661ff4003811b109e147401287e70cda00bc589411b800e31c428e811b004a2624336413f83f2026a095c1ff03e62b8a08dc00718f104060f98ae881a311142b18fc100a9021630582e919cd01160038bd8804b0094033808501a2053c068808502020114012806702364e2c0bc86a902ca233c06e84d5108e00a404b843506b207fc4b5411b99422f8c0ff845a81a302140808045004a001c0958105027e182c2f58143023605440688cd6828732940a88cd0827f04ac082810103fe1a1a095c0850202011400381790237182c2f58c65195a3294068c4ff135d02160428101008a009403380070236306468e842d1a55))))) (q (q (q (ReplayFast.packedGroup 6 0x50c592851f268e1b0431f85d10ba6032c35c8b1a82870f242fb850101721b8c25384c5110221744198148827f0dc41e483eb0c2607c4104898b13fe248c3b98857019205043fe81431a32147c0e885a9027d074613981f703a24bb406d414386e2082442b87fd0c260f240f887730282248c06482730b4a050c28f86c1141a07dc2a8934f01b61a2c98e41f78dee03ea0a1c37103e20fac4c580cd8d762ea2051c499006b009459f8c8d07d607c40fb80a30a3e00d2051c5a503e20fac1b883c90d8208244c588571a421ff4506806382862ef2012c007019a34ec06680251a82009405180cd03fe34b469a84f90bf2018a0ffcd4106e248bc483885d04122cea066c007004a082c6a2820b014600940ff8d350c321eb480180cc83ff082c0ff80a3004a088c29086b91a11088e5a087ad03e218fc4ff85a51a71082e00380a3044648bc483885d0416306c1688c5a8447028c1b880250f5a48bc4808907112e217449c820b041208f469689eb044508f61bc8ad083ff34fc0ff80251a8d033665e80cd1a7107fe051802503fe08ce003880e83ff48bc48088971272241c42e81ff1a5a256c111c371078e4b9c62a41ff86e248bc483885d04122cfa08bc47f264d028e0128c8f1912001c6458c8d004a028c69a895b005d028e0ff84fb0a3e1484051870104462bac5748ae715ca1b7c25381168447147c0f8823304462f52119c73d223218dc88240a38bf20f340c2853304662af45e883eb0c2607c405184c6846714cc1118ae915ce12341688ad2844717e41e6818507d6184c0f880a3098e26141688421184507fe3d681fe840f17f46b4414d83e20fac2fc83cb041205343b941ff8c7e16943808af3190e07c46ef41d598a2315c6748c28804b001c40785ff177200940ea8af305a2309464181f107d60f2c51841d5991a32241648d3505a2248493f876f024b3194612870f18f2320c3b1870520bd0096003880f004a07542d28d65024a2cec69f8d2b1a3a07c423489d4824b00940ff8007101e16946b282d101ca082c42a920324c2049438f82018d762eb2092cb2f164a06e430886b9094e140427a8b1b08ae148409241ff86e20f1c6978b3f03fe0b4462e41ff83e20fac9ed41d5804a0dc40ea8d331676048c2f981f1041248aca3c41d583aa0b4462a8a2115c10756105885510ae480c44a893903a907de69f8b3f144234da012c007101e17fc1648d3505a224843b7927f004a16940f981f703fb1ae468041f783ee30bc61e81d7189d07de1b8820b10aa21140fb86b9193907de3b186b9099a2e820f9cd3f1a0e32ec69781d78ec6238a012c3c7026605e46998cb7024600920bcc179041630bc0668c5482f3215c44a8939027f1ae467e41339a7e32ec0668d36820b07c459840cb887e36843c9855c816f29b42429440811f023c5d8873f16dd023e39e874116e102162a4840480ef16a428d402f990e254c6324027a5e208f2012c741027d008637086df17d500461c6945e800f009c0ff8011004e07f4012802f0042001c54c4025802200bc03b82d50022009c0fe8007004a0f4452c8a9f15222a642bb8a510e7218349c98ba504c229ac06481d680ef009c0fe80ca805f1d24013c027002201da013c085004e00bc04782d318e1023e0178c8d1612320a042c085002200bc013800700422982042c08505a6009a042c02f002231c405b8a62805f009c2f6802f1ab61ff445986230c1220dc11f402f805e00440138a2f011e008454c402f805e183c04280110bda0f440bc81330c46045408e88b114d62a4c9018d8515324ad453f86b9153d02d611182e4805f0f442f68027005e356c08e87fd026622cc311860d119e273c597402f805e009c2f680111532273c517823f0c4622f442e87e7135900be00886931385009e0178027040d00be0088a59004f00bc0fb802707ee17b40fb810506ee25641ca86091cf1009e01781f7020a02d401388570ffa356a05ac1f7020a26cc4ac402f802200bc04281f7020a4e9454985eb0f120bac05a81f3153224144318889046500be0fb8105010a004455085ed005e080453a83e928f629443fa885b130e023c444811515324ad4119ca7f176e2a42100c01103ee041454f808f153215dc387873911fe2e92017c01103ee04140178a9283ef07dc11f801104022bcc4ac8a2e83ef00440fb8a59040f08cc62785ed1ab61ff4459840d18b907de2f683f10c1e004410081f7128e256464141f7953e1dac54841f395424c1453141e587d607da0ecc51d151d075e16d83ed0551075659a871f1a4d074e1f787be82a31b644068aca829f1d8c64b4079a4fe207c03c81e4823729e440540ff82be0bc2076c6f51b75001e008808f020a298c1688006811f0bac2b480110c3a023c54f40cb802229d205bc20715e500960f98024816b1a1c550408f8d7627f2042c0111501019e1fd8a02804b08040828a1c80230044168801105aa00440ea861d0f6200940338233010a023c638860f03e617b41e58c8d131a1094210850d191e1dc463f408583e607642f6911d117a2174157827680cf009405881f30bda09dc30781f302a100963b6806707ca02dc0338025016a335c6728507010902d60ff83e90d0e317a033c02500ce00940ff8eb30196317a033c5ed04fe24144448cd7016a3392012c06707ca009405bc0b7161e) (ReplayFast.packedGroup 6 0x22320a4c0f902921cca162c09d058900f68d9844f241a00f2162c2d5056105961f180f501f20b542ba8a010fe601044e382b1264e05940f8866c82cb022c0b242b1852e4c9a104c1f701de03d407c809d012e0b543d6863f0b3e06cc0d781a90b4a08bc22782c1111a0ac41ef820885631c0415d82b08583172c39742bb804a1f12158d1e3022e46e2117c5fd0cd638d42e991c88453172c83c420b8f7a4cb201bc03724e9082604b809111ea08441044107998632fc4ce8b0118622e040838cc0840307dc07c863f0b4a06a40d780ef01ea17fc1f1863d24be1e8c2e885d30de60a1405688f502265014173875883ef02740ff41dd812e024410880f9013a082c0d985c90ba218e40ff417186ee4f52042c085166d057669b808502ba2a7c08f871282bb02140ae83cb03e20fac5de837b27b634ba0aec15d010a07c44ff8c8d0a2a184c1f08783079607c465d8c5d070a0b74168824d14522ef40a0837b0ee505766a383cb010a2c541e581f107d6450a0a5c3cb03e20fac3b981dd06b220244b081bc810b34dc59f81f30296186420080851a0e053e29085a90155021659f81f3029634d44b783cb029e050404284591a5d02162928cbb06ca1d8c0428572829f34d42b4876f08e2186469682c903ce49fc6978459197631743b192cf177a08bc8ba414b83e62cfc69b8a9f056205040a589e312b905260488097035206bc07a80ef04510486546847d0906468206cd2dd037903360a78ce0815718fc99c8638811f4e041cb85c901e61cca00dcb5f0242006c69683f700f21c3c15b82bb05b2023c28f82d5040202ac6a08d011832141447940ab829248f2047c2d50dfa02ac160889e803734b438782b70576212400d88d30199006e42491391a5a0fdc9c981ed16be037400d94a102e22bd4090870f01c20adc15d81bf039605742fe802f054216142c185790d6212ac38780ef05aa106c20c80d9011e105c9488f5303ee28e45ca8b7906d6242a0fbc2c51741023e52f84b508923d4c10d936f05c2023c5d6870520c61ae4167415d909234b438782b70576033616a80cc824314845af80dd056e528415d8d2d0e1e0b540ae812102de114c0fb80cd819a08020fbcb5f01ba299429082b70b02110c0fb9419093d033638286fd0156475c28080cc82bb0b54696870f0a420adc15d803b0b3a17f437e82010e0a02ac8f2412185aa34b43878521056e0aec09088d305b504860ae812105aa34b438782b50a420adc15d82cb05b7080438286fd0ede02ac8eb80030a021302165cb5f294203840bf8d2d0e1e0aec30c85fd05960b6638282008597043c50183f70836106494980d9117e3a7c4ed415d938604862908b5f01ba52840ae824511ea16a4252872500a2106c09042c58e0a141446442c1a38e0b1407780f31f1e475c160847b19dd0b16605845917f90b0605c80eb1fbd0aee69680e4856f2d7c30c80f313e90ad630c8932856307ec1e58870855f17fc2d8873284b30b7412c91e685533a3451b93bc854b42ac12d90cc84ff09344dd42798cc213ac33741f78c9e499a095cb5d0a4207da055c0ab025616ec69042778b6a2b143708b2284e32664590423f91ba29e42e6423d9f12063484a41978e76065c7a581951e59065e0cb81992059088e127845e8417069c33342098a5e501206bc78328a64c5c3eb403587c21e8c39a80d719ca0f84179803513860e2498185a9083a0fd469b820b1a7e082459f420b9656343467b8d29195217bc219852517323d7a01acd371a5e0bcc2f9811f167e18540f78d211a7e129c01a839f0b89082662e853b1975035e1f087a30e6a497c36a86170b3e16744e1863d09f6130c6698cd9199a21ec6614007800e035a0ffc00704e107f6003851883ef001c5b141f3800e350a0ebc13103ab1d3c2b041d18726142427e84f3204906d61c9807109e6221a0bcd04f08ea41520a8c9c303f607bca1d8b030a022c2a0a4c4590a0a46fa0a1d06d2986439a09fd1bb103e424a092c61502a1028e2d49346806b184c0a386ff0c6a1ddc3e14031a04a134c8688553030a06049a5804726e900b647793891e82432c24190c511de3aac01680351fe100b675590b51e82432c24190c5090a43244778031005a2082018c69700ba08e46a9829f0e1e433a016ce1d1c3e1f74946802d214200c405188b9219a09cc267844127a61a1447886fb0a9a004c36582ca805b4c4c36382c71f5209cc259802d0e85028e10c80f71f5100d685a83250c9e1aaca6187d5000241a41a98513036a4b6a017c5fd0c990096003880f005e009401a80a30bfe2484064c1fd1a7d028e6968d351912256c1b884f90792075413088e110aa028c81d877f1a81028e65a84a9195d00d60178025097a322459d81f106e2082442b87fd26fe34cc10488570ffa07c44c583c90b4a3474695851f0c2a248c3608773019228340a081f71a024d3c345402f800e203c01a8d2d1a6a00943b7802f014604940bc81338a4216a42ac8920824b18642fd86c11242147c09281430d7233e2092c6b919dd028e69a81331a6a0b242d285fb124249fc0f9402f806a34d43b78d2d05923234051802f0bfe248493f8124814700d469a876f059216942fd892124fe319464181d718f100be0178c8e806b009401a80a306e204fc0a48b351272204444c839b141505262d285fb165e)) (q (ReplayFast.packedGroup 6 0x18f452e824301f6037407086af0b9a078c387852b27be1b3c24486ef0f5a1dbc358829a84eb44e401d93de84d31eb41604263a9864ddc0ef4067802649fc0ef80ef248a019c0f340858bfa031426d82c101da021212fc51f018a1864017824301f6234c12281e3001e0b4416a87ad0586154c2d8817703da08c2122c0c505aa07a43d686f50401090e077882503cd08c600782d504360e440388f530f5a4e14161421b8a3e0b546b293468413003c4e14201874e23620cbc64f14fa1a142aa81970a26383ca398f5309e623bc3ab90c883ff13cc0168ba083a304e40e841f38726270c0f983730b46167409c84550936144a0f9c393138644b4226845106e6144c2cb849a83c3072427941df8f2214d46b341c380da13ca0d1d0df043a42b20c4c71b0e2a43e20b3c4f302b2270a0b1c1ef161d056635d8124829f3c9c23f8f2882970f7c34f93d3225a0b1c6da4145970e44ec6734133a0d228cc0a2866c82631dbc000898f176904960fd81ef161504468348a8b1d5504160fd823081370df41c892cb00b613f4047c1fb204901963b780cd08c200047b981932091016e1c8831a809f24ac12f8f49031241ba007c08f00b60f7c03282330222013c290800f01360b442ff8d65020a195425241059aca148407d84a514ce1154a328864811f0444119804f0a4218fc042c2d50f59016e0328233009e0444007809b05aa247402d838b02c606f202dc2d505a2026c0078111009e08cc2908085268e0f8c6b2808f036e4fac252865500a21ee402d408f9aca0f8c29081691476016c252801504d21b3c22a86f30539021616a804f0466171c0a740658466013c16a813280ab17c4032404f85aa4f3c02782971985013e007804f05a2026c08893cf03e604944378105010a0b2493f8c9b00a9021600782d1013604449e781f3024a04146908979011e0212092c02f0249041602793cf03e6044404d82d116ca185c8f68d2112f2223c047c3cb03e2102442b87fd12ea04540de81b706b205043b986151a5d013e9e781f30222003c16882d5004a323404783c712f2013c0828baf1662314c1b693db1a49013e16882d50136003c08893cf03e6009404781311fca185c8f68d210bde25e464683c7009e0d6420288570ffa4dfc0f88b3e809f06f40dd8109027a013c0a08f53156e2eac30a814a8263009430b91ed191a04c464d844f2072202c10081bc826333ec5ce81e1162d04be34480ce82571c1435e8bac8253311c3828d10824b147c0628929210e03ec53391b2807b0f8c06280ed01f6299c01e4111846616a499386b90466003c16a8ce50b3e057469f41078a3e031446980fb14ce08ba02ac15d19fd00668f7871b23c1003e00785a70b4a07fa007c2d50466003c6b2933280232c7c61c400f801e04c416a8011004a339435d801880531abc9c14019801e04c416a8011004a2e42008c00f0022068c09882330bf60b4416a91390b7e185c29391450b1e1484355838b03961d9c19c833f02ca1c3c3d681df0bc2267a008c00f026208cc2fd8129025e026c16882d50376050400c80252272149c13181670eb605ac0b684fb0a3e148413482430f163d4c014801115562e4c5ca812b181e2e72008c6c30262326c93e8011107100a67cb829d07c64c9c35c8d21191a2eec4bc84e28033026c11981bb05a20b5400c8d35056a023c9e79275019a1dbc5c68c350b9e325200cc00f04660b54168809b0376050400c8ce71aca0044014852100a902d62808cd680ab512c252846f0ab62d62014ccc3197e30c46608125160100461f187830bf604a4097813108e21b4c64d881f00fa1d6c0b6857d077a070c3a28010803308cc3c493470a3e14844ad8297020d003e088800f0032026c16882d500520a4405e8283037a06dc1228a3b046624cc2e885d50bae15841ff83c506020e2a014c00f0032026c16882d504660ad42908933037a06dc89c80fb0bae05641c0826908520cf44cf93468033026c16880150026030411985fb0a42016a007c09b05a20b5408880290026030411981bd036e003c00c878307c61c3c10480550896084405a8243071621f43b7931724fe14a435886da816b0d040b6834524fe1ac405a421187c61bb43bd40b5816a086a104cfc914fa0a041c5855f066e0cf4461405b8e661992007c51f001d006604d81bd022200a400c8fc900b5006616a81110052004c119809b037a06dc4ad93270182006453c8385004a0a5a00cc6170a4e05b41c581cb07be059414e86d50a224e8c93e801908fa3b1202dca7d00b6157c3948754840305b41c541dd868a1dd20b2c3bf14b504462fd8232805308cc04d81bd005217442b0855f0d12114428f80c51252195c31f4029a3da197c04d86c101ee47b40db85d90bba149c40f802907be0592014c09b036e044436080f701e61764446802902d206f416a838a82cb072c0de8fc902ca0a74a0392a502910596939814999364c9a04dc091012e027407c80f501de07dc10485ff07c605242d286c1045235942e8888d013608dc3a5414983ee03e410485ff265a0b540a48025058905260fb82090bfe0524100809d012e077410881af02c908460ee81f7041217fc0a483e301f203bc07a809d012e024416882d5015608a42e885d7111a23d41088275280a057c18d83ff044107760fb80ef01ea03e40d981dd0452) (q (ReplayFast.packedGroup 6 0x11c0148a7d04360e4c1b9803d0b8e185c38793470686036c1f1806b0f26013c27980072199013e0ac804e80d715847e180ce807b0e4c53e80470c7212dc32081d1089e00f43278093048d01962e48c4a80b746cc4b3404f8e1e0a9412d8007a1923fc48638189000d00f645281510a9d00a601483df006203d400c802f045203bc44682d50436013c190831f058e0b7c532402980620064017800f05aa086c1c8803d0052013e453874f268d00f602786ce80630b5400b8019005e08240c082d1001e00f4027821b07221b3c018802901f6299ca32404f8bf612dc2e881d5268d00f61c98180805f082400782d5009e00bc2d18497007a04e41c9805a807b00bc24b85a30032005c00782d100ca00f498593410d86008c0628664807b00f40178497009e082416a851306fe01a61be8b9080cb00f41ef802f092e16742d1804f0032005c104800f05aa019428991e706fe13cc098406587be003c168930b2682008c08580e7063a0a3407d403d87be00bc24b84890b4611c400c8017001e0b4416a8391064e00f4187805126160c4c9a0802301ce03ec062829508aa033c327933102ce1eb41238f3d00c900f601e8203005e168c16880170032125c00782d5072200c407d8a6728ca1a24193848908e20824387806b0ee21d4c334806909e60192035c02f0b460b4400b8019092e003c16a8391006203ec533803d28ca1c3c37786890c82080c39a8359091208243d6865705364dac5c586b10eba01a4279877d172101a679e805383f6058a01ec02f0b46003c16a839100620f7c00c8029051e1b3c71a80cf0f5a19aa018c0c501820a34a328028805f013c00c80170412003c16a802f01ea03bc023938526f6014c2fd91390aaa00c41c8839300520a3c16384df28a609a2018c555008e027c039938500620f7c8f3803d06fe07844518111218e11e4519403d89e600f41be87c0807b04cc86490c71fe213a45bc4031808e027c0398a7d06e6036c01e84f32192431c85a803120d211e4034881280a700bc023938501ea006416a844f05861eb4117403d83c2153a017c019002e0b4416a802f00a6041c01e87ac805f013c104800f05aa17ec2aa85530a8600bc163806b072200a41c9406ba85e016e1b98512805f154c2aa80190bf6013c00b8209001e0b5416187ad0c7a00bc1c88118809f006400b8209001e0b4416a882500b601ac0278633014a44e40be849b00da154c163845100520e4c1b98196814b014c06280fb14ce2abc8d9936a80d7003c02d88250032005c10482d105aa168c2ce817d093601ac036c0c5150e03ea035c6cf28ca1154014864f03a20e4c7078f52809f209400c80170412003c16882d5009e041c029c44f118229a2027c05b104a17ec89c85530c7a05f4017c04f051e00ba027c02f051a38d4163402f80520e4c1b9825703fd00a61ef89d88033005c104800f05a20b5407b851f0a420b1c00c8637005200bc2cb849b029611443278e0f036900be01480190a3e18dc29082c701f2005c104800f05a20b54226886f0c9e383c0e188868053006431585210a3e1a7c3188637058e03dc07c80170412003c16882d500521134227886f0c9e004c12381c31e7a0742014d12d058e150c01482930d0a07cc190832305ba0e42014c1cb023205944ab83928033147c29082c701ee03e400b8209001e0b5400c804f00a240e47ca854b08a217ec32880290c5e072c0b2829d075a0f7c2f18135004612c2014c1e12211006628f8521058e03dc07c80170412003c16882d5003249cc22784510bf6193c3448e0f005218ec2df85d102fa070c2b087e50cea0f7c0ee831c80531144344844f0bf649cc163862f039600a40c085fb0726514c3d640298a964d240b289568033014424d8181003221bc1c94019a40e16fc1c987ad0cae4c5a00bc00f037e186400b80f701e6147c290924503ce07ac16383b304020fec12092730bf6005450185970a4e16fc0fc93a2802f00bc01481bf001e0b5400b839107f60e4c1ef82dd1c3212c430c81e9273e014c22980510646011c9c9832704120b4438780ab01ba15fc9f887d70f3a11c4244863300da01940fd8b8d00220062032d0f3218643fc88a84e72511005e01780530c32082400782d105aa00a400b829101ea030407580bd014a49140f380dd24ea0ec402d817528ca0c740328f530135005e014802f00a61864104800f05aa01ac07780bd01ba005c31985ff01d208040f4805b1af20382074c5931cb6083402880e186e6221c82581931ee9005e06e8619037e18f43d68783042212c42f180e1050a1a14a0a80d508aa1674106801700a214c41b987310a26078c4cf40e187c61e0c30c81bf0402033c0f485790fad037630c81bf0bf6154c2a1863d0f5a0f8c07440bd8c3202aa035c61901f601ac0f340298c320b5400a8023017a037401480fb00d72094055405b8aaa297a017c2d10e1e031430c802f048603ec46980530412003c16a82450f5a078c1f182c30dea0a742a983b914be01ac157825f298605dc0f6839100b6142427e9041207e411c81e81db206501ae029861911a60914007802f05aa1eb4161855314be031437a83e3053a0ee412180fb01ba0824168859d0886114c52e839100b608c404d806480a718640df82d105aa01ac146828f05020a2c346805314fa190413a8d910e66) (ReplayFast.packedGroup 6 0x6630c82d505a2003c1048007000a0034008801903ce07a407580ef07f600ac1c88a5d06fa0a3c7d490c521923d0485a80312141006616a82d1001e0824002800d006601f400c839307220f7c0b7822d00560a14017401985a2001416a8619015600cc2c1800f0412001c006846f0002530c248893308e201f47f280111d5600dc0b783fb045a0064147802a806f1a640a0837d29ce0f2c86290c9011e52ac38c92b080670b5430c80ab05a20014008800f0412001c00680330696098c033939307220df422e403385aa18641688005002206fc0078209000e0034499849f01ea03bc04c802b03d64914142828f07620edc1fd803713da026a017cd91173605ea015c005000e0b446dd808b005304a469040199ab200641b984fd275100661ef8e63253e05fa006c1fb0021001610482d10e1e001430c8029001a00bc87c400d800e00142e9802b00663484006801905a21c3c104861900523d3413984fb007242b41478189221500e6240825d122900ce10480050c3200a400682d10e1e00cc87c84b90976442c14a8fb480670824002861900520b44387802f8c56440a015c51f040d00a616a805280330034002861905a21c3c10482d504e6014c01c400d800a0b443878007236218b48db400585a21c3c0038209001e0b5400680050052461c00c91ab01f203cc2909327007a46c472e8120805306540c7819920a2423c01f8f7c8033001400682d10e1e001c104800f04e600647be8193031a414484791b1288e04248b98029264e24cc09d8139026e44f4175802b049e085c310402988e211eca6191a08033001400682d10e1e001c00782d501de00cc993801908f2468200cc471269e46c42c181e703c1001600682d10e1e0824007800501f200a40218117000a082401482d10e1e00340078099126609cc07a80ef01f2010c027802f2596079c00c404f832a07147e9402f9f3a00bc7f34043a31606540c79059212a00fe084804300de24cc09b4029800a03e400682d10e1e001c00782d5007e013c0149327269e2322027c0ab0b3a4c9c1c893930d7e13ca01fc117000a00ce0068029813203bc07a80f9001e0b541c8802905822234229816680530b54007839307be0e440778b9b00324e0c0b787651b21006616a80530411001600682d10e1e001c104800f05aa09cc00284fb003211fc99389330156167401483930722064c0c68327093e3f9401986330f5a2e6c076803f203e422418786730d2e0a1c842403f85ba0f7c19e8ccb078a0a1413580d68067419484d9181027619cc34b828722c900a61c9839105ba00a419d833d07f63d9479b84f3030e3cbc18782511eb500a61758d7f1afa09cc4e093971eb63c84014821c8033082450a801908e212042398f8d29863e1200cc20909f6001c00782d1264e24cc00c8fe5093d006650a801903260664823916d021204dc09c80c1043e3f4c89980318976142a00cca1504e63d947b881951e5e042409b81390182087c7908f5b0976373a002c00d05a21c3c0038209000a00c400c803f142900161688209000e1c3c006803304e6013c7c4823d22f2064c82c91d5000a11c423b94c3237d001602e93270b4604ec1258004809f0034168870f000e082400782d501e6148401e9327007f048472e84831f1900f60f384f3264e1af409240339fca04840199447003208f2019c01900633e240cc918a80331484993400d85a21c3c003827321be38e40068019219e00c487c80f901e614848818f4d1fee530c02c90ed08ee00cc85f9275068e0d241109353007900c68678e3905a209cc0188f4d090200cc85f8fe524ea0d1c1a490ed04424d4c02f803d947a42b2019c03304e601741298089147a1f44856925d051a0a3c7da86792215006600382d10e1e437c139801921f200f4018c0f501de00c201ec2d10e1e0b540078007001a006487c8e3b1c72437c7a6839307224e7c19b833d217e27049cb805d215a088c7da40198e1e0062006c00705a21c3c86f820904e641c401e800d219d00f60c88f4d007303e407a80ef21f200c67da8ff7005f00e425d80a101761f7c1aa400d85a21c3c0068019a20618dc88a400d85a21c3c83882d501564454168870f21f2001c86f800f05aa09cc1c887ad07260f8c07682eb001a44e423f8019019e0a541478fb5215a068c014d24f1a9d006687c847f06220354856910b007e06240fe400d85d6437c139800d06221d3c06a90ad034616c4885881b08e221a48a0400d87c638ec71c82732222033c33e8295050a0a3c7da933712aa42b400090bf001a11ac8768f4d002f12449a7400785aa006401780ab000e014400c802f002e082400782d105aa17542eb86170e1e00a40188359040a22ec035803d220606e41c780b110a2480c42a840b00230044672403d89e600f4027406b801e05f4115833d27d1013e7c6818d04ba4202018c02905a21c3c30b8007005e006400b820905aa013c018910303720e3c0a3906e809f0144007817d14be08ac9a4855b01f60f7c16e828d063900c6018803d837207d40088124806300c48c64029805e086c0144031831e425a014c0070d8603d400c802f045203bc4468617002e1fac2e38209001e0b549a383e3019e1b4c3428a650d4214ac1c9802902b22342014c4f311a1001e00c802f00ca18fc00b8209001e0b4416a803101de)))) (q (q (ReplayFast.packedGroup 6 0x1e640f805280ef002c672407199c633640888cde80c7002c04d40458626027a020c06719ad0086005800519ce00845f986e102ae3482018c031022e273486b403f8b4e034201dc38505ba28a41d382ee8063439c49f90d8805b002c016809a804f0314809401b80021de4865401980323d0c49f8f44803302f406290d68017001400c8b570032002c013801b01ca2aec45588fb106a0ab45d6400b8016009c35d8bbe8017002c00cc6bb004d002e013823313e2002c11987a90bfe009c00d80e5000a48a4018803b13ae0d8c00c403b84661ea431f8027006b168c9e7403184661ea431f85ff2452009c00d80e5006222b42d28a4115762ed401f8b72806308cc4fa85d70f5218fc2ff922901ca002c5a880fd07ba009c00d810b00332aec5bf8bad03a62ed2005c00516ae08cc5a880fd0d060b4c3d483dd0bfe1e0c013801b000a002c01a803b01f203bc02092290c7e0b049c2884311e21beca4986cd00e202ec08389c313ae00c400c811d078636f201dc027019e0f7411987a9007610741f98b51004e006c16980050a4203ec52e8a67254e3d4a01dc2330f52002c5a880fd0d060f742ff8783081e00ec290808301f6168c0548107008a1d6201dc23301fa001465887a900162d4434183dd0f060b4c01d851f11e21bec36686cb020e275c2df8063010a49cc00982472201018e31585448077103c1198b5101fa1a0c3d483dd0bfe1e0c914863f01f602a436b8107008a02cc029403584661ea40058b5101fa1a0c16983dd0bfe1e0c01380f501ee0a2431f8035081e041c02287590b46033a01ac4ef083a0fcc01a88db01b63d4a01ac4ef0b46369c06d807e804f00ec6a380270466130c07280050f520adc01a910e8077009c69080e500760984373923b120620bc06c403b800a307a01ac0350b4a17fc91480350b4622b406440358bfe100401a89d6804f08cc2fe84c300764cb40028d3f183e0f5403180770b5202743d4841b1a8e06f43958115004e34da01dc0d3153e08cc5af88d3177a106c07783f7056e00ec2b48d2f1a8e0f641bf81111a6e0ad4033807900ba3daa088c11f004d00ee16980e504662d7c4698bbd083603bc1fb85fd098634fc01d939303da01741b38cba81a708cc2fe84c30222034c54f8121166e046455b41218f52351c69f913903de44ec69b411980760722069ca9f01ca0444169841b167e15a40a38d2f177a034c1bf81ef1fe22a1c8344111846617f426180e5000a443c91481110b46018a064cc8d0556032454f803f87e207bc01f411182220d8c60f8c8d177a34dc69f8a9f06ee044e10a8248822332ec6978d37167e14ec69f410da8d203ea072c2d301ca3172085c23305821a0c169800506c61d6413c866f108602a497780fa81cb0b4c0724107881e4b62082c6c70fde13bc42140ed80ba1fda058c5a30dd102961f087830bfa147c16e8385014a093405891cd0d8e136c20b87930581028e16980a319ca001401680a3183e03c459f83eb01d903c659e83eb03e24f62076c3e10f060b7401680b927b204140f889c30e2e0e14126815d145205b459b40a3814605ca06cc3d52581028e1698233000a028c3c183e101da0b74016872304fa270c1c2824d01b216a407040ed800a2e8a051c0051842028c39189c281470b4c11989f101464f3a013c0271629036e7f28da500a5035626587ba817706cc0fb80bb083625a205dc0bb013a07dc0d981ad01f2019406d8046817702ec04e80d503664d3c074d0e9127e436a073c98b1831011e023844f0bf6197a06ac0d5013a038615881f1055502ee0d981a7013a07dc07c861700ca198c05d40338b9600ca06ec8b70651036e0fb81b30122025c04e81a7035a036a02dc05b016d036e8f685d10a3e4d1c06b82a1280a0bc41c540d78a3e18fc8f685d10bfa02dc4b387930ac246ca06ac1f7034e06cc0d6861903d20ec49c1809701e21abc0328112819f1af499340c589064c9a060c505264d02f623e93268177167c10540b78a3e421a058c38504fd003e007931e814b0e1412c402588020092050c60303ad006e00d8232813f003ca29409b800a0b5a04cd25f021a1e7a049c6d10bc5023e13b827081172e1c0918b6a811306f40c089c2810b4c9c9b18c9a8063168c9c28557264e4d3c018408389a208ca039c0b7094a4c9a037c0b7264d01b61bf837d171900de01b932680d749cc097845080cf1164993405f83de38f202ec083264d00a62518029264d014e24f81df264d013e21993268087277c7e6403f823a05c201ec98b073a13da01cc6170b3e02aa01bc14f09061214827401fa4fe007400f8982806300c40bc40338ba618ea018c47908fe4132017c617015500b66968232805704f40db4029a83e121423c8f82803304740f78abc8023194ca5c400f8bfe08ca006c00d001e52445d3400f8dc21b7c5a5400d9a422d4c3738bba800f1134a0a8648800b08cc00c800f05aa0b441048007000a003400881b912fe00ac01486bf0696159c1c78851240621547244029805206e40088bbd06fa102c42a920328c60e3c89c8567069604ac1ad8b6080570064003808480330b541688209000e001400680f901ee147c290834b102a3f9401489b91e7a020c1478f431e3e12fc7a5400f85aa0b440078209000a003400c80f901e61484922834b00220fec1c8837d0059) (q (ReplayFast.packedGroup 6 0x1c0437e8016801b08cc2d486310c6e1694a0a869f0202005a003c233138616942d480090002001c007800d089a50543449067002d00364e180070466167c00685a900f1003e119859f004a06ac0d2800d0b4a16a40058005001e014c01b8b4d28ba022c32782251ea5003e00682330b4a16a422688c1282a1a2407d800f046618cc2cf800b0f4e00441d483a701360ae41a7400f846616942d4844d0d12505400b400793860004004800d046616942d48007001e18cc029844d1182505434480fb002a005e11985a50b3e002c15d80250b5200b401080e122190056119859f00161e9c008809b0572208a007c9c300020024003800d00a608cc2cf85a50b5200b4005844f089a2304a0a80250d1203ec53382b90022208c3d082bb004247ca003c2330b52167c003800d8466167c00585a50b520cac0168017002900260008233138600b4005800505ba0e1400680f9013a024400785a50b3e06a40d7832b0076002400ac0e10061003e04880f901ea03bc119800500ca08a400788f5024e03fa007c38505ba02b419483b307564b740d08eec801b270c0008385001a06ec908816d001e00543af8028802b08cc2909439103e0522007c385037605a40448127025a057c0b6800b01360fe445b826d253e490c166400d938600041c282330b5216942cf943905ba00b4005809b003200261fc8b4d256e4cd2003c00500dd00064e1800f001a002400382330b3e16a4016800b0ede03340708000800f06cc119859f0b4a06ac2d48359005a0014012886d000e2cec68e81f101cd001e01683e110da1dbc11980050bfe001c1ac82ab002a32941328be8802b05543b19091018a3ce2004c9c3001e0034119859f0b4a16a41ac802d000a0054010807b00961b9c004802d000a013c59a872117c1013e2fa804f0a4a0352004c009169e0154606404b804200b400281e500fa012c59c81f100b101f60168005166a0994608404b805a2d0401681e5000a07c428a804a80f7270c119800d0b4a167c0078015004200b403d8b231a2e346c28a8ca280f700144e18233001a16942cf800f002a0084602802d0d92009417583cb06b201ec35385e51a2501ee364807b166a0154556407b8c26101442b88fd22ae053200ac2330b3e16942d48015001601ec67383d90016339c2fc807d012a07240428b86812b32446648f5f0e7a371c44e40858a4a013c39e84d680fb002c0e48b8880f70d6400283cb07d607c420188552406119c0f883eb0096361402ccd1b1316305a025cbe71316328a00ac2330b5200b4155400d801a009c00a404981e23072013c2330a42002c2b34015801a08cc4e180150bfe4cb407c800f00160e2c43e83e1000e052400a89c3001a08cc007800b071617fc04d932d01e603dc07c802d000a4f9401381b71eaa0c4c04f88f103621dd407c802d00160122013d3e513860e2c43e83e1000e0a7c0b5927d0d1e23c404f807b0622009c024d1010165009e7a48fb1118e009c35980590fa21f3c9468711043208e484f4045a38602f47c54015801600b40708084801b003c4e1802d0016001403e801501f2011437e800d0a820124010804b010b1eb48844049805a002c0708f4b017a43aa006c005002a1bf407c802d00160e2c03d800d0042012c0748b4d103e3d5479e40459386003c03e8233005a002c022838b07c2046c0354045800a002c4e1800f00fa005407c8045005a012200cc0e10031011640f9363036e23c4022838a80df49fc36b810c802b002c01680bb002a0214227806e80fb003c4e180950c9e08cc290809d000a01f40144095801600b41198521013a00542528455010b08cc032800b071602849a34015802a004c53c81b7024e0e2a041c64f00fb49a4a0c810c80eb01d49b1407b9f1603148d740339c2e0a6200dc3ab24820b32007c9c30036003c04e800b0136024407c80f501de08cc016803300ca08a4194927f008e015e07080e8808f0cac11b8046806708cc07c809d012200142d2832b006604c40188b4d08da153c32785468067027402b401f97122e0c5c38b4713f62daa007c9c3003608cc00785a90b4a007c016803280eb196c32788f10131015e005802d01c100ce01980498032002c070401f8466270c00785a90396169400d8005169a015c31586370c6249fc9b180130cb6193c32c88f1044e026400f8f53001a012202bc2331386003c2d4801b1412270c00d800f046616a4002927f0dae007406380fa8067113c81c815a801f270c00d876f046606ec01680890212060c03d807d00ea29e4002809501f614840198eab1ea6062c95383190606003c12a8021009707c404740338066020c0444033805a002c0598018803708cc4e1802d0016001430b859f013603240c580390a4203e407b80f3037605ac0b08057002a09b406e85d9006612bc02580851ea60b341d3920b00d6033c00d405782d6167c04480572072033c2cf818b16b24e441548f530035033e2c481488193002c4e1809b0466167c29680c901de03d407c88f504520ca2064c52d0016026c119859f0c2e00b400281bb011248440b5812d024e22dc13680390a4203dca1c83290bb200cc257804b010a0b34176920b001e0c640a48f530a6e006e00d80b3972207c455d4085857e162c11d87088073002c01c823281071b0c5ac407f837602240398109100d) (ReplayFast.packedGroup 5 0x15ba003c00500162fdc1ea800103de051c67280f501ee08cc22b8b9106fe52ac66e80410b46127487a80b519a1000e00282330b460762000c9c30012001c11980030b4a05740038233138600042fe851f265a34fa004c077000f08cc4e180030b524f3a001c9c30002001c03182330a3e47b4007863f00ca004400980090c1217f4996802d001600149a380a5013e29340a0800307d60052001c76f019a000c014858719ca1c5438d91de802b0f2c0f88032801f003c119851f0c7e019400880131b4e01ca007c2330a3e18fc03280110026002c00740138466147c11485fd01ea027404b81cc8023002c05087ac801f026c119851f125203ec05491ed0bae17542fe932d005a002c05f80e3057a049c0db823f07c24d1a006c02d00162c3a004c02d0466147c00282290bfa4cb455d80290ebe041488040078002002c04d80070466147c9a3800d013a08cc28f832f23da175c2ea863f107624a43cd8008801b08cc2fe851f0c7e001c032822900164d1c065809b013a4cb419780eb001a06ec0db838b27d600a43af8cf324d221d491b400d85460e2c04681bc80130acc15e88b7078a070408781b6800f08cc28f863f0016001c07780f5012e024404d805b0ae208dc06b87ac800f08cc2fe851f265a002c0149389103e1b5c0dd809b002a0e2a000c02d0016001411989c300020024003800d0a4203e4079809b001e00940098011002e4e2400a4017829249cc02240118016026c01682330042005c5a6814908a21a2400880e10ee9005e1fc80150292114400d806a802b30ec8a6881f246d004e1fc801324fe052433d880b00a202241a08019008a005400b40198d0a4fbc1374017a2022d1a00ac1c9171a1b8c5c1400f82da06dc007801300a205249c4927d08721da491b400f82da06dc78483f9001e05249c48015027a4fac171835724f900560a4938902da06ec0e586170bf616fc293857d270e1da419c87ad24fa1e5c00e8093038e02cc718400f82da0fe422890390ca216fca4a931527121eb416683ab00d500361198005001a03d4039804d018e008c007816d227200aa007c00d000a03d4039804d018e029c014946901d6018c1fc8cf30ebe0b32006c00b013608cc1148065005a002c00680fb065202740488047007249fc02b400d8466002c00280ef01be038c0398029001e0d6400a800d036e202c81c84550ace020a006c005001605b4012800c802b038c06f80ef0466001489c8061046e150401f88b6801f01fc11b8088801b007c6388ce117ee044c66e400793860024003800d001608cc2d486310c6e03e42cf85a5005a001400780750031003e11985a5000a))) (q (ReplayFast.packedGroup 4 0x40f7800b19ce00140109427120a1f2c1074009800e002c67383d9000215a40f780710d760512003c001005a002c0028009000e2c3c5fb8cdd03de184c0a383d50f6e52ac02187ff0eee225c11a4007801600b40008009000e15a40c28005001a051c007801119a203343b7817d17ee02e47d14011801600040048ce50f1200140088bf7001e33442fb8a7b04ce30e40518c70801f002c0048ce50022001c119851f001e15a466b80670182050c09f4011800207bc006400f887e168c05b400d801a0026000837d000a0f2c3ca802d15a200041be81fb0816215c3fe83cb0f2a00b43968b35000e08cc6a480090e9e2cfc59280b1279d00261e5800103f60df420588570ffa352442c87f90f2a00b43968b35046600240cf8081164a147c00785a30185003e000802d00ba2aea004c001005a0474579400780020614016800b000a02bc003837d07961e545688b3f06de07ec391872d15e6102c5928b3507c21d3c1538857262e1ff441686d5039e09ec08a821302060e441904007805a002c58780af0002002c0028613028e2fdc0f783d5000e002466e800f041e073ca358115023a16e4638894f07c21d3c1538103192d003e309814703de0f540048cdd0ff61ffc901889b0ff219742b7819b073a16e4638881d010d00262928fcd25be) (q (ReplayFast.packedGroup 3 0x3e98b874f1f2d00361198617126500260138001005a002c09280110011001e0008007001e08cc2ce8597000200b400581250013001400681c900110046000800786fe001a007c2330b3a4f3a004cbaf00122ada006cbf3171a336403683d501d900261f58516800f00040058068800700b40058003161e000c0038001005a00141be8009011e07ec205885711fa509c567803d16450026119800300120004016872d166a00d4119851f000e002c9a34009805a2cfa001c00100060df41e587948007002c672800103de0024003800b19ce051c002800d17ee2e4437088ab06fe017c48080af0ff2000c02e819c801b) (ReplayFast.packedGroup 2 0x18153046600040038617001627c405540018002002c003802f04650006119851f1a4203dc000802d001604940048c8d000e001403b8fb116ee0fac30340098022001c1198617000200b40058005024a002403b800d23da149c2fd8d21001e102c024859510ad)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36573 : (runProg 6 (evenMask 217) (s36573,get4 s36573 0) p36573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h44 h52 h60 h63 h64 h72 h80 h84 h88 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36573 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,Z7085,(R u1 Z3 1)⟩,⟨Z796,(R (R Z4691 u63 63) u127 127),Z796,Z796⟩,⟨Z1606,Z5474,Z1606,Z1606⟩,⟨(R u109 Z2360 109),Z6242,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z141,Z3679,(R Z7313 u44 44),Z141⟩,⟨(R u88 Z1122 88),(R Z5021 u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1831,(R Z5626 u103 103),Z1831,Z1831⟩,⟨(R u49 Z2532 49),Z6436,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3876,(R (R Z7469 u44 44) u80 80),(R u1 Z414 1)⟩,⟨Z1337,Z5258,Z1337,Z1337⟩,⟨Z2033,(R (R Z5778 u63 63) u127 127),Z2033,Z2033⟩,⟨(R Z2786 u120 120),Z6676,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z563,(R (R Z4420 u63 63) u127 127),(R Z7629 u64 64),Z563⟩,⟨Z1434,(R Z5363 u84 84),Z1434,Z1434⟩,⟨Z2223,Z6018,Z2223,Z2223⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6848,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3500,(R Z7187 u64 64),(R u65 Z27 65)⟩,⟨Z929,Z4927,Z929,Z929⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5508 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2457 u44 44),(R Z6310 u80 80),(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨(R u1 Z195 1),Z3722,(R Z7400 u80 80),(R u1 Z195 1)⟩,⟨Z1160,(R (R Z5056 u63 63) u127 127),Z1160,Z1160⟩,⟨(R Z1868 u116 116),Z5674,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u49 Z2590 49),Z6524,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u14 Z477 14),Z4088,Z7492,(R u14 Z477 14)⟩,⟨Z1357,(R Z5281 u120 120),Z1357,Z1357⟩,⟨(R u72 Z2074 72),(R (R (R Z5813 u63 63) u120 120) u127 127),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u49 Z2895 49),Z6727,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z593,Z4520,Z7737,Z593⟩,⟨(R u29 Z1477 29),(R (R (R Z5381 u63 63) u84 84) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2277,Z6070,Z2277,Z2277⟩,⟨Z3206,Z6918,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3569,Z7240,(R u65 Z62 65)⟩,⟨Z980,(R (R (R Z4951 u63 63) u84 84) u127 127),Z980,Z980⟩,⟨Z1750,Z5552,Z1750,Z1750⟩,⟨(R Z2487 u80 80),(R Z6343 u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u72 Z285 72),Z3767,(R Z7421 u80 80),(R u72 Z285 72)⟩,⟨(R u88 Z1184 88),Z5211,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1945,(R Z5709 u103 103),Z1945,Z1945⟩,⟨(R u52 Z2651 52),(R Z6568 u64 64),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z512,Z4236,Z7531,Z512⟩,⟨Z1394,(R (R Z5312 u63 63) u127 127),Z1394,Z1394⟩,⟨(R Z2162 u44 44),(R (R Z5862 u63 63) u127 127),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z2962 60),(R Z6782 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4564,(R Z7775 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),Z5418,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2307 45),Z6126,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3325,Z6950,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,(R Z7286 u64 64),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),Z4985,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1788,Z5587,Z1788,Z1788⟩,⟨(R u113 Z2515 113),(R Z6376 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3829,(R Z7450 u80 80),(R u72 Z331 72)⟩,⟨(R u93 Z1287 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,(R (R Z5742 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2749,Z6612,Z2749,Z2749⟩⟩,⟨⟨Z542,(R (R (R Z4312 u63 63) u84 84) u127 127),Z7559,Z542⟩,⟨Z1418,(R Z5333 u84 84),Z1418,Z1418⟩,⟨Z2185,Z5978,Z2185,Z2185⟩,⟨(R u60 Z3007 60),(R Z6811 u44 44),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4620 u63 63) u127 127),(R Z7814 u64 64),(R Z750 u13 13)⟩,⟨(R u93 Z1533 93),Z5447,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2326 109),(R Z6174 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3378,Z7029,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3462,Z7091,(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4704,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z5484 u103 103) u120 120),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨Z2382,Z6258,Z2382,Z2382⟩⟩,⟨⟨(R Z164 u8 8),Z3686,Z7328,(R Z164 u8 8)⟩,⟨Z1131,(R (R Z5028 u63 63) u127 127),Z1131,Z1131⟩,⟨Z1846,(R (R Z5642 u63 63) u127 127),Z1846,Z1846⟩,⟨(R u113 Z2556 113),Z6494,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R (R (R Z7473 u44 44) u64 64) u80 80),(R u65 Z434 65)⟩,⟨Z1344,Z5263,Z1344,Z1344⟩,⟨Z2041,(R (R Z5788 u63 63) u127 127),Z2041,Z2041⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6683,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z567,Z4447,Z7707,Z567⟩,⟨Z1451,(R Z5367 u84 84),Z1451,Z1451⟩,⟨Z2235,(R Z6026 u64 64),Z2235,Z2235⟩,⟨Z3158,Z6859,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,(R Z7194 u80 80),(R u65 Z34 65)⟩,⟨(R Z933 u84 84),Z4932,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5526,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z6315 u80 80),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3737,(R (R Z7404 u44 44) u80 80),(R u65 Z232 65)⟩,⟨(R Z1170 u24 24),(R Z5197 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z1880 45),(R (R Z5683 u103 103) u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2614 113),Z6536,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z489,Z4104,(R Z7500 u64 64),Z489⟩,⟨Z1368,(R Z5286 u103 103),Z1368,Z1368⟩,⟨(R u109 Z2115 109),(R (R Z5824 u103 103) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2927 113),Z6756,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z600,Z4528,Z7743,Z600⟩,⟨(R u93 Z1485 93),(R (R (R Z5389 u63 63) u84 84) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2286,Z6082,Z2286,Z2286⟩,⟨Z3306,(R Z6935 u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,Z7246,(R u65 Z66 65)⟩,⟨(R Z986 u84 84),(R Z4958 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1757,(R Z5559 u103 103),Z1757,Z1757⟩,⟨(R u49 Z2500 49),Z6350,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z300,Z3794,(R Z7436 u80 80),Z300⟩,⟨Z1192,Z5215,Z1192,Z1192⟩,⟨Z1956,Z5718,Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z6582,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z521,(R (R Z4251 u63 63) u127 127),Z7536,Z521⟩,⟨Z1403,(R Z5317 u84 84),Z1403,Z1403⟩,⟨Z2170,Z5935,Z2170,Z2170⟩,⟨Z2982,(R (R Z6786 u44 44) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R u14 Z686 14),(R (R Z4587 u63 63) u127 127),Z7789,(R u14 Z686 14)⟩,⟨(R u29 Z1502 29),Z5422,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),Z6136,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3335,Z6955,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,(R Z7296 u80 80),(R u1 Z103 1)⟩,⟨(R u93 Z1076 93),(R Z4994 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1813 u103 103),(R Z5600 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2519 113),(R Z6400 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3833,(R (R Z7454 u44 44) u80 80),(R u72 Z380 72)⟩,⟨Z1304,(R Z5239 u103 103),Z1304,Z1304⟩,⟨Z1984,(R Z5753 u103 103),Z1984,Z1984⟩,⟨Z2755,Z6624,Z2755,Z2755⟩⟩,⟨⟨Z546,Z4336,(R Z7581 u44 44),Z546⟩,⟨(R u60 Z1422 60),(R Z5340 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2189,Z5990,Z2189,Z2189⟩,⟨Z3045,Z6829,Z3045,Z3045⟩⟩,⟨⟨(R Z773 u80 80),(R Z4632 u103 103),(R (R Z7829 u44 44) u64 64),(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5453 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),Z6196,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3412,(R Z7053 u80 80),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R Z7127 u64 64),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4719 u63 63) u120 120) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1639,Z5492,Z1639,Z1639⟩,⟨(R u45 Z2393 45),Z6278,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u72 Z172 72),Z3691,Z7360,(R u72 Z172 72)⟩,⟨(R u88 Z1135 88),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1853,Z5654,Z1853,Z1853⟩,⟨(R u52 (R u49 Z2576 49) 52),Z6502,(R u52 (R u49 Z2576 49) 52),(R u52 (R u49 Z2576 49) 52)⟩⟩,⟨⟨(R u65 Z447 65),Z4054,(R Z7483 u80 80),(R u65 Z447 65)⟩,⟨Z1348,(R Z5269 u103 103),Z1348,Z1348⟩,⟨Z2051,(R (R (R Z5795 u63 63) u103 103) u127 127),Z2051,Z2051⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6695,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z573,(R (R Z4468 u63 63) u127 127),(R Z7716 u44 44),Z573⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R (R Z5372 u63 63) u84 84) u127 127),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2239,Z6038,Z2239,Z2239⟩,⟨Z3183,Z6876,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3533,(R (R Z7201 u64 64) u80 80),(R u1 Z38 1)⟩,⟨Z942,(R Z4939 u84 84),Z942,Z942⟩,⟨Z1712,Z5532,Z1712,Z1712⟩,⟨Z2472,(R (R Z6322 u44 44) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u14 Z255 14),Z3758,(R Z7409 u80 80),(R u14 Z255 14)⟩,⟨(R u88 Z1175 88),(R Z5201 u84 84),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1920 u103 103),(R Z5689 u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2626 u116 116),(R Z6544 u44 44),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z501,(R Z4190 u84 84),(R Z7515 u44 44),Z501⟩,⟨Z1382,(R Z5294 u120 120),Z1382,Z1382⟩,⟨Z2133,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2133,Z2133⟩,⟨(R u113 Z2939 113),(R Z6763 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z607,(R (R Z4549 u63 63) u127 127),(R Z7750 u44 44),Z607⟩,⟨(R u93 Z1489 93),(R Z5401 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2292 u124 124),(R Z6100 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z6939 u44 44) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,Z7253,(R u65 Z70 65)⟩,⟨(R u52 Z993 52),(R (R Z4965 u63 63) u127 127),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1761,Z5566,Z1761,Z1761⟩,⟨(R u113 Z2507 113),Z6362,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z317,Z3801,(R Z7441 u80 80),Z317⟩,⟨(R u88 (R u72 Z1230 72) 88),(R (R Z5221 u63 63) u127 127),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1963,(R (R Z5724 u63 63) u127 127),Z1963,Z1963⟩,⟨(R u113 Z2726 113),Z6592,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z528,(R Z4275 u84 84),Z7542,Z528⟩,⟨Z1409,(R Z5322 u84 84),Z1409,Z1409⟩,⟨Z2175,Z5960,Z2175,Z2175⟩,⟨Z2992,(R (R Z6792 u64 64) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u14 (R Z693 u13 13) 14),Z4593,(R Z7796 u64 64),(R u14 (R Z693 u13 13) 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5434,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2318 109),Z6150,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3352,Z6984,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R Z7303 u80 80),(R u65 Z117 65)⟩,⟨Z1091,(R Z5008 u120 120),Z1091,Z1091⟩,⟨Z1818,(R (R Z5607 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u52 (R u49 Z2524 49) 52),Z6414,(R u52 (R u49 Z2524 49) 52),(R u52 (R u49 Z2524 49) 52)⟩⟩,⟨⟨(R u72 Z386 72),Z3860,(R Z7459 u80 80),(R u72 Z386 72)⟩,⟨Z1323,Z5245,Z1323,Z1323⟩,⟨Z1995,(R Z5761 u103 103),Z1995,Z1995⟩,⟨Z2777,(R Z6640 u44 44),Z2777,Z2777⟩⟩,⟨⟨Z551,(R Z4356 u120 120),(R Z7587 u64 64),Z551⟩,⟨(R u60 Z1426 60),(R Z5350 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2212 u44 44),Z5998,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3049 u124 124),Z6835,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u14 Z780 14),(R (R (R Z4647 u63 63) u103 103) u127 127),Z7846,(R u14 Z780 14)⟩,⟨(R u29 Z1567 29),Z5459,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2335 45),(R Z6206 u44 44),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3424,(R Z7071 u80 80),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,Z7174,(R u65 Z22 65)⟩,⟨Z906,Z4922,Z906,Z906⟩,⟨(R u88 Z1647 88),(R (R Z5498 u63 63) u127 127),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u109 Z2412 109),(R Z6298 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u72 Z180 72),Z3715,Z7390,(R u72 Z180 72)⟩,⟨Z1139,(R (R Z5046 u63 63) u127 127),Z1139,Z1139⟩,⟨Z1862,(R Z5664 u103 103),Z1862,Z1862⟩,⟨(R u49 Z2586 49),Z6514,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u14 Z466 14),Z4077,(R (R Z7487 u64 64) u80 80),(R u14 Z466 14)⟩,⟨Z1353,Z5275,Z1353,Z1353⟩,⟨(R Z2056 u8 8),(R (R Z5801 u63 63) u127 127),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u52 Z2846 52),(R Z6706 u64 64),(R u52 Z2846 52),(R u52 Z2846 52)⟩⟩,⟨⟨Z582,(R (R Z4511 u63 63) u127 127),(R Z7731 u64 64),Z582⟩,⟨(R u29 Z1472 29),(R Z5376 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2270,Z6060,Z2270,Z2270⟩,⟨Z3198,(R Z6900 u64 64),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3542,Z7207,(R u1 Z42 1)⟩,⟨Z959,(R (R Z4944 u84 84) u103 103),Z959,Z959⟩,⟨Z1735,(R (R Z5541 u63 63) u127 127),Z1735,Z1735⟩,⟨(R Z2483 u80 80),(R Z6334 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u14 Z267 14),Z3762,(R Z7415 u80 80),(R u14 Z267 14)⟩,⟨(R u88 Z1180 88),(R Z5206 u84 84),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1936,(R Z5703 u120 120),Z1936,Z1936⟩,⟨(R u60 (R u52 Z2645 52) 60),Z6560,(R u60 (R u52 Z2645 52) 60),(R u60 (R u52 Z2645 52) 60)⟩⟩,⟨⟨(R Z508 u78 78),Z4212,Z7523,(R Z508 u78 78)⟩,⟨Z1390,Z5301,Z1390,Z1390⟩,⟨Z2156,(R (R Z5852 u63 63) u127 127),Z2156,Z2156⟩,⟨(R u60 Z2949 60),Z6777,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4556,(R Z7767 u64 64),(R Z614 u80 80)⟩,⟨(R u93 Z1493 93),(R (R (R Z5411 u63 63) u84 84) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2298 45),Z6114,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3319,(R (R Z6945 u64 64) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,Z7268,(R u1 Z89 1)⟩,⟨Z1003,(R (R Z4978 u63 63) u127 127),Z1003,Z1003⟩,⟨Z1770,(R (R Z5576 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u113 Z2511 113),Z6370,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3818,(R Z7445 u80 80),(R Z323 u8 8)⟩,⟨Z1254,(R Z5227 u103 103),Z1254,Z1254⟩,⟨Z1971,(R Z5734 u120 120),Z1971,Z1971⟩,⟨Z2737,(R Z6598 u64 64),Z2737,Z2737⟩⟩,⟨⟨Z534,(R Z4285 u84 84),(R Z7548 u44 44),Z534⟩,⟨Z1413,(R Z5328 u84 84),Z1413,Z1413⟩,⟨Z2179,Z5968,Z2179,Z2179⟩,⟨(R Z2996 u124 124),(R Z6799 u44 44),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z724,Z4604,Z7809,Z724⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5442 u63 63) u127 127),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2322 109),Z6160,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3359,Z7012,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,Z7309,(R u65 Z127 65)⟩,⟨(R Z1117 u24 24),Z5014,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u52 Z1824 52),(R (R Z5616 u63 63) u127 127),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u49 Z2528 49),(R Z6422 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3868,(R Z7464 u80 80),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1330,Z5252,Z1330,Z1330⟩,⟨Z2003,(R (R (R Z5767 u63 63) u103 103) u127 127),Z2003,Z2003⟩,⟨(R Z2782 u120 120),(R Z6648 u44 44),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z559,(R (R Z4367 u63 63) u127 127),Z7608,Z559⟩,⟨Z1430,(R (R Z5355 u84 84) u103 103),Z1430,Z1430⟩,⟨Z2219,Z6010,Z2219,Z2219⟩,⟨(R u60 (R u52 Z3061 52) 60),Z6840,(R u60 (R u52 Z3061 52) 60),(R u60 (R u52 Z3061 52) 60)⟩⟩,⟨⟨Z787,Z4668,(R Z7851 u64 64),Z787⟩,⟨(R u93 Z1590 93),Z5464,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6230 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3434,(R Z7080 u80 80),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,Z7086,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4692 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1627 u24 24),Z5479,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u109 Z2361 109),Z6244,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z161,Z3680,Z7315,Z161⟩,⟨(R u88 Z1124 88),Z5023,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u52 Z1834 52),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u113 Z2553 113),Z6440,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3877,(R (R Z7470 u44 44) u80 80),(R u1 Z415 1)⟩,⟨Z1341,Z5259,Z1341,Z1341⟩,⟨Z2035,(R Z5779 u120 120),Z2035,Z2035⟩,⟨Z2787,Z6678,Z2787,Z2787⟩⟩,⟨⟨Z564,Z4432,(R Z7632 u64 64),Z564⟩,⟨Z1440,(R Z5364 u84 84),Z1440,Z1440⟩,⟨Z2224,Z6020,Z2224,Z2224⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6849 u44 44),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3501,(R Z7188 u80 80),(R u65 Z28 65)⟩,⟨(R Z930 u84 84),Z4928,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5512,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6311 u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z201 1),Z3724,(R Z7401 u80 80),(R u1 Z201 1)⟩,⟨Z1165,(R Z5193 u84 84),Z1165,Z1165⟩,⟨(R Z1869 u116 116),Z5678,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u49 Z2591 49),Z6528,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4092 u103 103),Z7493,(R u14 Z478 14)⟩,⟨Z1358,Z5283,Z1358,Z1358⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5816 u63 63) u127 127),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u49 Z2901 49),(R Z6747 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z594,(R Z4521 u103 103),Z7739,Z594⟩,⟨(R u29 Z1479 29),(R Z5383 u84 84),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2279,Z6072,Z2279,Z2279⟩,⟨Z3207,Z6930,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3570,(R Z7241 u44 44),(R u65 Z63 65)⟩,⟨(R Z983 u84 84),Z4952,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1751,(R Z5555 u120 120),Z1751,Z1751⟩,⟨(R u49 Z2490 49),(R Z6344 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3773,(R (R Z7422 u64 64) u80 80),(R u72 Z286 72)⟩,⟨Z1186,Z5212,Z1186,Z1186⟩,⟨Z1946,(R Z5713 u120 120),Z1946,Z1946⟩,⟨Z2681,Z6572,Z2681,Z2681⟩⟩,⟨⟨Z515,(R Z4238 u120 120),(R Z7532 u44 44),Z515⟩,⟨Z1395,(R Z5314 u84 84),Z1395,Z1395⟩,⟨Z2164,(R (R (R Z5865 u63 63) u120 120) u127 127),Z2164,Z2164⟩,⟨Z2965,(R Z6783 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4573 u120 120),(R Z7777 u44 44),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),Z5419,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2309 45),Z6130,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3327,Z6951,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,Z7287,(R u1 Z100 1)⟩,⟨(R u29 Z1056 29),(R (R Z4990 u63 63) u127 127),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1789,Z5592,Z1789,Z1789⟩,⟨(R u113 Z2516 113),Z6382,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3830,(R Z7451 u80 80),(R u72 Z332 72)⟩,⟨(R u93 Z1292 93),Z5236,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,(R Z5748 u120 120),Z1976,Z1976⟩,⟨Z2750,Z6615,Z2750,Z2750⟩⟩,⟨⟨Z543,Z4317,Z7562,Z543⟩,⟨Z1419,(R Z5335 u84 84),Z1419,Z1419⟩,⟨Z2186,Z5980,Z2186,Z2186⟩,⟨(R u60 Z3009 60),Z6813,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z767,(R Z4624 u103 103),(R Z7816 u64 64),Z767⟩,⟨(R u93 Z1535 93),Z5448,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2328 109),Z6184,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3382,(R Z7030 u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,Z7092,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4707 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1631 u24 24) u64 64),(R (R (R Z5487 u63 63) u103 103) u127 127),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u45 Z2383 45),(R Z6266 u44 44),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z165,Z3688,Z7349,Z165⟩,⟨(R u88 Z1132 88),(R Z5030 u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1848,(R (R Z5646 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u113 Z2557 113),Z6496,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3898,(R Z7479 u80 80),(R u65 Z440 65)⟩,⟨Z1345,(R Z5264 u120 120),Z1345,Z1345⟩,⟨Z2042,(R Z5789 u103 103),Z2042,Z2042⟩,⟨(R (R Z2835 u120 120) u127 127),Z6684,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z568,(R Z4454 u120 120),Z7708,Z568⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5368 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2236,(R Z6028 u64 64),Z2236,Z2236⟩,⟨(R Z3180 u64 64),(R Z6864 u44 44),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3527,(R (R Z7195 u44 44) u80 80),Z35⟩,⟨Z934,(R Z4933 u120 120),Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5528 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2466,(R Z6316 u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R Z7406 u80 80),(R u65 Z233 65)⟩,⟨(R Z1171 u24 24),(R Z5198 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z1905 109),(R Z5685 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2615 113),Z6538,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z495,Z4116,Z7512,Z495⟩,⟨Z1369,(R (R Z5288 u103 103) u120 120),Z1369,Z1369⟩,⟨(R u109 Z2116 109),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2928 113),(R Z6757 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z601,Z4529,Z7744,Z601⟩,⟨(R u93 Z1486 93),(R (R (R Z5393 u84 84) u103 103) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2289 u124 124),Z6084,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z6936 u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3585,(R Z7247 u64 64),(R u65 Z67 65)⟩,⟨Z988,Z4960,Z988,Z988⟩,⟨Z1758,(R Z5560 u103 103),Z1758,Z1758⟩,⟨(R u49 Z2502 49),Z6352,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z314,Z3795,(R (R Z7437 u44 44) u80 80),Z314⟩,⟨Z1193,Z5217,Z1193,Z1193⟩,⟨Z1957,Z5720,Z1957,Z1957⟩,⟨(R u113 Z2713 113),Z6584,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z522,(R (R Z4252 u63 63) u127 127),Z7537,Z522⟩,⟨Z1406,(R Z5318 u84 84),Z1406,Z1406⟩,⟨Z2171,Z5954,Z2171,Z2171⟩,⟨Z2989,(R Z6788 u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u14 Z688 14),(R (R Z4588 u63 63) u127 127),(R Z7790 u64 64),(R u14 Z688 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5427 u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2315 109),Z6138,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3337,Z6956,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R Z7298 u80 80),(R u1 Z104 1)⟩,⟨(R u93 Z1077 93),(R (R Z5001 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1814 u103 103),Z5601,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2521 113),Z6406,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3854,(R Z7456 u80 80),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1307,Z5240,Z1307,Z1307⟩,⟨Z1986,(R Z5757 u120 120),Z1986,Z1986⟩,⟨Z2757,(R Z6628 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z547,(R Z4338 u103 103),Z7583,Z547⟩,⟨(R u60 Z1423 60),(R Z5341 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2209,Z5992,Z2209,Z2209⟩,⟨(R (R Z3046 u124 124) u127 127),Z6830,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4634 u103 103) u120 120),(R Z7830 u44 44),(R Z774 u80 80)⟩,⟨(R u29 Z1556 29),Z5455,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2332 45),Z6200,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3413,Z7054,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R Z7130 u44 44),(R u65 Z19 65)⟩,⟨Z883,(R (R Z4731 u63 63) u127 127),Z883,Z883⟩,⟨(R u88 Z1641 88),(R (R Z5493 u63 63) u127 127),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u45 Z2395 45),Z6286,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u72 Z174 72),Z3707,(R Z7370 u44 44),(R u72 Z174 72)⟩,⟨(R u88 Z1136 88),(R (R Z5041 u63 63) u127 127),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1855,(R Z5655 u103 103),Z1855,Z1855⟩,⟨(R u52 (R u49 Z2577 49) 52),Z6504,(R u52 (R u49 Z2577 49) 52),(R u52 (R u49 Z2577 49) 52)⟩⟩,⟨⟨Z455,Z4056,(R Z7484 u80 80),Z455⟩,⟨Z1349,Z5270,Z1349,Z1349⟩,⟨(R Z2052 u8 8),Z5796,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6696,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z576,Z4469,(R (R Z7717 u44 44) u64 64),Z576⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5373 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2240,(R Z6042 u80 80),Z2240,Z2240⟩,⟨Z3195,Z6887,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3534,Z7204,(R u1 Z39 1)⟩,⟨Z943,(R Z4940 u84 84),Z943,Z943⟩,⟨Z1723,Z5535,Z1723,Z1723⟩,⟨Z2473,(R (R Z6323 u44 44) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R u14 Z256 14),Z3759,(R (R Z7410 u64 64) u80 80),(R u14 Z256 14)⟩,⟨(R u88 Z1177 88),(R Z5202 u84 84),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1924,(R (R Z5692 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u60 (R u52 Z2633 52) 60),Z6550,(R u60 (R u52 Z2633 52) 60),(R u60 (R u52 Z2633 52) 60)⟩⟩,⟨⟨Z505,(R Z4191 u84 84),Z7518,Z505⟩,⟨Z1383,Z5296,Z1383,Z1383⟩,⟨Z2136,(R (R Z5842 u63 63) u127 127),Z2136,Z2136⟩,⟨Z2942,Z6768,Z2942,Z2942⟩⟩,⟨⟨Z611,(R (R Z4551 u63 63) u127 127),Z7761,Z611⟩,⟨(R u93 Z1490 93),(R (R (R Z5402 u63 63) u84 84) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2293 u124 124),Z6102,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z6941 u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R Z7256 u64 64),(R u65 Z71 65)⟩,⟨Z997,Z4968,Z997,Z997⟩,⟨Z1762,(R Z5568 u120 120),Z1762,Z1762⟩,⟨(R u113 Z2508 113),Z6366,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z320,Z3811,(R Z7442 u80 80),Z320⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5222,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1966,(R (R Z5728 u103 103) u120 120),Z1966,Z1966⟩,⟨Z2731,Z6594,Z2731,Z2731⟩⟩,⟨⟨Z529,(R Z4276 u84 84),Z7543,Z529⟩,⟨Z1410,(R (R Z5323 u84 84) u120 120),Z1410,Z1410⟩,⟨Z2176,Z5962,Z2176,Z2176⟩,⟨(R Z2993 u124 124),Z6793,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u14 (R Z694 u13 13) 14),Z4596,(R Z7798 u44 44),(R u14 (R Z694 u13 13) 14)⟩,⟨(R u29 Z1507 29),(R Z5435 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),Z6152,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3353,Z6988,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,(R Z7305 u80 80),(R u65 Z118 65)⟩,⟨Z1095,Z5010,Z1095,Z1095⟩,⟨Z1819,(R Z5609 u103 103),Z1819,Z1819⟩,⟨(R u52 (R u49 Z2525 49) 52),Z6416,(R u52 (R u49 Z2525 49) 52),(R u52 (R u49 Z2525 49) 52)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3861,(R (R Z7460 u64 64) u80 80),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1327,(R (R Z5246 u63 63) u127 127),Z1327,Z1327⟩,⟨Z1996,(R Z5762 u103 103),Z1996,Z1996⟩,⟨Z2778,(R Z6642 u44 44),Z2778,Z2778⟩⟩,⟨⟨Z555,Z4361,Z7593,Z555⟩,⟨Z1427,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1427,Z1427⟩,⟨(R Z2213 u44 44),Z6000,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6837,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u14 Z781 14),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7847 u64 64),(R u14 Z781 14)⟩,⟨(R u93 Z1580 93),(R Z5460 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6208 u44 44),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3427,(R Z7073 u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,Z7177,(R u65 Z23 65)⟩,⟨Z907,Z4923,Z907,Z907⟩,⟨(R u88 Z1650 88),(R (R Z5502 u63 63) u127 127),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 Z2421 109),(R Z6299 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z182,Z3716,(R Z7394 u64 64),Z182⟩,⟨Z1140,(R Z5047 u120 120),Z1140,Z1140⟩,⟨(R Z1865 u116 116),Z5666,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u49 Z2587 49),Z6516,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z469,Z4078,(R (R Z7488 u64 64) u80 80),Z469⟩,⟨Z1354,(R (R Z5276 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2067,Z5805,Z2067,Z2067⟩,⟨(R u52 Z2852 52),(R Z6708 u64 64),(R u52 Z2852 52),(R u52 Z2852 52)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4512 u63 63) u127 127),(R Z7732 u64 64),(R Z588 u44 44)⟩,⟨(R u29 Z1473 29),(R Z5377 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2272,Z6062,Z2272,Z2272⟩,⟨Z3199,Z6903,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3543,(R Z7208 u44 44),(R u1 Z43 1)⟩,⟨Z960,(R Z4946 u84 84),Z960,Z960⟩,⟨Z1736,(R Z5547 u120 120),Z1736,Z1736⟩,⟨(R Z2484 u80 80),(R Z6336 u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z270 u8 8),Z3763,(R (R Z7416 u44 44) u80 80),(R Z270 u8 8)⟩,⟨(R u88 Z1181 88),(R (R (R Z5207 u63 63) u84 84) u127 127),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1937,(R (R (R Z5704 u63 63) u120 120) u127 127),Z1937,Z1937⟩,⟨(R u60 (R u52 Z2646 52) 60),Z6563,(R u60 (R u52 Z2646 52) 60),(R u60 (R u52 Z2646 52) 60)⟩⟩,⟨⟨Z509,(R Z4222 u103 103),(R Z7524 u44 44),Z509⟩,⟨Z1391,(R (R Z5302 u63 63) u127 127),Z1391,Z1391⟩,⟨(R Z2157 u44 44),(R (R Z5856 u63 63) u127 127),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2952,(R Z6778 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R Z616 u80 80),(R Z4557 u103 103),(R Z7769 u44 44),(R Z616 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5413 u84 84) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2299 45),Z6116,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3320,Z6946,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R Z7271 u64 64),(R u1 Z90 1)⟩,⟨(R u52 Z1004 52),Z4979,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1783,(R (R Z5580 u63 63) u127 127),Z1783,Z1783⟩,⟨(R u113 Z2512 113),Z6371,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3823,(R (R Z7446 u44 44) u80 80),(R Z325 u8 8)⟩,⟨(R u29 Z1255 29),Z5228,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,Z5736,Z1972,Z1972⟩,⟨Z2743,(R Z6600 u64 64),Z2743,Z2743⟩⟩,⟨⟨Z536,(R Z4288 u84 84),(R Z7549 u44 44),Z536⟩,⟨Z1414,(R Z5329 u84 84),Z1414,Z1414⟩,⟨Z2182,(R Z5970 u80 80),Z2182,Z2182⟩,⟨(R Z2998 u124 124),Z6802,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z729,(R Z4608 u120 120),Z7810,Z729⟩,⟨(R u93 Z1527 93),Z5443,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2323 109),Z6164,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3372,(R Z7015 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3674,Z7310,(R u65 Z128 65)⟩,⟨(R Z1118 u24 24),Z5015,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1825,(R Z5617 u103 103),Z1825,Z1825⟩,⟨(R u49 Z2529 49),(R Z6424 u44 44),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3873,(R Z7465 u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1333,(R Z5254 u120 120),Z1333,Z1333⟩,⟨Z2030,(R Z5770 u120 120),Z2030,Z2030⟩,⟨(R Z2783 u120 120),(R (R Z6650 u44 44) u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z560,(R (R Z4368 u63 63) u127 127),(R Z7616 u44 44),Z560⟩,⟨(R u60 Z1431 60),(R Z5357 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2220,Z6012,Z2220,Z2220⟩,⟨(R u60 (R u52 Z3067 52) 60),(R Z6841 u44 44),(R u60 (R u52 Z3067 52) 60),(R u60 (R u52 Z3067 52) 60)⟩⟩,⟨⟨(R u14 Z789 14),(R (R Z4671 u63 63) u127 127),(R Z7852 u64 64),(R u14 Z789 14)⟩,⟨(R u93 Z1591 93),(R Z5469 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2356 109),(R Z6232 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3451,(R (R Z7081 u64 64) u80 80),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,Z7087,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4694 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5480 u63 63) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2363 109),Z6252,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z162 u8 8),Z3682,Z7316,(R Z162 u8 8)⟩,⟨(R u88 Z1125 88),(R Z5025 u120 120),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u52 Z1837 52),(R Z5634 u120 120),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u113 Z2554 113),Z6444,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3878,(R (R Z7471 u44 44) u80 80),(R u1 Z420 1)⟩,⟨Z1342,(R Z5260 u103 103),Z1342,Z1342⟩,⟨Z2036,(R Z5784 u120 120),Z2036,Z2036⟩,⟨Z2797,Z6680,Z2797,Z2797⟩⟩,⟨⟨Z565,Z4433,Z7688,Z565⟩,⟨Z1442,(R (R Z5365 u84 84) u103 103),Z1442,Z1442⟩,⟨Z2225,Z6022,Z2225,Z2225⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6852,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,(R Z7191 u80 80),(R u65 Z30 65)⟩,⟨(R Z931 u84 84),(R Z4929 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5520 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2459 u64 64),(R Z6312 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,(R Z7402 u80 80),(R u65 Z221 65)⟩,⟨Z1167,(R Z5194 u84 84),Z1167,Z1167⟩,⟨(R Z1870 u116 116),(R (R Z5679 u63 63) u127 127),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2612 113),(R Z6532 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z483,Z4096,(R Z7494 u44 44),Z483⟩,⟨Z1359,(R (R Z5284 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u45 Z2084 45),(R (R Z5819 u103 103) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2916,Z6753,Z2916,Z2916⟩⟩,⟨⟨Z595,(R Z4524 u103 103),(R Z7740 u64 64),Z595⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5386 u84 84) u120 120),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2281,(R Z6074 u44 44),Z2281,Z2281⟩,⟨Z3208,(R Z6932 u80 80),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,Z7243,(R u65 Z64 65)⟩,⟨(R Z984 u84 84),Z4955,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1753,Z5557,Z1753,Z1753⟩,⟨(R u49 Z2497 49),(R (R Z6346 u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3774,(R Z7434 u80 80),(R u72 Z289 72)⟩,⟨Z1187,Z5213,Z1187,Z1187⟩,⟨Z1948,(R (R Z5716 u63 63) u127 127),Z1948,Z1948⟩,⟨(R u49 Z2682 49),(R Z6574 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z518,(R Z4240 u120 120),Z7534,Z518⟩,⟨Z1396,(R Z5315 u84 84),Z1396,Z1396⟩,⟨Z2165,(R (R Z5868 u63 63) u127 127),Z2165,Z2165⟩,⟨Z2978,(R Z6784 u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u14 Z682 14),(R Z4576 u120 120),(R Z7780 u44 44),(R u14 Z682 14)⟩,⟨(R u93 Z1499 93),Z5420,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6132,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3328,(R Z6952 u44 44),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3635,(R Z7289 u64 64),(R u1 Z101 1)⟩,⟨(R u29 Z1057 29),Z4991,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1791,(R (R Z5597 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u113 Z2517 113),Z6386,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3831,(R (R Z7452 u64 64) u80 80),(R u72 Z334 72)⟩,⟨(R u93 Z1293 93),Z5237,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1981,(R (R (R Z5749 u63 63) u120 120) u127 127),Z1981,Z1981⟩,⟨Z2753,Z6616,Z2753,Z2753⟩⟩,⟨⟨Z544,Z4325,(R Z7563 u64 64),Z544⟩,⟨(R u60 Z1420 60),(R (R Z5336 u84 84) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2187,Z5986,Z2187,Z2187⟩,⟨(R Z3025 u63 63),Z6814,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4627 u103 103),(R Z7823 u44 44),(R Z771 u80 80)⟩,⟨Z1553,(R Z5450 u120 120),Z1553,Z1553⟩,⟨Z2329,Z6192,Z2329,Z2329⟩,⟨Z3384,Z7039,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3464,Z7093,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4708 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1632 u24 24) u64 64),Z5488,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u45 Z2384 45),(R Z6268 u44 44),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R Z166 u8 8),Z3689,(R Z7352 u64 64),(R Z166 u8 8)⟩,⟨(R u88 Z1133 88),(R (R Z5032 u103 103) u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1849,(R (R (R Z5649 u63 63) u120 120) u127 127),Z1849,Z1849⟩,⟨(R u113 Z2558 113),Z6498,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3938,(R Z7480 u80 80),(R u65 Z441 65)⟩,⟨Z1346,Z5266,Z1346,Z1346⟩,⟨Z2044,(R (R Z5792 u103 103) u120 120),Z2044,Z2044⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6688 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z570,(R (R Z4465 u63 63) u127 127),(R Z7714 u44 44),Z570⟩,⟨(R Z1462 u124 124),(R (R Z5369 u84 84) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2237,Z6032,Z2237,Z2237⟩,⟨(R Z3181 u64 64),(R Z6865 u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,(R Z7197 u80 80),(R u1 Z36 1)⟩,⟨Z936,Z4935,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5530,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2467,(R Z6318 u80 80),Z2467,Z2467⟩⟩,⟨⟨Z244,Z3739,(R Z7407 u80 80),Z244⟩,⟨(R Z1172 u24 24),(R Z5199 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1906 109),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2616 113),Z6540,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z499,(R (R Z4119 u63 63) u127 127),Z7513,Z499⟩,⟨Z1374,(R Z5290 u103 103),Z1374,Z1374⟩,⟨(R u109 Z2122 109),(R (R Z5833 u103 103) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z6759,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z605,Z4531,(R Z7747 u64 64),Z605⟩,⟨(R u93 Z1487 93),(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2290,Z6092,Z2290,Z2290⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z6937 u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z7248,(R u65 Z68 65)⟩,⟨Z991,(R Z4962 u120 120),Z991,Z991⟩,⟨Z1759,(R Z5564 u103 103),Z1759,Z1759⟩,⟨(R u49 Z2505 49),Z6358,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z315,Z3799,(R Z7439 u80 80),Z315⟩,⟨Z1200,(R Z5218 u120 120),Z1200,Z1200⟩,⟨Z1961,(R Z5721 u120 120),Z1961,Z1961⟩,⟨(R u113 Z2714 113),Z6586,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z524,(R Z4256 u84 84),(R Z7539 u44 44),Z524⟩,⟨Z1407,(R Z5320 u84 84),Z1407,Z1407⟩,⟨Z2173,Z5956,Z2173,Z2173⟩,⟨Z2990,(R Z6789 u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u14 Z689 14),(R Z4590 u103 103),Z7792,(R u14 Z689 14)⟩,⟨(R u29 Z1504 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2316 109),Z6140,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3339,Z6957,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R Z7299 u80 80),(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),(R Z5004 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1815,(R Z5604 u120 120),Z1815,Z1815⟩,⟨Z2522,Z6408,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z383 72),Z3856,(R Z7457 u80 80),(R u72 Z383 72)⟩,⟨Z1321,Z5241,Z1321,Z1321⟩,⟨Z1987,Z5759,Z1987,Z1987⟩,⟨Z2769,(R Z6634 u44 44),Z2769,Z2769⟩⟩,⟨⟨Z548,Z4344,Z7584,Z548⟩,⟨Z1424,(R Z5342 u84 84),Z1424,Z1424⟩,⟨(R Z2210 u44 44),Z5994,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6832 u44 44),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z776,(R (R Z4636 u103 103) u120 120),Z7844,Z776⟩,⟨(R u29 Z1564 29),Z5457,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6202,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3417,(R Z7068 u80 80),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,Z7165,(R u65 Z20 65)⟩,⟨Z894,(R (R Z4732 u63 63) u127 127),Z894,Z894⟩,⟨(R u88 Z1643 88),(R Z5495 u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2397 45),(R Z6292 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z176,Z3708,Z7373,Z176⟩,⟨(R u88 Z1137 88),(R Z5043 u120 120),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1857,(R Z5659 u120 120),Z1857,Z1857⟩,⟨(R u52 (R u49 Z2578 49) 52),(R Z6506 u44 44),(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩⟩,⟨⟨Z459,(R Z4058 u84 84),(R (R Z7485 u64 64) u80 80),Z459⟩,⟨Z1351,Z5271,Z1351,Z1351⟩,⟨(R Z2053 u8 8),(R Z5798 u120 120),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u52 Z2841 52),(R Z6700 u64 64),(R u52 Z2841 52),(R u52 Z2841 52)⟩⟩,⟨⟨Z577,(R Z4481 u103 103),Z7725,Z577⟩,⟨(R u29 Z1468 29),(R (R Z5374 u84 84) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2241,Z6046,Z2241,Z2241⟩,⟨Z3196,(R Z6894 u44 44),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,Z7205,(R u1 Z40 1)⟩,⟨Z954,(R Z4941 u84 84),Z954,Z954⟩,⟨Z1733,(R Z5538 u120 120),Z1733,Z1733⟩,⟨Z2475,(R Z6330 u80 80),Z2475,Z2475⟩⟩,⟨⟨Z257,Z3760,(R Z7412 u80 80),Z257⟩,⟨(R u88 Z1178 88),(R Z5203 u84 84),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1925,Z5696,Z1925,Z1925⟩,⟨(R u60 (R u52 Z2637 52) 60),Z6552,(R u60 (R u52 Z2637 52) 60),(R u60 (R u52 Z2637 52) 60)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4192 u84 84),(R Z7521 u64 64),(R Z506 u78 78)⟩,⟨Z1388,(R (R Z5297 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2145,(R Z5848 u120 120),Z2145,Z2145⟩,⟨Z2946,(R Z6772 u44 44),Z2946,Z2946⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4552 u63 63) u127 127),(R Z7762 u64 64),(R Z612 u80 80)⟩,⟨(R u93 Z1491 93),(R (R (R Z5407 u63 63) u84 84) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2294 u124 124),Z6106,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3317,(R Z6942 u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z87,Z3614,Z7257,Z87⟩,⟨(R u52 Z998 52),Z4969,(R u52 Z998 52),(R u52 Z998 52)⟩,⟨Z1763,(R (R Z5571 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u113 Z2509 113),Z6367,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3813,(R (R Z7443 u64 64) u80 80),(R Z321 u8 8)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5223,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1967,(R Z5730 u103 103),Z1967,Z1967⟩,⟨Z2734,Z6595,Z2734,Z2734⟩⟩,⟨⟨Z531,(R Z4280 u84 84),Z7544,Z531⟩,⟨Z1411,(R Z5325 u84 84),Z1411,Z1411⟩,⟨Z2177,Z5964,Z2177,Z2177⟩,⟨(R Z2994 u124 124),Z6795,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u14 (R Z695 u13 13) 14),Z4600,(R Z7799 u44 44),(R u14 (R Z695 u13 13) 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5436,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2320 109),Z6154,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3355,(R Z7000 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,(R (R Z7306 u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z1114,(R (R Z5011 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u52 Z1821 52),Z5610,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 (R u49 Z2526 49) 52),Z6418,(R u52 (R u49 Z2526 49) 52),(R u52 (R u49 Z2526 49) 52)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3864,(R (R Z7461 u44 44) u80 80),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1328,Z5248,Z1328,Z1328⟩,⟨Z1998,(R Z5763 u103 103),Z1998,Z1998⟩,⟨Z2780,(R Z6644 u44 44),Z2780,Z2780⟩⟩,⟨⟨Z556,Z4364,Z7603,Z556⟩,⟨(R u60 Z1428 60),(R Z5352 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2214 u44 44),(R Z6002 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u60 (R u52 Z3054 52) 60),(R Z6838 u64 64),(R u60 (R u52 Z3054 52) 60),(R u60 (R u52 Z3054 52) 60)⟩⟩,⟨⟨Z783,Z4656,(R Z7848 u64 64),Z783⟩,⟨(R u93 Z1581 93),Z5462,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2337 45),Z6214,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3428,(R Z7074 u80 80),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R Z7181 u44 44),(R u65 Z24 65)⟩,⟨Z908,Z4924,Z908,Z908⟩,⟨(R Z1655 u80 80),(R Z5504 u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2435,(R Z6306 u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u72 Z185 72),Z3718,(R Z7397 u64 64),(R u72 Z185 72)⟩,⟨Z1146,(R Z5052 u120 120),Z1146,Z1146⟩,⟨Z1866,(R (R Z5671 u63 63) u127 127),Z1866,Z1866⟩,⟨(R u49 Z2588 49),Z6518,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 Z471 14),Z4080,Z7490,(R u14 Z471 14)⟩,⟨Z1355,Z5278,Z1355,Z1355⟩,⟨(R u72 Z2069 72),(R (R Z5806 u63 63) u127 127),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6712 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z590 u44 44),Z4513,Z7733,(R Z590 u44 44)⟩,⟨(R u29 Z1474 29),(R (R Z5378 u84 84) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2273,Z6064,Z2273,Z2273⟩,⟨Z3202,Z6913,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,Z7216,(R u1 Z44 1)⟩,⟨Z962,(R Z4947 u84 84),Z962,Z962⟩,⟨Z1737,(R (R Z5550 u63 63) u127 127),Z1737,Z1737⟩,⟨(R Z2485 u80 80),(R Z6338 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u72 Z276 72),Z3764,(R Z7418 u80 80),(R u72 Z276 72)⟩,⟨(R u88 Z1182 88),Z5209,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1940,(R (R Z5707 u63 63) u127 127),Z1940,Z1940⟩,⟨(R u52 Z2647 52),Z6564,(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4224 u103 103),Z7527,(R Z510 u78 78)⟩,⟨Z1392,(R Z5308 u120 120),Z1392,Z1392⟩,⟨(R Z2158 u44 44),(R Z5858 u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z2958 60),(R Z6779 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4558 u103 103),Z7771,(R Z617 u80 80)⟩,⟨(R u93 Z1495 93),(R (R (R (R Z5414 u63 63) u84 84) u120 120) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2302 45),Z6118,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3321,Z6948,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R (R Z7277 u44 44) u64 64),(R u1 Z91 1)⟩,⟨(R u52 Z1005 52),Z4980,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1786,(R (R (R Z5583 u63 63) u120 120) u127 127),Z1786,Z1786⟩,⟨(R u113 Z2513 113),Z6372,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3826,(R Z7448 u80 80),(R u72 Z328 72)⟩,⟨(R u93 Z1281 93),Z5229,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1973,(R (R Z5737 u63 63) u127 127),Z1973,Z1973⟩,⟨Z2744,(R Z6604 u44 44),Z2744,Z2744⟩⟩,⟨⟨Z539,(R (R Z4300 u84 84) u120 120),(R Z7550 u44 44),Z539⟩,⟨Z1415,(R Z5330 u84 84),Z1415,Z1415⟩,⟨Z2183,(R Z5972 u80 80),Z2183,Z2183⟩,⟨Z2999,(R Z6805 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z747 u13 13),Z4616,(R Z7811 u64 64),(R Z747 u13 13)⟩,⟨(R u93 Z1530 93),Z5445,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2324 109),(R Z6168 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3373,(R (R Z7021 u44 44) u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3675,Z7311,(R u65 Z129 65)⟩,⟨(R Z1119 u24 24),(R Z5017 u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u52 Z1828 52),Z5618,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u49 Z2530 49),Z6430,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z406,Z3874,(R Z7466 u80 80),Z406⟩,⟨Z1335,Z5256,Z1335,Z1335⟩,⟨Z2031,(R (R Z5773 u63 63) u127 127),Z2031,Z2031⟩,⟨(R Z2784 u120 120),(R (R Z6652 u44 44) u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z561,(R Z4405 u120 120),Z7625,Z561⟩,⟨(R u60 Z1432 60),(R (R Z5359 u84 84) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2221,Z6014,Z2221,Z2221⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6844,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u14 Z790 14),(R (R Z4672 u63 63) u127 127),(R u14 Z790 14),(R u14 Z790 14)⟩,⟨(R u93 Z1593 93),(R (R Z5472 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),(R Z6234 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3452,Z7082,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3460,(R Z7088 u44 44),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4696 u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1629 u64 64),(R Z5482 u103 103),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R Z2381 u78 78),Z6254,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R Z163 u8 8),Z3684,Z7317,(R Z163 u8 8)⟩,⟨Z1128,Z5027,Z1128,Z1128⟩,⟨Z1845,(R (R Z5637 u63 63) u127 127),Z1845,Z1845⟩,⟨(R u113 Z2555 113),(R Z6448 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3879,(R (R Z7472 u44 44) u80 80),(R u1 Z421 1)⟩,⟨Z1343,Z5261,Z1343,Z1343⟩,⟨Z2038,(R (R (R Z5785 u63 63) u120 120) u127 127),Z2038,Z2038⟩,⟨(R Z2808 u63 63),Z6682,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z566,Z4444,Z7693,Z566⟩,⟨Z1445,(R Z5366 u84 84),Z1445,Z1445⟩,⟨Z2233,Z6024,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6856 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,(R Z7193 u80 80),(R u65 Z32 65)⟩,⟨(R Z932 u84 84),Z4931,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5524 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z6314 u80 80),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R Z7403 u80 80),(R u65 Z226 65)⟩,⟨(R Z1169 u24 24),(R Z5195 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z1873 45),(R Z5681 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2613 113),Z6534,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z488,Z4102,Z7497,Z488⟩,⟨Z1360,(R Z5285 u103 103),Z1360,Z1360⟩,⟨(R u109 Z2110 109),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2921 113),Z6754,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z599,Z4527,(R Z7741 u44 44),Z599⟩,⟨(R u93 Z1484 93),(R Z5388 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2283,(R Z6076 u44 44),Z2283,Z2283⟩,⟨Z3209,(R Z6933 u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,Z7244,(R u65 Z65 65)⟩,⟨(R Z985 u84 84),Z4957,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1756,(R (R Z5558 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u49 Z2498 49),(R (R Z6348 u64 64) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3793,(R Z7435 u80 80),(R Z298 u78 78)⟩,⟨Z1191,(R Z5214 u103 103),Z1191,Z1191⟩,⟨Z1951,(R Z5717 u103 103),Z1951,Z1951⟩,⟨Z2705,(R Z6576 u44 44),Z2705,Z2705⟩⟩,⟨⟨Z519,Z4248,Z7535,Z519⟩,⟨Z1400,(R Z5316 u84 84),Z1400,Z1400⟩,⟨Z2166,(R (R (R Z5871 u63 63) u120 120) u127 127),Z2166,Z2166⟩,⟨Z2979,(R Z6785 u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u14 Z685 14),Z4584,Z7787,(R u14 Z685 14)⟩,⟨(R u29 Z1501 29),Z5421,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),Z6134,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3333,Z6954,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3637,(R Z7293 u80 80),(R u1 Z102 1)⟩,⟨(R u93 Z1070 93),Z4992,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1812 u103 103),Z5599,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2518 113),Z6395,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3832,(R Z7453 u80 80),(R Z352 u103 103)⟩,⟨(R u93 Z1299 93),Z5238,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1983,(R (R Z5752 u63 63) u127 127),Z1983,Z1983⟩,⟨Z2754,Z6620,Z2754,Z2754⟩⟩,⟨⟨Z545,Z4332,Z7580,Z545⟩,⟨Z1421,(R (R (R Z5339 u63 63) u84 84) u127 127),Z1421,Z1421⟩,⟨Z2188,Z5988,Z2188,Z2188⟩,⟨Z3041,(R Z6817 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R Z772 u80 80),(R Z4628 u103 103),(R Z7825 u44 44),(R Z772 u80 80)⟩,⟨(R u29 Z1554 29),Z5452,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),Z6194,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3385,Z7049,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3465,(R Z7094 u64 64),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4718 u63 63) u120 120) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 Z1637 88),(R Z5490 u120 120),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2386 45),Z6274,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z167 u8 8),Z3690,Z7358,(R Z167 u8 8)⟩,⟨(R u88 Z1134 88),(R Z5034 u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1851,(R (R Z5652 u63 63) u127 127),Z1851,Z1851⟩,⟨Z2575,Z6500,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z446 65),Z3946,(R Z7481 u80 80),(R u65 Z446 65)⟩,⟨Z1347,(R (R Z5267 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2047,(R Z5794 u103 103),Z2047,Z2047⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6692,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z571,(R (R Z4467 u63 63) u127 127),(R Z7715 u44 44),Z571⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5371 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2238,Z6036,Z2238,Z2238⟩,⟨(R Z3182 u64 64),Z6874,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,(R Z7200 u80 80),(R u1 Z37 1)⟩,⟨Z941,(R (R Z4936 u63 63) u127 127),Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5531 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2469,(R Z6320 u80 80),Z2469,Z2469⟩⟩,⟨⟨Z247,Z3756,(R Z7408 u80 80),Z247⟩,⟨(R Z1173 u24 24),(R (R Z5200 u84 84) u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1917 109),Z5687,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2617 113),(R Z6542 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z500,(R (R Z4120 u63 63) u127 127),Z7514,Z500⟩,⟨Z1380,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1380,Z1380⟩,⟨(R u109 Z2128 109),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),Z6760,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z606,Z4536,(R Z7749 u44 44),Z606⟩,⟨(R u93 Z1488 93),(R (R Z5399 u84 84) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2291 u124 124),Z6096,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6938 u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z7249,(R u65 Z69 65)⟩,⟨Z992,Z4964,Z992,Z992⟩,⟨Z1760,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1760,Z1760⟩,⟨(R u113 Z2506 113),Z6360,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z316,Z3800,(R Z7440 u80 80),Z316⟩,⟨(R u88 Z1229 88),Z5220,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1962,Z5723,Z1962,Z1962⟩,⟨(R u113 Z2720 113),Z6588,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z525,(R Z4257 u84 84),Z7541,Z525⟩,⟨Z1408,(R Z5321 u84 84),Z1408,Z1408⟩,⟨Z2174,Z5958,Z2174,Z2174⟩,⟨Z2991,(R Z6791 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u14 (R Z692 u13 13) 14),(R Z4592 u103 103),(R Z7795 u64 64),(R u14 (R Z692 u13 13) 14)⟩,⟨(R u29 Z1505 29),Z5432,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2317 109),(R Z6142 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3351,(R Z6958 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R (R Z7300 u44 44) u80 80),(R u65 Z116 65)⟩,⟨(R u93 Z1083 93),Z5007,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),Z5606,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u52 (R u49 Z2523 49) 52),Z6412,(R u52 (R u49 Z2523 49) 52),(R u52 (R u49 Z2523 49) 52)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3858,(R Z7458 u80 80),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1322,(R Z5243 u120 120),Z1322,Z1322⟩,⟨Z1990,(R (R Z5760 u63 63) u127 127),Z1990,Z1990⟩,⟨Z2770,(R Z6636 u44 44),Z2770,Z2770⟩⟩,⟨⟨Z550,Z4352,Z7586,Z550⟩,⟨Z1425,(R Z5345 u84 84),Z1425,Z1425⟩,⟨(R Z2211 u44 44),Z5996,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6834,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u14 Z778 14),(R Z4644 u103 103),(R Z7845 u64 64),(R u14 Z778 14)⟩,⟨(R u29 Z1565 29),Z5458,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2334 45),Z6204,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3422,(R Z7069 u80 80),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R Z7172 u64 64),(R u65 Z21 65)⟩,⟨Z904,(R Z4921 u84 84),Z904,Z904⟩,⟨Z1645,Z5497,Z1645,Z1645⟩,⟨(R u109 Z2409 109),(R Z6294 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3710,(R Z7379 u44 44),(R u72 Z178 72)⟩,⟨Z1138,Z5045,Z1138,Z1138⟩,⟨Z1859,(R (R Z5662 u63 63) u127 127),Z1859,Z1859⟩,⟨(R u52 (R u49 Z2579 49) 52),(R Z6508 u44 44),(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩⟩,⟨⟨(R u14 Z460 14),Z4064,(R Z7486 u80 80),(R u14 Z460 14)⟩,⟨Z1352,(R Z5273 u120 120),Z1352,Z1352⟩,⟨(R Z2055 u8 8),Z5800,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2843,Z6704,Z2843,Z2843⟩⟩,⟨⟨Z579,Z4491,(R Z7729 u64 64),Z579⟩,⟨(R u29 Z1470 29),(R Z5375 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2269,Z6052,Z2269,Z2269⟩,⟨Z3197,Z6896,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3538,Z7206,(R u1 Z41 1)⟩,⟨Z957,(R Z4942 u84 84),Z957,Z957⟩,⟨Z1734,Z5540,Z1734,Z1734⟩,⟨Z2478,(R Z6332 u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u14 Z264 14),Z3761,(R Z7414 u80 80),(R u14 Z264 14)⟩,⟨(R u88 Z1179 88),(R (R Z5204 u84 84) u120 120),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1931,(R (R Z5697 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u60 (R u52 Z2639 52) 60),Z6556,(R u60 (R u52 Z2639 52) 60),(R u60 (R u52 Z2639 52) 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4210,Z7522,(R Z507 u78 78)⟩,⟨Z1389,(R Z5299 u120 120),Z1389,Z1389⟩,⟨Z2154,(R (R (R Z5849 u63 63) u120 120) u127 127),Z2154,Z2154⟩,⟨(R u60 Z2947 60),Z6775,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4553,(R Z7765 u64 64),(R Z613 u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z5408 u84 84) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2297 45),(R Z6110 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3318,(R Z6944 u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3615,(R Z7264 u64 64),Z88⟩,⟨(R u52 Z999 52),Z4972,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1765,Z5575,Z1765,Z1765⟩,⟨(R u113 Z2510 113),Z6368,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3816,(R Z7444 u80 80),(R Z322 u8 8)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z5224,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1969,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1969,Z1969⟩,⟨Z2736,Z6596,Z2736,Z2736⟩⟩,⟨⟨Z533,(R (R Z4283 u84 84) u103 103),(R Z7545 u64 64),Z533⟩,⟨Z1412,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1412,Z1412⟩,⟨Z2178,Z5966,Z2178,Z2178⟩,⟨(R Z2995 u124 124),Z6798,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4602,Z7808,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1509 29),Z5437,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2321 109),Z6156,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3357,(R Z7009 u44 44),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,Z7307,(R u65 Z126 65)⟩,⟨(R Z1116 u24 24),(R Z5013 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1822,(R Z5613 u120 120),Z1822,Z1822⟩,⟨(R u49 Z2527 49),Z6420,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3866,(R Z7463 u80 80),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1329,Z5249,Z1329,Z1329⟩,⟨Z2001,(R (R Z5764 u103 103) u120 120),Z2001,Z2001⟩,⟨(R Z2781 u120 120),(R Z6647 u44 44),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z557,(R (R Z4365 u63 63) u127 127),Z7607,Z557⟩,⟨(R u60 Z1429 60),(R Z5353 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2217,(R Z6004 u44 44),Z2217,Z2217⟩,⟨(R u60 Z3056 60),Z6839,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z784,(R Z4660 u120 120),(R Z7850 u64 64),Z784⟩,⟨(R u93 Z1582 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6216,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3433,(R Z7078 u80 80),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,Z7184,(R u65 Z25 65)⟩,⟨Z926,Z4926,Z926,Z926⟩,⟨Z1659,(R (R (R Z5505 u63 63) u120 120) u127 127),Z1659,Z1659⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6308 u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R Z191 u84 84),Z3719,(R Z7398 u80 80),(R Z191 u84 84)⟩,⟨Z1148,(R (R (R Z5053 u63 63) u120 120) u127 127),Z1148,Z1148⟩,⟨(R Z1867 u116 116),(R Z5672 u103 103),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u49 Z2589 49),Z6520,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u14 Z472 14),Z4084,Z7491,(R u14 Z472 14)⟩,⟨Z1356,Z5280,Z1356,Z1356⟩,⟨(R u72 Z2071 72),(R Z5812 u120 120),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2893,(R Z6716 u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z591 u44 44),Z4516,(R Z7734 u44 44),(R Z591 u44 44)⟩,⟨(R u29 Z1476 29),(R Z5380 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2275,Z6068,Z2275,Z2275⟩,⟨Z3205,(R Z6916 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,Z7239,(R u1 Z45 1)⟩,⟨Z979,(R (R Z4948 u84 84) u120 120),Z979,Z979⟩,⟨Z1749,(R Z5551 u103 103),Z1749,Z1749⟩,⟨(R Z2486 u80 80),(R Z6342 u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u72 Z277 72),Z3765,(R Z7419 u80 80),(R u72 Z277 72)⟩,⟨(R u88 Z1183 88),Z5210,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1943,Z5708,Z1943,Z1943⟩,⟨(R u60 (R u52 Z2648 52) 60),(R Z6566 u64 64),(R u60 (R u52 Z2648 52) 60),(R u60 (R u52 Z2648 52) 60)⟩⟩,⟨⟨(R Z511 u78 78),Z4228,Z7529,(R Z511 u78 78)⟩,⟨Z1393,(R (R (R Z5309 u63 63) u120 120) u127 127),Z1393,Z1393⟩,⟨(R Z2159 u44 44),(R (R (R Z5859 u63 63) u120 120) u127 127),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z2959 60),(R Z6780 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4560 u103 103),Z7772,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),(R (R (R Z5417 u63 63) u84 84) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2303 45),Z6120,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3323,Z6949,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,Z7285,(R u1 Z92 1)⟩,⟨(R u52 Z1009 52),Z4981,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1787,(R (R Z5586 u63 63) u127 127),Z1787,Z1787⟩,⟨(R u113 Z2514 113),(R Z6374 u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3827,(R Z7449 u80 80),(R u72 Z329 72)⟩,⟨(R u93 Z1286 93),(R Z5231 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,(R Z5739 u120 120),Z1974,Z1974⟩,⟨Z2748,Z6610,Z2748,Z2748⟩⟩,⟨⟨Z541,(R (R (R Z4310 u63 63) u84 84) u127 127),(R (R Z7551 u44 44) u64 64),Z541⟩,⟨(R u60 Z1417 60),(R (R Z5332 u84 84) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2184,Z5974,Z2184,Z2184⟩,⟨(R u60 Z3003 60),Z6807,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z748 u13 13),(R (R Z4619 u63 63) u127 127),Z7813,(R Z748 u13 13)⟩,⟨(R u93 Z1531 93),(R Z5446 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2325 109),Z6170,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3375,Z7027,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3677,Z7312,(R u65 Z130 65)⟩,⟨(R Z1121 u24 24),(R (R Z5020 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u52 Z1830 52),(R (R Z5624 u63 63) u127 127),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u49 Z2531 49),Z6432,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R (R Z7467 u64 64) u80 80),(R u1 Z408 1)⟩,⟨Z1336,(R (R Z5257 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2032,(R Z5775 u120 120),Z2032,Z2032⟩,⟨Z2785,Z6674,Z2785,Z2785⟩⟩,⟨⟨Z562,(R (R Z4419 u63 63) u127 127),Z7628,Z562⟩,⟨(R u60 Z1433 60),(R (R (R Z5362 u63 63) u84 84) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2222,Z6016,Z2222,Z2222⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6847 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u14 Z793 14),Z4688,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R Z1604 u127 127),(R Z5473 u103 103),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2358 109),Z6238,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3454,Z7084,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36573 ok36573)
