import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s29151 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 954857688666898476) (lf 1417261) (lf 1417261)) (node (lf 5167996941) (lf 112161863598126) (lf 5167996941) (lf 5167996941)) (node (lf 68727060930637) (lf 1108015258960576620) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9597722763) (lf 3277175) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 819747501627588636) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415303) (lf 7822338331533634011208) (lf 135804250415303) (lf 135804250415303)) (node (lf 111225898279995991998988336) (lf 1153002877057630228) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1220629) (lf 900827138461597726) (lf 1220629) (lf 1220629)) (node (lf 12953526441) (lf 7822230222052832739358) (lf 12953526441) (lf 12953526441)) (node (lf 15101304989) (lf 137998239399950) (lf 15101304989) (lf 15101304989)) (node (lf 70926889558125) (lf 1098968476817162276) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 990895282651873428) (lf 1008918479804039244) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325151) (lf 963880282695057480) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 10402529328) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 1107986671322398776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 12080775220) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966907023) (lf 7822284277342989189172) (lf 14966907023) (lf 14966907023)) (node (lf 139104127590605) (lf 76971183046668) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 86321394720901) (lf 3441023) (lf 86321394720901) (lf 86321394720901)) (node (lf 103916265447589) (lf 7896017197248293535772) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348809) (lf 139651667968076) (lf 53332287348809) (lf 53332287348809)) (node (lf 16309182643) (lf 7969732112650693017622) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670533) (lf 116561320149076) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466539) (lf 8855355976573503766558) (lf 1466539) (lf 1466539)) (node (lf 1843423) (lf 1130533258775068692) (lf 1843423) (lf 1843423)) (node (lf 9335178535360133824700) (lf 972868784883367974) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 319523) (lf 1135039060579942512) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 1135039058768003184) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 1130512370469748792) (lf 7986815079) (lf 7986815079)) (node (lf 3277079) (lf 9003056051943247773766) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 4764852231) (lf 4764852231)) (node (lf 61026049777679) (lf 1135012668878323776) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 7896071254737473241142) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735787) (lf 6051207674188580175886) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961448981879698046982) (lf 117657408552995) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424767508519) (lf 7896125283639350624284) (lf 65424767508519) (lf 65424767508519)) (node (lf 761883) (lf 139654083887216) (lf 761883) (lf 761883)) (node (lf 1135041812513849524) (lf 972859988790345750) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12282224791) (lf 878307492130979886) (lf 12282224791) (lf 12282224791)) (node (lf 8389107741) (lf 783720904437121068) (lf 8389107741) (lf 8389107741)) (node (lf 106390194929471084095537232) (lf 90170355744804) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105473) (lf 1153030364848504880) (lf 2105473) (lf 2105473))) (node (node (lf 8412526037914533249156) (lf 1134992877669023772) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 7896071249239915102252) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 1153059506604736582) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 1071986461069115472) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1384583) (lf 3244397) (lf 1384583) (lf 1384583)) (node (lf 62126769446959) (lf 1144030863249358932) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704738771093) (lf 7896125303430559924288) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946257) (lf 891790796914212878) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 96217938911367) (lf 900827138327379996) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076626847213796245654) (lf 9372080982320913285148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1663131) (lf 137998105182220) (lf 1663131) (lf 1663131)) (node (lf 140204310323383) (lf 972867685371478052) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14564139157) (lf 954870336271843392) (lf 14564139157) (lf 14564139157)) (node (lf 8523358271) (lf 900818892795478068) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 91269867372582) (lf 1892581) (lf 1892581)) (node (lf 141304358772929) (lf 1153051255569743920) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 11342766245) (lf 94569275457580) (lf 11342766245) (lf 11342766245)) (node (lf 57730333810761) (lf 131952938975276) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080992019110461640) (lf 1130534362850115672) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375413) (lf 9445795942803289505896) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3293509) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 1144008873016803372) (lf 26941055082509) (lf 26941055082509)) (node (lf 7315628109) (lf 8855401021365870575662) (lf 7315628109) (lf 7315628109)) (node (lf 110016824881924623630630956) (lf 1153059509289091182) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 29140480991253) (lf 1080956280015552540) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 8265105225299742343240) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419347177) (lf 1062930883168305172) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10537312403) (lf 1080971123556745246) (lf 10537312403) (lf 10537312403)) (node (lf 516139) (lf 9297969747952281223198) (lf 516139) (lf 516139)) (node (lf 16980353229) (lf 1062934733740933134) (lf 16980353229) (lf 16980353229)) (node (lf 114852675792889672658288700) (lf 8707836070477622345764) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572064459407374) (lf 1144026466477916236) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 70922862534705) (lf 954875282463555660) (lf 70922862534705) (lf 70922862534705)) (node (lf 958565) (lf 127553751547952) (lf 958565) (lf 958565)) (node (lf 3547567) (lf 1044943972181082182) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106501) (lf 3424599) (lf 106501) (lf 106501)) (node (lf 1062952877763674276) (lf 918834389206007862) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 122059348295822) (lf 109963242962996) (lf 122059348295822) (lf 122059348295822)) (node (lf 9298240007368016167116) (lf 8560181039900245147660) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112710479126669) (lf 107212853870620) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702591025301) (lf 9371756723147742019612) (lf 134702591025301) (lf 134702591025301)) (node (lf 1549287205854937160) (lf 9298239993616737894484) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 68727329415221) (lf 747680006884605974) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 47832446984211) (lf 783720904101576748) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056363) (lf 8855392005370522796062) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 137998776008726) (lf 17114587351) (lf 17114587351)) (node (lf 69826975227967) (lf 8781623047872106397734) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1368227) (lf 1144052856904466556) (lf 1368227) (lf 1368227)) (node (lf 6778691661) (lf 7895990184446622285868) (lf 6778691661) (lf 6778691661)) (node (lf 7449927751) (lf 1130533261190987832) (lf 7449927751) (lf 7449927751)) (node (lf 3391773) (lf 9076897071433748742214) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1171591) (lf 3514795) (lf 1171591) (lf 1171591)) (node (lf 131403384971431) (lf 963880281084444744) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309182611) (lf 7896107283534492270646) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735727) (lf 7305649321597894688782) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 87420906365067) (lf 1179683) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104730989123407855638) (lf 116558702215196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 698136016963354636) (lf 1810643) (lf 1810643)) (node (lf 69826975260759) (lf 8560262110191096102934) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14429905047) (lf 1008901984982138926) (lf 14429905047) (lf 14429905047)) (node (lf 16980123837) (lf 954857690277511212) (lf 16980123837) (lf 16980123837)) (node (lf 123709958095064) (lf 90170356006948) (lf 123709958095064) (lf 123709958095064)) (node (lf 70927023743073) (lf 130849266335792) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 10847144912193109418018) (lf 783713206245113886) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15503777927) (lf 7527172396562072010796) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 138004279394384) (lf 1908841) (lf 1908841)) (node (lf 3260711) (lf 1099009158747635792) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11342585989) (lf 3260783) (lf 11342585989) (lf 11342585989)) (node (lf 1369155862660497452) (lf 1135039057157390448) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1098999269653364884) (lf 116561118134336) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856716849) (lf 1044913185855504398) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6420178585566483398790) (lf 1080971123422527516) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737953558581) (lf 900812295054622750) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 1130531059214909452) (lf 6510321741) (lf 6510321741)) (node (lf 1144050111280234678) (lf 7969822192339821985828) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 253979) (lf 1135014321366990912) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 864791195288076342) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 137999850012710) (lf 1876131) (lf 1876131)) (node (lf 141303419248833) (lf 1153056753127964720) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 12416524453) (lf 105564391735360) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 9372080991117006307372) (lf 15638143177) (lf 15638143177)) (node (lf 1080992019110232232) (lf 1130533264412213352) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3178809) (lf 9076897093423981297774) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 954858788178526254) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960038027404) (lf 138550143057966) (lf 120960038027404) (lf 120960038027404)) (node (lf 132507057873069) (lf 6051207673089068548108) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887652997285959254020) (lf 3416479) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 64325255864341) (lf 7895981168451274506268) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191327264458147414166) (lf 138551887888456) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140753663541480) (lf 9076861015148939018260) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 117108525670547) (lf 94569275613228) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548467) (lf 7896071241543333707806) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 1153059502846640142) (lf 1826911) (lf 1826911)) (node (lf 141304224719069) (lf 9076861023945032040484) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 999903581552459918) (lf 14362894422) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115624304824) (lf 1144026466813460556) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443580645) (lf 130852286480432) (lf 16443580645) (lf 16443580645)) (node (lf 3162383) (lf 1107994367903793222) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1155205) (lf 3211609) (lf 1155205) (lf 1155205)) (node (lf 1062952877763625100) (lf 1144014370574942262) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1071978770662473870) (lf 116560312827956) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9298226494919463764140) (lf 1062926485121794060) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552966797) (lf 107213927612460) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759956) (lf 7822284264148849655836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384981) (lf 9298239994716249522262) (lf 14564384981) (lf 14564384981)) (node (lf 13724936101521842143284) (lf 972859988790083606) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10256632915856606773254) (lf 900827139401121836) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362575917) (lf 8855401012569777553438) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 137998776270870) (lf 17114587295) (lf 17114587295)) (node (lf 115457101795695841518534718) (lf 891813885987192880) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10773348923200854310916) (lf 783712106733486108) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1459221260487163908) (lf 7822230229749414133804) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 6912794663) (lf 972886381565771846) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 1098997064119550032) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3342691) (lf 10134610055) (lf 10134610055)) (node (lf 855780147877691534) (lf 954875280852942924) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5973385237) (lf 116560447045686) (lf 5973385237) (lf 5973385237)) (node (lf 16040943791) (lf 8781388847497343172622) (lf 16040943791) (lf 16040943791))) (node (node (lf 96216999387271) (lf 139651064135806) (lf 96216999387271) (lf 96216999387271)) (node (lf 101717107859607) (lf 117658213859356) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827027) (lf 1130493675819008012) (lf 1827027) (lf 1827027)) (node (lf 65427854778423) (lf 7305658340891777351716) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1237141) (lf 900827139937992756) (lf 1237141) (lf 1237141)) (node (lf 12684992669) (lf 819750800967778350) (lf 12684992669) (lf 12684992669)) (node (lf 140752589652184) (lf 1130531060825522212) (lf 140752589652184) (lf 140752589652184)) (node (lf 70926889525313) (lf 1071975465952673840) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 100617059377319) (lf 918821195066474526) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973286983) (lf 8855355984270085161004) (lf 5973286983) (lf 5973286983)) (node (lf 1621353597059760200) (lf 138004682096720) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3391789) (lf 9003056061838852423768) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13490266245) (lf 3408241) (lf 13490266245) (lf 13490266245)) (node (lf 3691421747) (lf 1144052853481914492) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 117660629778496) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926084186193) (lf 6051207677487115059220) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1543675923) (lf 1144021518205829148) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719541) (lf 7527046288075924013086) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369941) (lf 1130534357749841932) (lf 8389369941) (lf 8389369941)) (node (lf 2056315) (lf 891802891542118436) (lf 2056315) (lf 2056315))) (node (node (lf 1269907) (lf 954873085252239432) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 1135007172930797622) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 1130531060959739942) (lf 1892515) (lf 1892515)) (node (lf 1157564758318907584) (lf 8707755016679445807160) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1044936279962468516) (lf 123156577779808) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5167996939) (lf 100067235512366) (lf 5167996939) (lf 5167996939)) (node (lf 16040960235) (lf 1130538761970434152) (lf 16040960235) (lf 16040960235)) (lf 3359035)))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651596) (lf 1144009972528431150) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 129757137707148) (lf 7822239241346715402292) (lf 129757137707148) (lf 129757137707148)) (node (lf 132507057823917) (lf 738667310071709708) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95117487743115) (lf 3539325) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716973740181) (lf 95667980976156) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 9298113888429124780108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662547) (lf 738672805482364950) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147925125) (lf 109964250382408) (lf 12147925125) (lf 12147925125)) (node (lf 1564851) (lf 7896107270340352737310) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 891797948303196180) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513900345131228) (lf 891803991053746214) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6510092319) (lf 15033983072) (lf 6510092319) (lf 6510092319)) (node (lf 140750441922744) (lf 1080981569588297814) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547813) (lf 135250333057072) (lf 16443547813) (lf 16443547813)) (node (lf 3195157) (lf 8781623065464292442182) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (node (lf 26941189316623) (lf 963875883037933632) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192777) (lf 138550545711156) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324271) (lf 8707836057283482812428) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7527046286980976582794) (lf 107215269789760) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1499191) (lf 9371810766343270563868) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 131956428636256) (lf 15101272277) (lf 15101272277)) (node (lf 139104664461493) (lf 7969822184643240591382) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671546515) (lf 13087637548) (lf 10671546515) (lf 10671546515)) (node (lf 4094074909) (lf 131951999451166) (lf 4094074909) (lf 4094074909)) (node (lf 70925010280529) (lf 1130534358420930582) (lf 70925010280529) (lf 70925010280529)) (node (lf 9445881521099734106334) (lf 972886377069330480) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517413499013) (lf 954848892573876252) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468229558448218118) (lf 7084369473998944649260) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15638257831) (lf 1062958374113345606) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 1071984262045827152) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3260777) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664227982) (lf 1144026465202847820) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771155) (lf 131953610063926) (lf 134704738771155) (lf 134704738771155)) (node (lf 17114718383) (lf 78070694674446) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745239183) (lf 878296495806578716) (lf 11745239183) (lf 11745239183)) (node (lf 135801968320663) (lf 9298239962830412316700) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 828747552983023628) (lf 1728715) (lf 1728715)) (node (lf 13798732086115580952630) (lf 9076545771971115532324) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1777815) (lf 864791194952532022) (lf 1777815) (lf 1777815)) (node (lf 1564735) (lf 11678318638) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 1130534359360454692) (lf 942183) (lf 942183)) (node (lf 141304359002337) (lf 1099005860212703280) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8486285992611741450374) (lf 1080950781652107294) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745223) (lf 116559775957036) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789404841) (lf 140754333728848) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178801) (lf 9445831962804215513176) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1646761) (lf 3162487) (lf 1646761) (lf 1646761)) (node (lf 16308936883) (lf 8855148809891132719132) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151126) (lf 131954281152576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926084153393) (lf 7969732111551181389844) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14161191059) (lf 783715955963707422) (lf 14161191059) (lf 14161191059)) (node (lf 12416639145) (lf 8855220868584682405918) (lf 12416639145) (lf 12416639145)) (node (lf 8389369885) (lf 738675560569667598) (lf 8389369885) (lf 8389369885)) (node (lf 2089211) (lf 972867685371740196) (lf 2089211) (lf 2089211))) (node (node (lf 103914386137229) (lf 13423370312) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 1080969474960392256) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 1153059504457252902) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 1044936275599687736) (lf 3227907) (lf 3227907))) (node (node (lf 11611234443) (lf 810742500590780460) (lf 11611234443) (lf 11611234443)) (node (lf 1663115) (lf 7896071250339426730030) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 1099008059235991579) (lf 1941613) (lf 1941613)) (lf 3350935))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 286725) (lf 286725)) (node (lf 26941055131661) (lf 1080958478233501740) (lf 26941055131661) (lf 26941055131661)) (node (lf 7315529805) (lf 8855392014166615818286) (lf 7315529805) (lf 7315529805)) (node (lf 68727060930605) (lf 1130538762238869612) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476770955) (lf 3309943) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 864783497901375516) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 112163608428616) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192107241) (lf 828743700665794580) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46732801187861) (lf 918841536971112478) (lf 46732801187861) (lf 46732801187861)) (node (lf 864792845495992488) (lf 7896017198347805163550) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14832804045) (lf 972862741193359374) (lf 14832804045) (lf 14832804045)) (node (lf 68727329366077) (lf 1107975676206120996) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 990895282651873420) (lf 1080976073842098252) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9371810785588483047582) (lf 1008916278968844360) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 860261) (lf 16844980272) (lf 860261) (lf 860261)) (node (lf 3350935) (lf 1153022668267192376) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 1144013271063314484) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040648847) (lf 7896071253637961613364) (lf 16040648847) (lf 16040648847)) (node (lf 139104127590573) (lf 828739302619283468) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95117487743109) (lf 3473791) (lf 95117487743109) (lf 95117487743109)) (node (lf 103916265447573) (lf 8855247889082935050268) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287332425) (lf 9372081008709192351820) (lf 53332287332425) (lf 53332287332425)) (node (lf 9224480056519836713138) (lf 8560027923010472411158) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136348821) (lf 131952670539811) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466523) (lf 112160789856286) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 1153059503249293332) (lf 17114603743) (lf 17114603743)) (node (lf 2089087) (lf 1062940778772955174) (lf 2089087) (lf 2089087))) (node (node (lf 352291) (lf 1144046259834699888) (lf 352291) (lf 352291)) (node (lf 5704884297) (lf 16912810108) (lf 5704884297) (lf 5704884297)) (node (lf 7047274567) (lf 101165472284728) (lf 7047274567) (lf 7047274567)) (node (lf 3293463) (lf 9076843028238220197958) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943850287122169894) (lf 1144019868133081152) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16309199059) (lf 105565330604086) (lf 16309199059) (lf 16309199059)) (node (lf 16175194347) (lf 6125057700878335901710) (lf 16175194347) (lf 16175194347))) (node (node (lf 1215988393071165446) (lf 117660831580246) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 65424767508503) (lf 112160655638556) (lf 65424767508503) (lf 65424767508503)) (node (lf 778315) (lf 9372081028500401651824) (lf 778315) (lf 778315)) (node (lf 1103514964915290292) (lf 1044917583902015510) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14429708439) (lf 900827139535339566) (lf 14429708439) (lf 14429708439)) (node (lf 12953559221) (lf 819749701456150572) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490649) (lf 137999715532836) (lf 141302345490649) (lf 141302345490649)) (node (lf 70927023841393) (lf 118753162035248) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 8412526040113556504708) (lf 1144000076923781148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497927) (lf 8855301941074556616748) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 118757658394704) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 1099008059235991632) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646727) (lf 3309933) (lf 1646727) (lf 1646727)) (node (lf 62126769446957) (lf 14362476630) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098999269854716114) (lf 112163071557696) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 62129856946225) (lf 7969885230639977381902) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671480967) (lf 918841536836894748) (lf 10671480967) (lf 10671480967)) (node (lf 9076653869361651826838) (lf 774711505488019486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956932425629850) (lf 972862741059141644) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310192311) (lf 1044925280483147812) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1777849) (lf 1008913531800387648) (lf 1777849) (lf 1777849)) (node (lf 4228309039) (lf 954862088324022324) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 137999849750566) (lf 1925349) (lf 1925349)) (node (lf 141304224686305) (lf 1153052355081388080) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 12416524455) (lf 95668787085358) (lf 12416524455) (lf 12416524455)) (node (lf 128107668906183) (lf 9372026947921477763116) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110461608) (lf 1130537661385048152) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424565) (lf 9076897090125446414440) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 9518673074317735018500) (lf 3342661) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 59926672416805) (lf 819750799357165614) (lf 59926672416805) (lf 59926672416805)) (node (lf 7315496973) (lf 117659421818926) (lf 7315496973) (lf 7315496973)) (node (lf 110016382146554406048989228) (lf 1153059509691744372) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 11275567132) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609976533143) (lf 117661166649416) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153054011731837160) (lf 1098959680724140052) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12147925139) (lf 13087522846) (lf 12147925139) (lf 12147925139)) (node (lf 417835) (lf 7379517371482252951582) (lf 417835) (lf 417835)) (node (lf 14832738461) (lf 1130533258372415502) (lf 14832738461) (lf 14832738461)) (node (lf 114852675792889672121417788) (lf 8781623046772594769956) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 855771350710796430) (lf 963886881576763476) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8657575993) (lf 1080976072030158924) (lf 8657575993) (lf 8657575993)) (node (lf 7852564517) (lf 138004279394352) (lf 7852564517) (lf 7852564517)) (node (lf 3178765) (lf 1062958370958999622) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 1062944631225090188) (lf 954863186225037366) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130855441318030) (lf 8855355988668131672116) (lf 130855441318030) (lf 130855441318030)) (node (lf 9298240007368016167084) (lf 8707754992490189996044) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112711552868493) (lf 107212988088350) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322458773) (lf 7822239228152575868956) (lf 134702322458773) (lf 134702322458773)) (node (lf 1549291054346977352) (lf 138552693194836) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 68727329169461) (lf 7969741119849947774998) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650327047) (lf 878297596391964716) (lf 30238650327047) (lf 30238650327047)) (node (lf 2056347) (lf 116558836432926) (lf 2056347) (lf 2056347)) (node (lf 14967038111) (lf 1130504671606538262) (lf 14967038111) (lf 14967038111)) (node (lf 115457138711704186634747966) (lf 8707908129171172032550) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1400995) (lf 711654512695427100) (lf 1400995) (lf 1400995)) (node (lf 5704884229) (lf 95669054717996) (lf 5704884229) (lf 5704884229)) (node (lf 7449927719) (lf 1153059505665212472) (lf 7449927719) (lf 7449927719)) (node (lf 3473693) (lf 1044953867785797712) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1237127) (lf 3162467) (lf 1237127) (lf 1237127)) (node (lf 131403384971407) (lf 1008916277358231624) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929188018558074372242) (lf 8265042165009354391606) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194287) (lf 738668409583337486) (lf 16175194287) (lf 16175194287))) (node (node (lf 96216999387275) (lf 1335440) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730988573316399126) (lf 9298113862040845713436) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810635) (lf 698139315498287116) (lf 1810635) (lf 1810635)) (node (lf 69826975260727) (lf 9076843001849941131286) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 100615985488007) (lf 1080959579020197934) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058221) (lf 1080958479844114476) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942040) (lf 137999715794980) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70927023743041) (lf 134148203872304) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10847144907794593103878) (lf 819742003264143390) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466154191170060422) (lf 109962706092076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960349040712) (lf 129752774836304) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309863) (lf 1108019656671526992) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13490069637) (lf 3285391) (lf 13490069637) (lf 13490069637)) (node (lf 1369155863667154990) (lf 1144046256412147824) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1098999269854716052) (lf 9298113881832055013440) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 70926084186217) (lf 1107963581578215438) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956877) (lf 10469269532) (lf 9731956877) (lf 9731956877)) (node (lf 171527639580724) (lf 11275583518) (lf 171527639580724) (lf 171527639580724)) (node (lf 8389402717) (lf 1062934733606715404) (lf 8389402717) (lf 8389402717)) (node (lf 1112522164304265398) (lf 8560118002699601379364) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 221203) (lf 1144021520621748288) (lf 221203) (lf 221203)) (node (lf 8523341871) (lf 900819992307105846) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 972868789379727398) (lf 1925351) (lf 1925351)) (node (lf 1157564759124345056) (lf 891813886658396216) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 128105521160357) (lf 109962438246472) (lf 128105521160357) (lf 128105521160357)) (node (lf 127557845983430) (lf 98967723868206) (lf 127557845983430) (lf 127557845983430)) (node (lf 1080992018976014504) (lf 1071984265065775208) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3211577)))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 1597573) (lf 1597573)) (node (lf 90671650296583557193433100) (lf 1080959577745129518) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 129756131049612) (lf 139649654702126) (lf 129756131049612) (lf 129756131049612)) (node (lf 139104127639757) (lf 6125057699778824273932) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887797112474035109892) (lf 3441021) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64324987297813) (lf 94568469331996) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 139651399532616) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140753663525096) (lf 9076897043945958047764) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10537312389) (lf 107213927809068) (lf 10537312389) (lf 10537312389)) (node (lf 1548459) (lf 8855301933377975222302) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 1130493676355878932) (lf 6510338135) (lf 6510338135)) (node (lf 141304224719037) (lf 91264834207782) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8191210140077751713934) (lf 1080987066810892384) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231151800) (lf 1080980470076670036) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 138004682096688) (lf 15638241445) (lf 15638241445)) (node (lf 3244303) (lf 1153030364848586822) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1220741) (lf 3277145) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 900825488254632000) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 117659824472116) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007367613317292) (lf 1098955282677628940) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 6346382602072256233604) (lf 95668451541038) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9002839869819446395028) (lf 7896071240443822080028) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 9372026971011221946454) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664576213) (lf 1044917583901753366) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10256777031044682629126) (lf 918828892922937388) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575901) (lf 117658348077086) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 1044920335768289302) (lf 1843297) (lf 1843297)) (node (lf 141304358953199) (lf 101160438923312) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10773348927598900822020) (lf 864776900026302492) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1459221260487196676) (lf 8855247897879028072492) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16040927463) (lf 1130522267014070342) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 1108004263508508752) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 1080976070419546188) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610133) (lf 8855401025763917086774) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718439) (lf 9002749776382260445198) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956871) (lf 878288799225069596) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 9298122869240100470812) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827019) (lf 747682759690207244) (lf 1827019) (lf 1827019)) (node (lf 13798732086116386390070) (lf 747687703466000420) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 12416376981) (lf 918841538447507508) (lf 12416376981) (lf 12416376981)) (node (lf 16980091053) (lf 900815594260594734) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 1062939682415673380) (lf 843877) (lf 843877)) (node (lf 70926889394241) (lf 1108004263508508720) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 100616656707719) (lf 954849992085504030) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047028807) (lf 112161729380396) (lf 7047028807) (lf 7047028807)) (node (lf 1621357445551800392) (lf 138005084799056) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3457325) (lf 9076843038133824847960) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384593) (lf 3482023) (lf 1384593) (lf 1384593)) (node (lf 3557187603) (lf 6641539521041959993372) (lf 3557187603) (lf 3557187603)) (node (lf 65426915254295) (lf 9298122889031309770816) (lf 65426915254295) (lf 65426915254295)) (node (lf 70926084186161) (lf 675621311187435540) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 82814444134824463330082835) (lf 92369916772382) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12416639157) (lf 8855211861385427648542) (lf 12416639157) (lf 12416639157)) (node (lf 6241820701) (lf 1130537656284774412) (lf 6241820701) (lf 6241820701)) (node (lf 1024123) (lf 7969885242734605287460) (lf 1024123) (lf 1024123))) (node (node (lf 1269899) (lf 963880284506996808) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 900825489865244736) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 1062940781927301158) (lf 1990891) (lf 1990891)) (node (lf 1157563658807279808) (lf 9076689898154307928120) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1400875) (lf 1376400) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 9297978763947629002798) (lf 1679563) (lf 1679563)) (node (lf 15906726059) (lf 1153059508886437992) (lf 15906726059) (lf 15906726059)) (lf 3391803)))) (node (node (node (node (lf 1204363) (lf 3490125) (lf 1204363) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 864790094165835828) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040681671) (lf 100067638165556) (lf 16040681671) (lf 16040681671)) (node (lf 139104396091597) (lf 7969732107153134878732) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112709673787531) (lf 3359103) (lf 112709673787531) (lf 112709673787531)) (node (lf 99517816152213) (lf 6715425576528734748700) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 131955086458956) (lf 1777753) (lf 1777753)) (node (lf 16443662515) (lf 6789140491931134230550) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408773) (lf 112161460944931) (lf 14295408773) (lf 14295408773)) (node (lf 1564843) (lf 8265042151815214858270) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 85222083919892) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513900345131196) (lf 7969885243834116915238) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6510092317) (lf 1135030264486920288) (lf 6510092317) (lf 6510092317)) (node (lf 140750441906360) (lf 14362673238) (lf 140750441906360) (lf 140750441906360)) (node (lf 1099008067021611172) (lf 138005219033136) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3277077) (lf 9002983994349209714758) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060967) (lf 1008911879311720512) (lf 61026184060967) (lf 61026184060967)) (node (lf 1513271052884082760) (lf 139650057355316) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 69826438291503) (lf 8707908114877520871436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7527046286980775231620) (lf 109964250185800) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339772796967) (lf 7527172387765978988572) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368585) (lf 138553498501216) (lf 14564368585) (lf 14564368585)) (node (lf 139104664330421) (lf 891795194960723990) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282159251) (lf 1135014320024813612) (lf 12282159251) (lf 12282159251)) (node (lf 8389107765) (lf 9298239963929923944478) (lf 8389107765) (lf 8389107765)) (node (lf 6510288977) (lf 1153059503383511062) (lf 6510288977) (lf 6510288977)) (node (lf 9445881521099733975230) (lf 1044943972181000240) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125906229502117) (lf 1008892088102420508) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504451858438) (lf 100067101294636) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16577847527) (lf 1130533262130511942) (lf 16577847527) (lf 16577847527)) (node (lf 3227941) (lf 1099005860212703312) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 1080980468466057300) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530389) (lf 138550679928886) (lf 119311307530389) (lf 119311307530389)) (node (lf 9372026984762366017710) (lf 972855590743572494) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 96217938911371) (lf 783715955829489692) (lf 96217938911371) (lf 96217938911371)) (node (lf 7010591510958326464662) (lf 9372026939125384740892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 891797947766325260) (lf 2056403) (lf 2056403)) (node (lf 140204310421719) (lf 828752495148138532) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14564139159) (lf 900827140072210486) (lf 14564139159) (lf 14564139159)) (node (lf 4362592311) (lf 1144009974139043886) (lf 4362592311) (lf 4362592311)) (node (lf 942187) (lf 1130537657895387172) (lf 942187) (lf 942187)) (node (lf 141304359002305) (lf 1153049056546455600) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8486322021408760414342) (lf 10604380190) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973352521) (lf 9298113870836938735660) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388457) (lf 1044953871208480856) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211569) (lf 8781713156148537688168) (lf 3211569) (lf 3211569)))) (node (node (node (lf 900812294115606660) (lf 3211639) (lf 900812294115606660) (lf 900812294115606660)) (node (lf 12282388627) (lf 86871887822876) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038389123694614) (lf 9298239982621621616704) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129454063665) (lf 8560027921910960783380) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161207443) (lf 878297595452440606) (lf 14161207443) (lf 14161207443)) (node (lf 106115288703145) (lf 95668115193886) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101305045) (lf 747682759824424974) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 1044925280483409956) (lf 2056435) (lf 2056435))) (node (node (lf 121506572181645) (lf 1135017070347386952) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325175) (lf 12886278208) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 101165472088112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 1062950674377605176) (lf 3260675) (lf 3260675))) (node (node (lf 15772000427) (lf 864785696119324716) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 105564793733166) (lf 1679437) (lf 1679437)) (node (lf 68727060930667) (lf 1130537662727225452) (lf 68727060930667) (lf 68727060930667)) (lf 3408193))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 90119) (lf 90119)) (node (lf 24741897609229) (lf 11543904300) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448781) (lf 116559910174766) (lf 5436448781) (lf 5436448781)) (node (lf 62129722466349) (lf 1153059509154873452) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624254603) (lf 3342711) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 900812294920405020) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415255) (lf 9371864833728054919240) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303419363565) (lf 891794095449096212) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10182981046450943836164) (lf 963877533244899358) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 499763) (lf 8855247890182446678046) (lf 499763) (lf 499763)) (node (lf 16980353237) (lf 1044920335231418382) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792889672658419804) (lf 1153011673150914596) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1302559) (lf 13691805772) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1080973873006903368) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 118757658394672) (lf 7047258149) (lf 7047258149)) (node (lf 3449251) (lf 9076861034940148318264) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 864791193677463606) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845455) (lf 105565196386356) (lf 16040845455) (lf 16040845455)) (node (lf 130307497500845) (lf 891789697402585100) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112709673787525) (lf 3506559) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973625493) (lf 98966515908636) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691792317210438565960) (lf 117661971955796) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2007157) (lf 8781388851895389683734) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957683957892) (lf 1376419) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056371) (lf 9298077834343338311710) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 1130493676490096662) (lf 15101321375) (lf 15101321375)) (node (lf 70927023792239) (lf 1098969576328790054) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 417827) (lf 16913031292) (lf 417827) (lf 417827)) (node (lf 5167980549) (lf 17047027838) (lf 5167980549) (lf 5167980549)) (node (lf 7047274535) (lf 138001057972280) (lf 7047274535) (lf 7047274535)) (node (lf 3326231) (lf 9003074066341757288518) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122169870) (lf 918844284810657864) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916691) (lf 9298023804341949300790) (lf 14295916691) (lf 14295916691)) (node (lf 16175194343) (lf 738668407435853838) (lf 16175194343) (lf 16175194343))) (node (node (lf 1215997189164187654) (lf 131952335257712) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 65424633159703) (lf 7896161312436369653788) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 139654889193596) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135041811574325428) (lf 1062931982679932950) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12282159239) (lf 918829992434565166) (lf 12282159239) (lf 12282159239)) (node (lf 12953559213) (lf 900814494748966956) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474265) (lf 891802896575283236) (lf 141302345474265) (lf 141302345474265)) (node (lf 70927023841377) (lf 127550328799280) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1368103) (lf 92369581113374) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 105564659515436) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 138003205521488) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 1108015258624950352) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13490266247) (lf 3211631) (lf 13490266247) (lf 13490266247)) (node (lf 1369129474381430828) (lf 15033565280) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 990910679573217428) (lf 7896161332227578953792) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129856913489) (lf 8707754993589701623822) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11745222791) (lf 963877533110681628) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 783718704742776862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 1130522263121756172) (lf 1810525) (lf 1810525)) (node (lf 1144050111280365782) (lf 7305739405685070168100) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 118759605059732) (lf 1080971125838446656) (lf 118759605059732) (lf 118759605059732)) (node (lf 4228309023) (lf 1080962877890625588) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 1130512369261789222) (lf 1990885) (lf 1990885)) (node (lf 141304224686273) (lf 1108019656671526960) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 128105521160359) (lf 98967321968692) (lf 128105521160359) (lf 128105521160359)) (node (lf 14564270279) (lf 138550008840236) (lf 14564270279) (lf 14564270279)) (node (lf 8855486620552901755048) (lf 1153059507812696152) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424567) (lf 9076870070726705397868) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 33538393350157) (lf 864786795630952494) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947084) (lf 9298122879135705120814) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091627) (lf 1153059509825962102) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 1134999475544096796) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 8855446071655795523656) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507124990184) (lf 8707836061681529323540) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14295408787) (lf 1135014319085289502) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558540946620442) (lf 100066161770526) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353181) (lf 1071941932995690510) (lf 16980353181) (lf 16980353181)) (node (lf 114852565098911132447113276) (lf 9076770951952484466724) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 999886538786652302) (lf 1080980471888609364) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8657575985) (lf 13691584588) (lf 8657575985) (lf 8657575985)) (node (lf 827429) (lf 129752774836272) (lf 827429) (lf 827429)) (node (lf 3195149) (lf 1071965570347958342) (lf 3195149) (lf 3195149)))) (node (node (node (lf 172037) (lf 3539287) (lf 172037) (lf 172037)) (node (lf 1062952877763674252) (lf 12214992950) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130856783528078) (lf 112162266251316) (lf 130856783528078) (lf 130856783528078)) (node (lf 8855504637150434525356) (lf 972854491232206860) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95118293049477) (lf 13087604880) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936804533563976614036) (lf 100066027552796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509781) (lf 139652204838996) (lf 123709622509781) (lf 123709622509781)) (node (lf 13724936101522781667380) (lf 891795194289455126) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 47830836371463) (lf 878300894926897196) (lf 47830836371463) (lf 47830836371463)) (node (lf 9224227824150015983770) (lf 9298113863140357341214) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2089183) (lf 1130512368188047382) (lf 2089183) (lf 2089183)) (node (lf 115457138711704186634616894) (lf 9076861025044543668262) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1466531) (lf 92369446895644) (lf 1466531) (lf 1466531)) (node (lf 1459221260487196744) (lf 7084360466799689891884) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 7986798663) (lf 108862053679174) (lf 7986798663) (lf 7986798663)) (node (lf 3490077) (lf 1062968266563715152) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1368199) (lf 3195235) (lf 1368199) (lf 1368199)) (node (lf 131404458746023) (lf 1080973871396290632) (lf 131404458746023) (lf 131404458746023)) (node (lf 1744981) (lf 109963377180726) (lf 1744981) (lf 1744981)) (node (lf 17114718443) (lf 7969732108252646506510) (lf 17114718443) (lf 17114718443))) (node (node (lf 9731956875) (lf 1597584) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957927) (lf 9371900838335818137628) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056413) (lf 1130484879725854732) (lf 2056413) (lf 2056413)) (node (lf 69826975162455) (lf 9076861016248450646038) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118209782210711) (lf 1144021519413788718) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 11544100908) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668572) (lf 1130522264732368932) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023611969) (lf 135247849717808) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10847144912192639614982) (lf 864777999537930270) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 7822338316140471222316) (lf 1646665) (lf 1646665)) (node (lf 1621357445551800420) (lf 138004547862608) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3326247) (lf 1153055653616320592) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1384581) (lf 3342703) (lf 1384581) (lf 1384581)) (node (lf 1369155863667154988) (lf 16912613500) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1761367) (lf 9371900858127027437632) (lf 1761367) (lf 1761367)) (node (lf 62129722695761) (lf 8781623034677966864398) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731948684) (lf 13087506460) (lf 9731948684) (lf 9731948684)) (node (lf 171528109367350) (lf 6420241643651337650206) (lf 171528109367350) (lf 171528109367350)) (node (lf 6510321693) (lf 1130533258238197772) (lf 6510321693) (lf 6510321693)) (node (lf 1144050110474928310) (lf 8781478931584518651940) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1286299) (lf 918844286085726280) (lf 1286299) (lf 1286299)) (node (lf 8523341855) (lf 963870387090407478) (lf 8523341855) (lf 8523341855)) (node (lf 1990887) (lf 1130522264866586662) (lf 1990887) (lf 1990887)) (node (lf 1157564759124345024) (lf 7969885253729721565240) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 15637749925) (lf 112161461502028) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 7084369475098456277038) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 1130534363923857512) (lf 7449976939) (lf 7449976939)) (lf 3277113)))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 11678122030) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097464460) (lf 9372080992216517935150) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091621) (lf 6789140486433576091660) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887797121270128132100) (lf 3473789) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93091568025198314593337364) (lf 7822203199355556839452) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 8855392030659290234956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913395) (lf 9445831925420820168724) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147990677) (lf 95668787241006) (lf 12147990677) (lf 12147990677)) (node (lf 1548443) (lf 105563719991326) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 85222083657748) (lf 8523620447) (lf 8523620447)) (node (lf 141304224653533) (lf 972868784883105830) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 4362330141) (lf 1080987068958376032) (lf 4362330141) (lf 4362330141)) (node (lf 1153027620231151800) (lf 14228455508) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 134150821412912) (lf 16443613413) (lf 16443613413)) (node (lf 3260687) (lf 8560262136579375169606) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1351813) (lf 3293529) (lf 1351813) (lf 1351813)) (node (lf 26941189349415) (lf 918839886764146752) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843418185) (lf 131953475846196) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 1152998479011381260) (lf 1957999) (lf 1957999))) (node (node (lf 7526974222789667537028) (lf 107214061830190) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9002857884217955877012) (lf 105563585773596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272279) (lf 138552827412566) (lf 15101272279) (lf 15101272279)) (node (lf 139104664576181) (lf 1107967979624464406) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10256777044238822162438) (lf 918841537910636588) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389140541) (lf 9298122870339612098590) (lf 8389140541) (lf 8389140541)) (node (lf 6510338137) (lf 1130531059885998102) (lf 6510338137) (lf 6510338137)) (node (lf 141304358887647) (lf 1153022668266995760) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 99517413531813) (lf 900805697045331996) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 98967589650476) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1044943975603830854) (lf 16577798375) (lf 16577798375)) (node (lf 3178785) (lf 1153040260453302352) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 1071952929991475342) (lf 13691387980) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7852433429) (lf 117659958689846) (lf 7852433429) (lf 7852433429)) (node (lf 140203773452463) (lf 9076536752677232869390) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96217938927759) (lf 92369916755996) (lf 96217938927759) (lf 96217938927759)) (node (lf 135801968418983) (lf 123155772080156) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056415) (lf 1130494775330652172) (lf 2056415) (lf 2056415)) (node (lf 13798732086116386258998) (lf 7969741127546529169444) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 14563860629) (lf 1080971125033140276) (lf 14563860629) (lf 14563860629)) (node (lf 16980091037) (lf 918829992770109486) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 1130533259848810532) (lf 876645) (lf 876645)) (node (lf 70926084087873) (lf 1062977062656868400) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 127005875314855) (lf 963857191340261406) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852103) (lf 9371864818334892130348) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621357445551784008) (lf 138005219033168) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3506477) (lf 9003074076237361938520) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1646737) (lf 3277173) (lf 1646737) (lf 1646737)) (node (lf 12282405043) (lf 7822131141761518780444) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 9371909865326282195008) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722499121) (lf 7305649324896429572116) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10134659219) (lf 107213659291678) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719529) (lf 94568603549726) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389369933) (lf 1107970729880502284) (lf 8389369933) (lf 8389369933)) (node (lf 1040507) (lf 8560181053094384680996) (lf 1040507) (lf 1040507))) (node (node (lf 1946329101) (lf 1080973874818842696) (lf 1946329101) (lf 1946329101)) (node (lf 17114341567) (lf 918839888374759488) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 1130533259983028262) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 9445624779629170049080) (lf 3187075) (lf 3187075))) (node (node (lf 3154485291) (lf 139649252196478) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 7379562416274619760686) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1071986464089030764) (lf 16040943787) (lf 16040943787)) (lf 3506491)))) (node (node (node (node (lf 1597579) (lf 3178833) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307602444) (lf 918833289694380084) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13624729743) (lf 7379562419573154644020) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091565) (lf 8560027917512914272268) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95118293049483) (lf 3383707) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322573477) (lf 7379508363183486566428) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287348821) (lf 9372026965513663807564) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880275) (lf 7305649325995941199894) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295670933) (lf 112161461657676) (lf 14295670933) (lf 14295670933)) (node (lf 1564827) (lf 8855337962174994251806) (lf 1564827) (lf 1564827)) (node (lf 8523603999) (lf 137998642053140) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345000124) (lf 8707755006783841157158) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 158336117375006) (lf 1144037463741677664) (lf 158336117375006) (lf 158336117375006)) (node (lf 1630403) (lf 15033761888) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 140747891277872) (lf 1892455) (lf 1892455)) (node (lf 3162391) (lf 9445705852119044259910) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1543626759) (lf 3473755) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060943) (lf 1080969473349779520) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513271053890756680) (lf 7527136373262611120182) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13503521126143666995246) (lf 9076861010750892507148) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7527046286980976582788) (lf 112163273441356) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 31339772796951) (lf 109961632350236) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101272265) (lf 139653010145376) (lf 15101272265) (lf 15101272265)) (node (lf 1135041812513980628) (lf 8560181045397803286550) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14429642899) (lf 1144021519279570988) (lf 14429642899) (lf 14429642899)) (node (lf 4094009373) (lf 138549069316126) (lf 4094009373) (lf 4094009373)) (node (lf 8657838169) (lf 747687708499165220) (lf 8657838169) (lf 8657838169)) (node (lf 9445881521099197104318) (lf 1062958370958917680) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6641602578041397330052) (lf 1080949682140479516) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1468229559387742214) (lf 7527136367765052981292) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16040911047) (lf 1130534361642156102) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 1108013059601662032) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187975) (lf 3342697) (lf 1187975) (lf 1187975)) (node (lf 35737416622125) (lf 14228258900) (lf 35737416622125) (lf 35737416622125)) (node (lf 134705007239381) (lf 139650191573046) (lf 134705007239381) (lf 134705007239381)) (node (lf 1974385) (lf 7969822180245194080270) (lf 1974385) (lf 1974385))) (node (node (lf 10671480971) (lf 878297595318222876) (lf 10671480971) (lf 10671480971)) (node (lf 9076653869361651925158) (lf 138548935098396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728667) (lf 1130512367516958732) (lf 1728667) (lf 1728667)) (node (lf 140204310421687) (lf 891802890870849572) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1515669) (lf 13087719478) (lf 1515669) (lf 1515669)) (node (lf 4362592303) (lf 819754099502661684) (lf 4362592303) (lf 4362592303)) (node (lf 942115) (lf 1130538757407031332) (lf 942115) (lf 942115)) (node (lf 141304358904033) (lf 1071986461069115440) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8486322024707295297670) (lf 1134993977180651550) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047094345) (lf 117659287601196) (lf 7047094345) (lf 7047094345)) (node (lf 128108474212521) (lf 1130531064315183192) (lf 128108474212521) (lf 128108474212521)) (node (lf 3244337) (lf 9003074085033454960744) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138699) (lf 3228023) (lf 1138699) (lf 1138699)) (node (lf 16308953267) (lf 9297870667660967264284) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748167) (lf 138551351017536) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926083956785) (lf 891794094777827348) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 14161436819) (lf 878307491057238046) (lf 14161436819) (lf 14161436819)) (node (lf 12953526453) (lf 7084360459103108497438) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 1130512367651176462) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 1062939679261327396) (lf 2056427) (lf 2056427))) (node (node (lf 846763051944411276) (lf 1144024269602144328) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819226783) (lf 918844286421270600) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 108862053597232) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 1071957873766563896) (lf 3285391) (lf 3285391))) (node (node (lf 11745452171) (lf 900814493138354220) (lf 11745452171) (lf 11745452171)) (node (lf 5436448843) (lf 7527172397661583638574) (lf 5436448843) (lf 5436448843)) (node (lf 68726792478797) (lf 1108015258624950299) (lf 68726792478797) (lf 68726792478797)) (lf 3522881))))) (node (node (node (node (node (lf 155659) (lf 3260741) (lf 155659) (lf 155659)) (node (lf 33538393350181) (lf 1135001673762045996) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162573) (lf 9298113871936450363438) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 1130538762373087342) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864371) (lf 963862689703706652) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164807) (lf 116561655005256) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303419363561) (lf 1044916484390387732) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10182981059645083369476) (lf 1008913529518686238) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 499755) (lf 98966650126366) (lf 499755) (lf 499755)) (node (lf 14832803997) (lf 1130531059349127182) (lf 14832803997) (lf 14832803997)) (node (lf 114852675792889672658419772) (lf 8560262117887677497380) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2080563215) (lf 1135019269370642508) (lf 2080563215) (lf 2080563215)) (node (lf 4362543153) (lf 13423149128) (lf 4362543153) (lf 4362543153)) (node (lf 893029) (lf 138003205521456) (lf 893029) (lf 893029)) (node (lf 3514795) (lf 972886377069412422) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 2483134469) (lf 2483134469)) (node (lf 846771849111306380) (lf 900819990696493110) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130856783528134) (lf 8265042163909842763828) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104127393965) (lf 7969885229540465754124) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95118293082253) (lf 3539327) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025317) (lf 9297969746852769595420) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549291054346977364) (lf 131955623329876) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 68727329415253) (lf 9076536757075279380502) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1237015) (lf 1597608) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 7896161313535881281566) (lf 1400987) (lf 1400987)) (node (lf 1827031) (lf 85222217875478) (lf 1827031) (lf 1827031)) (node (lf 69826975227999) (lf 1107976775717748774) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1351843) (lf 17047249022) (lf 1351843) (lf 1351843)) (node (lf 6778691657) (lf 1144052855092527228) (lf 6778691657) (lf 6778691657)) (node (lf 7986864231) (lf 1130531062167699512) (lf 7986864231) (lf 7986864231)) (node (lf 3375389) (lf 9076861042636729712710) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 954873081829687368) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 9371810780636921724982) (lf 14430134419) (lf 14430134419)) (node (lf 17114734831) (lf 6789140487533087719438) (lf 17114734831) (lf 17114734831))) (node (node (lf 1215997190170861574) (lf 131954482741360) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 93696104730989123407855654) (lf 8855392004271011168284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827037) (lf 16844980251) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 1107967979624726550) (lf 2023543) (lf 2023543))) (node (node (lf 14429642887) (lf 918841538044854318) (lf 14429642887) (lf 14429642887)) (node (lf 12953559197) (lf 918828893258481708) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942040) (lf 1130512369127571492) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70927023841345) (lf 129749620490288) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10846928735012479320070) (lf 774706006990356510) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430036103) (lf 9298023798844391161900) (lf 14430036103) (lf 14430036103)) (node (lf 9076870068535266164902) (lf 127553751547984) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227943) (lf 1153051255569743952) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1187973) (lf 3244399) (lf 1187973) (lf 1187973)) (node (lf 11216124835161333678124) (lf 16107307120) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1098997070630109332) (lf 8855392024062220468288) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 62129856913457) (lf 9002902898769591320590) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11745353871) (lf 1008913529384468508) (lf 11745353871) (lf 11745353871)) (node (lf 1515577) (lf 864783498035593246) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 1044920335097200652) (lf 6510321749) (lf 6510321749)) (node (lf 1144050111280365750) (lf 828752496758816804) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 237595) (lf 13087801408) (lf 237595) (lf 237595)) (node (lf 8523341879) (lf 12080971828) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 91269867634726) (lf 1876163) (lf 1876163)) (node (lf 141304224555201) (lf 1153055653616320560) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15637749927) (lf 100066833596470) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 139649520484396) (lf 15638012103) (lf 15638012103)) (node (lf 1049465172316979368) (lf 1062977065811017832) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3522871) (lf 9076897092324469669996) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 59926672416781) (lf 918829991159496750) (lf 59926672416781) (lf 59926672416781)) (node (lf 129757137707210) (lf 131953073193006) (lf 129757137707210) (lf 129757137707210)) (node (lf 132507057873101) (lf 6051171644292049518604) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864357) (lf 7822194192156302082076) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571270) (lf 131954818023496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140753663541484) (lf 9003056024455457079316) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 99516339626131) (lf 94569274638371) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564861) (lf 7822284265248361283614) (lf 1564861) (lf 1564861)) (node (lf 9298167940976408625308) (lf 1130534357884059662) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224719085) (lf 8781695104366632828964) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999903581552459926) (lf 14228676692) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 96718788228421268288241712) (lf 1135019267558703180) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906709733) (lf 138004547862576) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 1098987168514834502) (lf 3244301) (lf 3244301)))) (node (node (node (lf 303109) (lf 3178841) (lf 303109) (lf 303109)) (node (lf 8707709974640019669132) (lf 1135007171320184886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130856783495310) (lf 9298077846437966217268) (lf 130856783495310) (lf 130856783495310)) (node (lf 9298240007368015970476) (lf 1044912086343876620) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112710479093893) (lf 94568939913260) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424759972) (lf 7527136358968959959068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441764553) (lf 131955757547606) (lf 119311441764553) (lf 119311441764553)) (node (lf 13724904574675183108148) (lf 82468741185558) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47832447049751) (lf 878307491996762156) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575925) (lf 9371900839435329765406) (lf 4362575925) (lf 4362575925)) (node (lf 1826975) (lf 85222218137622) (lf 1826975) (lf 1826975)) (node (lf 115457138711704186097745982) (lf 9076897053841562697766) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1351717) (lf 774704907478728732) (lf 1351717) (lf 1351717)) (node (lf 1459221259950292996) (lf 7527082324569524437036) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 7986798631) (lf 138001997496390) (lf 7986798631) (lf 7986798631)) (node (lf 3522845) (lf 1071975465952673872) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1630343) (lf 3309923) (lf 1630343) (lf 1630343)) (node (lf 131403384938639) (lf 13422952520) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852466261) (lf 112162400469046) (lf 7852466261) (lf 7852466261)) (node (lf 140203773485231) (lf 8560027918612425900046) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 87420906365063) (lf 138551552508028) (lf 87420906365063) (lf 87420906365063)) (node (lf 135802102669491) (lf 8855401011470265925660) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810587) (lf 738675560435449868) (lf 1810587) (lf 1810587)) (node (lf 69826975031351) (lf 6789149506826970382372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7896026205551422750854) (lf 878307492533633076) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091061) (lf 1135001675372658732) (lf 16980091061) (lf 16980091061)) (node (lf 140752589668568) (lf 1044925283906158628) (lf 140752589668568) (lf 140752589668568)) (node (lf 70926889525345) (lf 140746078945328) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 88859811120685952352403462) (lf 900806796556959774) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416071) (lf 7896125292435443646508) (lf 5436416071) (lf 5436416071)) (node (lf 13282160193960349040712) (lf 130852286480464) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375405) (lf 1153056753127964752) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646725) (lf 3375473) (lf 1646725) (lf 1646725)) (node (lf 1466419) (lf 17046831230) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 8855401031261475225664) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129722695729) (lf 9076861011850404134926) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1204243) (lf 1135014318951071772) (lf 1204243) (lf 1204243)) (node (lf 171528109367348) (lf 7084324430306089467934) (lf 171528109367348) (lf 171528109367348)) (node (lf 6241820749) (lf 1071941932861472780) (lf 6241820749) (lf 6241820749)) (node (lf 9372058511608756486326) (lf 9076626836764408348708) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1302683) (lf 918844288233209928) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 12215189558) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 1044926383417786406) (lf 1892547) (lf 1892547)) (node (lf 1157564759124213952) (lf 8560181064089500958776) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 15637881001) (lf 116559508013140) (lf 15637881001) (lf 15637881001)) (node (lf 7181279307) (lf 7896026214343152943150) (lf 7181279307) (lf 7181279307)) (node (lf 7449960523) (lf 1130537662458789992) (lf 7449960523) (lf 7449960523)) (lf 3309881)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 90673421184014633310388236) (lf 1135002773273673774) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1062970472097464460) (lf 7527091336166825705524) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057823949) (lf 7305649320498383061004) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 86321394720907) (lf 3506557) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716973740197) (lf 7895990175650529263644) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 116561923440716) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577896691) (lf 6125057705276382412822) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295474325) (lf 107215269986368) (lf 14295474325) (lf 14295474325)) (node (lf 2056381) (lf 7527172388865490616350) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 137998641790996) (lf 6510338079) (lf 6510338079)) (node (lf 141304224653501) (lf 7305739406784581795878) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6509813789) (lf 15033720928) (lf 6509813789) (lf 6509813789)) (node (lf 140750441922748) (lf 1135023665605214292) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676901) (lf 138005084799024) (lf 15906676901) (lf 15906676901)) (node (lf 3391763) (lf 8707836089169320017990) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10000375941) (lf 3342681) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060971) (lf 954868683783176256) (lf 61026184060971) (lf 61026184060971)) (node (lf 62128917192781) (lf 9298239976024551850036) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574767) (lf 8560262104693537964044) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7527046280383705464964) (lf 107214598701110) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424645268) (lf 9298023790048298139676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384969) (lf 139652339056726) (lf 14564384969) (lf 14564384969)) (node (lf 139104664461525) (lf 7305739397988488773654) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10256777044239291965446) (lf 1080971124496269356) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094074925) (lf 123155906297886) (lf 4094074925) (lf 4094074925)) (node (lf 6510338129) (lf 1130533258909286422) (lf 6510338129) (lf 6510338129)) (node (lf 141304358887615) (lf 108857020432432) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125905692598437) (lf 918820095554846748) (lf 125905692598437) (lf 125905692598437)) (node (lf 1468229559387750471) (lf 9297969755648862617644) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15638257863) (lf 1130531063107223622) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 1062977062656868432) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3228009) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260750) (lf 1135019265948090444) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632852) (lf 123157516910646) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040911023) (lf 7969741115451901263886) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671497359) (lf 107213659275292) (lf 10671497359) (lf 10671497359)) (node (lf 135802505322663) (lf 131951865233436) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826971) (lf 85221546786828) (lf 1826971) (lf 1826971)) (node (lf 13798700558169410289718) (lf 8560036937906308562980) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1515671) (lf 13087703092) (lf 1515671) (lf 1515671)) (node (lf 9298023808193998979228) (lf 963865989043896366) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 942181) (lf 1071946881670430756) (lf 942181) (lf 942181)) (node (lf 141304359002353) (lf 1071984262045827120) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 6715398561535624495238) (lf 1008893187614048286) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874311) (lf 8855392013067104190508) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404873) (lf 140747891277904) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457327) (lf 9076861052532334362712) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13490266257) (lf 3309941) (lf 13490266257) (lf 13490266257)) (node (lf 12148170899) (lf 7895918118056491204636) (lf 12148170899) (lf 12148170899)) (node (lf 103366625961301253300994070) (lf 123158187999296) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 70926084153425) (lf 738671708118220820) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 12013707411) (lf 878296495940796446) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 9297933719155262193694) (lf 12953526455) (lf 12953526455)) (node (lf 6241755165) (lf 1130538755796418572) (lf 6241755165) (lf 6241755165)) (node (lf 2072827) (lf 8707755005684329529380) (lf 2072827) (lf 2072827))) (node (node (lf 85837127663780156267462668) (lf 13423108168) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 954868685393788992) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 1071947981182058534) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 972878680488017976) (lf 3195139) (lf 3195139))) (node (node (lf 11745468587) (lf 783720902826508332) (lf 11745468587) (lf 11745468587)) (node (lf 1925323) (lf 7822284274044454305838) (lf 1925323) (lf 1925323)) (node (lf 9224444023324234301610) (lf 1130534364192292972) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522875)))) (node (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 954862086713409588) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040845511) (lf 7527136372163099492404) (lf 16040845511) (lf 16040845511)) (node (lf 132507057627309) (lf 9076536751577721241612) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112710479093899) (lf 3408255) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322573461) (lf 7822230220953321111580) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106603593) (lf 138552156323916) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577880243) (lf 738672807629848598) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626117) (lf 112163273637964) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056383) (lf 109961766567966) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 1130531059751780372) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513899808129212) (lf 9076689888258703278118) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 303139) (lf 16107724912) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 16107503728) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 140754333728816) (lf 7449944167) (lf 7449944167)) (node (lf 3211543) (lf 8707908146763358076998) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810471) (lf 12886081600) (lf 61026049810471) (lf 61026049810471)) (node (lf 5839167571) (lf 7822284278442500816950) (lf 5839167571) (lf 5839167571)) (node (lf 13503584177088541573166) (lf 6051198666989325418510) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1171471) (lf 116561319952468) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 7822338307344378200092) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008925627905638600) (lf 138554572243056) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1135041812513980596) (lf 8707754997987748134934) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10671546503) (lf 878301994572759086) (lf 10671546503) (lf 10671546503)) (node (lf 8389107757) (lf 139648580960286) (lf 8389107757) (lf 8389107757)) (node (lf 8657838161) (lf 1130494776941264932) (lf 8657838161) (lf 8657838161)) (node (lf 9408965512754617893054) (lf 1098987168514752560) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412490009117514285188) (lf 10470162460) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430052551) (lf 7822284272944942678060) (lf 14430052551) (lf 14430052551)) (node (lf 16040911015) (lf 1130538759688732742) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 1153049056546455632) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13490069639) (lf 3195245) (lf 13490069639) (lf 13490069639)) (node (lf 62125695688749) (lf 1135023663994601556) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510599237781) (lf 109964048269376) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946281) (lf 8560117990604973473806) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 878307490923020316) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 139648446742556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056395) (lf 85221547048972) (lf 2056395) (lf 2056395)) (node (lf 140204310323415) (lf 90165322580004) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1777813) (lf 918841539252813888) (lf 1777813) (lf 1777813)) (node (lf 4362592287) (lf 864790095776448564) (lf 4362592287) (lf 4362592287)) (node (lf 13060808272824844976162) (lf 1153059504323035172) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 141304358904001) (lf 1108015258624950320) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 101716168335525) (lf 1144001176435408926) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047159881) (lf 123156845821996) (lf 7047159881) (lf 7047159881)) (node (lf 132506789159081) (lf 1130533263338471512) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260721) (lf 9076861061328427384936) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 16308920467) (lf 774711505353801756) (lf 16308920467) (lf 16308920467)) (node (lf 122610110881991) (lf 139650862661696) (lf 122610110881991) (lf 122610110881991)) (node (lf 111225898279995991999184944) (lf 972858889278455828) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 7748434236364146507923) (lf 900806791724818462) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622761) (lf 7379508364282998194206) (lf 12416622761) (lf 12416622761)) (node (lf 16980386013) (lf 85221681266702) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 1071946878650286116) (lf 2072701) (lf 2072701))) (node (node (lf 990878240020267148) (lf 954875284275494988) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325167) (lf 954873083440300104) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 138001997414448) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 1098979471933440056) (lf 3293443) (lf 3293443))) (node (node (lf 8633859947400709554314) (lf 918828891647868972) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7315497035) (lf 109962840309806) (lf 7315497035) (lf 7315497035)) (node (lf 68726792478765) (lf 1108015261108060268) (lf 68726792478765) (lf 68726792478765)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p29151 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba42b9846d0cb60eec1198815228a072a8a7c7f9102e430a8a6c5ad08de0eea8a5c3810a62420a845c2bf0522422c8905149a07e203a8a3c1a1057e04c488781cca0ff1ba437585bb20fd451642087caa287058c0ae8ef91cee11c40788132a277205489d85caa28315cc32d513f90da18f289ed1390ba144ee420885aa273427c42951378476072a89ac5730d79125e2c4844f0761125624a84d1092d44ce2208492a263054474f9127007a061c00380c2a25f160c1ef908d10aa222c40181511cee00b4896c45107611c4622e87230e4a3c142a287110c661dbc141838505fa0bbc77342b78b421a5436b846d08ea11cc7788ef9073a016c2e283e5079504ce1dd8133056e204a895c5ad08ea0eea171c5c1009e0f2a170c2e106320b8a894c03101d643aa893c03d030e04ca892c5910bcd423e0cf908ea2471af413c8632a2430684889511f86ea3fe288ec1a10582073488dd0b10ba544663e3911790fe1e4a88ac4830795444e2d28043039944460d080f1057e073409a910f8f920ade43587a085670adc18882b2a21b13ec28f8548a07b016c81e510b8a421532884c52d0c8e1ce2827c37f209d1b4e2d085810d2a172c429888910f21b4a362c3f308511b063558ac88c671b142b286c08c5f18cc2b1862ea20f13fc3b1854ca20b22543e9c8730fa5440e2178427011203a2880c5a30ba143fe07f8020a1fb17c432d50fb810202ca87cc6970d7d43de06e802083bb0de41be81dca1eb0ddc16d50f38ac2158c32d500189aa10a2122c2450dea4002878c7750ba143be04080e8a1db149c27150eb810202da874c0f501020082376c6f90dee1dba374c6e90ada1bb27a4cf471e92197c7a2501b82de406c27150e7835243962e181dca1c713f4848505786e2415a86fc4c721bd4386290854921bf132c21345518a5e063a2a7c551098e153a86ec5012121436e45387f7861a1ffc3fb42c98592221e45087e5910e1f9286cc5bb0e661b9a86bc37d0321435637386e505b212423bac77510a5060e0b68182a1a70dc432d50d18a4a1522867c081016943360b9816d0169432e0d581f90041432616081cca18f08e450650c586e20e42861c5b10771430626b8428a17f1ef443ac86b10e942f60d485bf0af542ee2908428a173078c2df804d03b1421e02490868eeb1dd440683b8a16f215c3eec87f0fb942d62e790b3839642c680188528fb322243ec50afa13e2072856c1f704a142ae02484289047221c41150a98cb203a421450a78af61bec34e84e2a14b0d741c750a3866a1c1a850c4eb0e09427e444880ca13b133c27084108363067c0d847078de61c1a84dc0492133013c21449c5830e2712382c6f30e09425e379833b0e0d42562d985e08d331bec34c50938b060f741d750918a42152234cc69909c5423e1468585005606ca846c58307be1742845c2eb21131f0c44487e8a10f07dc04380e8817b14c41c0873c817302e400780bca00b0de480246b78a061042359c6b70d6615ea842c33f0c0e1c2a841c16f031d41fe291907ea103139c2518540a0ff1be43b0907d86ea1cf238fc5090e3d41ee1fb86fd0a5a193439e831b0bed41e637b871d0e3e1a5c2ca857a8737069c01a8599054e07a40e0439987360c3c1cc50779ff6210a83ac37f0e7d41ce333859f0ba541c62c281b0a0df12041e5477d8fd21fb43ba877d10f2216436b85570ba141b613e832ca0d709d416e47eb8f721faa39fc6f90e7d343e43587ec90ef140c27147818f0221da686cd0f1a1a138a834c84110111ee644587b88f831a5c37547838f061f02045c1730115419e81983b0906721ac4195065852230c2831c4fd20c30fcc208505f8b86076a82ec1a903b93fce2808ff282430d440c0411182420444010505b821a046c01050598ae61afa82bc1f704ad06062838180a0ab140c23250538cb210b2828c30120550646297816f01ce064281dc16d2075413e37c852d0cb21cf2826c1a90b8a0772825c347072d4126402878f90fe1e3a823c349072d41161808ba4900f201c3cdc86b0f35218643f8860a08713f420850418dee1c7a81fc88b100540f62e281da904b2274412482b8f5221123e8c8910fa120a6424882a8f0b1e14414503182da40c281dc50b068e060a81cc80910821efa81bc34520453fd62858ff4a063143481850358002160c1d785d12067200c4458854a0630d540c1486f8be218aa340c86f0d011f8e3f18887112540be0fb8252913716d42f045eb8ac21b9a2f4c5e90ac217aa437c89b113a21ba809c33d202540b67fd888ca0570d141c8502986020e427fcc2fd1ff1096e190825aa04f02bc0c15025835606b4196502383ee08b2810c0bf04b5401e1ad90068f5322443d4501fa01a0e3a80ec1b50696089a80dc0fb031d40661cf83a109c5405e21f8478a02b180c10c501389f2180c385501184ea403e0fb834b0659403644787faa0170d34804c1151fd9401e13882c8a00b05bc0a0818ea00722243e147fd914e0e3c3c4c7890ff9212e3ba884b0abd400639788a30faf21cc3eb4fff81ea00827fec16f0321223e448888e8f6322743d84ffb913a226a17dc2fb1ff30d0c1c84ff7869608a27fac16d01623fce1a881828f0f1e1c3d64ff1940a023c52a418182da045c0c04fef8ae615ac0b7818f028605043754fed82da06027f5c3f7084d) (ReplayFast.packedGroup 6 0x15942f481a11a921e7c3d0888b10d6200c3bb88691762002c31f840b00fa1b9c70c82cf006243fa41bc163032120d62ad915f05a90f8e02c83e28f27116c27144218842138a246c39d00b212341e5455b9da6064477d82d50b6e46241e681e5224a3c0402d81a903b60b4c781869505720764119839d079611b42f485e70cba192c2c78eff1dfa169c2f6863d10ce21fc43e86d6894f4224176446b9e023b9c73b82b308ce0a4460c4191894e3c0c77381911da60b5477d85b723120f341ce804f0796457423685af08d63c0434a86d7110221ac3e481a1039a072476f803f047645aa253cee7106a3be42358f0105aa46241e68efb0b6e0e7402783cb03223b4c8ae846d091a3a7c832844f094e16ac77f84231c963b7c02181a10472071c3e387c910fe21ac3c987a12261129e02181a1039a1f343e187c90ff2222443588370fd21e84253915905d911ae77381911da60b5477d85b723120f341ce804f0796457423681a10b22178432e8edf08d63c0c2d79111007e392c2118eff047607243e687f910da221431e855b0dad444616a8efb0b6e46241e6839d009e0f2c77381911da645742358f0321923c163e188890fd2454a235cefb23120f3416a85b70b223b7c77381911da60e7402783cb22ba068424686971d3e010c2358f0507120bb43f6886b0f9207340e385ab22d911ae0c88ed305aa3bec2db9189079a0e7402783cb091a3a7c0218edf0bc21974773915d22b61a1c8d3846a906b06447698efb05aa013c1f18e9f008641bc78185af1dce16dc8c483cd073a0f2c8ae846d222220d478051119df60b5402783e31d3e41bc78185b723120f341ce83cb08da3b9c89291112369064616a9189079a3bec2db839d00b60f2c29381a903ce17a42f381d903b616441bb864b1e0246ac77c844f20ca00cc03d815101b2064474f8e4b085a061c26c84cb08c62caa8d5cefb23120f3416a85b70bce1644780839d07963b9c0af8e7705660a4422a84b1186100262d3800885ab0b548c491ab1de121360b18ef885ab3b9c76f82d5009a3b4c0258e9f109a3bc28dac15f1ced469e3438689234d217e445885e885f0fcc271442b8856134c21751b38b12115435742d59de2462416a91ab82c646aa3c8c8890f2146c643f8866a35f083c2c3840b22fd46b63ec826885ab3bc416a918923570f4477c51938342464a426c04710990b56778815905a92ec62be917d005a0eca580c75d15fb148c2a642d585aa3b4c7738edf008e3a7c426c2bf227e04c63e188890fd2459a003c00702610b564268ef905aa011443dc1591d3d21361e8918885ab056416a8edf1df616e40d48ee723120f346a5884d03ce179c2f481d903b644942c783771e023bf416f83110642095c3438f050e360e4c1c4870118f9213616a8efb0b7206a48c483cd03ce179c2f481d903b644941bb8f010aca3a7c7258edf1dce35240af818b1cee0acc0c3838722fa0a4457e8b0107321d7c25886e485ab056416a47f1913a1fc418642d59df616e40d48ee723120f3474f82d51e0616b423a82c303ce179c0ec91250afa163c1278f011dfa3bfc34a80098bda1b5c43d888511161fe442687a50abe002409a42d59dbe3bec2dc81a91dce46241e681e70bce07640ed91250b1e091c16a8f011dfa46ac01980311cee0acc70c822b22fa0a44205820f175e2ec42818418a3573bec2c78efd1e02159c76f8ee723120f346a4807b01d6032c0af8e190456008473b82b3041e03fc8be8291088a2ec28d4c3750ebe0e5a083c0f108a200b408351a79dfe17b477e5151834245428d2c5210a8d468e34b86e4a2fb16448be51758b1e17c4341862ca29f154c1dc514386e6062a89fc2bf22a9201e40391a2a223079c76980430b5e4442832cef91cee11447738f010566119c832480d808e20348aa4883835240f241ad0c90d2a1b5c8ba87cc88d71f3477f87f90b5608ec89f446788ce1324235482f88a200b42548831106a222c420880311060ec42ab86d6901b453c3e644a588e201141dd880d111220bc407888b0f3205748a18e7701e200b42288105032e12928d1c02901e211440ba8104a343055c74f519f8a0e05fa8cec4d909a6123a8cdc9b514660d1c0be519996d6462c5b9519790d6061c3d08136a32b061c4ed5189a32246228c9c1cb04d61f663ec87c2a32301e48c7c073149d46361898250a3170dbc16d8311072146265c3918780ea27ca8c2c02d08a203c41d8813510021e76444879ca3070afc0e642a385521184361429985460a64196518187e610b2864c1a12191457616082bf22ba3c0a8bfc5ed0c15445634f832c8aa3154487743e38b6e0e741f191148ae315bc2b88020a28b451440a517d88aa3c02837c39d0b6a0f8c837517b89fe42428bcc69b065945de16a82d7065945d63fc8884a2e7222c426855e901306a40ed47818f0220228b8c88910f145be00d80baa2db08e48b5ceff0846392a864c5af219145a616981daa2cf0e1c1765165a26a18a28b1c6970e1e1af28afd15f04763bfa8b0c23b1dbd18fe32e87230c8e3bfc2f6823b0c7d457e2118e4b04723b7a8aec48d1d3d456e0d085b7039a16ac77f86870e6617841df86e48db305e409246d58db2156436a5159833204da8abc1e5170d45560d085b10399454e17683871dbd454611c81caa1b31ccc2d881a121b2)) (q (ReplayFast.packedGroup 6 0x1c6a34cc6f70e310f2e1ce83ca850306b4140444b8742112a0dec1a7037906360b7818c832705bc0c9418b82de062a2aec6f70e4112a602b8774832314b40c8448d8b82123205ec6f9017911ae02d904c883f01040238e42876f0c8418d82dc856f05d44df41358b4644f41db412b82720082004c009026a3bc409581511cee056477c85a321fd08ae3c88800826b08ac09a8009025617142468f030b42012c1ce83cb090644bc77c4135856e04d476942d987be439209ac12b09063be400483df02690ade09582b702b23be215bc0091da60f7c115812b00960e741e585bd1dfe0b8c78180090b4a068489881571dce0b042e8885311121f0c8b081c8845704ac0a8822a8463078c168422b87ca3be41188ed30b8a08ac00483cd1cee11448ae8803111620c4254846d056e3be473b8451025600242d0859f1e063bfc8968c1905b2196423586970ddd0ade8728008845708c41158ed284630f9477c83cd026b00242d2812b02a2439473b412b8f9a013474f8d490012352c09a8045007a3bc4725839d0b8a3b7c11883cb08da149c20e84231dfe167c333812b083e3be4898913708fa3c0c27185cd10a62164444886b10f21fb415b86d50e223c0220fc6991dce3a7c09a80451de200f47258edf08463bfc095800907be20da095c0090d323b9c74f8135008a3bc43e685c5009a0e7411883cb05863c0c2408ef907be3a7c09a80451de21f340268231007a392c15c904d01ce04ac58f42318462002434c8ee71d3e04d40228ef1079a00f47258edf0846219a118ce9f026a011477887cd04570ae403c888283bb08ac1898230831f132c216413583ba1f342e2804d073a1a6420f83cd0796149c2368ee703523a7c6a480091a961e8477c913708fa057c25a8f031cee168416180f1026a1e7c3d287a311161fe44208777110a1fbc36b86d50aba1a54780802d001601f40c780210062386403f8e4b083a108c27187111dfd063e07f831904f6063c62b8b0d03320bb23d0c699083e0f7c00447958202059234cc84d0f9a078c0d48e9f0f2a0114778903d057201342e281d9007a392c8968f0308e6057473b86990f42036403d47a1801216841e6882e8f2b1f340f181a903ba40f415c912d1e063a7c239800902ba448473b4137826e1e84435879501851f3674f8ed31e0a2174725800900861f342c183cd0b4a068476f823910f6072a42ec04303ba1f3400483cd0b06169476f8423216a3bfa403c65f0b950926262830d049220fa3e6c1631df2010c0ee80090b4a0684889815d1cee03c476f87cd0086068411c9127221e072a34cc0310d32201c70c46998012008c1ef86988f9b392c2118eff0cce08ec0e587cd0ff2217443685558c7a15542e651218b060f7c8c25113873a45a2782ce9f1da63b9c15f80091e0a448220fd1591df23a7c0048ee7083e3b4c846c1a10b4a0afc88987cd0ff22174846516988da11cc1718f02a2c7061c58f441fa2863b9c76f81dd0b8a06a4027807900ea40f40ec82b906ee20dc77f824f1c963a7c6a4841f0326271241bc8370011457e3258690a2bb00b434c515b81b203b28acc1dd22a70f948a1d18f170d44de1f2839d09020b8a85cc4c72023132c21447f586ee40423d6c7dd04d509363d6830d049321243fa41db83c601340d490b90b7e092412681daa263160c004512d809a078c2ad44a58ff21f320eec1dd094a3be477881511d3e11c400483d90b460eec40a884110b64232888c18700fe030a252c15f03b9076e0ed82cd065907760048ef122220f640ee85a302ae129474f50b3834241cc11d90b2a223444477c4efb8b763bea85ac1a10476199c85a50b1a162173a7f5c5f11fd544460b181dd9de2077400485a31cee3be487fc3d921cb00b484690330d3107760048ef107a6077282fd0c910f742c42e841dd83ba21ea3bac1a905b2417a0eecee71de24394769804d03ba3b9c0048edf21ca3b4c0d483870efa3c0c2e181db05721dd443587ed05d92de63378b788efb168c16184750efa0bb2872c0091dfa1f343fc885d0b0644023bac0090b46204c1dc41dd80f201cc73b8ee700123bc42e48edf03e20e1c87f81dd024e352472581871466450c4e741dd80e603c40938d4903aa07741278eff0012168c3ba907283bb06a400485a321ca43bc781818508ea04ca0eac1a903aa07440ee50ff9cee352470c817523354226297906587e6109a2adc1a90ab51a662c1912c8aa311bc64540fb8d32138c07d844a83bb43bc0ee8550839b06840e64efd834216948c14efb8e661b9260cc05703520b648724bb18b2a458a43ec5a307710b460d482d090d3037c01048679dfe20de839885910d61fb48b3483588e20eea3ccc1a1226d0b46168903c8c7f16948a8455b8b8645a216ac701197d0b3e81991008323196483a41078cde173a004c19123423b7c8c483cd03220b540278efb03de057473b88370ab6010c2db912508ce179c8be858f1dfa15f4780839d079611b42f48835020e3c0c34a82c5001230143258efe820f46241e6819105aa013c77d81ef02ba39dc41b8ef901e2156c02185b70bce163c77e8565073a0f2c23685e9059e04d415c86e70c8e18fc34788650ebe222c18187990506041a167c2d51df616dc8c483cd073a013c1e58487032207bc0ae8e7701e2156c0218127005a179c2c78efd0ad2) (ReplayFast.packedGroup 6 0x385c73a8029080a01fc0c380930f161e440614c89879e3a7243fc04f10ba21ac43f8ed700fe068401f8c8907ba00a473d8eef01e2030c70fd1170ef132261ee8ea2845712a400490270456383c7208e4d202a392402284711c3e393c00490271911387e01485a31dc245241dd4e1b8a06119426c84108bab134c2a4422b801208ac81390108457002411590270ba938563f688048457002481384a9009e0b8c4358f010455384e70a8e1f1c36384a76ac2bf16d601cc5134ea79d463a6c7538e970b0600fc41e422b8012222c76c822b02ba312e1708ee7189600f48268f071e1a3b5470dc5831079312e7508ea71d2e14ec1608c4a845740f401e904d1e0e386c7f9802904563b82826c1870a762c6a81ece111d423a8c738900700fe1ffc01284052092024a813c881009e21741ed83dd1e0d322672684a91c82351c72484711067002429d88511911204e724804508e2168c255c3bb102620cc29d84aaa02b39041718e5508e6322a808c0091a8e175625488512021174e2ea85530ba5404e292818c9ceb385c0ba8e74a02303b478550079c2205d47384ff39c3644447504f0b94963c2c787ced9139d3c2e0c3853b1d413c2674b8ed11daa14ec2388c889e0b14ec7794ef99d4a3a8475186650a76323277ac0731dea2ba26a3c04f10b935166a28d4709c53bd61708edb1dd2291c5b74eef830e3a8a76cc52f0319275617089d51396277c3678eef148e3b62774c1871d2d3b6e0c38e9a948f0afc1608ea68bcb453c1d745558b1e1a0c2f244a99db6012c2aa885d095200cc0188a469db7012c2aa885d001205644404e79879e39222aac555001212a40188edb0066291e0ac8067149242e476f885102fe119452589b5148e127470d81751cf115560258f0110d6123400484a91db60564033855511163be276dc04b07b62274246886b0aab012c0ab81590aaa3ba2767d0331e0522761e783dd1de921fe1ee8e1c90cf3c0c2c1802d20cd16b677a8e491da23b7443f85a5223618fa254c5ad00960024433885d1db605640ab88511dd23b9429d83d5191211bc77784a9113a3b3a76dc04b10ce21742d6800903ce07bc7678e471db63b9401f8e1907aa0564774486782b2219a77fceff0e7918fe01f863e9e07160c2e74f018b7a0f2a778c3dd1c9d3b5e1ee8ed690cf16b40048ef110ce055c7238ee91dd63b9476d80410a76168c33d83b91dff42bc21e4ef98a76292a778c5ad009600241e5886b0b7a055c773483f807e20fa776c67b0cd23c3a773ceed1c8e3ba47758ecf07c200fc41f8eda9dc744640e34ee1880a424a20fc41f1c9a3b8470c8ed49a97352c39e4edf89a213642144ed39cee17a274fc097004139de3b483989a93227c4478818912314947fe486d8a0205fa433c86d1de60f5c78345ad809600244338159112206a4254886b085621442df81d9101208cc09d88811a9239347798f0d008216b41dc8811222e031403e891900412246004889110a222046a48e4d1daa3bcc7708e4b8082386639e85b10472352e40b84a50395352629d8b8298af1a1c2f4489d8e7a20443f6843d0cba17a2448c0090796123442e859d0b7a22242aa853b07c22e0c445d0910a42063a444cee31c9e3b5c7878387047200fc3349192910b16fc0ec488187b60f3c779487f9dba19ec77a487b89f6442a43cc5210d891e6e29783811ff9002e3cd800a908f199442345559c9a3c1c76a8f0d007e155486448738a5e3ff2433c2e7009600240ac807310ce3934770838710e6079c4358f0708563bcc33d83d70082168c52683b91466427c1cc88530d0a041c78448739dc207c476a885d047200fc77985b103961f2c3fc83cf0771219e00482e70a76219c43981f090cf002429d88668aab169401f87cb0ff2155477983d70771155680188530f8e46c42d283cb0b7a1554785487390d62144525886d87c20f5477a486b8b8a0f2a433c85d10a2299242ec5b70795214684885212021155633282410aa9213e2dd90d881f7406407d484d8b864352099c045026521262d29146908f169488e48418b4a42d2083c57f020d20fe2d290b2907b169482f483b867e405241cc663235d20de023913e9063067c838482f8de64212410c50b204d1c36379870c8367067c0d9417782ce05da40dc2e9200d06260b48188839f06840e741c78342071a0e5c1a1039507260d081c88e571bd439547318dea1cc2396c6f50e59206637990128e131bcc384470b8de61c2a397c6f50e5d1ffe1ef915c8fcf1ffc3f347af8ffe1eba3cbc8490f2d205642488469007212440d477f90821dfa3fcc84110291fce43988188ef722443bd430d91220c32079c89101e51f0e44e87c28fdf21ac44047ed90fe20823c6c88b0f19157e428855e8f9b213c2af44c5907a13123e1c83909891e5e41f84c48ef720ec262430d8fe60c32079c79701e5002e3bd800a8ef31de4005477f8efe002a3d2c5730c551e8e0b6919e8f431404868479f895a44323bbc04722a90b8e1ce82e28eeb1be4884473d808e430a38fc6f70e3d1cee1b8902a8e731be483e472182da3fca07fc17101fd1a8e37d86a283ff06ac0ff471d8df21ce238dc6f90e751c6637c873c83b306a40ec417d82da05f20bfc16d02fd070e0d381c28383069c0e041bf834e06fa0ebc1a903ad17de37e85f68e231bdc38e46d58dee))) (q (q (ReplayFast.packedGroup 6 0xe1c4e680911e2202fc6fe8e01004a083410182bd1ff206f40f683df1fbd0af61ac837106de0dd44e489cb13be08f415e90db0e5504160c5818d20260dcc2958a331476128451c4091817e02340d7820903ba00964fd84ab138d002e7af807f1d9a00f407880250f2a05d40058f11033e0824048878f0ef1002e76680f11fae07a401a839b00f63f9c02784531f4e125408284711182002a574c53b030e049c24d83b515d1393629790829c930f6c7e24e4787ba3f12722c3e11f892db617382e1057e2db2721c115069a142c7f64e41805e16142e78855207e1ee41d781b107f60804894484788463f92409c5a51c863904075807b108e204c781484790aa214c81f90030b5a3e9c1f28fd70ffe3a440ae81511f0a211c7664e438062390671e8835102719ec7af44198b4a204a209c4130996106271fc5b1008e08ec6a54e1f94c6299470ec49d14b90b3e2c182cf0951385e83083f3098e109a60ec24f0b7e4172442c24f110920d676784a88f27112434f80fe88bf117c3c9481d808a20d22f9c2f70721088619682210be630722f2c029080a10ec40f881d207e427c2f24e1584ea0ab2709c5c303b1384626884d90859383e07f8020991b21542e54c8989ae13842144c2784ca0314100807d016d03062b58628800f001c0604c1d810607fa513c4a9080a289a5c0c3fd0f852dce81985ca8efb1df47814b1d86ea0e5a58dc373072d2c6629d8efe962f161c03f8029041e025482483ae95ff0dcc439483f8b66163c34185e28127024c41f918695d33b6442889d6953b100c8494a47a126289e70a843a93ab163c2f14889886e299a427c4ff0d31211e0218efc907f01e4049483389f61192409c63f0cf6446a408c67b0efa174a21ec53b087920361dc866522751df642985ada13e1cf22c4c4fd081d12a60148ee0883f16241d842e3839a45141dd40c7830e3b8c06342d789a61532094c5b50bcd024e254800911120b8c20f815f02c6024c7248e3f1c8e04a4039805d1c8a0e1c2d68a4b05ae393c2dc912503b220241598e5306ee0a4457f8c1d1da60e446138347032e2a7216bc5ad1c8e39141c38e410cf62e044198b730efa2e140978e771caa2dac5c182d7032e0e441a38a848b5b391c72283871c82390c15f9198825322245274093883e058c1718889012600c42548129101a01cc02e883f0b5a204c0c38810907f3a747728edd030e2752406c87f108e058c4098e9d1dca3b440c382bf139e291c513412982c6057c018880d009a20fc039884f0012061c0944a4b83160de41be81d6825310ac76f8ed90b7e24040ec81290c96026c1fc8b1d162e10a421b85211635213e0048ea31d3210ac33d85bf170a192c0ec483f907e211e0c38f0e907f002474d8ea31d3242e41c3867b1e1e28cc5268c8d1cee292a406c15f02c62c6440680731912204676c8ae8901b20344238f0e901b01040048e970e7a10ac85c8ed9102220344e787ed057220fc6468a4b087a14842a6865d109d32360cb8199136a28cc625c3471fd92c6674e8ee5030e3c3c0398edd13ab0e1c419cae916e612ae1b9818a883f0b8c20f8e49095239047268471111220ca20fc4ab05c622242548e0f00e6017420f85ad8b7207644ea842a883f12a444482e31c1e01cc00485ad083e00242d6881310a23b64826481380822c6474b45ad9d3a3c140c38b8320262ba2255c2e3111212a400484ab1c82393c4098e4c895712ac254888905c601347078073001210ac4288ed90b7e076432585ad030e2ba22d6cea11d463a6429d867b191912ae1718889095200242d68e411c9e390c7268e490b4a011c23884aa8b5b0b8c44484a9001216b400488511db23c24625904d083d383e00488511e1532267748847189700fc74e8b199c323a62423cedb1dd20afc4234a4786f2062a423ceef1dd2169401f81cd0f961fe439e81871d3920fe76d8a471dd10b8e44484a90012013c171885d10d63c0441f81631db22c647208e471caa393c7218e510086211a58ccef5139e0b8476d8ee9148e289a55dc42d07e623fe04280b4913b09dc07f483f8952222444e804f1e0221ac42e82e30012222c76c8c4b11fe01cc57481871d463a5c752883f1d3123fe0ae804f07961674780885d001223fc32e91631d4239c4751845110cd23fe77c8187139d227680a8e4c9113002481381631112227421585b311fe079c02681d913ab192c2f448ff801212a4813815f02c6222444e842b0b663b7c85c88ff00e6449423484bf0bd21484343854c91ff002444e842b0b663b6476f90b9191239e40c388ff08d22aec4ea86e5097e14842a6856516171a1c2f04abb885614b432386c513b210d44e848ff8b6616442f086470f162752444c04f10ba21ac78083cb0b3a0f744448eea90ff079c026807a8f1716d48d1422b83520082094c1a90b7e202401080c384f603fa049c4a9001208ac0af816310fe030c0498e0f1c7e10140ba90b902fe418455d4093895208ac0af8163001221fc061800902be024c0c38ed901da273a049ce111d3a401c03f8029080a0104049878b0f1e427c40285e48187013c171885d10d60b8476c80c31c82391c76a8e4281870b84753803d11fe2c6458581290186384c70e40c380fe00a406148ff9db63b5477440c3818623fc70f487f90fe3bc46a38e7890ff21fc64483cf007a) (ReplayFast.packedGroup 6 0x77e0ef82d088fb11fc23e84e28ef3167c40644c5881a1fcc2624421883a1082395c5ab0f3118fe08480208b530a940e0453b851e162c0d9448b84ea0b7a012c5c503b1002e005802502c63e12082c67b07ae173a063cb73075d00960058f5f004a3cb40828fdf091616c42d58fa71fca0f8c2118ecd1cde010c15f8239018d122e29d848a8aa7009c10481b08a7714ec2c68f108a7704147ef80251e5a0b9c00581ed02b23b3417082bf16dd122e0828fdf004a3cb4173853b1d9a0b8415f81cd0f8a1ee42458f1103da2dba245c00b08a6122a29dc1590015114e016828d03650ef623683bc839b010c15f81cc820b3d7c0128f2d0016169429d8fa7020a160c2e688532006154c02184528aa7169431f81cb1cde08ec423453b804a3cb402385a50b060f4c878445382b23b32012c00b08a607847888025051a122e0af8e90804b114c0f08f11004a122c7ef445388a6002c0af8e9116ce0a441468fe71e2200d4244c59903810096229800b1c0637fc1f481e7004a16e40af8f11224a3a447f3829316cd114e005848908a63f7c1f481e70b724492229c00b05060b9c2c1848b1e22114c7d383d3220221646878f5f070e0bba245c5831ebe00bc0d987b9020a215472385d289130b9c244800b02be0aca244cf5f1bfe380c0128fdf03c20134244848b101112266ff8e03004a3f7c7af81e1009a12240ec848b8b7e3f94333868d173d122613a82e700160ddc0ac82de88a7078402685c5110605640ec827506ee0b7a21ec269216e174a1ddc4c709250e6e1a5902284cb02ac2094247827a03fa012c1ed006a0134012420d8f7232320e3c44121d9001e01e87910f3a001a078c4d10a91002e7e28fd700160f6c015c07500e62e1a005cfd700563e9c00583d51f89002e7eb800b038e3c442c68f11005e03c44058783036605440ab820c81e300bc1d8845101e108367c2828d1d21071e0158fa700163f5c0e38fdf006a083412381e11e59091e1ec8f5f10223f12106c04b230e01ea0e3c035001600ac7d3804b1fae3d7c7018dff03da00942c9807b02ae3cb41e68f851f8a0e1c71f853b1fca27c44f485b30a9e1da42f1402b9fae3d7c0158023006a00cc0188f111d2238f422882091c920e6a015c00b1fae00ac737839d00963d7c0e38f2d041a0f341f38fdf1f8a160c2d2867b0b9e20d442a8e3d207e020472087ff1e223a440d38ffe841b071c796804b1ebe01ec0a881571d223e141c3820d1fbe07b47888fc508460a347f2823b0cd209ac3ef8d0f05dd08367e283e1149d071e7af81c710fe3f147ef84230cf60f843468a4c838f06a41ce804b1ebe0f341f38fdf1f8a19ec2e98855207e1ffc2548e9121d238f2015c00b1fae3d7c01583cd07ce3f7c7e2867b0ba6215481f87ff01e30544748402b80963d7c03d815102ae3a447c2838700563f7c08280f11e5a0784788828d211e04ce3f582ee81e300fc11c85a5232500ae7af804b02ae3e141c381511d2201ec7018dff10fe16dc42e81ed1e5a12242458f11007e08e4146802b01e245442a985ab03663f943db87bb08361e443ee84e3018a04cc03f8e3c8267099410080c500fa309c28580b281e31f143e387b90fba06cc135857d0cba1782005cf5f1d9a002c71e803101e239bc01e81331f4e013c1068fdf07ce21fc42e807b1e5a11b40f782391f0a0afc0e391970f9108367eb8f5f1f8a19ec1f085d31ebe19ec0eac8570fda10f2099c0f11fae3b347378ae91f8903c60058e3d00623b347eb804903aa01ec1e6820d1e5a010c1238fa708e216c41dd8817094a20dc7c2815d1d2203c4099818521de08cc0e54247879a01241f38fdf10263f12106c049001638f401881d500f602047eb8f5f035222147f2820d1f4e0e741f385c5110600847ef868d03b20ddc13d866705be057474880ff08a2111452d420d809207544428fe5001638f4018807b079a02047668fd71c0637fc1da804508e216a41dd8495101e40fc1068fdf004a16e478881d90b1a00bc1d7824707f602dc8678351045108367f28f5f0b92199c3468b9883ab01e47eb8ecd001638f41068f111ebe07547c281e303de3cb47ef80430b0a114c7d3849507b212ae2388a4888a739144208846857b16cc58541d580623b341068f111ebe0af43f48d0f2006216425581d51fbe079c7968043038e1ddc11d88471f4d07561738f1100923d7c6ff85c90b0a07c40ea8c1d08a63f92255c0491ebe0ae415f8f2d10fe30747ef8fe50b0a114e333859f0b990af615e82b908a60afc7ef81e71e59114e1738f1100923d7c2e481f1183a3f94333859f1c92390215ed1671ebd08360f481e103da3e14796908d1fbd002e7668fd71ebe002c737820d057a114c0f481e103da3e147968fdf0263010c77e82bf0261114e0468f5f1e2207741048a04873716340d8903907610af6024808d1ebe01ec01a8f1103ba082472489fc841b023403c8fc5082610144f641058cf63f12005c00b020a083403c80bf1ebe018c0ae8a4b03163e141c38f2d06fa0dcc863420d80f23a447af80bf011a018c525818b02ea3cb4187837d047205f44d8410580163b3403c89c4804b16e42c9880903b207043fa81be80173d7c05f808d1d9a3f5c0058e91006605747c28387030e04144e789cd07321d040128203868a0e44048c31b045900967af8ecd030e)) (q (ReplayFast.packedGroup 6 0xc7418a8327045a453c8b4825107721384267917d041e105c8c1c40b10b545f66698cc9199e08e4105892aa2db135c8b5c39d085145860b8817322c145a61dc8315064e08b427084cf082a45a4107916aa2d3337c33a9169199e082c8b5d15d10b545a62118cdb19be05c40b9816f034e00848ae83cf123e260c4b7864b00ee03a28b0c1bf034e159c010485b82e205cc499893500410ee60b881730772216c0104db989c2133c20a485b862a0c9c11681a71aa633ac10484e1099e105c8b4893287730c54193822d229e33ac27084cf082e0ee48b58d528773159c0df83b903da379a1dccd73073a36e402385b107a6160c42d87f90771216e2d8885b020a372a8a7c4e102e2133c0b981a90042159c20b916119d645ac8a78d52a2d7082449a9169880a372a8b1c20903ce244a458c8b1073a36e41e9893100ee244a8b0c4cf09c2105c8b09154841b08344185161899e138420b820b126a4576205840319bd456641885cd8f7221542e651558ace4554107840b12694556667914f83c206fa420ccef19d615fc18a8327045a335c0b8831d02e6334c129823b1256082c66781a700420e7466d804707a62102495c17102e624ac4948020a293082c66746178946293a307c60f0c2e15ea0d5c1ab035209428a3d031006e43628a0c5150dea059c276877aa27f07f412b513d873e103a35cc6150c1a15ea35ac6b50d7215ea0a6c3790a560534841513b8ada1584361513186f205040c543078a56050c0c6421d8a56050c841414b86f2052c0c54217843a0c1c10b512f8962443a4d9c9b3032e273276ec6f30ea23b72893c3550e213c462868f10a1b3143486c5121822a0aca88ec4c709963c2288cc33104ba4462876c50d21d9096632c825584b20c6c12a47a3822e1e8a803c34d200d446e06c864b04ad20be2748e49105d44660fa8218a22f186c207511388961a7417051118eba192487f4edd9dba1c2a81dc6e32075313661482e91899443e08b8464876f07441db8252a1bb12d486e510d82a20b7a884c741221543fe1bf8718a1e3140480550ed822a4362874c0a92061439627f85230eb2153286cc3551fd93c1e27f8f069dc312e477050d5820221b2863c3750ec20e52861c7690a9d3fce27f8ff2852b1aac14a50b786ea0e4285ac44701fd42ce1b89028a15f0d1c2f95093806601ea846c3490ece215a842c1610a9d41f61a49040a0e30d243b38396a0cf147c25a8493099215221cac34305fa0e5282fc05303ad413612f81f50c0a023c10c5049910610aa81ec48d10d60b7277fceff112540ee0a482dea04f0db428e872ea047148c2a5501586ea1d6c1ca501185ee4312803c11502f91a0621b86809e5b0dc47fc47af867a28e435587af11323cb27ffc7670e2241043f5c5950fd618b27f9c76720813f9e2b691409fcb13d438547e983ea1fa257ec50115f9394612f8e508feb1a7c3fa4fdf89fe1d9c8854afd8ec22bf23e7c7f10f9e0852144c28902ed3f5e280910a898713f4580440d881a130c2a04fc5868e0e527d3c76507313e16054903a9ebf07d412f82189e5b181c27a870c9e230d548204f0f89ea20ba786c3f3081d3c2e1aa81808fc71aac3f14f098c9603642164f078ec6442a782c6350e5d3bfe41184569dcf0fe477346118c3218442bd4efd86c21cb22f9c36f0be53be606c82509deb0cec35587089de30bd41c84ea586a2029c0be81090226017403990cb1d49393e1a98e4e9ddf13f42a44ee981463ba2775c6370e5d3ba604c80209dcf03340454ee589a61052770c54f0a92148c3b64edd8f2e225a76dd01f0e113b5e0e982da910f221c396463f8a0218fa390c75d0a9d18fe3908fed006e027431f47e386761f8c3844e4f89fe393a76ac5011fd93a9e1a88ea69da33fec3974ecf8c96094a766c44501fd393e3b18e4e9d4f14044e24ea5814e05f4116822702263a82751c2271d43165c0e04c27868a309a74ec375068a1d6c1cb4e9b822a0ac274cc1b5055d3a5e1a28c1c9d2311042484e7b814e40c273cc4ff221539d628f84b50a9539c618c82b09cdf12d48484e5589f6394e25c90909ca318dc34042c78aca26c211ac235058d39162808e449c9f18748204e49912e20542a04e47815608b2340c6810e5d39163b4910a9c8314948024e3d8fae090a398c6f50d9e09c43984e03869230724f4c37d13d138063678cae8fc71f8c14a4dff864208a26fec391063608a26a3c08d02ed309e1ba8761072d048e0918fec8e63436c3984c1d86e20e5a5b9c37104ad2c2e22c84e295d314046254a4b8d9e1cb2268c4d108c5292613887f094730cdc277808f13e3040c0bb49e981aa22424e7c4b909f6152a4e5c301073120a641488a4938b029c0c149b18ae618a2460c4610c6522161b681890e5a049c36382de90ff074412848598a02060a42bc36f05ee0e52423c58d0aa5205e2c98813806a06fa408c3e71a8d05ee01b812502da05ec271480f80a23ffa406c5b10395092621f82488feb03dc140441f88aa107a171c46d05720b8a3f9c05311091fb63f887e105291fae2b986c28fd31fc43e782188fbf00e40df469b8d360a023e3c38905dd1b6601b86d8800f061c003479d83b21fd440442ab8076166415581c08f3316142a9479586de3fe23c8c7dd04d117d60ff832c88ff17d40ff42d18b0a167c333820d0aa5) (ReplayFast.packedGroup 6 0xc9c47a82270876009c11584e1099e1df42bb891308220f3c0b688af118a450a48bca45136a023c4fe48c580e201ac4d689ed011e2782457c17102e600848a188c5041222fc03b88ae918b05cc0b78d4f0cf601d4074864b1189244e1158315064e23d41138d0c8efb334c84e85b1079e38fc677917519ce19ec3be48d7862a0c9c47a82270876009c11584e1099e159c2ba84110c5a197446b8cd3079e16c471f8cef22ea1df467348d7922615d418a832711ea089c115856709c2133c208862d08760c74767817302de03a420283cf11ad244e27083b5218123d6270817109ae05cc0d3803500420e74214843b02e605c427084cf0822069c01a80210bca23d466983cf005616c4023817302de03a41198d4a922320fc67348f582e605c40d38035004210141e788bd11af01d44b745e5873a0c540b6831d02de336c20288e3120605d40ca8d1912be05741c8443b82e205cc2f28dad073a10ec40fc1a7006a008221dc81f0bca36b421d878d864e0c740b9816f01d2108c12945e58bca08ac0b8816d063a05cc0b7881f034e165c01a80210f1a070446b88f5032a3fe448b481f99be009c1938315044e0024104881f00e622fe0b881731222244c010481f82da00cc0348d1b02ea29fa134c65d0d0a09a41358dd7040208241c480091b4600d40f491608f1b07b403b8dc70e7b0f4c8a145e59ace05c40b9816f087603a411985e5034e00d401085b1008e072c45687cb03da1fe46e383d30e7917962d8804719be009c00481cb117e1f1221dcd6719be009c1938171062a0c740b9825119fe08e445a88b3004200d41138009041227da04ac3b50aed00161e780290876179440f80050f1a02524c4c58f0d0642524c0c2270c5d247627084d70861230e461891d13f6097c51e491d84ba098450148c393ee230c50948d5a0b218aa461c263141922fe3dc88468fff163c316856b0bc11c96461849d117d17462b986308aef138426b84268a7317c485e40278a7236242bb872519ae0c9c18a83df0ffe069c0d482271a8235840f880270b0a169446a85d112222154047903f075d1ffe3ff85391b1215dc472c3df22851ffe0b8817300ea01bc03c88ad00411c962bb85391b12335c0b8816d02e61c941ef81571a4e1ffc8a1815d00f234540ba88d500420e7447284711af923560b688d48fff14e46c4857707be055c24d84d709ba12441df91428e4b15dc24d85391b12135c26e87ff1ac244b46cc815709261c941e683d910d635f2392c5830e4a177a3ffc3df0b4a160c2e8872590aa40fc01987ff1a2915de29c8d890aee361466b80350066350468a8d810952202c3c1908f02c635ea2efc5a10ba115de29c8d8904560c9c0b8831502e6177c01081a7035215a42bb82271ac216946c08cd709c2133c20883dd106a197431645df9b02335c27084cf082210144c2453999ae08ac2708171099e05cc50e85df00420e746be8d81082210141e7896f0a720fa46c245398aea163c26784dd093614e434486290e1e3654231844f12fd14e624d8d8109ae133c6ce85470a7226022efc5df1b0a0c5419381a7044e15dc115858f19ae138426b831d099e360420884050c5a1a243418d9d1b221c644c487251b3241bc21345df834e0c5419382270aee28742b8822b0b1e24744cb85df213a18b24cbc58f0bc2360424d84d7099e1a246ce85470a72265a48eccd7034e0c54193822702da244446a808f213a24722b8c17102e615c2642c7251909354e1e7914296bb15ac3184a1d96ba36140198d1508a213742678465006a335c6c0909d080a28745c44b5d99ae2d742db8d7d006a00cc1f48d81213a10141e78a1d16f92d760198b5c9a1b163c27084cf0d0617c4208862c96bb00d41f4822b0b1e335c6c0909d080a179c50ecd411a2a0c54191806903de35ec156828d14392c5e61c8747187524ae1608b5c845724ac66b8d8d04562c5c10880351a812c5e26784e1082e24ac66b8d8d08160c54193822d17a5251e20289fe925724ac18a8327045a08ac01a8d0d099e138420b8ceb1b9610145e9407f80fe0252495c315064e08b411584e1099e00d420b8d0d22ba2f4a458c40b162d218e4319069075d21063dc87da880f16e40ec43b989020b7a115c315064e08b42708171099e05cc1dc822b034e06bc8b08e190042105c20388b1041e455442091849163133c2708417064e05b418e8ceb1bea07841298d730476251c04788dc880f0c54193822d045605cc0b881a70042159c0e1916102da0c740b788f711b20bec0ca892e84570ee418a8327045a05c418e8173229e36e4686822b04a606a449c80208457343442d817102e624ac8a4822b1bea354c11d8d730352008445891631bcd08ae495885b09c205c426b8173080e373c213823b073a08ac6b35149a2ba33aa686cd0d229233aa686c209041e354a67dccfb047a08e46bb4cfb89c2135c26784dd19f608ec686514f862a0c9c11684e1099e36348a78cd687730c54193822d09c2133c1dc8d8d19ae38648a7c4151a82084442d84071b01386666b8d8d062a0c9c11684e102e2133c0b981a722c2008420b839d081635f445e8e1900ee25ba70cc3d303da36221dcc315064e08b42708171099e05cc8a783b922d245f40d391610042105c1ce918319a6332466d803f1c320f4c8c2c1ed19cd460e1079182a2fb)))) (q (q (q (ReplayFast.packedGroup 6 0x27de27084d7099e13746a28d3d128b011c4a24963805e258a4cbcd41005e265a4f2c4e109ae2792032c9f70046017c03289f293ef08ac27084d7006226b44f2c0eb0851245e48b8d808aef0fa411589890aed275e017858d036126ee27084d7009210c24d6c16d02e602cc30f80b4849f05cc0b7824f00a603a24cbc22b02da05cc05a80b307f608041128d410b1a258e1d790390361251e11989458b62352a229c58d08a501c62a4830100e1245e6b3823919fd244601c89108877163c21d47818f0246ca48ac1871a6523164628dc6922705240b249118b2e08940df48e7922206540cc88e69223237c0cb8962920f23f4469819b120d23d60758022918b0f3c6da48bf801a00c4011406b82e205cc03548af89c2135c84d481f89c2135c84d802285a305c40b981a900b60082115c2d1099e1384207822b19d60c9c18a816d02e600c411480ba901705b42678173002644f405d42d1845633ac27084cf0072103c86680eb045633ac0b9803909c205c416881a722da0082168c22b19d600e426784e1081e433402782d101d634222adc163056108ae1158d09011a156a3eec17102e6207a115c0bf09c2023426b8429009e08aa2adc049045501c60b6816f0ab605b40b780708f3329bc3c8c74d147d1e0e27c83410e15009602d80248bcb3fc44df45cd89c2135c84c455b8ab626ac0cc89ba8ab7066c0ca89d687cf08ec8d6872a85a302fc64442698cce25d2038c9b31475009e01383d307be36c2013c0271b6901ae2b385690041009e1e88dda804708ac168802300d6009c6e381e7107d009e16881a900d605c40b98071004e00d4010839d1b5a0f4c0ecc8ad012b01d448c402780d6337c01382d1004601c42df81d9046608ac2f884e1099e1044193831502da137411385e500121e6445f8b470f7600cc46287dd168a09a41d1862d16921654234407185a206a4035858319be08ac01185f109c2133c2088027064e05c418a817303c6078411385e50012154c3dc885500e200841ce85671b5a18b41e985a30cba3c0a038c0091b460c54191803300d2346c156828d13f101ae16881a9004e05c40b9806b00e2079c0f08095073a04160368020812b02546a78db5080a00a4104858d03620f3c81c83ae812b138426b84cf09ba19ec1ee84a9106a202c2d187830f323512038c07107ba009c038867b144e01aa038c22b05a2138426781a90822008c41f87f3004e01ac1938171062a05cc2028c89073a008401a82271a9e08245e9406b804608ac0388911004e0b4401180710fe606a4270817109ae05cc0358035012901ae0d483dd0cf613840b884d702e601ac04ad16b004101ae0198ccb00d6156c67a85a110ce11440b18ce280d700cc6658ccf062a0c8c66c82ad051a2d8403589e480e30b440d4802703ce078c0f08ce719b2333c1ee809500e2450a04ac02f0b060f740b8816d02e600841ce8cdb0b46041442a903f0f720ec40d9908f089a0a0c0928cca80470b44013817102da0f9c01181e303c202542e68ccf19ce33bc66c802f0b0a0f748398855207e1ee41d881b3211e11341418ccb006604922e6c02705a20f9c01181e1012a0c54193822709c2133c20884d7084e07840d4817102da05cc1ce802100d201c448b89f7128d025666f8dcf1b8e0024423859f0cce160c2e6402387ce0b440d4802702e205cc04a802319be373c6e386670aee0e740128021046600d400487990efb1e443dd402385a206a4270817109ae05cc0118035115d008e01382d107ce025427084cf035210441938315063a089c47a8023006615dc01282570efa03644a3477d99ce0f743be48f589c205c426b8173115f008442dc39d084d0256100885b012a179242dc03522c1025604a83dd19ce08246a74095835205c40b9809510b60e74010802300661df410484051a9e3bb4523477d82da333c6738cef1996163433d859f10ce41cc228885519c61ee41f281b302062a121f3c4e105a208ac26b858f03ce16e41f384268bcb337c1048008800b1014002443b8d12178a168c327063a05cc0b785e505a210ec129857701d20e743be43e787ce179a3bec17102e6019c0108073122910ee2f28027087623d43be8913115d216e27084d7099e137466d82091a890b462f2877d11ea10ec01382d112261794013843b11ea0c54193822702de05cc11980e9128a138426789970476216c69e499789c2133c6ab885b84121044202885b00d22d1a168c8af128a0b4469e823b1aad0b464cb8d6f1aee0f741684997847637ac1ee867b0b4a20d24a2ccd3047633ba457c4e109ae133c26e842319b635144a28db48bcb0c5419388f5044e10ec013822b115e179467d8d0d11ae24a44a2c7990f7e41a425449299a0a08e46b748d79a7a08e467c45e5915e0c741938251062a23d4113816d0bca24a446d808f213a25122f2c43b004e22bc18e832704a21df418a88f5044e08ac2708171099e05cc20888d70bca00844cb89ad13ef08241ee8d4e935b27dc0348b40932f138426b899691af10ec457831d064e09443be831511ea089c270817102da133c0b984110bca235c0104997a2ea10b246bc8c5122e01a45a948af864e0c5447a82270876009c11584e109ae133c6698cc9085a104445791750832339a457c4e1099e10448ba83dd19cd1df627084d7076a10a446b83b5062a) (ReplayFast.packedGroup 6 0x38c0c54dc38696370a6e3c3bf0a4e109a675c52719d5370e0dd8591055d36e644f88f49b6b16d43734db1809201ec00780e89b5b112c2714d6b8a5e420c6b58ffc9b4716ec7f386e69b3b00c4113469b83761a6a6ccc04d1c2516fe12b82510b7e365602688089b2307c402690e69b1b14644624a7f8c3229fa6c2cedf0921333e6678cba8d5f42fc35740f584ee03d41564d7d8dc61cfa6bdc6470e7d35de0718ffc9ae71d2c65c4d6f828605926b5c13901c533ae67584909acf406483c4d198c8e34626b0c52d23011c7e30d871e9aaf14b432385cc9a9f056c8414d4b877e10aa1e1c1470786125267fc64919fd3506297864b1a81351626484d9082d35060739180835b06b467a4d3d8c9202f24fec31913f915c60a185709a67131c7724d2f8c3e433a095c13f0255349e024807a9a3704e476640e381c643da68cc52d0e3123ce0b2804b00f521a68c083f301c623ca070c0e510d1036e07080da9a2b06e408c82b2835f06bc15647ab8fa61eaa686d0ef001a43aa684c5312009341635e82b09a07043c08f802099ff05b429683f30a16121c2134cfb86420c4c15740db81b6008267cc10b0041265613c86a28f031e0420f4993932626542bd43f787ee17da67ac277004133be1f985cc99d71364213405384a6014c12b469d8b821baa243c6f920ea138c2e0869d090e1baa673cfed19ce060a029c0531011339e01b80b699c7060c7f6803721d5337e13c832c99b715942b086ea90b70e7c42d4cd98d3a15ea66bc04d03ad334e04381fe852f0a5c1964ccf8ea232e2665c53107021cfa664c4bb221d32263e99118853718047f2422f853608ba321c6430c8a15ea5b0c34d1fd92d16293842c94ff0d2c0dd8a4b83ee08a2523c36b1ca128ee46b8ea49293251c4a444cf8b62133a0e5c3d703950b3e1eb82ce906b0f7441a441987ba1062424c043109123161b58eea900f144c40344e18b3e13822c0c5810bbd15de2bb88c4944f0dec81d4a1d888244ba4fec34d1d3527e61a58e9882d700fc8a840f382d603ca48bc51d122d23d61b388f493ef14848c0480d808e20324f5c4f11de927161a49014883f00b420f49bb86a22712091c50702450116022912a935b0dcc4484997a03e425a410c16d104126261a381808ae314bc0c9429f853e15c24b1c3491fe5252e2869126902f07b440b486b80b621aa4a4c531017a1e3480285bb0dd5251e1b9821c9253149425c854a923b060c8a380b6922f0db43964915869e047435d82b091f3074487a48f58a32292a0c9c37d01ce064a479c42709c6236e2e08487079518fe1a8863e91af029c80348bf8ee6413a45acce519c6138a459c31b061e08a2457c34d030122b61f985090c4e105243fc765208d207e297881d81ae3ff2403c49d202d1f761bb887e8f1b14c41c0871a8ef3191c05e46d986420c440da82288d370d2c6ff82ae8b9b173421646258a16060a2e6d0ef00aa109a2bfc5950a7105e601b817922de1b622b8c0f70d35088e2cb8223037d13862bf8806838f140c1f981c6899f20748a281cc895716548b242d1850618ca0e5c0470ef105ce22a807185262d8a035d0b1039501962278c86804f009c032804911e90196115806500d6173445f84e102e2135c26781730a9201c41ce82d1004210b4255831d064e09441ee83db1bb636146818d6b0d0608e44a48439129512ae18e832704a205b40b78917129223e40cb88da80e301c46d883db1b5901c61e883cf1b8501ae0158027917e05c40b9806b0046009c0d48021073a18940f388ac804f22fc0b9816d00d6008c0598201045643341fd8a1d004e0f340b7807121de1e34119824f13ed01c60358023117e08ac50e8027079a265c0b9832702e20c74128807111ae22cc45a802080e3009c1e688bf00d601c4011406b80c6009e032832709ae0c7426e80270046013c026804900960944248806b0ae2207c6c48d7d1a4e36143ee84aa903f01940138023063a0134193804904a215c4035804f12521f7403089ea8fbb245c1eb83e11b6115c603089e280d7009c011822b1312013c4dd4027917e019411584d709ba28740358571009e01240258491012601c401385b3123901c60b9816d0166080486683fb049d01ae11588bf143a019426b84cf00d622bc03d8625073a0b4403881f08c4b4334115817302da02cc10083fb143a26b40328027132e27e46a7824f8b1a258a035c8bf219a08ac0b9816d016618941274065845601941ce88bf009e0f94168806b0ae2008c3ee88f3135a178440f48f380ca013c1f2839d117e0b440b9817100421f74011822b0ae20f2c241894709c2135c075842d1312341448a816f00e623ca4a3c023117e172440f80eb128e27961ee9142928f0c74193825102de245c6978cff030e23e240fc07b02c607c2127c9ad0bc101961278065228615de1ee83d31b59093e2bb8065118a450a032c57709c2135c1e68065117e207c6c48db513ca251c6b7842909c2135c47a824f084d251e4f2817302de011c7258d0511ea251c07449e5809a01246b78e4b1a09207e4fe89e5103d28760b681731439279602f89e50045207e115816d02e6207c50ec225016527f640f83cd09c2135c4f28997215627e60b68173016a0fec059820102e227e4010858312c6002433d88c693f305bc0d48c8921de08cc4fb858512c5)) (q (ReplayFast.packedGroup 6 0x384c24551e389d2139c52851e18416082471844498892278a8efc50d2062020448e51358b2a44d431851dd8b22164c15742cb86ce0b2a443c6cf18e10b2e44382caa3b7066c4df4abf89da13a42738abe853b0d2c14e51d9832e276a8ebc31b210547561608b6ea3a7276c0cb89bea3a3142420751cd84ee47322e8c5650ba1473619282791b59470e285840e9833306424751bd886629528ddd09519b618c2052c0a5004145762cb8812848f09dc1234b5d8ac22d72585c19703322ad2519c4eb09d2295a22ec45d161526d6519819b136926ce1a582b0821f26cc087875f2362403a67cc03719f144868048b14a1974574115500fa01e42fe58a81971569403e0cc9009833629ea573c27705692b8e5718ae68dbb0dec36e827c9c1f05740ab8e0e9ea3013c01a807a854300d4693429785420a5a794c1190216038a70fc59f0b9d355e8e18c709a070f2c2b6844a99eb09dc08580fe99df050c25b84909367043c4df819b2379048e4d9819b033226aa087c34d0246043a669c433105d043e323852d021e10b4265900a96c3409467a832c8c2f185c52e4ae58a66387a53fc23d04723ca2120c2411ea11a762b685610d79043e34e8ae50eae043c0b686f914fd043e1a691bb0d3a043c80484cb1aae401a087c11f069a191c29680a701a6033442d817d021e340c86581a7044d29fe1bf90bf201e29fc0da912305fe448244ecb33093a2caa34ec34d0d3a2274312c0a90c49227689490068d3b390c34e837f2376473234ecae5069a05b4323852d0df2409439f8cef069a036406980cd10b6334c6818b6102fa132426580a10d3a109c010848d1139473e0cc89da99ff0f2c2134cef8a5a191c572834d0df205b48128cef19fe039406f834d10b6340c0be8031016d33be8dd8ceea39b34348034cef869a191c677900699a70d340b6857319a6337a8e5cc690946317a8e4c517105d471e48188f71e1e243234ecdc70d3a109a64cc4eb09d2139c64c51c58a262cca8e1c49d18d12b961a6812306f61d5c323852d15ca1cfa8e0c4c901fd2b9613a834d022a0bcc6824ae395ca09745714d0585621a5c4f1d03b1a0927864f089e2a37f144c41751bd8ebe28fa4f0c25d13c146ee684879b01ba0d3437c8381104214b484190d70c8e332c0b69025236246ec08f81431ad615e42b786eaa3770e048418ccb069a1be40b6902519ce050c8038fef19b602dc0ff801319be15ec2e090dea373035c18351b7802e003409251b58a3604bc0c4507b8af2159c36146b38a0a14b483d869920821acc18786530e3146ce1bc881ea363035c3cd4ea1845a00ec75051af85ee0e6210bc605011e085a8d6c8c5205a0a6a40ec52f06e620728d5c1d11df1469e816870aa34709c48b442cd865a0b341284d6782da359a58ec3471639359e2868d66a343166435f4a1d8a0e28728cfc66d1e9d466e0569199822605f28cbc1572105336680c8cd909c5463e21183eaa3130c3c388518786922c728c2c69f0501460e093818893e30ce427989f0a2df142c089916e849704ec12547fd8ffa23d28bec33505d227ac8bad00d21490c2e0fa830a9c9b04bc164470786e63932102c337040a0a3c1428706a2df02bc0bf516d866a1c2a74cc0e31d320082853c5c1214d45ae1808fa6a2d307d419b830c96370d1c58d428b8fa20c3414582149aef21bc2f8912e904314bc0b690250a1620841f9901b1aed45961a9832ca2c7165c314516186c629228aac6a1088e0a0213ec27d05b9063e263818e8d47112435151518ed63a5a778c36f1de1453e19d829aa2931aa48b95145806202d2897c5610cb540a61b99028a25709ec16f5127868a0e5a6bec37b1af9443e2db857aa1ef142430d8f0ca1d70c4416f47f78eae1de2398c69722761b9a125c27b11f1021e125808686170d8c31b85190e61084e185828504250b261b386cf059223d2383c7f711321c1a46ac59511a9439e1138597006a0702860c59303b90a5608182948fc713e408187e2a17f07dc6f58659205d42c62c886be8d6308b4114848980721222218c65908611ab61b8887e8aaf1ac42ab86ac84330cc410c509d802a003405b509b803a004c05946bb869e1aec282855c9d4b3a9401a82aca13304543ef9006a0a714c407383f320a5425e2c98591056536162938d84a093412412a50958ae615ac375508f8b861baa83ad1050e0d3a96156903b037d195e882821a8ca3194432b857a890f15ac3154057999e015c1284431890e10c266fc6fb19bd392e01b80390565333e725825698ef333c63b4cef8a5a33bc2e684cb07f2339a23fcea51295021e043847e997741d465d4869999614c437c8868a0eb32f43a38c76a0b3111c2714d778a5e40646bb47dfa0761f7c156503b855a16641584cef8a5a191c677470d867e0864882870ca0731d043bc4ee586ea3b9280bc1f5042540561ba875f07293fce281840e9fe317043734fe58a5e401277ac3731ff13bb6669832c9dd7136c26684649dcb1d7c68c4ecf8a624062752c2a921b13a6e877800d219d3a6609f8ed89ca3012402682509c97195c4048250853b0c8414e82289b3b0d2c0dc8d9c9c33134c04e808a9bff038c76c43f78c220fdc2bd4df58ed60e626f5c6590322170c0294de784ea0b6a6edd08300a23ff208fc34b023e02b40be4dd7911a373e7fd88f49b97) (ReplayFast.packedGroup 6 0x246449083e9089e377a6d0c9270af534b669683e7228534b61da815f07d533361da91ec8fbf34743ef8c17894a04c45c647df8262100c2028d2112223332305c6fb0df2170c16986e68ab716642ad45a9807616a22adc1310df61bdc1558eeb0d79129609884df099a1044488840e87cf0f9c02484d5094a137c21443e7806a129409883e70ace15bc0e083cd062e0c946d987cb0ab64494245cdb7079e37221f3c131079a00d403d860b0036129418b8325034e36cc0af816307ce3ba43ef81bc87cf04c401a83cd094a137c194807b0c1636cc0b1815f02b21f2c37e86fb062e0c7c26686f7064a069c045841101960e4460b848b1bce3a9481d8201045a15ec314865d07ce0f3c6b28da11afe34b45b4c2bf070e2da21f3cdc91b0635a491285b307ce3742305c035064a136c0d380210c1612946d9cf511b660f3c6e24f5187b60f446d74c1782620ca418b81bd0382165c116460b82b2057c07f455f8bda197c30544a5873a1bf437d81a7094a15ec1e484a5182e0f741ef83cd034e0e740988329064a136c01a8f51037e37140ac815f01fe00847748ee68ab7057c2ad44a5982e0f741e68131063e0c942cc87f91ba605640af81631a6234741dc8da5211635a20e7c1a10d2a0b142af84a5039d305e88792290b2e16646f78de909be0c5c18f84cd064a372420783db080637740ac815f02c644dc69a82df1a3e40ec6d38df105860a4460b5229a21e0e7437e84df0df60cac26a831f099a0c940d38b45214e15ec6f885bd1b920f6c6ee815902c634d416f8da7058648a2887c1a70b26443a377c6fb0df2170437743b991060ee44355239a066107a5a2c6fd0df60e745a2406588c6019291bc6fb0df2170c37252358df61be491a4ff18df61be47f852358b8248ce24086e4a34337446d78d0188463402153c6fb0dee0a9c8d052318b7a36da917ce3f1bd948ae33183e6a44f121437242e38b62011c37d86f90dca0b8c373510f8dfa1bec1ce910ea3230e748534d2b8df61bdc35e46ef89021bba43ed09f10f9341e16082c51a55118618b831f0dee1be41c8876c877b1bec37c8db483c3118435e41319a0e0ef48c881e903c20f746988d831ad204c46d25167947e06544df4d0782b246441de87f987be0f746e247cb87ba0f4c6d743bda32207a40f081ed0df2369c6b88d8b1a0e36dc02385b122ce48ac15c82c11be2489c2dd8ded0e561f2c3fc83bd0dd1489e37d86f9244e1bba915cd8b1b4e0c5c18f922b07220e1c621522d8b321af2914cd8b1ae20ca418f82531bda08ec914522b9ae236dc194831f064a0b7491585bb04a637b46c5823b1b4e0c5c18f8391070e2fea915c6fb0df21b94913c48507a237728b3c1ed03c235c46838db703d2369c69a8837057e1f246878d8b22ce369a683c1ed1b1607846b881e9244e341c6b88da71a6a0afc192831f05b60ca4915842304a648a2915cd711b4e34d415f8325063e0b6c194922ca44f07b40f08d7103d2369c8c883cd06520c7c192848d1be20b741609227245648b612892299b16369c18b831f245148ae91381ed03c235c40f48da723220f342468df105820c9418f82dd1b160ca418b842304a648a61c8838717d9489e0f68d8b03c235c4683c23b1a0e37b2912cd69008e36ba376c5490dd9341e11c84231a0d488e2d185a51ac9484e1a492128363082c0d8406b807e08e40355221809a00d40f0807a90832104136521f872a0492529d21f14d2181c529521f8c0a180c52b51018b060f4c880521d868e05f2035c5a500d5486e27e910aa42f14941b9908290ef0fcc43b4489854e12227dacfb51f260f6c7ce47d9851a0a3c74a4267808e08ec39587d904cd3ed690b83cf1f69485e1da83d5242d218e693842a9073102c0148863107148661e88f6aa42f0f447c94e8380123dfc149c2931d052f5e5eb860719292936526843314a546de8db9092948b10e45224fcd80123f341478f82969f18145a7521586921b524cbc32f04c6180c4cb52138ece1c428fdc3750ed546d61a285f28d67098c1c7461387e614c40b786f70d6602f43c686210c26194c66c471f86921d9438f50db85d20e3a2ecc5d90d1940f6329852d084d3bfe37a81f521b623126b9c9eb0d563bfa68dc36d03110fde1fb842a9993141c66449738e9a35ca199c33312e50d961b291b484970be41254929821a346a351c4fb125109fe13f86a2864f0c9c01385f9062a08b2442c51d11093ffe27f8ffe9dbb0cd476e4b6d824e2db278ac059207939b62b385e69caf0d9c5f6469b8b221a6a5e3c36b11f529fe24191fa8483090472b8e6d0476396a120ca7f04823c5247ec53311f9262e18782de92e70cf45e34971931625cc24e897093171284251898a848f042c12348fd91ce23f40cd88d2a423066c58a520f91da48360cb890aa4172b740cb8b3ca4132bac903c1971515481628a851713bd480e78789faa40321ac21551ff89aa137c21651fd8a4e12428fdc059079547e600a800d01652d162e2857a87ef2d141e541fb8af607ec1fb51f78ff60e3a8fac34f0ab947ce18c8ffca3e30c6418782ae816f006c00880b6a3df14342ae413588de04d2725ce4b219d47b626a84df084d47ae1a190c4978f0d045e351e99d0e05d471751e7917a10cc45d51e58b2e18c2223c5f9004d091e2238246a0bf066c51f448ba0be))) (q (q (ReplayFast.packedGroup 6 0xcac6c784191aea00941198039037a080421e40399b1e0f9c09882830ab234841528da923d600e2195c32b0005068e0ea82490556377c0d386fb0dfa0e746fb85bd0af616646fd844f054e160c00184a5080a12a481f885503460cae33d8d8e83470f9c2e585a5034635d2155c39d0006129409886fd0df6069c48885970ab615ec32e859d0b7a20d467841d58b3e000c33283e70b0609242e58855207e12a40ea813109be135426684db0f1507561f3859f000619942c181d50b950a9e09884cd09b63bac155846284930f9c8a941df83420e7400184a507ce04c437e83290df60c7c0d38de91222165c6748b450af6362c2028d710b7a37b4129823b17fa01d450741bba26e05640b182de834b0e1c5ba41a3826200943258c948343000c2528131182d01ae0758081219e00840848fec80730e1c5bb4003800a0f9c09886fd0652137c37d832b09aa0c7c26686f70df2069c2528daf073a443c6e48039000637342cb86290c222d148538d830b3a16f46b482531baa374411d907316b62d4c42983c120062d5c36781c8800700e410080051b5e443c6e48583073a0f9c09886fd09be0cac26a84cd034e17e41538dd3000637442f6865f0b3e138442a885310be1824346892310961a543548dd516ca06ec8534003800a36bc8878dc90fbe00e40d386fb0dfa00146d7839d0b7a15ec0dd910f1b9201ac153820107ce04c42e9885510a6360c00185a51ad20094119843c8007374c81f841f1a3a37242c184cd0dee136c0d086cb1b8a118c24b844f00060eb45cb8b630bfa45220d0cda51b92374c2c186f71baa1a540d188831ad2068441e82c1109640d42fe8b7083470c7c192910c80d700146d7910f1b920a9c6e980390402160c66383e702621bc40358d691106016c0ef82b905a634c46ea86950b42068c6e88d830cde172c42991710dae11b423985811e01068e2d086950b0617b432f84e10da6215442987290e4e217c81f917322e2157c30481a30006069436b83ff08121c0c12483b080d700146d7910f1b920a9c6e985f9007208042c183e7099a136c0d085a500d637442f6865f09c2215442f91730c121a543538dd5246a1a342318ca680d7443c6e4858307ce360c337806b1a011f7e3378d82854f00146d7910f1b920e741f381310dfa137c37d832b09aa13340d3859905562d14853857b1a3a16741538dd51ad20c7c1928da505ba0b045b582d90b030f946e24039894a00e467085ff0b0237322ffc6fd0dee47922c0c40b17a6083c6c141bf8c02180c5e94039800a36bc8878dc9026200e40df85991ba615844888dcd0b0612941f386f70fbe2e8c37d86f90b0248cc6ea45818b021a542d088530bfe2d1c48785fd109517fe2ff86071236212a3efcdd3099a1bdc26d8dc508c6113c5c48b490c0e2e5a365c6fb0df248ca2acc583083e1e0481f8559191917ee37e86f70d0618a2167c4df09aa0b3a2adc6fd0dee458a1f4c4df20010b3e3f98428808b1a1c8f64005894a04c40028c17059e164c00285870fbe00b408084a507ce04c40d3855b1a56113477583b11002427c1f48159025234c40228dd48ab7040437e86fb099a1bdc26d84691ba62e1c22a8b8d172e2484300857b0bae2e4a167c0050fbe00b408084a507ce04c426686f709b60b3c2cc84690ab6168c2fd8dd308aa2e5c5c4860110cd17ee54e90331b41156e6e48def080611545c442cf800a161c3ef802d094a0f9c09886fd0df61bdc37c81a7059e156c6e48403171e247c48d8b91075e2e2c2fd857b100219842ce90031bda212c85e85bb1ae237c436587768ab70b3c00284a50262156c201866d1715156e2d180050fbe0f9c37d86f71b0619bc41f42cf800a161c3ef802d07ce1bec37b865d059e168c2e7886710aa113422a903f153a156a167c65d000a161c3ef802d094a0f9c09886fb034e3724201891f075e201401a8861037e08048bf86431bd900163ef84a507ce04c437e86fb0dee069c0028dcd0b2e18a432e82cf1b92168c41fc867089a11542adc6bd1ba50b3e37e86fb1a5a2e1a002c0050ab60b3a3c5cddf122222d2167c7df0202001477583b507ce04c416785c907d62dfc22884551bc50b3e3ef8101000a3bac25283b507ce04c441f8cf308aa2dfc49083eb123236ca002c7df094a0f9c09880050f160b3c41f8cf308aa2dfc49089191b6637a248cc1310dfa1bec37b81a71222165c674857b0bae18a241fc131080a2e2422a8dfb199a20fc6f742cf8fbe00143c583e7059e440491c8cf28f171bec37b922c800b1f7c08084a507ce133426d84691c7e135426f83b5084e069c26a86fb09be1bf409883e7076a16643c582a708521fcc098831f0df20c940028b9b174a1b1c36782dd16dd1e2e25784ad12322df45c1857b086e2e143228426800b16641f381310dfa1bdc7a889110c5218c432e82010f16001467b478b8df61be43c592370dca362c6b885bb245d3d4637c8de90f16002a71fc44d005a160c1d8903f10aa44026d0c5a30cda3c0a679c1311bf624446794c1788062e323efc1310fbe0aac26d84cd182e057c2314d2d8bae368260bcc170fbe04c41558dd302be37142278b94982f04c43ef82ab094a0ed437e86f7182e100c69685931b6618a434191ec9b67164c1f381310dfa1bec0d38dfb1b1e36cc2bd85b90b6635d471f8df69b67) (ReplayFast.packedGroup 6 0xe7c28580b10821039e1ce839f0a5e039c21448618a2a409c39285588bc7218445c44538bc6114a48ec5750ace0e7c84d84110826246e284862a920f15d42b7865b21ae22aa463c907118d22ae4548197115524661a383909223259c3aa899e8bc715bc2b3839d07d601e42f1490f86ea1d6c8234907886e22f2480c4e90a2e06642a0882f12c22114497888f11ae27ac4a748e792be066448148e1921a06644b448b59212065c47448b18a5a0e7400c839f003a42a42134881949a10dc5224871873e1a0c8e14867a016060483d4861833222aa42fd1b11151216e0878d1890031e348028800907f05bc41f461b8c363c42423c4eb09d2261a3f6c16d0a1640621f3c39d073e14b41f3447f89da13a447142a38eca252c3528f110c3a1c7c28683550ace15e400e90d9059e2474080887f07322c6c8d4835906de0b9c23f82a3022e01d4498894312fa256c4a88901066e07d437a827102d21fb241fc6f91d9d20f61a9861d0da90e6e284839a906b0e7c28580a9082120ae73d90e90c591afe2b385790d7e1b0c28288058eca187483e48018ade15e437586e70fbf0e0410e478f858a3dca3c5c50508d11df618c89e28e530bf41cc4727866a3b6a381c33b203e27aa378c52b19dd1bb628284648db31bdc0b6850d20311b2e36c89f88cff23844b7808f126118264b7843712e916061e78dd88ab341dc2a0440988a23a521cdc39f222d01de03b85810ab2153a03bc5810ade159c2f080770a4216042ba8567073a0064009839f003a424421484a90a9e13fc28084fd0c6a1d0431480b50c1203a432c839b081219fc467439b8ace004c0ee839b0d5307b40e0467f8b6219fc4468ffb1156409c468467f8f063c3c46c46098026424427e801d00ee140405a85750ace13fc314854f0e8216042b790d70bc607b40ee88cf0b621824438888f0f0623b2304c54f095215bc2ba865b0ec21d0431a80770b02172446388c30cfd17fe3a8896680ef16042b785670bc201dc2f140238032004c86680228bf71d842a745d382da14041e045cb845640622afc55f133d16c62d889830c0e24da2d8c6010c0624d22c0c117073a0fac4bc43b187623ce2253c51f0921114e08b897885df0d146fe42ed857e129a0d8c3712159045e0d8839d022e0f441ef83db1f11045e0d8839d002600741e883db0b9607b40f785fb24323cdc2c6802f00e60bb44eb8453108e14ec0d982011d0a38947c782830166045c83d42ed836216041e883db0b9607b42fd839d03de48640f38f190f7a343c17682ef057e0a3475d81511d0916060d883d107b60e742c083871e6d16060d883db07be0f441e6856f0ace0e747c48f6b03de179a0d8c1b10ba60f342b785670bc206c41e786cb1f5a17fc2e981e71e4216c402381ef0d5218241ce865d0d121a0c7da8581071208ec8c946cb836217fc2e981e7079e3c8402381ef0d5207b42fd8609079a15bc2bc865f0f6e400c395877721923ebc15c8fb3087a191c37346a9879e3dda32fc20b13ad09ae2638fec836317fc1ce81b11e36079c32f41b1873a17fc0d88f6d03de197a0d8c6ed073a1aa42ff81b11e720b9c1ce8ef3038a07c4173839d0b1a00bc3788f9d07120e6445c41b185ce1bb432e839d0d523bcc2c6802f038a17fc1e6856f00320e7c79c81f10de23e741c4826b0fb61ee40d888471f2e1b2c713426b84da09ac10482391c4e03ac73146f18cba1a1c3448f991f2e08ec105877d03611bb61ce83cd0ade159c7c383dd0bc23e52369d1f105f51aa61ce85ff03da197e32f8f948bff0f342b78567073a17fc35485e71f291b2e075868307ed1aa61ce85ff0cbf0f747c34609879e3d0a2ffc3cd0ade159c2f385d28bfb03ac1fb45fb873a220400445d7868a46a22e9c3cf07a63eaa2e5c3cd0b3315bc7364581879e3eba2b5c5750ade159c2bc856b1326266c3a1899c8ad715ac3a48745134115ae4d1874f1351157e30089848ab70df47fe45598d0e12a2270c4fd227912a6290885a894b14842714497879a10f62b785670bc1107e2a28543203110661ce839f0a5e035c21443ff87fe269a204c07511790ffe1ce839f130a10dc296899f07cf191c21343c18df2148c80c43b388aa0eca1d8cf5308ea3ac2195c5610ad618b20e4c2c104760722167c34718390aae19f860309d61c2a153c58b04121df42a942a59666127c5954249830e2baa0efc19715ad07564158540837b13ec2a441a787320e441a4876a8347239c48341a18be244bc3144131805e0ec203fc4ff242500e631a91ec805308ec601400589aa133437640038006129400281a70052164c88780391b76100c8f686fd0df616cc4c2857a807300148878593000612941f381310dfa1bec37c81a71222156c2fd8cdd0d1236f42028dc1130a15ec2da85d7190a36fa014c039005101ae26f84d5215500a600180051b6e00a46dd8403006a12941f38131062e13340d38d7f00fe33740d08d650832247c67e804900d506868f68131059d01fe3368583107222c40d08dbd0fe633f2014c0050b06000c25283e7026224442ad85ff19ba19741008029080a12a4402903f0f1e215403f8cfd03421fcc70f8dbc8343488c41a40398342077c1ce8003094a0f9c09886fd0df60c5c26681a7006a013c0ea8249054e0aac6ef8df70b7a15ec2cc8dfb089e068c676806b1a16)) (q (ReplayFast.packedGroup 6 0x223c275870b06760cfc805892c87ff145400f8635204e1cbc1b5864b11f50f0647888ef11b2234c275833f04cb469c81341ff8832039c00f86850c3e17e41cd83e703fe2c6c13283c113521d4c4b543c18e9a1d144b44265803e0e6c2fc861f01ce07fc3428b1b0782233c27582650e150f061cf801f073617e430f80e703fe142c208808d0d0a2c6c1f3888d112a3fec3e983c1127a25ac88c8d4112990f0600f86350a2a1cbc1b0836b0c962502132c335067e24ba0ffc01f07ce18d447888ef11b214543a284eb067e192c38588dd111a0dac76840e7803e1a142fc839b07ce18d490680e703fe1e0c29b888d1ff6099446884250e5e0e641b382f7116d099620c920c83ff106446740e787360f9c058c9a700471d144d2401f803e008c37c84530162148c073816f083e2002073c1ff078213ec37c841f21ca039c27085230ba615e425e914304ca0dd4863871b08be0d141ff88e9134224dc4c1898d0f5e25521ffc43513090996132843511c6240c0ca895e84cb23a44b28195121107fe2b78567073a12f42f085772285039e2ba85670bf218a427e8027078102c600f802308a615d42b380b101ce0994458882b03fd099641f87150ad507fe4cc890f11f9039e4cc856f073e474446381db0a5a46c48a186d911fa0dd43ad8349242a215c25b87c10e3502c60118999003e1be4058873501ce1fb413240e781ce008c4cc80b10ee61cd400f845303fe0ffc48e881d241d0ffe4cc86f90a1e076c25d914283ff26640ff8265918e076c01541ff84ca2332073c02301621dcc39b84530aea159c073862a8347207446640e7868a157a058c9990aea159c0d180e70c5602c431441a38046266400f81ff0346207445a84390055068e2b581a283ff26642b588aa81cf007c0118723073e470c1ff401f80461be4229849b073e125c00f81ff088e135c0738999034624442f1816d1e2216c480c85110b9602a420b45cb91c213ac2a08845111e239c8e3882f033224ba2d8cf1111c2178c488850b0a0e239c480890a81cf15bc2b3839d0a46039c25e85e12286153427e845d1f160f4c7db40e789fe039c18a904089af008c2b5844783fe007c24b802308a61cd422385451332247c0d184d711be46c421244d78336217a223c6f9107e40640b6822b227a11743ac81a283ff008c24b85750ace18ac0ff883f0c5a007c1cf84471332135c20880a911f9135e00f8023092e15d42b3862b03fe20fc22385e31331111e8728022803f125c01185750ace16c400f91870c5507fe2ba8567123618b200fc0230b620dd482381ff003e2664405881d0b62125c26b88b50f163f1a00fc5b1088e07fc0118375092e15d42b3801f0026007490f8e790c56442c27e80bb0b95202e2d8844703fe125c01185750ace202c4338963120e18b2433c02303fe16c443389989017426c433899911620dd4009801f243e15d42b3862b107e13f42e5c45d1c623a240ba88ec8b6316c424b80230eb61be40ff84470e6a1d8448e850f8aea159c315850f08ba172a2d8c0750b611e2e3c5819711b2180c477478b91ee180c48645b1888e008c3b087350e66114c1ce83a1097e056424c444783fe008c24b86f908a615d42b3839f0f16111c3a087610eb618ac466881d0b624064115840f08b916c64cc849b0a0616c446c88d311c6472447745b18a0626642d88197121916c64cc849b032e12c447b8903237e241222ec5b1134224ec3028986888f1e2c01186f908a6202c22e8505088e41f2483d09b20c5219e2bc89491155202e24b85750ace18ac229856f101613ec4cc84d70976178414c91429017125c3c580230df240641cf8ff31016432c4c2478b8a5a008a2ffc16108d116a6180891883ff008c00e8575092e1be40b68375068e16a4196865903fd16a6011834706ea16a226bc4d70f1626822d4c01f0af217cc7fc8280892f008c2ff8375092e1be422985750ace14b43f686d90c5216a44588d4f123116b62d6865f8f6e197a2d4c351014e05f40ee891903d216a23c5c74f133d17fe01184970ba6247c4cc89110bfe02c42ba85670a5a22c436c80a70c5238d47e3840b130917fe01184970ba6247c2b5c5311001125e46684190046125c22981a3068a0dd42afc1630721135e3a789a4892f267c0118453184e1be4872856f0ace0e7425e84970bc2450c2bb841f0531125e2ff89a488bf12d442b907e884b066c45c40e789fe0f02011c0230ade15d432d88cd01ce0e741cf80d9217210a4208852101520b369078998804715bc2ba865b073a0e7c0118521085203644664023859a2664011802b118d008e011856b0aea159c314876b1f8e157c4d242cd804615ac4cc81db092e1dac14cc39d1f260f4c7df41db887210cc4c140238aea15bc0118521098e196c0738299059a076c70181a283b715d42b780230a42196c21284d70dee117c1a987710362076c39d445f8046131c14c82cd084a004c00e80bb01d90b362ba856706aa39ec31688670ab90a662b785750cb6008c26385211332109426b86f701ce007c2bc801d120e0d5486c8ce703ee117c3b883710e760b3419682990501117e74b85e280471bdc2b785750cb60e741cf84290db20364011901909fe241c4cc445d873e0e8422f845d0f15248e3b58c1c8813113c204492180060ca418b8228923f1cd436c87728163) (ReplayFast.packedGroup 6 0x5443ec8b6688bf05ac6bc81a903922d1422f81e70b1e384c2f4864b0d1d117e1718de508bb37cc175c3e11bb10b8e6d58d9f062e0c7c1c9838718bd07266f28dc10392450a0b5cde51b5605ac69d82e31b82072426742e3863e0c940e282db1fe234ec0e28de5000636ac26a84db1c1a124c239885d03e22db20b5c1c51bca000c6d58d9f062e0c7c1c9832502d61f243f782e3091a383416e85af05820bac229c1f116dd0bae00086fd0df621742db846d0dae1a5470585910af60e1c4ac42e39b56367c6f2816b0f92343c0e28317063e0e4c1948dc105d60b8c7048253047607241c38bf487ab000c37d86f916a236d46c842eb9b56000c6af8e0d05820544691828d05d50b8e2dd82e303930f546ec416b8dfa1be40b58dc1008e203439590c90466382470685bb0cb619746ec83d5163105ae2468e0d0b5e07240b58e090846344221ec5610dc910962dd82e288330f6c6ec40f981f2406c1878fec87cf11042568462879b191c43443a186420c4c156439f8dee1be43b640a58002026c052439d8002028474f439b99421d34631407780ee102c2018e2c80ef3eb42028e38800301dc4cc839b00020664485439b88322332178c0d5226100060008966859b145414cc43904cf156446241a38a560e6a08bc50122110076291871c8027133426a854c800301dc4cc8117032e23b44668001003a15d42b38012822f068c4854013814e3e1473d8629003a159c009820303ba0c0417e81c081d314c413440e785e241aa04ac5151189007e1b8902e800300044664019868a42ca000c01d068a00042b785f300320dc40fb90b300a500661f3856f0af200741a285f30dce0a6400c83a120ba039c1b9894720520e447fc801f0d7e0254263811701d217fc2314117803a1974100838500020e747d48fe91e5e099c7b240959a9e045c04a40e7803a00041ce80e721be26ea151c0a7044d0a6600e80010c3a1d9434742698eb61ce20ffc36b1dfd076e06c8254803b0a6400e40e9934a255c355898e81cf01dc166401d81ce03a400e80010ade00641cf85fc83870dbc87585f281d300041ce8e16803b03a40738001073a004c00e80b31c2d03a60738979073e20d41a3850b022e00042b7839d003200747f6908907ee03a40b090c481cf01dc4cc82a301ce070c1e691e700e616620e1c1db0c11039e151856f0ace070c2f381c303ce039c0ff8269001216340008fc1073a3e2c79180471e8e1cac3e287b90aa6114c7184269902e070a0ffc5750ace18c43168fa706020a8c2cc81c38aea159c0e183cd0c59070e07382a300020e747c58fc11f6e0f4c1e682691e8d039e0ff847f0bf20004073866f1e91039e0ff82a3000217e4212843d092e11fc03b89990ace004c4c180e708be00240e186bb0746263221ec7650d1510960ff83cd08b907fe2fc82a300ee2664000843d0d1e1d043b281ff022e126c212443d854610f223fc2a3079a00047dc847f1e89125e498896f0c0a25d223fc45d0bf2159c0098663130625d449b83a30416263400486bb0385117e105866f126d114e894842a884b00041ce839f134a261449c882f0a22109a20fc21104123d1a1f5c605148d0f3600085750ace1a4434687650c610a8e1ce8077133200041cf842721be10ac297807511560d1c67141ff92de24c4303897a8163000c004820b1b0501de00084a8803f25744d386cf13210006058801f00022664280816d00ee107c18b815f1fd902c600089991fae007e058801f000226643b4839902c601da058c0b112cd056e3a08e788163233420c88ed032a242a03dc4051c75008e011838b070e3d3a011cf83071a3cca000c01f0c6a0f9c00081ff01620f3403d8515073a0e8445e8023117213a41b0872f0bc6066c45288a9102a150424d811711763324378872480f7007c325801f054601ec1e688ab00020f3400e8013016a0a8c3a080b106e614bc89390830a7a056c1f5842482b71d040ad8398884b045c33f8e2c85470f3405881ff0a2a000431a82a308fe22ac297900508a61cbc45288150a82126c08b88bb07d70dcc00f839d07d61a1c8cb8398854718d400080b103fe007c28a82a3068e2624423842506e6251c7f2845f003e0e7424d897107d61a1c1cb44258002007c1518847131218d405881ff079a14541ce8019073e007421280e9114a10a440a85270a82218444e445f8a82210c7fd872f08a70dac1b3893e888f0dcc43f4425a04e2f1c39743cd80e6249a1e0c2f70e7502c64668419016210cc8a1829980ea2332058c53f03fe000400f86350af2240c4739027032e227c471888f05460d1c0c0898712fe27ac4a982fd1ff204543be407b87ce01ec15180b083c30c647fc41d983c20ab2073c39d08663d141e98f3680f7259c3a689a6804722e43a688d08003008c07383fb003e19741ce839f00f621c48e18685000101ee07388ed05320064009913d082607641e68425078201ea212c0730849076607388ed0532104c89e81d90782109645584252136105e1a2902885330fec00f865d073a1a1434180019f263efc14c85830b463c0c0638853000221f21ffc583005e031a073c39f01ce103c20988cd07830e7407590b8873703542ad40e781ce008e00f839b004607fe00f83e7134d039e0ff80e7003e187c2fc839b07ce18d41e088350a16234446783ff113e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c0168d8b005a0f746c1404b8f96122a022c0b11b9900b6021802d1b92450c1ed81631bb900b6016803900061bf437b89e5001216340258dd10b3e199c035806520e60ffc42a83fb0c6216540228dd280d7000c004802f040220c43dc885500ca41ca025c00300121a1403886fd063e1bdc025806b0ad206ac4378629084608041fd87cb049d01c6001832909be0c5c26686f708222602035c06b0652135418f832509b6012c03883e904a2171443581e3225a08c440481bb092501c60008031064a136c0408e0e80971bdc37c804b1aed01ae027806a80971bf426a831f0dee1be432d81a10b7a1b140558049232e43ba016c4cd09be103c02180030096161c016859b00e2031c3378107001202c40179158820f031c20183dd1905031e000800306520c5c11486fd0df635446e4820b080619d45e48bd112660f3c34692310af501c600084cd09be103c0018329062e08a437e86fb0b3a15ec0388d511b92082c201893280e306a42d085a5018e35a4201896c805b010c02584cd09be103c0018329062e08a4038802d0b421694063810708062f241058d5d0c1634fa083cdd50c1635a2063c3dd0f961fe491a8dd480e3000c19483170452010c6a881351b9100b6016806582c61fe2016c66f0b0e000c03280090806000c37b85cf018e2154016903f1a260eb4154844d0c6501963378587005e082c106404b80061bdc6e68d551bd219ec017858d07ba012c0328f0310aa40fc3dc81310366113416840658b421694005860b1ae9012e0008de900061bf437d859b1bf6012c2ce85a50af606a46ba404b800635542c686f71e062154022c1071921010e000803900061bf419486fb062e010c0d485b903ca182c2bd85e9087644942be86870452011402591430002133426f840f0df61bf40d4857b0afa182c0328dcd1ba6375434a8dd1000600240cf85ed0b4e212c32f406587b601940b18dde80cb100c001912917a6082c1078cd08097000c6c18d431b26363c6cb8d9b033e00bc2f684030b4e1a543e690690766057468b40458072010c0f285e90d0e47fa021c0390dfa0ca418f86f9008a010c2db84230d0e094432d40438b6e137c26684db008607bc21d912508c6103c0258d871b06363c6cb840307b6113c640404b86520c7c12985b70bce15f40018317045217a432e84cd09be103c1da804f07ee02fc894804b00ca46840388d6880cb05ac6fb806508062d1a0b5c0711aea33541ed883880e308ec5ac404b800637846a68d6d1bc6339411d82a6808707bc91a8325063e0f8c17285b700060ca418b843b224a179c02982290afa01c40258d591a7e35546ae8d251ab608ec2d585ed0086073a025c4cd09be103c192831f05ca012c6b48d75026b082c2018bd2809704d40258043058a002c703820b2455012e69c804b1a6d04d65a88b4304760192038c4cd09be103c192831f05ca358c6c18d8f1b3634a420182c5189d011601c81ef008a17a2032c0031ab2082c6fb404b8476082c5a04039807201942c08dc0807301c46f9804b0072455c6bc4039800201946e080711be61bf437d80391c1216cc6cf816b0006357c2c785ad1c0900e60328038820f00bc81f87b902621aac0d9407180ca37040018d5f0b0a01c46f283d9020e04d470641078096182c6bc80651b82041c70480031abe16140e58dd8820f01946e080711bca1bec26a86f909b6041c6bc884d00ca37040388de507b2135426d8e0d091e1542083c3d90006357c2c28047020e38342ef91392299041e1ec842480e3058c0254065a28601946f983dd1bb101962db80651bca012c0018d5f062e133419284db03de057c8928d23056a382c234817280cb01c470684d5063e0c9426d849b00ca34ec249847310d635e417282c518920f7c4088df280cb106400080711c1a041c6f985b70dfa1bec032816b92ee15ea032c49b099a136c2c880651c15041e02585a105b2054c69140718096041c6f992351bca17040018d5f062e133419284db03de44940ae84631c16348c15a840900e1041e91a8de505d6450a025cdab0652135418f832509b6367c0838049009a013c0258d1104a235e46e08d3b05b608e415f83d51c1a126423a8bee820f36ac0b5810705c607240018317064a0764157839303ce2d9a1c9c6fb063e1be419282dd05b616d491341d980061bec18b86f7064a0762171c0031abe1bec37b8283051e42c470541c9820e05ac00183170df61bdc19281c903b316440ec90b083930ef47068dab00060c5c19282af16ce079c6bc82c11835041e6d5816b020e000c6af86f705060a3c1468e0b1182348a083cdf302d6072489b8dc10b46000c6af85851b3e1bdc171802f07a606cc3df87b920d2215409883af0b9e041c22683fb0cba12ac70242e39be605ac0e491371b82000c18b8325055e30a41eb8dd8839338340018dab063e0c940e48d7903e20b748ea41c9800237cc0b58317063e0e4c6cf86fb039237046ec82e30cf60f5c5ff8c8f18be097434986911796186429c42e3800237cc0018dab1b3e0c5c18f83930df60c946ec867b07ae323c5c38c5f0d261a440e88c4d0afe0aba0e4cdf31c1a367c6d5831f064a171453f8d3b05be0b0c2358dd90cf6457c62c416b9bca05ac6bc82e308be11746d584db039221ac26a849303522d140018d5f062e0c940f3859123ba) (ReplayFast.packedGroup 6 0x33c06480208b570dcc0d4418b86fa036c0c5414b819e052a2d3d14b2062436401b879a8a9713fc3b3854a8b4713fc3b1854a8b43049c1c9459f8212073a259c4b30832153c2cec4ff0ed9166e1df88508b3309d41798a268b1b0efc6758d850d0e463a168c4c905a1161e29285010a9916161df919d1b8d160e371849486f718043c142a786f60a9a2c0c52d1af515fe65d857f0ea61d34662457f997631f43a28c7e820f141c08384688afb322c2518ca48af7015442e457989fe157220fd1e1083d15de084839c876f0cc4359431786ee0bd41db40f98a2a145c59740018a5e0fcc28580e301f20c7c18b908300023fb207cc16d01f2138a16cc34705b115d61aa91de80970dd41a485090095096e18c825a8adf02ac69943098a4241920d9c6af0365012e184804a806f0c2401b42eb86120baa031c30900c5083e184820e849f0c2412742e586120b92153c309054d0b8e18482e2873b0c241ce40a586120292000c309000107ee18481fa83cb0c240f2456b861233620f1c30903c5075e18481d6892f0c2424b4569861246420e7c309039d04ae184812a83970c240e541c9861207220ddc309037506ae18481aa83530c240d440e186120382071c30901c5036e18480da82e70c240b9416b861205aa09ac309026904c6184813082230c2408841078612041a058c3090161067e184819e80730c2401c4021861200822b3d1790e21157e51a89b7032a27422adc17d02fe0c3c2aac4c72105154e29185518a0215221f2c3e5217114fe2808b00848b0dac122453d897206f229cc525220d14de1a686248a233fec04a450f8c8e3582270c4eb1c9227aa0dbc1b7149500ee01d8466837306e40d6426b84d6420a255c70f0955110e221887689bf0d548f744d78b22163c34c44d585ee1ba2268c1030209133e5bd8a8b032a2baa266c4b502be1e4c37244ad820205da20fc41f1c410f360b783cc87af0ddc8d540958e9202521e9c75707a508ee1eb823a80b30dfc02c40e786de039a1f3c4fb07cd12a628e8d1a805b164c01642ab8e9e0aaa145c337051508161088204892f1bdc6b3449386923ffa185c337061512361bf8dea83cb06ec0f243238646473214ac3410529084e1828212852f163c34d400380060a5a134c441095e0b42025c75b009609a2153c759054d122e1a986271c8d120e187881e88ff1bdc8b2446186fe0cb2151c3510545117e1ba90d288bb12f4848445384e2393221dcf010d89109625e854e883312cc848440f896a35ba204c74511e90ffe27d84b921a10fde291911087d312cc2a743e3837a13ec26843df8a2a1cba11bcffb0fe208dc39743dd8e8623121c7c27103fd09361268a388613249403988ca8433225444c87d30f120864184838e87b3049c16443d782da1bdc1aa902487ab0c3c16d43d38c1a0f4c38c84c709a6410418985f687a70c3c18d9041099617da154c6df05510166324873e80a3014402c90b8879f294c4ff8a030c02281a05ac883003d003600a800d01690ef629383bf0d890bae00a800d05d50ee613a82f305610ece37984f10ef50ebe292820c875b0df4448439f9cfe39cc2388e7c8727035c76c432986fa03540c5432584ba4292175c5250256033c0c6404b80961c6a171c3470a0221641718fec85cb1b7c36d803885c7485c01b89ac85b30dcc41042d1877e47f2162c5230ec20dd438d42a98a521c72153c52309fe1c6c025871884af1404811424f8ca6193401c406380de018c0104037810200dc00041839ffa0c3c0c1423b89fe14941aa8fed10b2451c448908301020002025c5bb208217c402542318b661552107c5f10b7a00e2106c4fd0a990006000880e83f7000430941e5800207ea0d6c0010359078e0008f2883b300045b041d7800233e20e7c0011d3104ae000812a839700046ff41c9800219420ddc0010c8506ae0008dca835300046b540e180020382071c00101c5036e00080da833f000431f4173800218420b5c00120b504d600086b882630004307411180021ad2083c001022102c60008ee880b7000451d404b800241e201cc0010af500860008020805b00d43544005805a00140588039009605643e5831f064a0b6c377805b07ba375202dc05b1a0e0c7c19282db0b92000c229405b87ba35a2025c039000a1724016800303e22e1a01cc039005a02c400291430b92016c0254105887e037e2788d7280b7041c00085c510d6016c192831f14fe0ee424082df08d606a419484db04ae037c0af80ff0209041e192886b09020c7c2e28a7f05be11ac3258460818f384c16f81d68163450c3fc800480e340b448b4043808601c45d78601176501c630386031855010e6178bb70c0a30da002c043007200b418f83170722001401c802d063e0c5c1c8839f09be1a1c26a84270dee00e437c876f00d712d440840658b72079c6ca4043805a010c035806500060c9418b82ad1b16369c18f8391070e01cc50d406b800635446d3828d1a3e01968a1815f1bba0f6c6e44043a286012c0018d511b4e362c18b831f064a01ac021828d1a3e054469a8065072235c416d8b6880d7000c6d38d8b062e0c7c19282ad02a234d47fc80651ae2379c5b440438df60c7c37c832500ca010c6b88da7063e0c946f882dd1255019618f832510d637241ed8ddd09060ee2021c48d0b820b6c373402da286)) (q (ReplayFast.packedGroup 6 0x1d5466042a383ee0a8a001c0a700051e4e06c864b20911a4e21b882e8c3b10dc20687d51ebd1036274881510061032244c74915ad08a625184e083d71d941a4883d0c3a08b4114848903d61a4a056c527077e371c6a590df01591e466699142815b136405f918301591e3621b8a128f17181c661477f99821d3c662477d8e921d1465f42a3868e029c1518ea124391dee0fa8a488e730dac37a91a28e6f0c6c43f47359dca2b7a398ca711e1e2822395cb3b1e1e2bca392c341067629ca38ec6010c0a2bda38dd0f3057912be3a191ac806f12bc01b43b78ea20eda2f1c0110bc5167e089859e87571d441d5420f9fce083a35bc6750d6d182e17e860a845f0d2c117427d86ee09f216cc81d05b1110e37d84428e331aa463b46d58a021172193c1f70fb9000e39d81f706e20c9c1a28002840b1bcc102421986620862307c751132d07ee28281fa892f0d5424b434f990610e464d42e586ba0d7c57d41118eae0f4c1a7860f0222132436a8615026a0b944ca47158ea6327a388c6f50499183e1a781110e210eae300916c87530eac1d4860e814731147878bb88077028c01d81dc8de30974502424d83ea0932192c331064916be19a85ae8ddf02c4076424d867a059c138824c8dbf2f8c3008be8827b3ff418d813d0305083e879820e816b0dc40fb85d323fa02d4667446b88d61b7c8fe448f8b6e123a019c03500660e846ce46ed94de1d2453346df88d6306236dc3451de11b663378fc68daf2ce43a48b3e8d7f2e943a28ba285270a3c14940038006089a2c1c1490b051aee22086ec8bd7163c86044dd8aca17aa060c5610181136e26e84da816b108c05a46b99e921adc7db86671f811ade331866f1f71136e26d915506591ad651f875314d91ace51f875514cd1aa635487550ea632fa154c65305511aa663c874f18f91a6663f874918f11a2e1ad835d17e1195655e84a31591193e37182e08837106c23e417182e24162230c6f903ee1182324c3511fd9190e0da8ff68baf309463e86ab18d1126667d822688ff28dc52089eb14350eee26483ba86ff28844f58a5c84d7297453686ab144108be190822e828f0d841b58e56827b132c04540ad8842126204ec1470279018e04e80ac80b3327c64883a31955007e2eb8197137e018c1a8801f0e823a5c34c8791148614a41bf805921fe1c6c3278655092e19fa00fc35100c614cc00f868b1d2e42cc1e0826b07823cb439d83710c4a07dc0b690d9206211fc084815302c21fd404e8021078e1252135c26b0ed5014e3558b06803f1a2c2fb8a6d00c60d4402c8a6f00c61a2c79683510302190c02c8a5d240a276c00f888d13d6288200fc36d07820d44859873b06e207dc3d88ffb122e409c363863520ae007c02980bf0b8a0624093849502c2437c62545ff833228fa2ebc64313b50f0e219908080b307dc294837f0c9201646be86db0dbe014c0b981b703c904f609e802080c7018c3a0868b1fea0d444c485ff1396215c2eb867f0a1a436481890ed1d3a1c44084809d0e620e6401081610786450c4f683a313dd19fe536874f14cd185e59e874f1671175e2fb85d70a2329bc3a28a6c83c32cfc3a28b3c80c71a2c1a889890bfe078450a868b0a223a745378ff50d1614442fb90d9021240c404e861700c6220230bc6430d16276c28890d9021240c404e89891fea17dc28b91e314ce025445288150a82018c30b4511942a1a2c4c48a5d0cfe14443548a6e8d5f222452a46a98d160dd42d489f28a23288453689eb111a1444533467f8d16262452e8a150c861a2c4ed83690bae19fc5378a6d0c86276c1b485171fea28844f5888d1ff61a6c8de91428d3712dc2c2467f94de288433f8a6c83c3402c876811505fa091c80384c9098e02740108147009e12640f08d048d33190c8e7468b8c861a0e8e78a3e8cff14544f584e1111a126c2518ffb0b0a450a32fc65f14e21d3c535465f8e8a1d2453446438c861894328c21d06320c1c0a180dd039e167c85a464d843a0c640a189290395190e4a38641a3b628fa31fd0d9073214840b0854a84fb074417c827c891b0554809423b86fa08ea056c0ad004109ae0fb848c831745dc34f908e81b70df40fb83510c4a09ac0c580db025638647fe426b8272042413546318aca1e92315c5010c4a0d440cf8fed002a167a312c35123351866882883a8c2740b44f54611813a13240e7812b01fd123632c848d003d183e3bf87cc813f0dfc42d40018a5e45bc28580011db2027c0c1460d86e617fc0d4460b822a0592304c6010c062f3a2ffc113015a4872059c0b320c5155637d906c898303fc010443b887627da145c747196d03a644786f322da428c260828a810f0e0437b816f069203a43ad8949010e44543c643ad86fa0eb4841813901b50ede40c900d076d047e08f900b200e0454264809d0256155418c80ff039d17f61b782f5123117de286880485b30dcc37b852f05b215d47fe409f813e04aa2f8c761209d17b63b482ce8bc70e748cc45b18eae462468c43d38c820f4a1dec52d0b6100de22083bd07e6415401b86b6815f027c05780208bbf16442c784de8ba70f1c8fe45cf83020c3c10e4483890606022e5c247200e01741ce45858e5a1cbc36386350b09000606e80008b93049c25445bb86ea1d7c82545b18e361cfc32387728b5f3c3c12e91748b5b) (ReplayFast.packedGroup 6 0xd0c08a9007011a12b45348a030de606be0fa81ae895b007c536821b14090dee17e83430a660dec1cc91fb07210fae3c384ad035d0dee1bd82fd06860fac085c39902160e421f5caf505fa271436b8b3f06d60e7459c437b85fa007c39889d907d6271430b89dd13560dec44a89c70fa61b0a1f5c7a513b210dc90289c707d6277a398d007011a43b400f8b3d15ea086c4ec41af835e3c3a14fca710e621bcc0d7c33f0c0e06ba12ac24700ce017412a410b86320c6c08587370459034e14f819701a62b0c2e58a5481a7065c1238889014a034c066887c9113390c4df40a581da01740524619994e128c647429f814e033c4ed8b2305fa091c1a18618823b047414f483580ce20d230cc3910636019c02e8021014a3b9a10dc1f504be186415541af911a22543f887d304de06bc10d40a7814e033c28581991665142e0538c7084ab1cdc12a40a7814e06642854719992e128c641450b814e065c55a81118b9628fa053c719019e2224053874d0ea6044459f40a7911222743df80cf0336142c53d834d022a05f459188ab014e007a455c34d022a05f4046862315e9142e59e90ed201102a628580a920c1227644e80cf032e066429b8ab4915332b42518c928ea72c543a98b3c913b033c58a85372011139e27684e714e921f6033802090d3023443445378a6e390c091455d8c060cfc2ae4719819e21f438c8b39033231e238cc5330e321d5444e487d819e21f44548199166622a40cc819b0b9629ea454cc710b9642fa44ed0ed217d224619e8605011e1872444c0cf1629221e443826104ba2bca443cb1304be2bba43ec0cf0a66298c00f88c3024643b4721862f0ee60f3c7b046938e9e1a4a3c6c78d141d21c613a834d10e11efe06787bf15f6065c54c8a151f0a26246008c05074600aa21cc4eb055610e472448779ff20c6417e834310e301cc84c47bf819e2bec0cc8bfa84d31efc61640cf84d22074067426984d22882350c76b10ad0a063508280819f09a40678c2490bf05d47444269819e09a440e85e28d0331c42508c5e8bc701cc5bd439d84be1a02134c0cf1dea28fa0e3c6af0a81028e0518c3c823f1b3c5164095812a2b5a01bc1c7000a00dc13440cf823e033c0cd8aa501af035c297881f07260c3c09c813f073a178c09e81ce8d03145431b86050d01033e08f91b1023e217c067486f90b63282434c33104ba405a433c74d03362b7a42fd0ed03361dfe0398a8a819f033c154811e819f047c1c2819b10be1d34067877e90bf066c0678adf019e066c549819b10be216c067819b237246cc4308ac3101a2ab2430c073150d216e8dc885a90bf033c56e485b81ae14bc1c9813f10b5033e80590070142025c067485b8d8a460403a8f00823f2854510811f21da476a42ac03121f5214e27684e71591047e8ed811f070a1ad47219007011a29b4426ca050c462952414c75315b91f3e36788f51052201a32bca6111ea28aa318c55508951766055861f0825147619b836904090b2e28e812f0d9e0b2a144c4f90de60cdc04785d91e1e223444b87f10f0e0a222ecc607011e195c78744c18962244a1e3c06702ba1302143c63108950a1609d912a842b17e4699420583ea180c3798215050a08141e342158de61f3c1439075042909560fc8020818f031c16d41c981b2072412a41e585522cda0ddc1e50376176239bc247107d042e1a9870f1a2a0abc1588225021607e441a41b19f46354c7de404d83ee0dc485980d90362013466741eb8eca075e1cc873703d5033e09584c9098e420c0c68319019e16b40eb80fe909702ac456483b8eca1ca214fc0731d49088614f822083b7192c0ed47e9819644fa1eac31107a909ee13d810d1d991d5e39c889e8d870cf482643c784be1fa2043c0870f3505c61f986c502e20f1c05290608553019c41d41118eae0aa408846158c2a1b0a423c33505d203a48fb405783ee015a41fc05d016120f60398b9c9077207c1c9831b027204fc09580b11dcd1ff61b087fc907309c41748e4c88331dc420c42f18c6e09847b1405785e20df403980569063092c4188326906b0174010483181a2032c0368020905746c4410c195166d046608581190041203e81890d900ba15da3f5c50d20163c2c20ccf110fd6252a0fcc1f91dcd063e1df90df083101461c980d700a2063c78090b88e431d7458087210c8e1dd40c790df0d22034c83746238c0e188c787480d9bae3c3a358c6071e1e023c311cc891129157631b826488a30c4c0fe8ce6826b04d482043b181ae03b214ec29d0d610e861a986230b2215721cfc3b108a20e7a10fc21f07411d260b6835108c10eae27a83aa8e2b1c5463142cf8ed60b3a3a2c9c30e9226f2244c48915bd1a5e5c0888c8b6b2b743a28ade8b630d5428687570c8e16c482087750d2e04d42da869090172be41318aec84b303640e88258900b0c8418982b08c8b19145d44803a1ae2832109c21322d1200662c8095141503ce07983a88ff33fec3fa46459e1e3032194c88718850356322869080af035402b83288feb23d458647ef903a31d23f6c81d18e11f7640e8ab48fb3207463f47d58c0a31ea3e6c53322a11e964ef874913b11dfe3d2875315c11df63be877e8f972bcc3038b3a8f93480c52047c18196034401047bf98723c3c5da47a5956e1d1455c46998e82413c299869912e6))) (q (q (ReplayFast.packedGroup 6 0x44408e8575060e40c41aa850d19ce021486c8109228e1bdc0b780950a6614bc16c81cb01f609540bd841912961a14708421b822229ba08ec001001d044606b800e81470ba4556400f801e04440518d09023a280486b80cf0436059c0cd8a511456284451b81f506c6021c1448a5e823b028c3ef8111001e435c067821b0336040c531849d087e037c08e8087142e295c50388911dca29a208ec49d019e040c21f80df13f628d45208a0d0fee224451e40a3822202540518a011372059c0cd8a1f146e251c53190d70239028e088800f04363f94051894714c60dcc537852f2106049c3e78a2c8147066c04a80a313f6286c51a86f50a5e435c8028a0d144a051c126421b937e04468d8821b060a066c088881d23723192088c3050336086c185881d02ce025461090d723662fdc61f81111b710c2e40e8c6c860b086c56691b9158a0c1440e8ab0860b025454f8a8f066e435c8d98a951556097e12e824585d21ff210dc00f157e086c0cd881d012a091412f86f5060a435c40f91b923660d646308bc117f209346204305819e15c4611425f848a46e463a424582ce144c24e843f18fe1bd404f91b30726049c3e78c3d177228e43d387a90f8621141fe8540843746cc10d91b910c1086e1c9812715be1f3c0398a80801f216c52e885b0436003c0cd87df14c610fc24e8a3f010e435c067810301be29b2007c21b10b6003c52e85350936066c0b38095093a128c531814d043a251c2b88a2506b2028c4fd8a1b136a283439c889f0b09003e42d800f14b904765088fe514c228ac3ab8656801f003c10d816710b643dc122894714c610fc86b80cf0206037c5038a71142e3f9408e8a2e848b066c0b38095014611fc4fd8a1b0666290437a888d0206037c21f8a63029a15c451281470ef62832007c21b0336059c42d8095001e280450f8a61146e296c4a38a6321ae3f94508830b1455003e10d819b02ce216c04a800f048a251c531843f21ae3f94067810301be281c5348a71142e0c2c5174245814611fc51e8a410a2a22347fd83dd1005003e7f2885b0436003c0cd8167012a028c4fd8a1b147a145419e824514c605342b88a25071e2832122c515012a286c284843f038a2314401400f928e0dcc0b780950dee14241a490d70a5e16ac1f9901b09c6003c22582810ae617d210dc85b137d071644f87a9228227c41f6808d0821041624e8104823b1ce46dc4111977e1ce461f410f8746450a079cb3b086e2c9205bca7903362c4a051c9c30336290a04ac283013e02545758073012a276a04fd0d7019d0106097843f0de6145c0b484370c02150420684c51086211444b83f107de1ec4412829b21420d94403847707460c1435387810da201040794095833202dc0888185012a028c51f809f092a14dc08e846d0c8e043c3ba91bb0d1d04760cc80b7012a0474051409f8332044405b80950146401c0e2808d05062f1404f87bf043631e20e2c0b7012a066463e411d8506027c28541118332065c55a80b7a23e028e08e88af030a02dc29b80950332145c14185ff092a07141b68245014e0444194872d113e223c05180e718d1091604a80b7023a17fc0e284df092a22bc0c28537033218bc2e583290dd209140058c67177e180c63542458c5e0db428b83290dd21cb4005889f111e028c0738c730c1231ba0e2c0b7033231fa04dc09b014a034443e411d961602de04a811d10ee0a0c29981c5014e11b408a921d1c86402c45781851a1a42bc05b860b07ca12fa08ec343012a065c29982fd038a26fc7fc85f30632097c08e824484bf0a0c0538197048509160cb8ac884872b7c0738aac838b0bf41fa8398812b43b404a8b0b034f0bf44e240e7825e1f3a04ad0ed161614cc17e883b012a245418c81a6812b43b40cb8ac905063cb43df883b0cbe43b432a81970dbe025445088a30f0a1f5c56b81f506d2065c28b825f0c6e09140c38243100e071436386cf01ce2ab236fd0ed032e2b7a32fc2831e5a029a32ac19721da2a4a0d6c07300ba06b475244dfa23a402a256c6df17a912561798870885f435c58a43f5a3d61dba1f5c88307d6202204fc533013e22fa05bd0071c8602dc84e814e83fb05648a540cb95ae1d3c56e409b83fa032c1fa809b01150fae2e18494867f3b0423a8f8684ab143407d84de835f279c47a89f482171be4296842e81a72ce43aa8b14814f033c05380d3035e298c46b810a835f298c43b810b9666065c56840d3814e0d0c3df80cf01a60bf4085901506f606bc41d872907220c6418e831f04aa1d042e5819706d2047456f829f1526065c28b84e9067e3c3c303888d04ca1ec47fd8635122e1b1c05691430caa334a14fc19715b906be80a83eb0a22065c4df83eb022a401c046834305fa40540cb801f053e1bd41b4816914da06bc502429f86d205a44e18a09022a401c0fa808d053d0fae0cb90ed137d0dee80a82fd06861efc067837b10760e441ac825503c2172c53d8b3f15ea1bd40b382fd09d20d0c0fa808f067a2cf478783eb112d0dee06789da82170bf4299911f1bea12b417e834302160dec0cb84ad223e172c2448ad7032e2a4c0cb8369073a2b7a256c37b032e0da40b482fd0686007c398873721da0454803865f011a12b45358a6914061bd40d747378e8a26f44d7839d13851cc64df82fd138a19fc00f836902d2) (ReplayFast.packedGroup 6 0x2234303882f16521bcc029843f1bf22e02122c693167907560d180a5001e02540ea8517186a1a4c61c40f3834602940078095048a03cc0b48517032e0954127869315b9095656386931595093e2748ad9105e071421f8ace838b3c3c44686f3170103ce079851314ee2c9c3d78b3481e703cc53c869314f903ce27483fb049e03cc0e28b2c849f1ebc3498b28848b075428b8197154e1a4c55141d59606144c58486931609068e0528037001e0d240ea86ad0eca46a443f85f307320d640d181fd82ba43620d1c0950346090c0cb81fc848729ec5958b3f15f61c4458641a3960e065c0d141d5901e07540ef80a5032e00dc1a48243138a0c04545424383fa2b7c17b836d073a431454c41d5814a003c04a8b071666144c2748b3914f62cac21b81c583aa28e2052c0a5006e3e140398b8c814b00dc0078095038a090c0828245053e065c28b8ac3159227ac44687b11ff6093c17b91af06de17cc3af831115be22141b6872d017e1b1c14280a4849f07f43918734848b02540fd4243838a003c04a8105032e071404a800f020a0a7c28b8ad7087201d455e4105960e2cac5998a7b167a040c08241c5806e003c0e2871f1586065c59141c5806e0d240e28243138a0c049034243832e17cc0fecac904862b420fdc1971549071601b8349001e02545918b0716562ccc59c8a7b0a12071459f89c506022baa0e2c43f038a363447a8afb20222c320d1caa9153e2a840738a9a806f068c01b8bc4826331a41d18c5e806f068c51f81a3006e003c0fe813103f601d48a18245143a472a122cf0f112e181c1d18433105e103428b808d0f462c3a0fdc00f034607f4098807503f6450c3408cd28263068c0988c6283fb068c0fe8c7d006e4364818805f0aed07f68a181a30262318c63e81a3006e3c2c1d18c6883f7144c28b8b108357181c3ea41a38332068c00789da834706640b2c00f00e62baa0a6cb2b07462c7a0a5c57721b1051e219802a82830d6c86d413b8c06328a098c131147e003c8e78131815200da08dc24b0135042e2588f42820f026c064c13b04f502f651c87ab0d85021e443880a806f403c007c0c9029600dc05e8ee50b5601bc44080c9006e052c05e8ee5001e26242d5811b010e042a05ec14b070214c437c800f02de025405e87f70b02051c2e78507200a1e6c6ed8fef19b6037487c810709b215ac2b4903c817b00dc06486af019214cc00790d7118602f478581fc817b00dc06480b921ae230c05e410b8c5e02e44df83cf10be38c205ec5e51c4100de0a5800f02de02542818037010e042c77285ab0236068c23388d50062351201bc00f000205bc01b800f0a06052c1c08531019205bc04a853320a6042c22180cf088a05941ab81fb077a04c43b980bd0ca61bac0a081aa82631be4287814d1e1a1b8409841fd8ee63d3a0fdc16f0a06042c82983810a6212ec6a7845908b60f343b988c31e6a3a041488f6682cb052c00780950346452c0b28ccb03f605bc281810b088a414c1c085310df2050409f9181029a0374389816b08cd05960b78531088605920d1c1fd029505961f9824f0c4247420a6d095230a3bb20a5c0c9029605344a38a62829b003c0a580c914c612c422081430ba6025418380dd02d605340b2864d00da0c0a0a5c14b048a068c064800f03020c3c4c48f0b0a5e3f9404f908304aa049c51682c984e20ba41644289a10609c417483d884ab28d43e48dd71449052e12281a3001e1e8c04689891e1603245048a5914e2290c311814a848b00040d14147828e032482f41a38346032450241ab8356046c0188e1a83470324537809f019226fc0d18167019223d444f87390437435c50a41a39fca28b20a5d0d71431051e06489be823b3b1c7d984711f2104467bd820b1e6503268d881a30192435c08e81470436052c8d980cf103a04445dc414b90b6068c0a5421ba3662074623414783360472088c167028e04445f6411d823a068e064885b001e46e4241824521ae033c0d18a9115822a5c40e821b1565093660081f517a504460fa82888193044442d80c9049a435c8d982d918862eec62d825517e10b6640e8c3c84ab0dac1ce844718b10936088819b0239052e8d98c4e823b003c24191b315590326088800f18ba44c40a58141019209ec43e411190b6003c8dc8483048a047408881a383361fb2088c36703462a445608ad3152e04441ce8ab3088e2b3a08ec245237204743f741a383462b42122c245049a1bd41b388f5113e09540b390d7019e09c419c830d103a2fec0fa8bc484ab091400784830fb909363ec8245823a1b3c47a88a10fca435c06785a1103504760cd800f09062b7a088c19b15a103ee1978244801f003c07d85a70fbe3424000811d0222298c289809f21ae32ac64b824d1dca2804572869314b509365088a2b140228dc10dc2e90b5d047600780fb0002452c09c81270f3634241c087df0b4e435c067811114c6144c24e811d01c6044c10d8ee5243a023412686af09c1093624e8a57140e0f3c53483370c39086e29983bd0d8e201c413882d111e1f9c4f58a41103628ba08ec49d0a26033c093811d1dca30443c684e0823b033c1c08533077a1b1c4038827111e27ac50b40fb82222974088800f0436435c07d811d14c6050c32881130062156a08ec0cf1fca28b447a889f111e27ac53640fb801e)) (q (ReplayFast.packedGroup 6 0x6401d800f06ea414440e8aea8077006412191b1048900668a18243001e029c02b8105001e029c02b81f70076090c299810d068a46d439d8f2d06e20064491848b0216065c586816b093612842518b331656136c35d8153016905ae1b38243001e14542768541108603647fd8f0520ad043600780a700ae09141214105832e2cfa053c0a70076090c299881d020a1dac4e5819715d504161218197048600ec053800f103a13b4082849b0942128c5998b2b08821414575846508c60c044e5810d0e1e20fc10140a78486029c0cd8c7e814f090c0538244821710cc1a740a78076090c0cd8515048613b45fd8c79014e0a6201dc03b2285029e8dc86808077003c0fe81eb0486065c00784ed0552176401d80a7048a46d45838b23167e0dec21985150ab203ca01dc00f05520534121819709da059c19c8245236a2c8c2198afb167a2cfc58686f30a2a09c41148b2b0216126c2508b330a4e1104235823f111a1c2438586a50bf200ec04e8e912266174c1e286e702d6008434f90b4847f14541b58ffb0fe208dc1ef823f1e25042e59f85150a82210c7fd8237021603ca122c1972421029e25080a7160d07ae12181970336003c15481eb1629090e007805b0efd08de1b586f5046d07f60fb864b01b2446c0398377209101368da8345009907ee13080fa83f31d0c2ae41df8e960bc20eac321053907164148ab4836711b419440f9a46e03e20a0c32f0281000e00182a28317235c24a4165868e4312053c283014d03f607e8280829b02640fc40f98642062a068c58b036500de37d8566801f003c0cb80368097107c004403781a200dc0258989137d0346039800f032e00dc02589891515025617b84c0801f003c0b289da8097012c5ec80950096281204ac095006e3e140258bd3074601d45e54095812a065c0258a92812b003c57a804b8096297401b80d1012a012c0078a21029a0cdc4ed816913d6223437980f9142a07d41b487f104e2051a07cc34701f105360a6804b14d905360258037029a068e8b589f2829b012c5338095006e012c068800f21b240c44ed8a21021205340d18301138a0c0419b851702d229bc50a836d073a07fc52a826f04e202bc516814506de3b5a0d1c04b13e5053601b804b069203e20a3d0af145903e685989f281a3012c00791d2815b277453880e7145d014e74684551fa9012e03a8053006e03e405690af0b760d1c7c2804b0936003c04a8c31029a1c64454857d09d22cac0a3836d02d21bd419b8cab18a23c3c3038271111a09943d887f10c6a07cc0fa8c0506e242cc5b98253017e03442e483ea828f00dc07c805322d62e5207cc075006e012c0a380f906022e5207cc04b001e00dc0568f850c32051c1a390c501f20dd42d48b9481f31c6421b8605115203e45238c04829b128464341478946450a056c0ad032e014c56440ad801e2cac029c04b094600aa025c053006e3b94025803700a60dd4007814d1f0a16a45758517173e1a4c5c6404b806e012c0298375015a16a45d140ad801e012c905405380a61bcc01b8147029a3e1403a81c5066e068c28b8169215e0d1c056836d0f22313c64b827113d622343f8824d21661e4a056cca119a6324a029c1c50346145c0b4804b006e05347c290af068e05b40298c9f198a316c655836d174616a4859831f18221ce444f87b3108a245c81383c30d8e18d40568c90838b068c0258037029a3e1402980951872145c04a8c3b185a09a41b6882f111a10cc7fd869b1851068e01b814d215e3e140258053001e2cf45918f0f111a3fec59f8b2b161a14541d183670d362c7a0a6c073001e48220a3c04b006e003c29981471f0a0b3c3b589cb15d6145c5d18b9f05561a4c4468b9116aa3fec1ee4147812a014c02580370a661dac4e5814d03f6145c31981a31fb2065c25b81468347065c360829e829b00dc02585330ed6272c0078aea828f2a2454684391509012e01b800f012a0d24025871f0d5a1d948d4887f0be60e644e5835903fa051c90382431645051e0fd8b06809700dc487880f0096077c0258853032e2b7c01b814d153201d40a3414d869242cc545404b901e012a052c14d1645012e0298037001e0294294875b0096380c5918a7b1672224457d40a5801e00dc1a480a509ce0bdc86280750209051e28a82992285041659f8b3915f60b3458f40a5812a003c01b8b07066e0d2459f8a7b16722c3428a816704e207fc57d90b315d5014e01b80a50346014c0828517038a16ec8578147196a32ac66280e718b5051e0a3882e838b068c0528105032e145c0b484e915ba20bc5648ad1087e0712082c03700a6068c052800f012a04142dd90af167a3c3c4468ffb01e72cfc3fa8b3280a7068c05284e9006e03cc02981690a2e07541ba85a9048a32fc4178ca7038a10fc5cc4245834600dc07981d506ea16a402980a50a2e1a4c5d141d580a6145c0ea80f30346029427480370a660b3c122824f105e329c787888d0de605a419b81c5087e32cc604836d03ea1fc41388c530bfa2e62127c2450a6600dc0d180f300a60d1c6618cb11952039c3508c58848b14cc01b81a301e60b3c0298517068e02942748605086e1a4c2a08845111e1dac4e58857049e301c1228644849f291c5d3424597e6039c60a40538346029400791c5012a18cc1fd862f09d209143958b3b1662) (ReplayFast.packedGroup 6 0x34e1878ce2802b005400c409f803201042928501013e29b41aa90d9003e393c2d18ce30919027e0208019013e1d042c3409f81ce010400c81050c560064720811f08da1ba417188c31ed21db4069809e820b169c53640e7803201041718a3e80c70404146886902fd015e7fd89170d92409c31d86390f62146c0b48237047a09cc254812d075100664ed804100c6015c00c8a6f142a1d1c07384b902421e8c502808d0c46438c52a40e78032015c0318a6f0e8e146c0b480410de60a0c1bf8a5d111a224c21f86ab09e23fec41187c30daa148481383ed149e18d424f85cd21aa115a031c9db008214fc02b80410a02006436a8063097204843d190e304ae02343a0884d1429018e1af816914ce297450a8a4f0ea2098421f849f0e06037c28e81010c92281202bca3f0082391402b405f8c0618045de40578082006402b89cd139227644c48afd13a6277c28c83dd0e86184a02bca150082006451f8afd1312146c02b8ff514ce29bc52e8a0509e207e202bc33b14ce29bc2578a54803329b40208f0714da285402b804113b63c2c02f801912963c443918283227643f40ef8a6680331bd428d816921b204241aa8859011a3c2c1ae86f7065e1d045338261118a227c4538789214a00645028ff5033e018c069c0fb1459018e0a286f50a3605a4197828308da098446288a5114e295452e878909de10fc852879713e60b9c29083ed03a6444c0bd405fa1b20d5442c86f7070a05b4031809f12963c44872805e813f1d64537406386aa0a9c5374057947e010453687670c7d01060078a64803f1d8c30d40198fa2084a007c00f00ae00640cd89bf027a003c02b8019239d003e007810b01a6015c00c91d8801f041409e8057001e3fd40858019003e298c02090af013e018c52c89d101ce28a204fc057001e048400c8a5c80c7048c0858057001e018c8578019003e298c28984eb013e051c086889f111e054c3528a2105fa27f47fc415388061c120a3c43f13d602b444681690ff1048e02b800f0242042c00c8063003e298c28984eb1c3a15044218ffb021b015c0078019003e298c0208147081229ba056c6f30d2e27aa031c05700c602b4091806300ae04343b281d7001d043603180ad1569032e1879082815b054c08680ad00ae183400740ad8196010402b800f1312007c52f8a63215e02b2086c10d02a7015c08585f7001d048e00c89c080c7027c0318104819f0364293817080c7018c0a980cb14d2145402b800f02462624067801f1466295c52f8a1714c610dc24e826682a7018c086c0570219018e0858057001e40c486c810900c6048c4c490af02a60dc40fb8e5082a7032c02b800f003e298c70e91e30a2a054c4528815038d054e02b88f5100103e60559036819f015c00780410f99027e02b801914de010604f805700320104341409f819e027a070c0e10322196407c413d80ae0054007412380ae3fd400740cf819e048a085c057003228fa067c0cf0082169c0658682819f042c19d80cf0506010402b8019024604f40cc801513b504f67fa83510302015c00c801f14c6144c27586f31aae175c384888d112e20542a08015146e28d421f8b8102d22732091c05700820064320410b819e048c02b80190332066c08589dc8247015c020810d80322902085c01513810106487804101a7033c20b8057003227ca020c0cf02163b940698057003204344ed80570032007c4c48ae51fea3264531851314aa23243578a5d09c228848579007145a0234020410d80ae0064533410b80ae00648e9410580ae00644df40d380ae006453640cf80ae003a065c01900af041402b810b0196034c34c80ce820b04140858152820b0414085817d162a015e02b8123036503e607c825a80af015c35a810b821a042c09e410d821a069c0d9410d80ae19fc085c1970216032c0d180cf0219042e0cb810b01962c1c35680ce832f06cc0858123a1da065c09141b38196015c51041a386861d0460e410b9dca042a0bec0cb0e8234f4067416b8b720b82065c16b019604f602b86ec802b05f4084859f027a0054031417d8c4a06a418c835102fa18447f6413d8a5e044c084859f01c604f20b5c16b0196054a0b5c0cb00ae068c288415380ae1e62091c057137d047e08f8a6e821b015c4ed410b80ae1442065c0cb0216015c359410b921e032c02b867e81973b943a0877901960f4c14180570e8214b43ba81231296125c785913a820b1d043bc8057239d032e02b86b4816b1bd43798cc480bf0e0c1104057819602d402f80570912207408240cb816a015c02f91b1121e032c0cb8616820b065c36b40b78622262a05ac05f00ae178c3aa874d0336066405b91b115b5017e05a805f088e1d044e58057241102d605a80570b6a04140cb81e0820b207402f40b59dca017e02f805710ce178a054c1b318fd029e32581db01b2480202fc05f0332017c0cb80571569017e02f80570fee448202fc057038a40e40cb875280af017c3a0805721d239ec3f5405f8e82015c286805f189605741cc405f814e015c3a0861b1e1640c486c839b0aee018402f81310e9a2e92053c5b100af015c3be8741163a1aa402bc7410a66015c2bf839906021afa02bc0a90b76015c06b81990ea5015e03a85bb0e2a1d0468c830f030204c201dc1db01b2192c215807510d5006603a8243032e)))) (q (q (q (ReplayFast.packedGroup 6 0x97c07d8263181d0386720807316dd037e28c868b06622fac61a8c1b04ba07d43a58637118a07fc3fe88a3057638f205ac33115be2a945568a9915ae1d2c12f40ad807627a4720802b066202d41ff80ad02ce037c61d8cc51826317465681f505d209c48b080e481bf00ac01d8e4113d202b41ff80df0a4a03843a0842500a21532070c9e90a4a390419880e11dde126c071825f02423042071cc5b09a23142070ce410726049c1648c4f18b61ebc62840df9c822c5c61c8c1b101a216c61640ad86622b7c5528add155a2a643a3825e81572c8c08d8aea80af08141db403b80e6133a015c057001e00ec0158ad5105632f2015c0ab00760384056802b01be0aa45f240df93d246c43a88e410d1619743b68c5d18261a8c17482610e0632b2015c0e10efe048c01d80ab015a1dfc08585230ea214f40ca8b2b020610fc06f82a5005502b601d80ad01c646c41548be681cb1f8414a40e3821606543908b38815b2b5c3908ade815700ec5528c3b032a46c4583403b8076015e5ee8ad1032a0aa4599403b81c200ec02b87230cba1db405680ab17ca0aa409140ab801e1c8c32e876d0156038c1548bde81c71464197874b1c8227a41d786a302422fc42578c4e8157003c391865d0eda208428c832f0e961c8c05580e3032a2bd4072888d1ff603cc4188aea81cb27ac8a7878316562c8c2fc856f139d038e0ca8afa81571d2c1ee84af113e06544478af516461e0c10680ab042902b65498add05522a2c197874b14f602b40828831153102b60078ad50a3212bc90d8ac28077003c01d8ad517be06540f2403b8076015e5528117176900ee070803b17ba2a4c5f28057032a2bd202bc7471c8214944f48bbb0a7a048201dc0e30552039472a85d9055218cc01d8747167a065456e403b8076146419786f5025a23ac5648a7b15862a6456e84f10d5610fc4f58169111a1f0c1f88057015a3d2a096c5190dea048c0ca84f902ce2cac591843f13d6223444b87c30f0e10044f84123832a2cf2090c167065e0d8437a82e904e21b3c07d88f50fc6227c4508c05061a1f9411a40e395ae0aa40ca8b3881c3038c0704117855204360ca8b068217065459f40e3801e20f427f82a91ca6038a082caad0146114a072cb33032a2b42071c00f107a13fc425845d01c6450c0ca8ac907462b0a071c84b014903865da800f01c220f407180e523622f9a072c9e91c8203945ee8be1177607ec5d540e381c62bd2072c74b17c1038e0ca8a9281c3003c783883c81a70004531830701a6087206dca4f14ba0e8c52a40af8292193a054c613122d027e0208501000239bc53140638e8e23d2000c00121e20102000c001144100de29283ac800300043a0801f9fae010200ac015003e1d443a38cc0803f31e43a18c7e802b32fc662874b18f900060208001003e0d1c4c490b315fa00dc0318ba3174a0cec5b780151729018e857801e806f2ba41b88767210a3f1200fc0410002018c1fb801f147e00dc5168a6f13b614941be8288806f00041fb80ae803f01040318e41147e276c02085011ca62324000804106ee007c536809f06be146c0b483f7016a29741bf843f09e222347fd87c30e5e3bf42f786c90d9a00da04fc3f714dd00de32e82330daa18f48a18865074e45ca00fc50102da0d547858e4f003e1d8c22880371296185478840638002018c04f80a921ae036a054c09f01521bfc3b68063008231e46218c7f11ea227c447914f2436318a054c09f00c601040548a6d000208ec06dc9db015f28b441c8a6e8153027c0318041000208cc0548c7d188631fc11d8f0b04e2146447a8b1518d20b2c450812f087e1e1423d8479093e251204fc0410a02439477080410a4643940318501000229b404f80e114ba1aac51689db06b6036c05740e194ba0d7c28d81690de61be40b6843f0d5613c44f5888d0f860fb427180fd0e9202be5168a67140a0ba4307409f8082018c8728a6d0de6148c280800102da31a421f84f113d6223421787b1188605a428d83650f8602fc1f6843080c70104280800102da390403180af013e1bfc3b6863313b62974537851b02d21bcc236843f0d5613c44f58e0b111a3fec3e1891707da1b1c4f98521049609f46d640af8a02038204fc041013e02bc8188a6c815f29b402080af13e5027e000819f013e27ca070cf0b09721db48d240af8002092c0708061015d0386000824b06aa1bdc1bb850108da05b42288ce70aaa021422584a4813f03941934063808239044ed80410a4614042a6804100c628fc28d80e1000211b45028a6701c60c44189809f0972154a04fc35f06fe22343d8809f13e5038e30182630a3605a429186f900020ddc280846d02da21640c08fed011a2974084843f0d5613c476e870d07da07cc31884e281c301048728a6c813f0ddc0e882f90dba0b6c16e81271df640840c4406380820004236816d06a2067c3128461002e038200ac6ab09e2005200cc00f1739000602090f10002288200acdd70e1100060008063008200643d084b91809000602081170032010404f80150002018c72081048003452c3cd81390002038c089912910d904164f5888d1826373c5f840638082018c280909109722972073cbd70c0618045e64063813e039c00a80190082390408b843f0a02424424d80df0de227ac44a87d306ba45f438180631775) (ReplayFast.packedGroup 6 0xf2c393839f172d07d600c8e41060507ce29290830632404c03385ad01e203fa082c31b061e04120e5c52521060c6484891c1039507ae1df858283cb066409441e1838a00220efceab038a3aa20edc3a5228507661e8914283130f848a1402b870a00aa0bec17d0311062e1a58498828b1a1c38d40c983160322089c769028904260848112810f0e1404341d781d621520eac1b323e9074e0ac84cc807300e42b5401d8eba00720d6c15f02c606b20e2c3db228506fe61a86cb1785053e1c4867318f103d607a82ad1c2a47cc0a7417d82fa3b2423a8fd2834f07dc1a283710659062675e8f9508e63e8a086c1bf0311042e086810a81bb037409540e981d21ae40d386b90cca19b47ae40a38b6e028c1e541a396ee2a0c0818b5e8043019c0104057886a450a010c05700420ec47ef8ea7007504c640281d881f707b42f4402181d604c402b8353004215e40a681a321221174737805d106a01cc0ac81d501f603fa098c05703460712010c22500ae14847ef814d10963a9c0d1835308ba39bc29e81c51cf20174387802115ce021c0988c62838f39e402b41c582be42420d9c1a309fe01020cfc11f14c506763138f0c83373f7c02b41819d4e027a0bbc67b1fc1045e8b389da820b3a8c04840f9986a32fc3558ca681cb036c53140c985e60412054c05d01c902566608e0118b1023e1cc8371072e0c4c1808070811b067c5d1407180060dc406c85be80070dc40c080030e820e641cb82d301f1000e02b85f100ae0dc4838817700ae02540018071067227a427c80a90192045c0468103165612e404741998aca10f2064c1c50192395402b40f986263be2064c0a90302000c363819d03ae066a054c0030302015c4f486c70152015c4f481810d8e03244468ffb020e330448b8b38819303e41e080c903322f8207cc1b300ad01c6038805701f22b5c083c2f71ced03e602b807100060dc48388add03021b1c4f48a7b15be245c44f888f13d62b2419d829b020e2b0a04ac0710006015c1b8907103021b1c04a80f915ba2b7c48b889f111e27ac3cf8ac881f303e402b837120e205de0e28ba281f302540e381810d8e03e444f891705ee17cc0a4831111f22e9207cc057111e20643c185f90f3e000c4f5819b01f22f6204ac1c700e2000c02b837120e227a43ca8b3d14f61c9427c8117011a040408180951655045e1b8805720e227a459e865d10321e0c57a85f901f2045a046c8970f0e05dc046915a838f015c00189e903021b1c3cf80a985ee0e6473b814519822ce40548ca6833b015c0c080d90a42438c89b86c480e3015c2fe85ed173e17f41b8805720e23e1400189e903021b1c5d18aeb174a01c40ce400380ae0dc483889e903021b1c3ca81c703a62a945838f850bfa000c57e826903af01c45d241d3838e0dc43ca874120962a920e3c2f700ae0dc483889e903021e5439d83991cee1d043b08b07176a30ec61a86c7122e352461c41c585ea0dc41c8831307ad06ce3b4887a834f3d543308f56834713fc02b419f972a1aac5b3419da29e2e320cdd14f13d6325a0c0c2f703010666787809b1935065e27e83f309490606862831106ee060416f814902b2023a0c4c605193d060e0c18189169e2e3a0c4c6030c022d1a0c1cc9b1696181c5d04181a18a0ddc18882dd03a200620bfd0df2215050e02b804081b746e406d84b50081036e0a1817f030246e487180da828705fc3ef8143128e12cc2c683e8830314ac29e417fa3720102078c4c901e105f623784711d9505ee27f83a082e311f4681416d8b5a404a0b4c4cb05ad056e04385d682a7132c2ea41478a3e12d42a541458ece32fa09ecf61233e3d6a09cc05723720e4c0ac81388277153c2ce854882730144848411385d614942808577022616b40c1412d97c22f9c3a18be481cf039c5ed412387e6148443c820f085904862b08486823713f4786411796722cf43008b22822b12b408a8605027504563c58c9c821b1c7457886031649042e3e58b2080030004531410584ea000408a834d115e43b45318e151a0a052448982e1096e488207dcedf1e023842079c69d224903a635b86b90cd219ec7ed40e582ae0f1a071c44919e9038603a805d106a091c780400f801e067206fc00f197102f672e81871d71020604080eb228900e637d86fd007102461878090816b013c1e540ab80da02ac18d81a88157190c697901c8147107423e408fa122036485c888b00ea017478040878056015e007883c805702b487280ad005646c4051810d016a015c0ca8b3d167213e43a882630c06206444c878902822c3405588970f0e22543e982630662023c10b8177051a086202bc16706620804172819515f62cf40438b390ea2015a05ac523098614f40ca8b3d16461ebc59540a38a462a9456e80b515ae02f454c89e914f60d7c06f80a30c1e14f436040df954a2b7456b80bd1532096454540bd8c061d441ae825d03ea211c0748aad0ff639041928a7b02d2147205ac5230eba130c29e842515862b241d18abc815b00ac0568cb715a230cc0b38195166639044f48c5518161ce412e87fb02820a2c3a58cb50a7232ba056c02b007639044f480ad0a7202d406f8c3b18263174660825d01c205043a086a3075e32b405e8ca081c3304c66087fb0fa21b0c43740df82ce14e44f48e4101be056c4f4833101c2)) (q (ReplayFast.packedGroup 6 0x3c9202ac02f076a163c0a1811b00861d842ed8191118617ac018809f010207ea017c5dd0b22163c04281ef0e8200140a1804b0a8a164c004802f0236010c3b080c50bb601fc02a8f8f0972027c8b380b302aa452c135810b1c9601aa059cf8f015f0acc13540558a5a01542bd8423063a05f203fc1430096010c3cd85910b1e02140f78593001200bc08d8761018a176c533809f015d01ae1178dc2805f3dec7e1802f00d63e2a017c02f0a761edc80181e700fe3c8a057c55f0c02270406489dc8097010c0a187610b22163c04285db0096046c062807314ce0f3c7a38a0504c628fa025c5db0b22163c04281ef0086050c062804b0166079c14b807314ce09ac7bf8fc31e963c943318fc9015e1ccc51682c11f9502ce0a1858f023602cc8488501010217aa059c81110a1012e2c883e30285010e2c780850086012c1c281ef1ef6164c00485911f860a3c01781330a7501fe41b81591d89012e02181ef010a164c2c785910bb61dc43b681d50bbe05ec0048f7b1f86046c147804b00e602e2025c04b1e8e0e1c5d6404383de02142c9858f0b22176c05980e70012050c08d80430eda07542ef817b00fe01a4068828f026d03460d58e2280ff075405c813701a20a3c146807f1d15034605c81d51efe0a4c03fc4b901a101a60d58e32808704342c785db0b2202140a1811b0b2607bc03f8347068a01a40db85e500d2176c2c7859303de039c2ee80850286164408d807f021a0d0c02183150a8a00240598741000a03b48ad81e700aa05140bc8663037901a62c78143023604341a2834700d202e2086c58f0b2607bc2ed8085028616442bc876d1bfa046c08a80090166158c2b081890722010c1b8845f037a18dc0868baa837b3f241478f7c836f1db40048e331c460a3c3698042826f2ed43028c2c81cf176c2c8858f0b2607bc073814302221db408d9091026e062402141378b26021400481ef0b221774147828d03e63a2c408815103ce0eec8c584dc822345ec0a140e7828602cc0f780850b26163c2c885db0bba002408d8f7f1eee076422781e71ed63ccc08888110cc60f9c7be81450846086409b857901cd06ae205821117a5010e3b682ef008502ce0f780850b26163c2c885db0bba06ac0db8c3503aa1db41a182af04ea137406f800902363dfc7c08c9b021e076c05941b783de02142c98591036e00247bf815f052506de2ed81ef010a164414180df0a4242440de8f7f09fe03e20d5c5db0b22163c2c9808503de00240c48c35051e3d2c096820b070e21020c4c1d523e20bec3b641798b26021400481ef0b1e16440bc87c50f7204b20bcc1ef010a1774023cf331e263cdc0ec8047106e1ddc7a190c91d5e0ae47a6848519b504b601789d7022214ec7a5820b1f85011637c86f7000a2484022812c826f08640db40d1804205e42bc40c9832a31f2062c759109d02ce34a80d0810b164c2c785910bb6177405980851936037c53384031aa610140ed80c5021e20441f38ca6818b3cf477b8fa51c5607bc0f380eb1ee23c7473283870a7608e43d687ba810b176c059808501bd02ce03985dd00ae295402080858b1e046a034c5210bb6158c2b0806903de079c0eb80bb0732020c0428761085a196c22f8250801f40c43174007830e001c3da800e81470ddc4358f1521e901f67e18fdd03123f5201fc1f5173500f663e805f1786180c0d58c9a804b050c0d984c709920ae423684b51c820bcc12381490b3212440518073106a153c03e814d019a00943ca876c804b222c62b84cb098e39dc7848025007a2b8c01f80b3017b0e1c5bd40b3817a239472f403f830e077c11c803f1dc6031201ec0b3019200f40c38136819339640e28e5a81673acc75781891d61028e0a187951c82032408b401b9ef21cf47b5401180360044059405580aa028a0bbc67502ed0866187918c823b047419f847308de3aea10bc28d1d150856558810f155d084e0188d26841b090460742059c5e239471641ff8a4207ec7808aba83f7148436288ff2175066e89b819a83ef0bfc00c41f596de1b3c5d2419b90d60b820bec4810e7d038e0b1815901c5055e52a8a050c0e29b2015c4b50055006600c81630a9e05f40a38075006a0bf400c8157242e0bdc3a0876114c60b9c8228b6715d6114c5b7417d803207d40a3c19b02c6055c00c8035025e17ec0a3851f05fa057457482f705ce41145b38a8b16de2e8c3a1827102fa1f8c0fb9133172907de02788db21c62e34419810f172905f628f8e91094e05f45ca419b83ee2e7a0bec4c90fc61d0473a412f8032058c871803503ee17a417e801902ae0bdc0b181fb025e066c0be8b9a833700d40fb89f300ba17a478083cb033603040fec0e9173d04be162921705ce2bac5cd812f186a330462c854f0e82114a097c2e7208a2d9c5b7812f08a61b3c33c8eb483f717ec26a41f98636439c04841f7806a00640b190c283eb055c0b182d1212107ce0f98d5303b23ec20f9cf9b038a3e3a054cf010151072e0e28fd081530334445406f869608b201ac035099e006404f815d0a023fb4188886d02c6025c07880a8806b05740b181570032072c5bd815d02c6055c00c81f30a4a420c1be901301b6298c018803500de39041ac831b061e0c64024914b044e27840fa82b50dd207dc0d9854883ef1a94173909109ca13ec2a7869d0e82) (ReplayFast.packedGroup 6 0x6cc0f7823f0c5e1cec02084dd13621b9a021c05f02fa04dc0de8043043607cc090818f004a092c2558145022d017e02f8043043605f40c780250496045c7fc83431ce1017e0be8043043607cc090818f004a04dc0d9807f00e207bc11f862f0e76068403e805f1b62075203ec04302fa04dc0f981b3024201fc03881ef037a18cc0c7802500f22954135807d008d01fe34480c113aa01e401740718086086c02ac17d031e009412581168087063c0be802504960064180804280a705ec0124051829640c2012c07300ea090c099802500a60144267405380e6090c01280db099d0096086822900e6006403a806700ba07bc11b8399027603c4012810b0c5e0f2c815804d029a0274107883519ea07540758104804b054c0398019073204ec0f7810d00ce0094101902b009a03ac04c88b3085a43cc07081c0804b08a403a8241048604cc03980190732076c11b81ef021a019c02e805501d602ec054808300e601d4012888309ca00641cc813b0e8201fc02980e916e60832029c07300ea009400c8399027601c47f390f31b461af41dd81510306014c5ca407f95fe01fc0fe863500e243cc40981e103062e945758b4d1746081c132405581da015421180e919362f843038112822b093c633410d822a01cc03a810d02e9093e0878c9a82eb05d47c3873d1f5505d66a989e51f29045603a81d90229050e0ba8214820f041c0a14085810a050a01bc037028500ae0158142802300440a141ff83fe050a0fdc1fb028502a605481428237046c0a1424d8b12050a00ec01d0285092e86e8142848f42ec0a14197832e050a0bfc17f028509168338142848715440a1416d82da050a0b4c169028503c6078814282a7054c0a141238246050a089c1130285090629e8142815b02b40a1423f8bf6050a11ec45d028508ee2f881428473430c0a142378a96050a11ac53f028508be1848142845b21e40a142299dde050a110c87b0285074e0e98142843b3c1c0a1421b881e050a10cd21b028508465748142841727dc0a141f5a1e2050a0f9ce6f028507be73b814283d743940a141e792c6050a0efc4930285076e769814283ab222c0a141bf90da050a0dec79f028506de86881428357418c0a14191a086050a0c7c51f028506262a18142830312e40a1417d896a050a0bdc521028505e627d814282ef12f40a1416b8ec6050a0aac75d0285053e2918142829314940a141458ed2050a09ec767028504ee3b08142826f153c0a141358a9a050a099c549028504b62a38142825715140a141258a02050a090c4fd028504560398075038a23947c4810d8286153c62b90e082170cac01080c0821304f40bb86d91f7d040e871814281cf036402780e681b3050c83180e701d6040a067c1430026148427e80d9019e10ea081cf0113ed03de39e8f8c81cf050c27e906101d621e206fc14307e61484831811b23f235dc0908cfe8027050c00287410025035e848814280bf017c0a140d39daa050a068d10b0285032e75d873d1d85031e03e8a54805f17a401785e0818b05641c940b39a2a23ca020c041028602cc062876d004a052483380791b32462a062c2f70ed902ce01284b703d501060128075004a0fa4020407d80ae299a023cfbb11ca3ec2012c1430f3e050c25a80472186438c84680c70db618bc0a480b3018a4244012863304d60f3c03e4047818a011a064c10f14a9031e0a180c7004a39ba063c143096a03140638913013e46da063c0c505ee011a062c0730032149c0a184b5029239bc83386e3018e0094039805d0aa214f406d891300ce049407b80c4818f054c0018f09027503162a880c706de133a059c5e905f200bc05940bf8bce04a40b540b3815e05ac2f040af8bd200bc44d40858ec60212052c0410e4602945338769015e39dc17e854f096a12e40b0819f0dd209ac3198e931442040c52e40af814a299c0838040814b0d0452a84f70c021d0c14d888d1ff6029413280af14aa13dc1a087430c0209944a389da815f1d0c5318d8d015d02960528637015f086c4ed40a58c6e18d452a83410e860a6c4468ffb0f621c8c48b86c7014a067c50a831713e5029648b86c7008212d40528127095202fc44540a5a0ce0102050ca35021e28da04bd083022d021627f813480ef0e1c03b407f838a23947a2407b830e029203bcf75071a3cc41c58f4080d7315c01782bc80bf166c8c7818e80b301640c085250a02034c084886d1fda028404b812b0195016606b8040806f01b401b405581d6108c02a84130d1a03a464d805901d6104c64d88e5021e01dc03984b91725016603d8fb680ab108c34680e901bd012e0258f9f1aa63eda025c9e50e7a3e2a023c09f0087036c08b402f805e07bc042858f0b22176c0238143109e010c7c18f7b1efe19cc16a40438bb616442c78593010a07bc01780470286046c1cc800900863f1c7e1812d051e1ef468787c68087053c004820b1f9a213c0118042808f02142c78f47028602140f78f330b1e046c0178591109e164c042800903de17747a78f4b025a1c0414787bd00b221d42268556805f01cc017404398fa06fc300805f0d96307a017c5910b1e02140f781430096164c004812d0f6e400c25a81e7005e0ed40a1804b0a8a010c2c8858f018a14b40f780850b26177402380550e66336c21382b909b21ddc0af8469015e))) (q (q (ReplayFast.packedGroup 6 0x5ac26b4029801e1a32003c03b023600bc0bb817d030200ec01489e51aa6001c0258f3b02c619d47b78c9b070e07bc6314007805e05dc0be8181007600a46a9817702c6056403981db000e3ab40d28eb6800f058c0af817d00ae15942b08591212e0114627817702c601cc0ed85e900ce05640af805d030205f400381e502aa07ac11a815b00a23cfa003c2e1016e101c069808504660ddc043815b000e0a143e08e66808b0ae40328cdb0089015e0bb816300e605642f38129017e16e46278045808a0b0c15f8f1e808b1e3c78b402f82ee05f40c0803b0052354c2018405021e38ac0ac80eb1d7e3b647328187165500a64f2881110d6017408d8f0107961a34074856d0ac2326c0e4802f0806043c79580291fb500ee01d817702fa039a01dc17713ca354c0c0817d001e011402b8405021e01740398ca700c200ec0b48e2901d6091a030c8111e021a42022c177001e05f40b18073008a018405a80d5021501861cc89e51aa63cec028c07716e901160bb800f00e605f4408803b846205fa002c65d02ee00ec03080510456012c0748045009e3c040028fc680c300ec115817700f6012c074804f1e020014084867700c100163a0812b000a106a03dc65d02ee0142030cf550cfa0422022cf470cf23eda01dc17700f603a401d86750ce219b46c581091b12354c09580891e7500ee0bb803b0c6601ec32e8045010619bc030807301190226027841b1e01020e0748f4500823604335804f1e020424095841a80f71974028c0730bd100ee0f3817700ba04e4028803a80c33d6433a8fba80b7013c06c404d85da0732020c0971e8900de7168d531c4d00ce0ec8e24805f100c4f28f54801f003c0ac802e801f00bc0c4800f028a1a240aa816b0d0a0104010800113e601840198117006e02ca021c0010056067a019c0410302058c0af803313e621ac05a913703e22d7417081b504d600e60cf8fe313ca3f2a019c595224618cc89a869d00660d2c05a82ad036a218a015cfe5022d00860178181001e01042fc802702d605540a28741000a008443580c5014e01741e58b5d0d3a17040a6805b02c6057c039806705c20e0c041834b026100860178181001e0104342816b02aa1a240a28741000a058c0af807300ce00ac01080390bae0acc11183b905621ba413c804c807301740af8163008217e4013816b02aa062409580430dd2066403d86e503a615cc2e888350dde022401c407b96ba170c02d83d50772021a021c07302be058c0c0868502d61a240c4812b00860234026c06700e60174159915d044605cc4f183b90b8e0c640dc87e919ad010e02e80410ba209fc02d88350dde021c0448323136500ae033807300ba057c0b181810bf2009c0b58155028a16545d891230c6644d434e86bd043e1e741a58cdf05c2038c3c9816d0705008606089e51aa63e82007c043005e06247f5807b0726003c100805b004218a42cb802b00760e1402689e50012025c054826d0fb61ee44eb40a9812e199c07b404d80420132015c043005e01ec0078021058e053402d80a9015610ac76f802a809b04ec02681a0805701cc0be815f106a33d477d80c3005606c45bd813b007d02ae021802f03123fac03d800f004218a42ca859700b602a407580730302019c0b1815f031600ac082808d2056068c747400f808600bc03d862f027a1c5c007824701da0fe4018880f0175025e39e8f36801f0334894800f00e6019c0d6808380562dea03dc043005e06247f580c700f61ffc317862d0b2e002404b85752252057c0418f4523d238bc1048a92812f01ec3178717027a00bc02181890256091c0c683f9021901ee0178043012e06240c6842b00d6060406380ab0e7a3aec03d8e6081573b0c734818701922caa04bc0c7008600bc0c480970bd2012484982a1042606040b184ab056602ac04680c19f761cf47c740ab8e2e089c0709083210d025e0638043005e06247f580970b2e08940da862920621c3c07d81e902be06040418e8723d23eec7bc845505222a7a04bc02f031204ac0af864901560c3c1a28096815700bc095815f0c9202040c480ab005e04ac0af86490102421c11340b382be109c88184d907f2420c18c80ff00da073a055d1d7044d020e39e8e85056e3892038cf910e7a3ef2023c05b21b218ba021c02f031204ac3a080050086030408585c10b8a0f242db83c503d6031c023816f030a3b648418421083a0de40c0817101de067c7de8ec71e4e21240b18f80808f010c08580c1027a01c2021c025016900be0218145027a030401780828087014c02180c70156163c44d802f0b6e030407881b3008e06dc531811d022e054486c40ab8086020e02a8041009e0f2c08880c08087014c344816b0d0a0154041804f004a027c1e58b5d0d3a0754021811704d6078c05581f7016504366738116801f016c00740e1861e07e2057c9e51c6d02a6344810b005d0276344813680ab01540ba40998242104c208868909a604b2041c17901ad01fe180814680fb05f40814071813e045a012c07d02fa063c0a98041049a06f4012807114a901f60be818f004a27ca02fc293042d015602a81c500bd01c603c810f00e6297202fc1d91f1101564728174808f063c01780af091d010e02389e50395010602080db00a901060be80f1031e010c0a88491048a17040ae81f30242) (ReplayFast.packedGroup 5 0x36640e14011803a057c1084003803a000c108816102c9000e1b8801d03020024001813d1d2e0e5410c81de800700ac00e81770026005c0018371030200940048ff9023617e4013819701fa069c0088286805717cc00e8177004a00ac17b800306e20c44051805a80570bdc00e90b303a205641ea4017800600740bb809b002e033a001c01d02ee060401280090056001c001808f1e5a04ec00786330dd2001404a80f91f9500ae11d80568053179431780b9079e38c200ec053004a00641cc813b027a0004081805680330c0400c400d82f2060406b4009801205dc029800900f227ca004c01d010a00240298001001a00a402a81ed005600dc0e280328057002400680550132021402980010bca02740ee402980a606ac40880b50ada15842de80290bca08140e280ae805306ec0078690803b002402989f2801300ac0428073025e07bc0148009010e0142004c21d001a00ac0398181000e0214097815f0012179c2d98129003a00a4079802d0d1205fa016c1ef02be104c03582b3100a01bc40b4009837e07bc04285930bd61644017858f212e00240ad841300d23f0a015c085001a00040c08a5d005600b40b48191019100b651689bf02ce13cc531843f09361d040b5814502aa04ac0c48a6d147e29bc08f80630a32045c44f88a1111e0ecc3c2916d07da11e42fc8415024e055c0489082805702140008107005500a6027808510ba00a4042885d1e0200b41e585c1003a05ec0c0800102c605640af819b043a1a7408b803921060c6418782b104d500b60a28690801b00340c0808500c200c4003816302be0174039821d01d603cc01d802d0126017c5b34031810a0004038806100ca00c486781fa80e30184042881080c301840428031009e00a404f81ff010204840414061801a01dc04480850002058c0ac81ef00c2298c08b84751fca452c374807081130034028816300e607bc043c0bd003501de0068077000e056403980eb00c2398476c824880ef0034042800102c605640f781171fca452c374819f00e301dc038400d810a014c000810300a60034040803103fd02160be82390496036c029811680ef010c03b4083809e3c0408d90610416187c0eb407b82fa05dc0c080431f023d341c380a080ef354c4f28fa280770acc01d881704ee02c2035c1bf02ee0604003817d0c6602b40ad8e8b028638ca033ccf51069019610c806b045d018603080ca80bf017c741406193ca354c75e405b845e08b40ac87f305b5015e53789bf014a29b2022c1490269006e022801a80a301046a989e51e7501166a989e51edd00ee15882b30696205a014c05b1e0200a4030402f8366)) (q (ReplayFast.packedGroup 4 0x12c1c38b79022a00140fa821523d203ac2148edf07f2019a000c3931db2003c03e80010022075c0d54011801e452c0058121000600240ce876c801f027c0a481931db2420c8a58fe50016004400980e50012031c0078081000611b402186e90122230c7a64013836608f2008c0030012002c8a5876c8017002c0298075000e01cc0af8163043204e40e380090442000c0118011024a07d44dd80470c66175c01e8fc28023000c267400b8006007c08b8149026a002c7f2914b000600d401281210006002409b81770dd2031c03d400b800600940048079002206cc09080c700163f948a586e9008600547e74011808a002e001801f022d000e00e800302b21c1a001c0170032004c00e817703020024001814f0276447c85b863304d60d1409a8121018e18bc1e78fc28007004c0058027002e004c0088003003a05dc012800901be031c01440278db627ca005c025003a004c0cf86e913e6002c01381591d8e4654735400b8026000c00581ab009243ba005c0170032004c0088003003a05dc0048e9b0016272c0078202801718bc1e7800a804f004c001801d02ee002406381230235005e0d9813d01a1004e00e817700fe01cc1cc813b003a001c0bb8025070a00240ac801323161ba401f85e91f023b1c7938fbd0b4a0132009c00319ae) (q (ReplayFast.packedGroup 3 0x29541d588990f12225c3c3888d1ff613d43a8833500b23f9447a89c31432098435890a500222824173834b000206bc09f81b5002a21cc07a831b020204646a3808a802b000403680dc8027001c0078381035201b44f9400582f60012008c009000e299c0058a55075622643c4888d1ff61d440078141144623d4072400f801e001c4df8007032a276a007c007013d0016002813280170014081400780a600160ac8001800a000c04f8001022d0016005800900a601d4039805d02fa06042f480d90042001478080e9049e329a002c00b00ea014c0be805d01b20084004800302c601cc2f4818902be060400380410036) (ReplayFast.packedGroup 2 0x6001c51f80070002003452e4001800e00040d9800b14aa08f40874001800e29b400780db0012001c533800b14aa0eac4468ffb0ea2003c7f28a6321ae004c0008a311b1a282a000c009000e05ec005800f21ae298c00284cb14ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29151 : (runProg 6 (evenMask 217) (s29151,get4 s29151 0) p29151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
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
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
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
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h20 h34 h60 h68 h76 h80 h88 h98 h103 h104 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s29151 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R Z4806 u8 8),Z1095,Z1095⟩,⟨(R u34 Z1931 34),(R (R Z5556 u60 60) u124 124),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2748,Z6683,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z221 65),Z3855,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,(R Z5076 u20 20),Z1304,Z1304⟩,⟨Z2223,Z5754,Z2223,Z2223⟩,⟨Z2864,(R Z7237 u88 88),Z2864,Z2864⟩⟩,⟨⟨Z459,Z4216,Z459,Z459⟩,⟨(R u76 Z1456 76),Z5240,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2359 109),(R Z6140 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3169,(R Z7543 u104 104),Z3169,Z3169⟩⟩,⟨⟨(R Z720 u80 80),Z4604,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1595 93),(R Z5376 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),(R (R Z6462 u88 88) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R Z7710 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1131,(R (R (R Z4835 u8 8) u60 60) u124 124),Z1131,Z1131⟩,⟨(R u103 Z2021 103),Z5601,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2777,(R (R Z6974 u88 88) u104 104),Z2777,Z2777⟩⟩,⟨⟨Z284,Z3883,Z284,Z284⟩,⟨Z1344,Z5121,Z1344,Z1344⟩,⟨Z2247,(R (R Z5815 u60 60) u124 124),Z2247,Z2247⟩,⟨(R u113 Z2939 113),Z7313,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z503,(R Z4288 u20 20),Z503,Z503⟩,⟨(R u93 Z1493 93),Z5281,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6216,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3209,(R Z7605 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4716,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5413 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),Z6500,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3427,Z7784,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1167,(R Z4857 u8 8),Z1167,Z1167⟩,⟨(R u109 Z2110 109),Z5657,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2815,Z7054,Z2815,Z2815⟩⟩,⟨⟨(R Z321 u8 8),(R Z4025 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1369,Z5159,Z1369,Z1369⟩,⟨(R u45 Z2301 45),(R (R Z5870 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2995 u124 124),(R Z7370 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z544 76),Z4380,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1510 29),(R Z5313 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2456,(R Z6354 u88 88),Z2456,Z2456⟩,⟨Z3264,(R Z7659 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z933,(R Z4766 u8 8),Z933,Z933⟩,⟨Z1799,Z5458,Z1799,Z1799⟩,⟨(R u113 Z2615 113),Z6600,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3496,(R Z7808 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3813,(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1210,(R Z4888 u8 8),Z1210,Z1210⟩,⟨Z2178,Z5719,Z2178,Z2178⟩,⟨Z2843,(R Z7137 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z343,Z4152,Z343,Z343⟩,⟨Z1410,Z5192,Z1410,Z1410⟩,⟨(R u109 Z2326 109),(R Z6072 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3043,(R Z7505 u88 88),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z607 76),Z4528,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1557 29),(R Z5342 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),(R Z6402 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3300,(R Z7681 u88 88),Z3300,Z3300⟩⟩,⟨⟨(R u68 Z1018 68),(R (R Z4784 u8 8) u20 20),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1835,(R (R Z5503 u60 60) u124 124),Z1835,Z1835⟩,⟨(R Z2675 u124 124),Z6640,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3563,Z7836,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3639,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1107,(R Z4812 u8 8),Z1107,Z1107⟩,⟨(R u34 Z1941 34),Z5573,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2756,Z6700,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1315,(R Z5084 u20 20),Z1315,Z1315⟩,⟨Z2230,Z5774,Z2230,Z2230⟩,⟨Z2877,(R Z7267 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u76 Z486 76),Z4240,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1474 29),Z5245,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2363 109),Z6150,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3181,Z7547,Z3181,Z3181⟩⟩,⟨⟨Z750,Z4618,Z750,Z750⟩,⟨Z1624,(R Z5383 u20 20),Z1624,Z1624⟩,⟨(R u49 (R u34 Z2530 34) 49),(R Z6470 u88 88),(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩,⟨Z3339,(R Z7770 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3719,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1143 u88 88),(R Z4840 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5614 u60 60) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2781,Z7003,Z2781,Z2781⟩⟩,⟨⟨Z288,(R Z3980 u8 8),Z288,Z288⟩,⟨Z1349,Z5126,Z1349,Z1349⟩,⟨(R (R Z2266 u12 12) u60 60),Z5848,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2953,(R Z7324 u104 104),Z2953,Z2953⟩⟩,⟨⟨Z528,Z4314,Z528,Z528⟩,⟨(R u93 Z1497 93),Z5294,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),(R Z6248 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3229,Z7614,Z3229,Z3229⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4732,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u34 Z1729 34),Z5425,(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R u49 Z2587 49),Z6516,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3452,Z7794,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1187,(R Z4862 u8 8),Z1187,Z1187⟩,⟨(R u109 Z2128 109),Z5666,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2822,Z7086,Z2822,Z2822⟩⟩,⟨⟨Z328,(R (R (R Z4037 u8 8) u60 60) u124 124),Z328,Z328⟩,⟨Z1383,(R (R Z5175 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u109 Z2314 109),Z6030,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3011,Z7377,Z3011,Z3011⟩⟩,⟨⟨(R u76 Z548 76),Z4402,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1530 93),(R Z5320 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6370 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3272,(R (R Z7663 u88 88) u104 104),Z3272,Z3272⟩⟩,⟨⟨(R Z958 u20 20),(R Z4770 u8 8),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u103 Z1810 103),Z5464,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2628,(R Z6608 u104 104),Z2628,Z2628⟩,⟨Z3503,(R Z7812 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3822,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z4899 u8 8),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R Z2187 u98 98),(R (R Z5735 u60 60) u124 124),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2850,(R Z7146 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z347,Z4176,Z347,Z347⟩,⟨Z1414,(R Z5198 u20 20),Z1414,Z1414⟩,⟨(R u45 Z2331 45),Z6080,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3048 u124 124),Z7515,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4548,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),(R Z5352 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),(R Z6420 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3310,(R Z7687 u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u68 Z1029 68),(R (R Z4788 u8 8) u20 20),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u68 Z1864 68),Z5508,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2679 u124 124),Z6656,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3581,Z7849,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z4819 u8 8),Z1114,Z1114⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5584 u60 60) u124 124),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2764,Z6918,Z2764,Z2764⟩⟩,⟨⟨(R Z268 u8 8),Z3875,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1323,Z5096,Z1323,Z1323⟩,⟨Z2237,(R (R Z5786 u60 60) u124 124),Z2237,Z2237⟩,⟨(R (R Z2891 u88 88) u104 104),Z7285,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z492,(R Z4254 u20 20),Z492,Z492⟩,⟨(R u93 Z1485 93),Z5262,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,Z6168,Z2382,Z2382⟩,⟨Z3196,Z7559,Z3196,Z3196⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4684 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5389 u20 20),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),(R Z6478 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3382,(R Z7774 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3726,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1147 u88 88),(R Z4848 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2029 103),(R (R Z5635 u60 60) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2785,(R Z7011 u104 104),Z2785,Z2785⟩⟩,⟨⟨Z293,(R Z3992 u8 8),Z293,Z293⟩,⟨Z1356,Z5141,Z1356,Z1356⟩,⟨(R u76 Z2272 76),Z5858,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z2972 u60 60),(R Z7336 u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z533 u12 12),Z4332,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1502 29),Z5299,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),(R Z6264 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3237,(R Z7634 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R Z906 u20 20),(R Z4754 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5436,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2591 49),Z6574,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3460,(R Z7800 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1195 u88 88),(R Z4869 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u34 Z2151 34),(R (R Z5690 u60 60) u124 124),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u103 Z2829 103),Z7091,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z332,(R Z4048 u8 8),Z332,Z332⟩,⟨Z1394,(R (R Z5180 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u109 Z2318 109),Z6048,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3019,Z7492,Z3019,Z3019⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4432,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u93 Z1534 93),(R Z5328 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6380,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3279,(R Z7669 u88 88),Z3279,Z3279⟩⟩,⟨⟨Z967,(R Z4775 u8 8),Z967,Z967⟩,⟨(R u34 Z1820 34),Z5477,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6616 u104 104),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3528,Z7820,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3827,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u29 Z1255 29),(R Z4903 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2198,(R (R Z5740 u60 60) u124 124),Z2198,Z2198⟩,⟨Z2854,Z7174,Z2854,Z2854⟩⟩,⟨⟨(R u1 Z408 1),Z4188,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1440,Z5213,Z1440,Z1440⟩,⟨(R u45 Z2335 45),Z6088,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3105,(R Z7531 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4564,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),(R Z5361 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),Z6428,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3315 u124 124),Z7700,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R Z1037 u88 88),(R (R Z4794 u8 8) u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z1880 45),(R (R Z5529 u60 60) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2708 113),Z6668,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1119,(R Z4825 u8 8),Z1119,Z1119⟩,⟨(R (R Z1976 u98 98) u104 104),Z5591,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2773,(R Z6951 u104 104),Z2773,Z2773⟩⟩,⟨⟨Z276,Z3879,Z276,Z276⟩,⟨Z1336,(R (R Z5112 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2241,Z5800,Z2241,Z2241⟩,⟨(R u113 Z2927 113),(R Z7308 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4276 u20 20),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1489 93),Z5271,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),Z6198,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3205,(R Z7597 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4700 u60 60) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5404 u20 20),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R Z6486 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3413,Z7778,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1154,(R Z4853 u8 8),Z1154,Z1154⟩,⟨Z2047,(R (R Z5650 u60 60) u124 124),Z2047,Z2047⟩,⟨Z2802,Z7017,Z2802,Z2802⟩⟩,⟨⟨Z297,(R Z4008 u8 8),Z297,Z297⟩,⟨Z1360,Z5147,Z1360,Z1360⟩,⟨(R u76 Z2281 76),(R (R Z5863 u60 60) u124 124),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z2990,Z7346,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4360 u60 60) u124 124),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1506 29),(R (R Z5307 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2452,Z6280,Z2452,Z2452⟩,⟨Z3258,(R Z7653 u88 88),Z3258,Z3258⟩⟩,⟨⟨Z926,(R Z4761 u8 8),Z926,Z926⟩,⟨(R (R Z1788 u33 33) u39 39),Z5443,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2605 113),Z6582,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3489,(R Z7804 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3797,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1199 u88 88),(R Z4875 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2165,(R (R Z5702 u60 60) u124 124),Z2165,Z2165⟩,⟨(R u103 Z2833 103),(R (R Z7110 u88 88) u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 Z336 103),Z4132,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1406,Z5188,Z1406,Z1406⟩,⟨(R u109 Z2322 109),Z6058,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3024 u60 60),Z7499,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),Z4470,(R u76 (R u68 Z600 68) 76),(R u76 (R u68 Z600 68) 76)⟩,⟨Z1553,(R (R (R Z5337 u20 20) u60 60) u124 124),Z1553,Z1553⟩,⟨(R u49 Z2496 49),Z6388,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3293,(R Z7675 u88 88),Z3293,Z3293⟩⟩,⟨⟨Z985,(R Z4780 u8 8),Z985,Z985⟩,⟨Z1826,(R (R Z5491 u60 60) u124 124),Z1826,Z1826⟩,⟨Z2661,(R Z6628 u104 104),Z2661,Z2661⟩,⟨Z3545,Z7831,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3850,(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨(R u93 Z1287 93),Z5069,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2212,(R (R Z5747 u60 60) u124 124),Z2212,Z2212⟩,⟨Z2858,Z7208,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z441 65),Z4198,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1447 76),Z5231,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2339 45),Z6114,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7539 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z714,(R (R Z4580 u60 60) u124 124),Z714,Z714⟩,⟨(R u93 Z1591 93),(R Z5369 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),Z6448,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3321,(R Z7706 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4800 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5536,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2734,Z6677,Z2734,Z2734⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1098,(R Z4809 u8 8),Z1098,Z1098⟩,⟨(R u34 Z1936 34),Z5568,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2749,Z6684,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z226 65),Z3856,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,(R Z5077 u20 20),Z1307,Z1307⟩,⟨Z2224,(R (R Z5758 u60 60) u124 124),Z2224,Z2224⟩,⟨Z2867,(R Z7240 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z478,Z4220,Z478,Z478⟩,⟨(R Z1461 u124 124),Z5241,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2360 109),Z6142,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3176,(R Z7544 u104 104),Z3176,Z3176⟩⟩,⟨⟨(R Z721 u80 80),Z4608,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1604,(R Z5377 u20 20),Z1604,Z1604⟩,⟨(R u49 (R u34 Z2525 34) 49),(R (R Z6464 u88 88) u104 104),(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩,⟨Z3328,(R Z7711 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨Z1139,(R Z4837 u8 8),Z1139,Z1139⟩,⟨(R u103 Z2022 103),Z5602,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2778,(R Z6984 u104 104),Z2778,Z2778⟩⟩,⟨⟨Z285,Z3884,Z285,Z285⟩,⟨Z1345,Z5123,Z1345,Z1345⟩,⟨Z2253,Z5816,Z2253,Z2253⟩,⟨Z2942,Z7314,Z2942,Z2942⟩⟩,⟨⟨Z504,(R Z4297 u20 20),Z504,Z504⟩,⟨(R u93 Z1494 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),Z6232,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3211,(R Z7607 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4720,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u34 Z1723 34),(R (R (R Z5415 u20 20) u60 60) u124 124),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u49 Z2578 49),(R Z6502 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3428,Z7785,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1170,(R Z4858 u8 8),Z1170,Z1170⟩,⟨(R u109 Z2115 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2816 103),Z7082,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4028 u8 8),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1370,(R (R Z5162 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u45 Z2303 45),Z5871,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2996 u124 124),(R Z7371 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z545 76),Z4384,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1527 93),(R Z5315 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2467,(R Z6356 u88 88),Z2467,Z2467⟩,⟨Z3266,(R (R Z7660 u88 88) u104 104),Z3266,Z3266⟩⟩,⟨⟨Z934,(R Z4767 u8 8),Z934,Z934⟩,⟨Z1800,Z5460,Z1800,Z1800⟩,⟨(R u113 Z2616 113),(R Z6602 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3498,(R Z7809 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3816,(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1216,(R (R (R Z4891 u8 8) u60 60) u124 124),Z1216,Z1216⟩,⟨(R Z2183 u98 98),(R (R Z5722 u60 60) u124 124),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2844,Z7138,Z2844,Z2844⟩⟩,⟨⟨(R u103 Z344 103),Z4156,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1411,(R Z5193 u20 20),Z1411,Z1411⟩,⟨(R u109 Z2328 109),Z6074,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3044,(R Z7506 u88 88),Z3044,Z3044⟩⟩,⟨⟨(R u76 (R u68 Z611 68) 76),Z4536,(R u76 (R u68 Z611 68) 76),(R u76 (R u68 Z611 68) 76)⟩,⟨(R u29 Z1564 29),(R Z5345 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),(R Z6404 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3304,(R Z7684 u88 88),Z3304,Z3304⟩⟩,⟨⟨(R u68 Z1023 68),(R (R Z4785 u8 8) u20 20),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1852,Z5505,Z1852,Z1852⟩,⟨(R Z2676 u124 124),Z6644,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3566,Z7840,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3641,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1108,(R Z4814 u8 8),Z1108,Z1108⟩,⟨(R u34 Z1943 34),(R (R Z5574 u60 60) u124 124),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2757,Z6708,Z2757,Z2757⟩⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨Z1316,(R (R (R Z5085 u20 20) u60 60) u124 124),Z1316,Z1316⟩,⟨Z2233,(R (R Z5776 u60 60) u124 124),Z2233,Z2233⟩,⟨(R Z2887 u104 104),(R Z7269 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4244 u60 60) u124 124),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1477 29),Z5248,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2364 109),Z6152,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3182,Z7548,Z3182,Z3182⟩⟩,⟨⟨(R Z771 u80 80),Z4652,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u16 Z1625 16),(R Z5386 u20 20),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2531 49),(R Z6472 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3372,(R Z7771 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1144 u88 88),(R Z4842 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5621,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2782,Z7004,Z2782,Z2782⟩⟩,⟨⟨Z289,(R Z3984 u8 8),Z289,Z289⟩,⟨Z1353,Z5131,Z1353,Z1353⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z5850 u60 60) u124 124),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2965,Z7325,Z2965,Z2965⟩⟩,⟨⟨Z529,Z4316,Z529,Z529⟩,⟨(R u93 Z1498 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2421 109),Z6252,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3233,Z7618,Z3233,Z3233⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4751 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u34 Z1730 34),(R (R Z5428 u60 60) u124 124),(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u49 Z2588 49),Z6532,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3455,(R Z7797 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3765,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1190,(R Z4863 u8 8),Z1190,Z1190⟩,⟨Z2133,Z5667,Z2133,Z2133⟩,⟨(R u103 Z2823 103),(R Z7087 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z329,(R (R (R Z4038 u8 8) u60 60) u124 124),Z329,Z329⟩,⟨Z1386,Z5176,Z1386,Z1386⟩,⟨(R u109 Z2315 109),Z6034,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3012,Z7386,Z3012,Z3012⟩⟩,⟨⟨Z555,Z4406,Z555,Z555⟩,⟨(R u93 Z1531 93),(R Z5323 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2484 u80 80),(R Z6372 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3273,(R (R Z7664 u88 88) u104 104),Z3273,Z3273⟩⟩,⟨⟨(R Z959 u20 20),(R Z4772 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1815,(R (R Z5470 u60 60) u124 124),Z1815,Z1815⟩,⟨(R Z2649 u60 60),(R Z6610 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3505,(R Z7815 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3823,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z4900 u8 8),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z2188 u98 98),Z5736,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2851,(R Z7150 u104 104),Z2851,Z2851⟩⟩,⟨⟨(R u68 Z380 68),(R (R Z4177 u60 60) u124 124),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z5205 u20 20) u60 60) u124 124),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2332 45),Z6082,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3049 u124 124),Z7516,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4552,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1568 29),(R Z5353 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),Z6422,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3311 u124 124),(R Z7697 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z1030,(R (R Z4789 u8 8) u20 20),Z1030,Z1030⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z5518 u60 60) u124 124),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R Z2680 u124 124),Z6658,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1116,(R Z4822 u8 8),Z1116,Z1116⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5585 u60 60) u124 124),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2768,Z6946,Z2768,Z2768⟩⟩,⟨⟨(R Z269 u8 8),Z3876,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1327,(R (R Z5099 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2238,(R (R Z5787 u60 60) u124 124),Z2238,Z2238⟩,⟨(R (R Z2892 u88 88) u104 104),Z7290,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4256 u20 20),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1486 93),Z5264,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),Z6180,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3197,(R (R Z7570 u88 88) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z776,Z4694,Z776,Z776⟩,⟨(R Z1654 u88 88),(R Z5399 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2552 113),(R Z6480 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3385,(R Z7775 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3729,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1148,(R Z4849 u8 8),Z1148,Z1148⟩,⟨Z2041,(R (R Z5640 u60 60) u124 124),Z2041,Z2041⟩,⟨Z2786,(R Z7013 u104 104),Z2786,Z2786⟩⟩,⟨⟨Z294,(R Z3994 u8 8),Z294,Z294⟩,⟨Z1357,Z5142,Z1357,Z1357⟩,⟨Z2273,Z5859,Z2273,Z2273⟩,⟨Z2978,(R Z7337 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R Z534 u12 12),Z4334,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1503 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,Z6270,Z2435,Z2435⟩,⟨Z3242,(R (R Z7635 u88 88) u104 104),Z3242,Z3242⟩⟩,⟨⟨(R Z907 u20 20),(R Z4757 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5439,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2602 113),Z6576,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3462,(R Z7801 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1196 u88 88),(R Z4872 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2152,Z5694,Z2152,Z2152⟩,⟨(R u103 Z2830 103),Z7092,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z333 103),Z4124,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1395,Z5181,Z1395,Z1395⟩,⟨(R u109 Z2319 109),Z6050,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3021 u60 60),(R Z7493 u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u76 Z594 76),Z4436,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1535 93),(R Z5330 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),Z6382,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3280,(R Z7671 u88 88),Z3280,Z3280⟩⟩,⟨⟨Z970,(R Z4777 u8 8),Z970,Z970⟩,⟨(R u34 Z1821 34),(R (R Z5478 u60 60) u124 124),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6620 u104 104),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3531,Z7821,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),Z3830,(R u76 (R u68 Z184 68) 76),(R u76 (R u68 Z184 68) 76)⟩,⟨(R u29 Z1260 29),Z5060,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2199,Z5741,Z2199,Z2199⟩,⟨Z2855,(R Z7176 u88 88),Z2855,Z2855⟩⟩,⟨⟨Z429,(R Z4190 u20 20),Z429,Z429⟩,⟨(R u76 Z1442 76),Z5218,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2336 45),Z6092,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7532,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4568,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),(R Z5363 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),Z6430,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3316 u124 124),Z7703,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z1042,(R (R (R (R Z4796 u8 8) u20 20) u60 60) u124 124),Z1042,Z1042⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5530,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2714 113),Z6672,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3677,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1120,(R Z4827 u8 8),Z1120,Z1120⟩,⟨(R u103 Z2015 103),(R (R Z5595 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2774,Z6952,Z2774,Z2774⟩⟩,⟨⟨Z277,Z3880,Z277,Z277⟩,⟨Z1341,Z5115,Z1341,Z1341⟩,⟨Z2242,(R (R Z5811 u60 60) u124 124),Z2242,Z2242⟩,⟨(R u113 Z2928 113),Z7309,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4277 u20 20),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1490 93),Z5272,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),(R Z6202 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3206,Z7598,Z3206,Z3206⟩⟩,⟨⟨(R u16 Z793 16),Z4704,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5405 u20 20) u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2574 u98 98),(R Z6488 u88 88),(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3417,Z7779,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1155,(R Z4854 u8 8),Z1155,Z1155⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5651 u60 60) u124 124),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2805,Z7022,Z2805,Z2805⟩⟩,⟨⟨Z298,(R Z4012 u8 8),Z298,Z298⟩,⟨Z1362,Z5148,Z1362,Z1362⟩,⟨(R u76 Z2283 76),(R (R Z5866 u60 60) u124 124),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z2991,(R Z7362 u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z541 76),Z4364,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1507 29),Z5308,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u16 Z2453 16),Z6292,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3260,(R Z7654 u88 88),Z3260,Z3260⟩⟩,⟨⟨Z927,(R Z4763 u8 8),Z927,Z927⟩,⟨(R Z1789 u33 33),(R (R Z5451 u60 60) u124 124),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2612 113),Z6584,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3491,(R Z7805 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1200,(R Z4885 u8 8),Z1200,Z1200⟩,⟨Z2166,(R (R Z5705 u60 60) u124 124),Z2166,Z2166⟩,⟨Z2835,(R Z7111 u88 88),Z2835,Z2835⟩⟩,⟨⟨Z340,Z4134,Z340,Z340⟩,⟨Z1407,Z5189,Z1407,Z1407⟩,⟨(R u109 Z2323 109),Z6066,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3037,(R Z7501 u88 88),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z601 76),Z4476,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1554 29),(R Z5339 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2499 49),Z6392,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3294,(R Z7677 u88 88),Z3294,Z3294⟩⟩,⟨⟨Z986,(R (R (R Z4781 u8 8) u60 60) u124 124),Z986,Z986⟩,⟨(R u34 Z1829 34),Z5492,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨Z2667,Z6630,Z2667,Z2667⟩,⟨Z3546,Z7833,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z190 68),Z3852,(R u68 Z190 68),(R u68 Z190 68)⟩,⟨(R u93 Z1292 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2215,Z5748,Z2215,Z2215⟩,⟨Z2859,Z7209,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z447 65),Z4200,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1450,(R (R Z5232 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u109 Z2356 109),Z6118,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7540 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z715,Z4584,Z715,Z715⟩,⟨(R u93 Z1592 93),(R (R (R Z5370 u20 20) u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),(R Z6450 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3323,(R Z7707 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4802 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,(R (R Z5539 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2736,Z6680,Z2736,Z2736⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1101,(R (R (R Z4810 u8 8) u60 60) u124 124),Z1101,Z1101⟩,⟨(R u34 Z1937 34),(R (R Z5569 u60 60) u124 124),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2750,Z6688,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),Z3857,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1309,(R Z5078 u20 20),Z1309,Z1309⟩,⟨Z2225,Z5760,Z2225,Z2225⟩,⟨Z2868,(R Z7257 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R Z481 u12 12),Z4232,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1469 29),Z5243,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2361 109),Z6146,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3179,(R Z7545 u104 104),Z3179,Z3179⟩⟩,⟨⟨Z724,(R (R Z4612 u60 60) u124 124),Z724,Z724⟩,⟨Z1606,(R Z5378 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R Z6466 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3333,Z7725,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1140,(R Z4838 u8 8),Z1140,Z1140⟩,⟨(R u103 Z2023 103),(R (R Z5605 u60 60) u124 124),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2779,(R Z7001 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z286,Z3885,Z286,Z286⟩,⟨Z1347,(R (R Z5124 u60 60) u124 124),Z1347,Z1347⟩,⟨(R Z2264 u12 12),(R (R Z5840 u60 60) u124 124),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2946,Z7316,Z2946,Z2946⟩⟩,⟨⟨Z510,(R (R (R Z4302 u20 20) u60 60) u124 124),Z510,Z510⟩,⟨(R u93 Z1495 93),Z5283,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),Z6240,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3216,(R Z7609 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4724 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u34 Z1725 34),(R (R (R Z5416 u20 20) u60 60) u124 124),(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u49 Z2579 49),(R Z6504 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3430,Z7788,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1172,(R Z4859 u8 8),Z1172,Z1172⟩,⟨(R u109 Z2116 109),Z5661,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2819 103),(R Z7083 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4034 u8 8),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1380,Z5172,Z1380,Z1380⟩,⟨(R u45 Z2312 45),(R (R Z5872 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2998 u124 124),(R Z7372 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z546 76),Z4386,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1528 93),(R Z5317 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2473,Z6366,Z2473,Z2473⟩,⟨Z3267,(R (R Z7661 u88 88) u104 104),Z3267,Z3267⟩⟩,⟨⟨Z936,(R (R Z4768 u8 8) u20 20),Z936,Z936⟩,⟨(R u103 Z1808 103),(R (R Z5461 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2617 113),(R Z6604 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3500,(R Z7810 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3820,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R (R Z4895 u8 8) u60 60) u124 124),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R Z2184 u98 98),Z5732,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2846,Z7140,Z2846,Z2846⟩⟩,⟨⟨(R u103 Z345 103),Z4168,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1412,(R Z5194 u20 20),Z1412,Z1412⟩,⟨Z2329,Z6076,Z2329,Z2329⟩,⟨(R Z3046 u124 124),Z7513,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4540,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1565 29),(R Z5348 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),Z6416,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3305,(R Z7685 u88 88),Z3305,Z3305⟩⟩,⟨⟨Z1024,(R (R Z4786 u8 8) u20 20),Z1024,Z1024⟩,⟨(R u68 Z1853 68),(R (R Z5506 u60 60) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2677,Z6652,Z2677,Z2677⟩,⟨Z3575,Z7844,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1109,(R Z4815 u8 8),Z1109,Z1109⟩,⟨Z1948,Z5575,Z1948,Z1948⟩,⟨Z2762,Z6712,Z2762,Z2762⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨Z1321,(R Z5086 u20 20),Z1321,Z1321⟩,⟨Z2235,Z5779,Z2235,Z2235⟩,⟨(R (R Z2889 u88 88) u104 104),Z7273,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z489 76),Z4248,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1483 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2365 109),Z6154,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3183,Z7550,Z3183,Z3183⟩⟩,⟨⟨(R Z772 u80 80),Z4660,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u16 Z1626 16),(R (R (R Z5387 u20 20) u60 60) u124 124),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 (R u34 Z2532 34) 49),(R Z6474 u88 88),(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩,⟨Z3373,(R Z7772 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3724,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1145 u88 88),(R (R (R Z4846 u8 8) u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5622 u60 60) u124 124),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2783,(R Z7009 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z290,(R (R Z3988 u8 8) u20 20),Z290,Z290⟩,⟨Z1354,(R (R Z5135 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2269,(R (R Z5851 u60 60) u124 124),Z2269,Z2269⟩,⟨(R Z2969 u60 60),(R Z7334 u88 88),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z530,Z4320,Z530,Z530⟩,⟨(R u93 Z1499 93),Z5296,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6260,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3234,Z7625,Z3234,Z3234⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4752 u8 8) u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5432,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u49 Z2589 49),(R Z6570 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3456,(R Z7798 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3767,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1192,(R Z4864 u8 8),Z1192,Z1192⟩,⟨Z2136,(R (R Z5669 u60 60) u124 124),Z2136,Z2136⟩,⟨(R u103 Z2827 103),Z7088,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z330 103),(R (R (R Z4040 u8 8) u60 60) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1388,Z5177,Z1388,Z1388⟩,⟨(R u109 Z2316 109),Z6036,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3016,Z7390,Z3016,Z3016⟩⟩,⟨⟨Z557,Z4420,Z557,Z557⟩,⟨(R u93 Z1532 93),(R (R (R Z5324 u20 20) u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6376,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3274,(R (R Z7665 u88 88) u104 104),Z3274,Z3274⟩⟩,⟨⟨(R Z960 u20 20),(R Z4773 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1818,Z5474,Z1818,Z1818⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z6612 u104 104),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3506,(R Z7816 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3825,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R (R Z4901 u8 8) u60 60) u124 124),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2189,Z5737,Z2189,Z2189⟩,⟨Z2852,Z7154,Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4180 u60 60) u124 124),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5208,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2333 45),Z6084,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3050 u124 124),Z7518,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4554,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1569 29),(R Z5357 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2512 113),Z6424,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3312 u124 124),Z7698,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u68 Z1031 68),(R (R Z4790 u8 8) u20 20),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1871,Z5521,Z1871,Z1871⟩,⟨(R u49 Z2682 49),Z6660,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1117,(R (R (R Z4823 u8 8) u60 60) u124 124),Z1117,Z1117⟩,⟨(R Z1974 u104 104),Z5586,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2771,Z6948,Z2771,Z2771⟩⟩,⟨⟨(R Z270 u8 8),Z3877,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1330,Z5108,Z1330,Z1330⟩,⟨Z2239,Z5798,Z2239,Z2239⟩,⟨(R u49 Z2895 49),Z7291,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4258 u20 20),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1487 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),(R Z6186 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3198,(R Z7571 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u16 Z780 16),Z4696,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1655 u80 80),(R (R (R Z5400 u20 20) u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2553 113),(R Z6482 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3386,Z7776,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3730,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1149,(R Z4850 u8 8),Z1149,Z1149⟩,⟨Z2042,(R (R Z5647 u60 60) u124 124),Z2042,Z2042⟩,⟨Z2787,(R Z7015 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z295,(R Z3996 u8 8),Z295,Z295⟩,⟨Z1358,(R (R Z5145 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u76 Z2275 76),(R (R Z5860 u60 60) u124 124),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z2979,(R Z7341 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R Z536 u12 12),Z4336,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1504 29),Z5301,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u16 Z2442 16),Z6272,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3245,(R Z7642 u88 88),Z3245,Z3245⟩⟩,⟨⟨Z920,(R Z4758 u8 8),Z920,Z920⟩,⟨Z1765,(R (R Z5440 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z6578,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3469,(R Z7802 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z4873 u8 8) u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u34 Z2156 34),(R (R Z5695 u60 60) u124 124),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2831,Z7093,Z2831,Z2831⟩⟩,⟨⟨Z334,(R Z4126 u20 20),Z334,Z334⟩,⟨Z1401,(R (R Z5184 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u109 Z2320 109),Z6052,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3022 u60 60),Z7494,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u76 Z595 76),Z4456,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1536 93),(R Z5331 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2491 49),Z6384,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3284,(R Z7673 u88 88),Z3284,Z3284⟩⟩,⟨⟨Z971,(R Z4778 u8 8),Z971,Z971⟩,⟨Z1823,Z5480,Z1823,Z1823⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6624 u104 104),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3533,Z7824,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z3847,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨(R u93 Z1281 93),Z5066,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,Z5742,Z2209,Z2209⟩,⟨Z2856,Z7206,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z434 65),(R Z4192 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1444,(R (R Z5219 u60 60) u124 124),Z1444,Z1444⟩,⟨(R u45 Z2337 45),Z6094,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7533,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z682 16),Z4576,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1583 93),(R Z5364 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2516 113),Z6432,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3318,Z7704,Z3318,Z3318⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4798 u8 8) u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),Z5532,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z6674,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3689,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1121,(R Z4829 u8 8),Z1121,Z1121⟩,⟨(R u103 Z2016 103),Z5598,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2775,Z6953,Z2775,Z2775⟩⟩,⟨⟨Z281,Z3881,Z281,Z281⟩,⟨Z1342,Z5117,Z1342,Z1342⟩,⟨Z2243,Z5813,Z2243,Z2243⟩,⟨(R u113 Z2933 113),Z7311,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4278 u20 20),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1491 93),Z5273,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2398 45),(R Z6204 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3207,Z7600,Z3207,Z3207⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),Z4708,(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5409 u20 20) u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,(R Z6490 u88 88),Z2575,Z2575⟩,⟨Z3422,Z7781,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3738,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1158,(R Z4855 u8 8),Z1158,Z1158⟩,⟨(R (R Z2055 u8 8) u39 39),Z5654,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2810 u39 39),Z7029,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z299,(R Z4016 u8 8),Z299,Z299⟩,⟨Z1363,(R (R Z5154 u60 60) u124 124),Z1363,Z1363⟩,⟨(R u76 Z2286 76),(R (R Z5867 u60 60) u124 124),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z2993 u124 124),Z7364,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z542 76),Z4368,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1508 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u16 Z2454 16),Z6350,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3261,(R Z7655 u88 88),Z3261,Z3261⟩⟩,⟨⟨Z930,(R Z4764 u8 8),Z930,Z930⟩,⟨(R (R Z1791 u33 33) u39 39),Z5455,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2613 113),Z6588,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3493,(R Z7806 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z3800,(R u76 (R u68 Z172 68) 76),(R u76 (R u68 Z172 68) 76)⟩,⟨Z1203,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1203,Z1203⟩,⟨Z2174,(R (R Z5706 u60 60) u124 124),Z2174,Z2174⟩,⟨Z2840,Z7121,Z2840,Z2840⟩⟩,⟨⟨(R u103 Z341 103),Z4136,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1408,(R (R Z5190 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u109 Z2324 109),Z6068,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3038,(R Z7503 u88 88),Z3038,Z3038⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R (R Z4504 u60 60) u124 124),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨(R u29 Z1555 29),(R Z5340 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2503 49),Z6396,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3298,(R Z7678 u88 88),Z3298,Z3298⟩⟩,⟨⟨Z988,(R Z4782 u8 8),Z988,Z988⟩,⟨(R u34 Z1830 34),(R (R Z5496 u60 60) u124 124),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2670,Z6632,Z2670,Z2670⟩,⟨Z3547,Z7834,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z194,Z3853,Z194,Z194⟩,⟨(R u93 Z1293 93),Z5071,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2217,(R (R Z5750 u60 60) u124 124),Z2217,Z2217⟩,⟨Z2860,(R Z7229 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z452 65),Z4212,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1451 76),Z5236,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2357 109),Z6136,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7541 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z718 u80 80),Z4588,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1593 93),(R Z5373 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,(R Z6458 u88 88),Z2522,Z2522⟩,⟨Z3324,(R Z7708 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4803 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u34 Z1925 34),Z5542,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2742,Z6681,Z2742,Z2742⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1106,(R Z4811 u8 8),Z1106,Z1106⟩,⟨Z1940,Z5570,Z1940,Z1940⟩,⟨Z2754,Z6696,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1311,(R Z5082 u20 20),Z1311,Z1311⟩,⟨Z2229,(R (R Z5771 u60 60) u124 124),Z2229,Z2229⟩,⟨Z2871,(R Z7266 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z483 u12 12),Z4236,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1470 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2362 109),Z6148,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3180,Z7546,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z729 16),Z4616,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u16 Z1623 16),(R (R (R Z5379 u20 20) u60 60) u124 124),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 (R u34 Z2528 34) 49),(R Z6468 u88 88),(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩,⟨Z3337,(R Z7769 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1142 u88 88),(R Z4839 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5612,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2780,Z7002,Z2780,Z2780⟩⟩,⟨⟨Z287,Z3886,Z287,Z287⟩,⟨Z1348,Z5125,Z1348,Z1348⟩,⟨(R (R Z2265 u12 12) u60 60),(R (R Z5847 u60 60) u124 124),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z2952,Z7318,Z2952,Z2952⟩⟩,⟨⟨Z512,(R (R (R Z4304 u20 20) u60 60) u124 124),Z512,Z512⟩,⟨(R u93 Z1496 93),Z5292,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6246 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3228,(R Z7610 u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4728 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u34 Z1726 34),(R Z5417 u20 20),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u49 Z2586 49),Z6512,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3451,Z7789,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,(R Z4861 u8 8),Z1186,Z1186⟩,⟨(R u109 Z2122 109),Z5662,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2821 103),Z7084,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4036 u8 8),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1382,Z5174,Z1382,Z1382⟩,⟨(R u109 Z2313 109),(R Z5922 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,(R Z7375 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z547 76),Z4388,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1529 93),(R Z5318 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2482 u104 104),Z6368,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3268,(R (R Z7662 u88 88) u104 104),Z3268,Z3268⟩⟩,⟨⟨(R Z957 u20 20),(R Z4769 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1809 103),Z5462,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2626,(R Z6606 u104 104),Z2626,Z2626⟩,⟨Z3501,(R Z7811 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3821,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨(R Z1223 u20 20),(R (R (R Z4898 u8 8) u60 60) u124 124),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z2186 u98 98),Z5734,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2847,Z7142,Z2847,Z2847⟩⟩,⟨⟨(R u103 Z346 103),Z4172,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1413,(R Z5197 u20 20),Z1413,Z1413⟩,⟨(R u45 Z2330 45),Z6078,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3047 u124 124),(R Z7514 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4544 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1566 29),(R (R (R Z5349 u20 20) u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2509 113),(R Z6418 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3306,(R Z7686 u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u68 Z1025 68),(R (R Z4787 u8 8) u20 20),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u68 Z1854 68),(R (R Z5507 u60 60) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2678 u124 124),Z6654,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3579,Z7846,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1111,(R Z4817 u8 8),Z1111,Z1111⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5581 u60 60) u124 124),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2763,Z6887,Z2763,Z2763⟩⟩,⟨⟨Z267,Z3874,Z267,Z267⟩,⟨Z1322,Z5095,Z1322,Z1322⟩,⟨Z2236,(R (R Z5783 u60 60) u124 124),Z2236,Z2236⟩,⟨(R (R Z2890 u88 88) u104 104),Z7280,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z491,(R Z4253 u20 20),Z491,Z491⟩,⟨(R u93 Z1484 93),Z5261,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2381,Z6156,Z2381,Z2381⟩,⟨Z3195,Z7553,Z3195,Z3195⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4664 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1628,(R Z5388 u20 20),Z1628,Z1628⟩,⟨(R u113 Z2549 113),(R Z6476 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3375,(R Z7773 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3725,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1146,(R Z4847 u8 8),Z1146,Z1146⟩,⟨(R (R u103 Z2028 103) u104 104),Z5623,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2784,(R Z7010 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z291,(R Z3990 u8 8),Z291,Z291⟩,⟨Z1355,Z5139,Z1355,Z1355⟩,⟨Z2270,(R (R Z5857 u60 60) u124 124),Z2270,Z2270⟩,⟨(R Z2970 u60 60),(R (R Z7335 u88 88) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z531,Z4328,Z531,Z531⟩,⟨(R u29 Z1501 29),Z5297,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6262 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3235,Z7630,Z3235,Z3235⟩⟩,⟨⟨Z883,(R Z4753 u8 8),Z883,Z883⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5434,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2590 49),(R Z6572 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3458,(R Z7799 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3773,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1193,(R (R (R Z4865 u8 8) u60 60) u124 124),Z1193,Z1193⟩,⟨(R u34 Z2150 34),(R (R Z5677 u60 60) u124 124),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2828,Z7089,Z2828,Z2828⟩⟩,⟨⟨Z331,(R Z4044 u8 8),Z331,Z331⟩,⟨Z1390,Z5179,Z1390,Z1390⟩,⟨(R u109 Z2317 109),Z6046,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3018,Z7490,Z3018,Z3018⟩⟩,⟨⟨Z564,Z4428,Z564,Z564⟩,⟨(R u93 Z1533 93),(R Z5325 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6378,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3278,(R (R Z7666 u88 88) u104 104),Z3278,Z3278⟩⟩,⟨⟨Z962,(R Z4774 u8 8),Z962,Z962⟩,⟨(R u34 Z1819 34),Z5475,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R Z2651 u20 20),(R Z6614 u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3527,(R Z7817 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3826,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1254,(R (R (R Z4902 u8 8) u60 60) u124 124),Z1254,Z1254⟩,⟨Z2197,Z5739,Z2197,Z2197⟩,⟨Z2853,Z7165,Z2853,Z2853⟩⟩,⟨⟨Z406,Z4184,Z406,Z406⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5211,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2334 45),Z6086,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3051,Z7520,Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4556,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),(R (R (R Z5360 u20 20) u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),Z6426,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3313 u124 124),Z7699,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u68 Z1035 68),(R (R Z4792 u8 8) u20 20),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u45 Z1879 45),Z5526,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2693 49),Z6664,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1118,(R Z4824 u8 8),Z1118,Z1118⟩,⟨(R Z1975 u98 98),Z5589,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2772,Z6950,Z2772,Z2772⟩⟩,⟨⟨Z275,Z3878,Z275,Z275⟩,⟨Z1335,Z5109,Z1335,Z1335⟩,⟨Z2240,(R (R Z5799 u60 60) u124 124),Z2240,Z2240⟩,⟨(R u113 Z2921 113),Z7307,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4272 u20 20),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1488 93),Z5268,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),(R Z6188 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3199,Z7579,Z3199,Z3199⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4698 u60 60) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5401 u20 20),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R Z6484 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3403,Z7777,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3732,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1152,(R Z4852 u8 8),Z1152,Z1152⟩,⟨Z2044,Z5648,Z2044,Z2044⟩,⟨Z2796,Z7016,Z2796,Z2796⟩⟩,⟨⟨Z296,(R Z4004 u8 8),Z296,Z296⟩,⟨Z1359,Z5146,Z1359,Z1359⟩,⟨(R u76 Z2277 76),(R (R Z5861 u60 60) u124 124),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z2989,Z7344,Z2989,Z2989⟩⟩,⟨⟨(R Z537 u12 12),Z4356,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1505 29),(R (R Z5304 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u16 Z2444 16),Z6276,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3246,(R (R Z7652 u88 88) u104 104),Z3246,Z3246⟩⟩,⟨⟨Z922,(R Z4759 u8 8),Z922,Z922⟩,⟨(R (R Z1786 u33 33) u39 39),Z5441,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2604 113),Z6580,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3488,(R Z7803 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3795,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),(R Z4874 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2159,(R (R Z5699 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u103 Z2832 103),Z7100,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4128 u20 20),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1404,(R (R Z5187 u60 60) u124 124),Z1404,Z1404⟩,⟨(R u109 Z2321 109),(R Z6054 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3023 u60 60),Z7495,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R (R Z4460 u60 60) u124 124),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1552,(R Z5334 u20 20),Z1552,Z1552⟩,⟨(R u49 Z2492 49),Z6386,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3292,(R Z7674 u88 88),Z3292,Z3292⟩⟩,⟨⟨Z983,(R Z4779 u8 8),Z983,Z983⟩,⟨Z1824,Z5490,Z1824,Z1824⟩,⟨Z2660,(R Z6626 u104 104),Z2660,Z2660⟩,⟨Z3540,Z7825,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3848,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u93 Z1286 93),Z5067,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2211,(R (R Z5744 u60 60) u124 124),Z2211,Z2211⟩,⟨Z2857,(R Z7207 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z440 65),Z4196,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1445 76),Z5220,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2338 45),Z6096,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7534,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z696,(R (R Z4578 u60 60) u124 124),Z696,Z696⟩,⟨(R u93 Z1590 93),(R Z5366 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z6434,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3319,(R Z7705 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4799 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5535,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2731,Z6676,Z2731,Z2731⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,(R Z4831 u8 8),Z1128,Z1128⟩,⟨(R u103 Z2020 103),Z5599,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2776,Z6957,Z2776,Z2776⟩⟩,⟨⟨Z282,Z3882,Z282,Z282⟩,⟨Z1343,Z5120,Z1343,Z1343⟩,⟨Z2244,(R (R Z5814 u60 60) u124 124),Z2244,Z2244⟩,⟨(R u113 Z2934 113),(R Z7312 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z502,(R Z4280 u20 20),Z502,Z502⟩,⟨(R u93 Z1492 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),Z6212,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3208,Z7603,Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4712 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5412 u20 20) u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6492 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3424,Z7782,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1161,(R (R (R Z4856 u8 8) u60 60) u124 124),Z1161,Z1161⟩,⟨(R u45 Z2084 45),Z5656,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2811 u39 39),Z7039,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z300,(R Z4024 u8 8),Z300,Z300⟩,⟨Z1368,Z5158,Z1368,Z1368⟩,⟨(R Z2289 u124 124),(R (R Z5869 u60 60) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z2994 u124 124),Z7365,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z543 76),Z4376,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1509 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u16 Z2455 16),Z6352,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3263,(R Z7657 u88 88),Z3263,Z3263⟩⟩,⟨⟨Z932,(R (R (R Z4765 u8 8) u60 60) u124 124),Z932,Z932⟩,⟨(R u103 Z1796 103),Z5457,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2614 113),Z6596,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3495,(R Z7807 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3811,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1205,(R Z4887 u8 8),Z1205,Z1205⟩,⟨Z2175,(R (R Z5714 u60 60) u124 124),Z2175,Z2175⟩,⟨Z2841,Z7122,Z2841,Z2841⟩⟩,⟨⟨(R u103 Z342 103),Z4148,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1409,(R (R Z5191 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u109 Z2325 109),(R Z6070 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3042,(R (R Z7504 u88 88) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),Z4520,(R u76 (R u68 Z606 68) 76),(R u76 (R u68 Z606 68) 76)⟩,⟨(R u29 Z1556 29),(R Z5341 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6400,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3299,(R Z7680 u88 88),Z3299,Z3299⟩⟩,⟨⟨Z1017,(R Z4783 u8 8),Z1017,Z1017⟩,⟨(R u34 Z1832 34),(R (R Z5500 u60 60) u124 124),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2673,Z6636,Z2673,Z2673⟩,⟨Z3548,Z7835,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3854,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),(R Z5073 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2220,(R (R Z5751 u60 60) u124 124),Z2220,Z2220⟩,⟨Z2862,(R Z7231 u88 88),Z2862,Z2862⟩⟩,⟨⟨Z455,Z4213,Z455,Z455⟩,⟨(R u76 Z1453 76),Z5237,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2358 109),(R Z6138 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,(R Z7542 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z719 u80 80),Z4596,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1594 93),(R Z5375 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),(R Z6460 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3325,(R Z7709 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z1091,(R Z4804 u8 8),Z1091,Z1091⟩,⟨(R u34 Z1930 34),(R (R Z5548 u60 60) u124 124),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2743,Z6682,Z2743,Z2743⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29151 ok29151)
