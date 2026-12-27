import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s32230 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 7969885253729721565240) (lf 57349)) (node (lf 119309428007049) (lf 756688307798474776) (lf 119309428007049) (lf 119309428007049)) (node (lf 864792845495992488) (lf 123157382692916) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1585320401457348696) (lf 1044909887320621064) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 22541666230281) (lf 10939924496) (lf 1099005860212703312) (lf 22541666230281)) (node (lf 88859811120682653817520134) (lf 7084333436405832597532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 85221278613512) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 9076545759876487626766) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750407) (lf 112155286896675) (lf 25840603750407) (lf 25840603750407)) (node (lf 130304812884109) (lf 123155906297886) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871693) (lf 13288824902) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662515) (lf 1062931982679932950) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 7084324422609508073488) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447589) (lf 7527136367765052981292) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 1044953871208480856) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277077) (lf 17181638744) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3539287) (lf 891820483728162884) (lf 1335435)) (node (lf 10478164998020038606860) (lf 8264952076524132401176) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 105558754000960) (lf 1466523) (lf 1466523)) (node (lf 1892581) (lf 1153051256106614792) (lf 1892581) (lf 1892581))) (node (node (lf 92919001391241) (lf 85769423708188) (lf 8781713156148537688168) (lf 92919001391241)) (node (lf 57727112241189) (lf 918820090991411228) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736542807803314182) (lf 85221547048972) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108541542568) (lf 134150351650836) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 96217938911367) (lf 15033172035) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664260774) (lf 7084360464600666636328) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13557612686) (lf 828752501791981604) (lf 13557612686) (lf 13557612686)) (node (lf 16577880247) (lf 130852890460196) (lf 16577880247) (lf 16577880247))) (node (node (lf 30238650327047) (lf 783705507516235792) (lf 30238650327047) (lf 30238650327047)) (node (lf 65424633159703) (lf 11543412780) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 8559955857719852957704) (lf 5973401625) (lf 5973401625)) (node (lf 3178789) (lf 9002758795676143108132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3309929) (lf 8781623064364780814404) (lf 11074084997)) (node (lf 104464276209814) (lf 83570400591896) (lf 104464276209814) (lf 104464276209814)) (node (lf 4362592311) (lf 13690830920) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 891789697402585100) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143932939) (lf 878297596391964716) (lf 42333143932939) (lf 42333143932939)) (node (lf 57728185999369) (lf 756691606333358110) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852101) (lf 1071941932995690510) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307497500845) (lf 1107966880113098772) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 79724190736521) (lf 684626315713904656) (lf 79724190736521) (lf 79724190736521)) (node (lf 3020234769) (lf 963862685005971496) (lf 3020234769) (lf 3020234769)) (node (lf 12396716473473078722576) (lf 1098969578946330662) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1693418338057388088) (lf 118759604551736) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 118208171532423) (lf 864770300809052176) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 11677532206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15034163352) (lf 134149546344456) (lf 15034163352) (lf 15034163352)) (node (lf 3424565) (lf 9002983975657512042532) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764852231) (lf 3424633) (lf 1107994367903793222) (lf 4764852231)) (node (lf 95119098552453) (lf 7084306414808068325404) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 14362001492) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 9530114062) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293082253) (lf 864786796906020910) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745468587) (lf 819742001116659742) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 10403102742) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 135249997512726) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 7084261372214724771856) (lf 1220629) (lf 1220629)) (node (lf 16308936883) (lf 7527055302971760164908) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 1107993270875504708) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 127556637229126) (lf 3350935) (lf 3350935))) (node (node (lf 31337759285257) (lf 9664593936) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639465) (lf 864790090139303988) (lf 3825639465) (lf 3825639465)) (node (lf 6510321741) (lf 7305793433487435923464) (lf 6510321741) (lf 6510321741)) (node (lf 3178821) (lf 1044926379995037734) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3211601) (lf 1071957873766563896) (lf 155659)) (node (lf 972878684850667656) (lf 7527046284777389129752) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499763) (lf 105565330604086) (lf 499763) (lf 499763)) (node (lf 141302345474265) (lf 1107960283043332104) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 79790579942186610048679940) (lf 83567716098072) (lf 1099008059235991632) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 810733699665920028) (lf 127005338443943) (lf 127005338443943)) (node (lf 42336097181701) (lf 1098963530357309448) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040911047) (lf 972855590743834638) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365067) (lf 117653516124227) (lf 87420906365067) (lf 87420906365067)) (node (lf 1062952877763674252) (lf 7084324435803647606824) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629901) (lf 14496784472) (lf 130306960629901) (lf 130306960629901)) (node (lf 1108019665060905138) (lf 8781623039076013375510) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 810733705035423890) (lf 7895981161854204739600) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 134702591025301) (lf 864785693971841068) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270019068054) (lf 140753058881640) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3424537) (lf 135255500439656) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3539291) (lf 9002902928456405270596) (lf 872488965)) (node (lf 846763051944411276) (lf 100065759117336) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575925) (lf 918839882737614912) (lf 4362575925) (lf 4362575925)) (node (lf 1876131) (lf 107761535320076) (lf 1876131) (lf 1876131))) (node (node (lf 756688309476966532) (lf 89620801454110) (lf 1153052362329145452) (lf 756688309476966532)) (node (lf 31338833174537) (lf 918820093407363100) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430036103) (lf 1071941932861472780) (lf 14430036103) (lf 14430036103)) (node (lf 15638233256) (lf 747678907372978196) (lf 15638233256) (lf 15638233256))) (node (node (lf 6420178585566483398790) (lf 5756068777307456864272) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 98967321215016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395977) (lf 1044925283906158628) (lf 53331750395977) (lf 53331750395977)) (node (lf 1112522164304265398) (lf 101166210285606) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615582834835) (lf 7527082309176361648144) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407757334) (lf 11543642156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 675614716265152520) (lf 5973385289) (lf 5973385289)) (node (lf 3309861) (lf 7969822192339821985828) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3244397) (lf 8781695121958818873412) (lf 13221601413)) (node (lf 1351843) (lf 1008889886931681304) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 1008923970718318664) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 8707836057283482812428) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143932933) (lf 94568939323436) (lf 42333143932933) (lf 42333143932933)) (node (lf 101716168335497) (lf 774706002963824670) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166948361) (lf 10403086356) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307833036972) (lf 8707908119275567382548) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 9731948684) (lf 6346382602065745772560) (lf 9731948684) (lf 9731948684)) (node (lf 7583670289) (lf 7896125290236420390952) (lf 7583670289) (lf 7583670289)) (node (lf 14430134419) (lf 101165472284728) (lf 14430134419) (lf 14430134419)) (node (lf 17181884654) (lf 135252279214136) (lf 17181884654) (lf 17181884654))) (node (node (lf 7895918115861830975622) (lf 963849490866438160) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953558581) (lf 963865983540953134) (lf 35737953558581) (lf 35737953558581)) (node (lf 778323) (lf 7969732104954111623176) (lf 778323) (lf 778323)) (node (lf 3408183) (lf 1153049058962374692) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9002983994349209714758) (lf 9597689991)) (node (lf 99517413499013) (lf 756690506821730332) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304824) (lf 123159664394326) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 134149948997646) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 918841538044854318) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633859947400709554314) (lf 864777995511398430) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 891797948437413910) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211053) (lf 7231862349700968775702) (lf 7584211053) (lf 7584211053))) (node (node (lf 29139004497941) (lf 86871082516496) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 95669054717996) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 1062958374113345606) (lf 65426781003847) (lf 65426781003847)) (node (lf 3178761) (lf 14496235600) (lf 3178761) (lf 3178761))) (node (node (lf 10330573028832560988180) (lf 702645112269930520) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825541145) (lf 105565196386356) (lf 3825541145) (lf 3825541145)) (node (lf 6241755165) (lf 8707745983091911983112) (lf 6241755165) (lf 6241755165)) (node (lf 3293509) (lf 9002983976757023670310) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 9002983986652628320312) (lf 1204357)) (node (lf 1286299) (lf 783709902878392344) (lf 1286299) (lf 1286299)) (node (lf 1564861) (lf 918834387058524214) (lf 1564861) (lf 1564861)) (node (lf 17181712604) (lf 8781623031379431981064) (lf 17181712604) (lf 17181712604))) (node (node (lf 79791760605869320014209030) (lf 774704902311346204) (lf 1108019656671526992) (lf 79791760605869320014209030)) (node (lf 6715398561535624495238) (lf 98966515908636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115943859833552900) (lf 698140415009931276) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 675621313334919188) (lf 15503777959) (lf 15503777959))) (node (node (lf 96216999387271) (lf 112157702848579) (lf 96216999387271) (lf 96216999387271)) (node (lf 7449468967) (lf 8264916056523206393896) (lf 7449468967) (lf 7449468967)) (node (lf 1062970472097464460) (lf 15838961772) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 134706416615604) (lf 91270471270436) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1237015) (lf 6641611572038928285712) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 11543314476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 76974940848136) (lf 53332287348821) (lf 53332287348821)) (node (lf 3440925) (lf 135255903092846) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1044942872669454404) (lf 1409392645)) (node (lf 8117414155484147122316) (lf 83568521445400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 105560633147456) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 134149814779916) (lf 1892515) (lf 1892515))) (node (node (lf 1006739467) (lf 878296496611885096) (lf 1006739467) (lf 1006739467)) (node (lf 2751766537) (lf 10469670940) (lf 2751766537) (lf 2751766537)) (node (lf 57729259987013) (lf 10403037198) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 882786896194338836) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898509) (lf 6641512492847125954576) (lf 44531361898509) (lf 44531361898509)) (node (lf 7583686701) (lf 819747498674798632) (lf 7583686701) (lf 7583686701)) (node (lf 53331750395921) (lf 1107975678689460260) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986815065) (lf 127554489745446) (lf 7986815065) (lf 7986815065))) (node (node (lf 118208171548823) (lf 98965710602256) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669463) (lf 819750797209681966) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287234073) (lf 101164197019656) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227943) (lf 7305793448880598712356) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7231862348606289805445) (lf 3244399) (lf 9003074065242245660740) (lf 7231862348606289805445)) (node (lf 1351717) (lf 6420178592157042720796) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 917576) (lf 12953575583) (lf 12953575583)) (node (lf 6778560549) (lf 6051198666989325418510) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743115) (lf 918841537910636588) (lf 95117487743115) (lf 95117487743115)) (node (lf 128105521160357) (lf 783713204097630238) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874249) (lf 828747553519894548) (lf 57729796874249) (lf 57729796874249)) (node (lf 1648379043718709350) (lf 1153055654958497812) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 1543675923) (lf 7084252365015470014480) (lf 1543675923) (lf 1543675923)) (node (lf 7583834129) (lf 11274977320) (lf 7583834129) (lf 7583834129)) (node (lf 48933972254741) (lf 891820488761327684) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248821441) (lf 118760409858116) (lf 17248821441) (lf 17248821441))) (node (node (lf 7896026205551422750854) (lf 918813496337596432) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558553) (lf 117659421818926) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810635) (lf 7969741112153366380552) (lf 1810635) (lf 1810635)) (node (lf 3211577) (lf 8560118003799113007142) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10134610055) (lf 702640711203520528) (lf 1044953867785797712) (lf 10134610055)) (node (lf 8412490009117514285188) (lf 6715389547731715719196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441922744) (lf 698136016694919176) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274535) (lf 6789140487533087719438) (lf 7047274535) (lf 7047274535))) (node (node (lf 7526974222789667537028) (lf 12080021539) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7315234829) (lf 963857187447832606) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162629) (lf 1071941933532561430) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722695761) (lf 8781388851895389683734) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46731190509573) (lf 7084306408210998558736) (lf 46731190509573) (lf 46731190509573)) (node (lf 64324987297813) (lf 810742496564248620) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 140750777180230) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 16375513168) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462613) (lf 8264852997332330070040) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974297) (lf 12080185396) (lf 101717107974297) (lf 101717107974297)) (node (lf 123160135041180) (lf 891787498379329544) (lf 123160135041180) (lf 123160135041180)) (node (lf 3227975) (lf 7305793459875714990136) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 8781713129760258621496) (lf 1204359)) (node (lf 1286173) (lf 95667712540696) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 8265105215404137693238) (lf 1564851) (lf 1564851)) (node (lf 876647) (lf 8781695088973470040072) (lf 876647) (lf 876647))) (node (node (lf 92919001325703) (lf 810737553593761820) (lf 9076843038133824847960) (lf 92919001325703)) (node (lf 8486322024707295297670) (lf 864776895999770652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026932878448541828) (lf 747682759690207244) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584161833) (lf 9932767252) (lf 7584161833) (lf 7584161833))) (node (node (lf 11745239183) (lf 1335380) (lf 11745239183) (lf 11745239183)) (node (lf 131403384971431) (lf 783718698971414568) (lf 131403384971431) (lf 131403384971431)) (node (lf 13624729743) (lf 16510050422) (lf 13624729743) (lf 13624729743)) (node (lf 16443539636) (lf 11006509092) (lf 16443539636) (lf 16443539636))) (node (node (lf 47830836387863) (lf 7527055287578597376016) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 112161729380396) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 81372987424776) (lf 6510288983) (lf 6510288983)) (node (lf 3440927) (lf 6789149506826970382372) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 1107993268392165444) (lf 4630683653)) (node (lf 10551960982613777399830) (lf 10201137176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559197) (lf 1008911877164236864) (lf 12953559197) (lf 12953559197)) (node (lf 1990851) (lf 7231952416195958210572) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 11275624488) (lf 11476787339) (lf 11476787339)) (node (lf 57727112224777) (lf 10469900316) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453641) (lf 891797947900542990) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722466349) (lf 972858889278717972) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1140957193) (lf 7526956208386795044880) (lf 1140957193) (lf 1140957193)) (node (lf 4362461201) (lf 8265006128515753967656) (lf 4362461201) (lf 4362461201)) (node (lf 62127843385361) (lf 972868789379727398) (lf 62127843385361) (lf 62127843385361)) (node (lf 7852597305) (lf 17181229094) (lf 7852597305) (lf 7852597305))) (node (node (lf 100615985488019) (lf 819734304535265296) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 864786793483468846) (lf 135801968320663) (lf 135801968320663)) (node (lf 15034163414) (lf 118756383326216) (lf 15034163414) (lf 15034163414)) (node (lf 3211569) (lf 7969885242734605287460) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 1044943972181082182) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 86871887822876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564855) (lf 123158993305676) (lf 1564855) (lf 1564855)) (node (lf 15638241445) (lf 9076473702282449567758) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835723) (lf 11544059948) (lf 112711552835723) (lf 112711552835723)) (node (lf 1044936279962468516) (lf 810734801861902366) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 99135754527527676485861384) (lf 972862741596012564) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1648379043718676526) (lf 10066984982) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 12013723795) (lf 85771570872336) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 1008898683024703528) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 1062957274601717828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3195139) (lf 135253084520516) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346069) (lf 9664364560) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953542185) (lf 7084369478396991160372) (lf 35737953542185) (lf 35737953542185)) (node (lf 1663131) (lf 7231952413996934955016) (lf 1663131) (lf 1663131)) (node (lf 3440961) (lf 8560172046994641551398) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355901063) (lf 918841536031588368) (lf 1108004263508508752) (lf 13355901063)) (node (lf 30239724216359) (lf 7895981168451274506268) (lf 30239724216359) (lf 30239724216359)) (node (lf 614467) (lf 747682759421771784) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 8560027918612425900046) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046286980976582788) (lf 100061195821110) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130303739125901) (lf 86868935475230) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947140) (lf 11141341222) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312605488510992464) (lf 828744800177422358) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 99516071190675) (lf 92368640737296) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740197) (lf 7084369473998944649260) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 130852286480464) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162383) (lf 129756868477016) (lf 3162383) (lf 3162383))) (node (node (lf 119309428007063) (lf 7084306412609045069848) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288703145) (lf 98963563380788) (lf 106115288703145) (lf 106115288703145)) (node (lf 1843297) (lf 9002902895471056437256) (lf 1843297) (lf 1843297)) (node (lf 3375433) (lf 8781532985775163473976) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 90117) (lf 3440973) (lf 1153030368606601272) (lf 90117)) (node (lf 828746454143238280) (lf 92369177608216) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495992472) (lf 12080513076) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1585320401457348688) (lf 1062924286098538504) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 40133852274697) (lf 9664225296) (lf 1108013059601662032) (lf 40133852274697)) (node (lf 88859811120685952352403462) (lf 783712104586002460) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 1044920334828765192) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 9076626824669780443150) (lf 15638257863) (lf 15638257863))) (node (node (lf 81604190059559036492267526) (lf 112155286896707) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 846771849111306380) (lf 10604118046) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629957) (lf 13288562758) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880275) (lf 1098960780235767830) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626117) (lf 774698305577123856) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916265447573) (lf 864785692092792876) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 1071975468972752984) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162391) (lf 129757942218856) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3359067) (lf 7969885260326791331908) (lf 1335443)) (node (lf 85837127663780156267462668) (lf 98966247473176) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1400987) (lf 963875879145504832) (lf 1400987) (lf 1400987)) (node (lf 1925349) (lf 78074720927756) (lf 1925349) (lf 1925349))) (node (node (lf 6198790635083801870468) (lf 10940022812) (lf 1153051262549065832) (lf 6198790635083801870468)) (node (lf 3825541159) (lf 85767544700956) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821732469624815622) (lf 972862741059141644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542568) (lf 135249863294996) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10671480967) (lf 15033983072) (lf 10671480967) (lf 10671480967)) (node (lf 1071952929991475342) (lf 810740296735686696) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15973564558) (lf 882795697320525860) (lf 15973564558) (lf 15973564558)) (node (lf 16577781975) (lf 134151425392676) (lf 16577781975) (lf 16577781975))) (node (node (lf 47832447049751) (lf 95667175669776) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 117659287601196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287332425) (lf 82472499068936) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195173) (lf 1153012775078117412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3342697) (lf 9002983993249698086980) (lf 13221568645)) (node (lf 104464276209806) (lf 10201235480) (lf 104464276209806) (lf 104464276209806)) (node (lf 4362592303) (lf 117653516222536) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 972854491232206860) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957921293) (lf 810742501865848876) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716168335525) (lf 92369580261406) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874309) (lf 1098963530759962638) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307833233612) (lf 140747421122580) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 79724123619464) (lf 83572547584016) (lf 79724123619464) (lf 79724123619464)) (node (lf 7583670313) (lf 1008898681950765096) (lf 7583670313) (lf 7583670313)) (node (lf 1728595) (lf 1107976778201088038) (lf 1728595) (lf 1728595)) (node (lf 1693417238545760312) (lf 127555697705016) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 118209782210711) (lf 105562780467216) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 918829987132964910) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 135249057988616) (lf 778333) (lf 778333)) (node (lf 3506485) (lf 9076770951952484466724) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617434119) (lf 3449251) (lf 140750776565830) (lf 2617434119)) (node (lf 125905692598437) (lf 756690504137375772) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702584) (lf 123152819290196) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 127552879132686) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479126669) (lf 95668450951214) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611234443) (lf 100066161770526) (lf 11611234443) (lf 11611234443)) (node (lf 1925323) (lf 738675561106538518) (lf 1925323) (lf 1925323)) (node (lf 16040911023) (lf 17181098006) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944596496403) (lf 711647910793822224) (lf 15944596496403) (lf 15944596496403)) (node (lf 12282388627) (lf 783720898799976492) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 108862053679174) (lf 65426915254343) (lf 65426915254343)) (node (lf 3449251) (lf 129755660517446) (lf 3449251) (lf 3449251))) (node (node (lf 48929945329673) (lf 5829873772398985314328) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825639449) (lf 7896071253637961613364) (lf 3825639449) (lf 3825639449)) (node (lf 6510321693) (lf 882780299124572168) (lf 6510321693) (lf 6510321693)) (node (lf 3195205) (lf 1071947978161913894) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 1098979471933440056) (lf 77978150488493595035746308)) (node (lf 972878684850651272) (lf 8264916047727113371672) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1007677) (lf 963870381587365942) (lf 1007677) (lf 1007677)) (node (lf 140752589652184) (lf 140746615816200) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 79791760533807327459983364) (lf 83568521404440) (lf 140753326932048) (lf 79791760533807327459983364)) (node (lf 100616656707719) (lf 7527082315773431414812) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926090784102505085681668) (lf 1107970729612066824) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911015) (lf 1071934784022380558) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387275) (lf 589891) (lf 96216999387275) (lf 96216999387275)) (node (lf 1062952877763625100) (lf 774711499716657192) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097464516) (lf 14496522328) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007157) (lf 9002983967960930648086) (lf 2007157) (lf 2007157))) (node (node (lf 810731505810817156) (lf 8264916043329066860560) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322458773) (lf 105564659515436) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270018969750) (lf 1071986464089030764) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3490073) (lf 17181769832) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 9076689904751377694788) (lf 1409359877)) (node (lf 990878240020267148) (lf 8265006119719660945432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575917) (lf 112163071557696) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 9395896332) (lf 1925351) (lf 1925351))) (node (node (lf 756688309946753158) (lf 86866250981406) (lf 1153055660864077932) (lf 756688309946753158)) (node (lf 57728185999399) (lf 112160655638556) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 1098963530625744908) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 8707691946493453205524) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187857) (lf 6198790635077291409424) (lf 1187857) (lf 1187857)) (node (lf 3154485289) (lf 7084369471799921393704) (lf 3154485289) (lf 3154485289)) (node (lf 62127843418185) (lf 1062939682415673380) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986913385) (lf 107763280150566) (lf 7986913385) (lf 7986913385))) (node (node (lf 118207768879251) (lf 810727103401459728) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957927) (lf 7084360467899201519662) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972287513) (lf 8559964864919107715080) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326245) (lf 8560118002699601379364) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 9076843027138708570180) (lf 11074183301)) (node (lf 1368227) (lf 123155503644696) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 117655261069384) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 1153040261258608652) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217805837) (lf 94562832375852) (lf 42334217805837) (lf 42334217805837)) (node (lf 128105521160359) (lf 774706004842872862) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259970569) (lf 9933119508) (lf 57729259970569) (lf 57729259970569)) (node (lf 1067481769849749676) (lf 9003056024455457079316) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731948680) (lf 6420169578360718196752) (lf 9731948680) (lf 9731948680)) (node (lf 4362412049) (lf 112161460944936) (lf 4362412049) (lf 4362412049)) (node (lf 16309182611) (lf 1044936279022436408) (lf 16309182611) (lf 16309182611)) (node (lf 17181884606) (lf 17181376568) (lf 17181884606) (lf 17181884606))) (node (node (lf 7896026205551489900690) (lf 1008885487811231760) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772813353) (lf 95665028497454) (lf 31339772813353) (lf 31339772813353)) (node (lf 680011) (lf 9002749773083725561864) (lf 680011) (lf 680011)) (node (lf 3424567) (lf 9003074047650059616292) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 1153040265150922822) (lf 10134560903)) (node (lf 125906229502117) (lf 92369446043676) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 14362214486) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 135249460641806) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552835717) (lf 1008901984982138926) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 864777997390446622) (lf 1417261) (lf 1417261)) (node (lf 59928820162635) (lf 85222218137622) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129856913489) (lf 7305649325995941199894) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190542357) (lf 6346436645261274316816) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638464533) (lf 7084360466799689891884) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 1071965573368102982) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 15570108496) (lf 3211529) (lf 3211529))) (node (node (lf 10330573028832560988168) (lf 85772107743256) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 94298575369917379513745432) (lf 918833285130944564) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 15101305037) (lf 9002893888271801679880) (lf 15101305037) (lf 15101305037)) (node (lf 3342661) (lf 8707908129171172032550) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 9076770962947600744504) (lf 1335429)) (node (lf 1302683) (lf 783709903683698712) (lf 1302683) (lf 1302683)) (node (lf 1548467) (lf 112162400469046) (lf 1548467) (lf 1548467)) (node (lf 17181712600) (lf 9002983960264349253640) (lf 17181712600) (lf 17181712600))) (node (node (lf 79791760605869320014209028) (lf 783715955829489692) (lf 8707908156658962727000) (lf 79791760605869320014209028)) (node (lf 8486322024707362447522) (lf 7084369465202851627036) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125907840311429) (lf 10403020812) (lf 125907840311429) (lf 125907840311429)) (node (lf 1908841) (lf 90169885884436) (lf 1908841) (lf 1908841))) (node (node (lf 9731956871) (lf 13690830915) (lf 9731956871) (lf 9731956871)) (node (lf 7449468943) (lf 774711502401011752) (lf 7449468943) (lf 7449468943)) (node (lf 8707854107422429315212) (lf 15838699628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443654324) (lf 101166076067876) (lf 16443654324) (lf 16443654324))) (node (node (lf 17044108140563) (lf 6715398548333900709904) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002839869819446395028) (lf 918828887621337132) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401685) (lf 7231754255613330292744) (lf 5973401685) (lf 5973401685)) (node (lf 3522845) (lf 135256305746036) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 1062957271447371844) (lf 2483134469)) (node (lf 1302559) (lf 963853888912949272) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 12885590080) (lf 4094009373) (lf 4094009373)) (node (lf 1990891) (lf 135249326424076) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 783718705078321192) (lf 9597722763) (lf 9597722763)) (node (lf 7046766629) (lf 963856089681149980) (lf 7046766629) (lf 7046766629)) (node (lf 40136939708425) (lf 738675560569667598) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 7969876226739257507860) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973577) (lf 6715299469142098378768) (lf 1140973577) (lf 1140973577)) (node (lf 4362461225) (lf 100066832859176) (lf 4362461225) (lf 4362461225)) (node (lf 62127843418129) (lf 882796796832153638) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986815033) (lf 129753513033766) (lf 7986815033) (lf 7986815033))) (node (node (lf 100615582834823) (lf 7084369458605781860368) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968418983) (lf 100067235512366) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288921) (lf 107761266884616) (lf 6510288921) (lf 6510288921)) (node (lf 3309863) (lf 7969876235535350530084) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1153052359644790852) (lf 1105927)) (node (lf 29140078370853) (lf 7084261378811794538524) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581247) (lf 112157702914124) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 6051207674188580175886) (lf 15906709733) (lf 15906709733))) (node (node (lf 112709673787531) (lf 94563637493795) (lf 112709673787531) (lf 112709673787531)) (node (lf 128104447385737) (lf 95668115193886) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745161) (lf 882790749048438804) (lf 57730333745161) (lf 57730333745161)) (node (lf 13503521126143666995246) (lf 90170020102166) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10134659219) (lf 702640711539064848) (lf 10134659219) (lf 10134659219)) (node (lf 11215908652483279650832) (lf 8265105207707556298792) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 64327403610133) (lf 107762542051396) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248813248) (lf 127556503011396) (lf 17248813248) (lf 17248813248))) (node (node (lf 1253401) (lf 112159850332176) (lf 1253401) (lf 1253401)) (node (lf 4362543159) (lf 1008901981559586862) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 8560036922513145774088) (lf 1810587) (lf 1810587)) (node (lf 3350935) (lf 9002839861568947552294) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 774698305241579536) (lf 1062968266563715152) (lf 11208351879)) (node (lf 8412526037914533249156) (lf 7084324429206577840156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140750441906360) (lf 698139315229851656) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986864231) (lf 7231862345302922264590) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046280383705464964) (lf 12080930868) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926403915789) (lf 86868935376926) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 1098963531296833558) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194665) (lf 9076536757075279380502) (lf 7584194665) (lf 7584194665))) (node (node (lf 46732801187861) (lf 756683907067609104) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337380) (lf 8264952087519248678956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215052822) (lf 118757658394704) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3178765) (lf 16509747280) (lf 3178765) (lf 3178765))) (node (node (lf 119307280507029) (lf 86871619387416) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288719529) (lf 918833285667848244) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510338135) (lf 7969885227341442498568) (lf 6510338135) (lf 6510338135)) (node (lf 3260743) (lf 882806687403638840) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 9003074058645175894072) (lf 1335431)) (node (lf 10478020865789331144716) (lf 6715425574329711493144) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564843) (lf 123157516910646) (lf 1564843) (lf 1564843)) (node (lf 843843) (lf 9003056017858387312648) (lf 843843) (lf 843843))) (node (node (lf 84122371432581) (lf 864776894858919964) (lf 1153049062452035672) (lf 84122371432581)) (node (lf 1384489) (lf 8265006121918684200988) (lf 1384489) (lf 1384489)) (node (lf 125357547602052) (lf 828747552983023628) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047028777) (lf 118757188632596) (lf 7047028777) (lf 7047028777))) (node (node (lf 96217938911371) (lf 688195) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384971407) (lf 8264925063722461151272) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681615) (lf 2097307) (lf 16040681615) (lf 16040681615)) (node (lf 2023543) (lf 118758262374436) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 783705505637187600) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772698647) (lf 963864884029325356) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348761) (lf 7231790284410349322248) (lf 53332287348761) (lf 53332287348761)) (node (lf 3473695) (lf 7305658340891777351716) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 140750642348100) (lf 4630814725)) (node (lf 10551960982613777399822) (lf 918817894384107544) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 123158187999296) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 828739302619283468) (lf 1990819) (lf 1990819))) (node (node (lf 7453250302387237781643) (lf 11274838056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825541129) (lf 6641584558137745408030) (lf 3825541129) (lf 3825541129)) (node (lf 57730333745223) (lf 85221681266702) (lf 57730333745223) (lf 57730333745223)) (node (lf 110016382146554406048989228) (lf 1044916484390387732) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 44531361882121) (lf 684626313834856464) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583834159) (lf 864783494948585512) (lf 7583834159) (lf 7583834159)) (node (lf 62128917192721) (lf 1044926383417786406) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852466233) (lf 107764488110136) (lf 7852466233) (lf 7852466233))) (node (node (lf 118208171532435) (lf 100065222246416) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 105564793733166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866687640) (lf 127552476479496) (lf 123159866687640) (lf 123159866687640)) (node (lf 3244337) (lf 8560181053094384680996) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 1062958370958999622) (lf 4764803079)) (node (lf 88255274414891845003001860) (lf 6346436651858344083484) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 13691125836) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 90169483231246) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321394720901) (lf 11543273516) (lf 86321394720901) (lf 86321394720901)) (node (lf 1044928033423917192) (lf 98966650126366) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663051) (lf 1044920335634071572) (lf 1663051) (lf 1663051)) (node (lf 1958123) (lf 118757322850326) (lf 1958123) (lf 1958123))) (node (node (lf 14161207443) (lf 6346391609265000529936) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 123156577386536) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 1071964473856475204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3219847) (lf 17181474884) (lf 3219847) (lf 3219847))) (node (node (lf 31337759301641) (lf 117657408552976) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542169) (lf 8264961099116549947444) (lf 35737953542169) (lf 35737953542169)) (node (lf 120960373571738) (lf 7305739390291907379208) (lf 120960373571738) (lf 120960373571738)) (node (lf 3506497) (lf 1153029267886997542) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 89619862257680) (lf 140751984590928) (lf 13356032135)) (node (lf 88858040197222780681601030) (lf 774704905331245084) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 680003) (lf 828747552714588168) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 9002749776382260445198) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 12214362166) (lf 1171471) (lf 1171471)) (node (lf 103915460010125) (lf 10603888670) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 12349300792) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1990771) (lf 7969822184643240591382) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626131) (lf 6420241635954756255760) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 7527091331768779194412) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 134150821412944) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211535) (lf 130856380121176) (lf 3211535) (lf 3211535))) (node (node (lf 101715094446217) (lf 756688305114120216) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288703129) (lf 12080283700) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332555800657) (lf 9076689871766028861448) (lf 53332555800657) (lf 53332555800657)) (node (lf 3424585) (lf 9002893914660080746552) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 972878680488017976) (lf 90119)) (node (lf 972878684850667668) (lf 6641602569237720039448) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 833265998702641304) (lf 8265006136212335362102) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1585320401457315920) (lf 1071931485487497224) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 40134926016521) (lf 702645109250031640) (lf 140753058463824) (lf 40134926016521)) (node (lf 100617059377319) (lf 95667980976156) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 1062934733338279944) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 882783597659455502) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961376916589078724614) (lf 112163272884296) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1062952877763674276) (lf 6420241649148895789096) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121509793800333) (lf 1269840) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 140747555340310) (lf 16577880243) (lf 16577880243))) (node (node (lf 6641530511650192507012) (lf 7527046280379342618640) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 7896071249239915102252) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068102) (lf 1062977065811017832) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3277079) (lf 130857453863016) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 8560181070686570725444) (lf 7158066364012550996100)) (node (lf 103914386137229) (lf 7084369463003828371480) (lf 103914386137229) (lf 103914386137229)) (node (lf 855787295240175770) (lf 105560633049152) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1990885) (lf 6051207673089068548108) (lf 1990885) (lf 1990885))) (node (node (lf 684626317392527492) (lf 10469531676) (lf 9076897090125446414440) (lf 684626317392527492)) (node (lf 2751782921) (lf 10469572636) (lf 2751782921) (lf 2751782921)) (node (lf 12027736550504384708614) (lf 1044920335097200652) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108541542568) (lf 17181081620) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11745222791) (lf 1335408) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664260750) (lf 810740297540993064) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15973531790) (lf 891802896575283236) (lf 15973531790) (lf 15973531790)) (node (lf 16577781943) (lf 135250937036836) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546404981246148614) (lf 6715425569931664982032) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 1008900882047959084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288981) (lf 7231799291609604079624) (lf 6510288981) (lf 6510288981)) (node (lf 3227941) (lf 7231952429390097743908) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3178861) (lf 1153040265016705092) (lf 10000375941)) (node (lf 303139) (lf 8265105198911463276568) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 123151745450056) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 1062926485121794060) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143965709) (lf 810742495423397932) (lf 42333143965709) (lf 42333143965709)) (node (lf 92919941079177) (lf 6641602572536254922782) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 1107970730014720014) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307833233580) (lf 8560262109091584475156) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 79724123619464) (lf 5829873768000938803216) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362444817) (lf 92366493515816) (lf 4362444817) (lf 4362444817)) (node (lf 5839167571) (lf 882806692436803640) (lf 5839167571) (lf 5839167571)) (node (lf 17249001711) (lf 129754720993336) (lf 17249001711) (lf 17249001711))) (node (node (lf 118209782145159) (lf 918813493921644560) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 918829989012013102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 17180983304) (lf 761939) (lf 761939)) (node (lf 3522869) (lf 8781695104366632828964) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764917767) (lf 3506553) (lf 8560262136579375169606) (lf 4764917767)) (node (lf 99517145063557) (lf 7527028272577902870556) (lf 99517145063557) (lf 99517145063557)) (node (lf 141300197744825) (lf 15033172052) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369543845) (lf 129751902421006) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552868493) (lf 107214061240366) (lf 112711552868493) (lf 112711552868493)) (node (lf 15772000427) (lf 864777994706092062) (lf 15772000427) (lf 15772000427)) (node (lf 1663115) (lf 747682760361295894) (lf 1663115) (lf 1663115)) (node (lf 1958063) (lf 6125057705276382412822) (lf 1958063) (lf 1958063))) (node (node (lf 29139004465171) (lf 711647911599128592) (lf 29139004465171) (lf 29139004465171)) (node (lf 16308920467) (lf 8264925065921484406828) (lf 16308920467) (lf 16308920467)) (node (lf 48934106488855) (lf 972886381565771846) (lf 48934106488855) (lf 48934106488855)) (node (lf 3482023) (lf 135253218738246) (lf 3482023) (lf 3482023))) (node (node (lf 48932092846101) (lf 702645109585575960) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543145) (lf 8265006135112823734324) (lf 4362543145) (lf 4362543145)) (node (lf 6241820749) (lf 7969876220142187741192) (lf 6241820749) (lf 6241820749)) (node (lf 3227973) (lf 1098969576328790054) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 1107986671322398776) (lf 1106053)) (node (lf 237595) (lf 774702706307989528) (lf 237595) (lf 237595)) (node (lf 516147) (lf 100063074910262) (lf 516147) (lf 516147)) (node (lf 15101296856) (lf 8560262102494514708488) (lf 15101296856) (lf 15101296856))) (node (node (lf 79791760605864921497911300) (lf 10939990040) (lf 1099009158747635792) (lf 79791760605864921497911300)) (node (lf 127005875314855) (lf 8264952078723155656732) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681079912863791333380) (lf 698136016963354636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 9003074035555431710734) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956875) (lf 1597512) (lf 9731956875) (lf 9731956875)) (node (lf 1433647) (lf 7527046293573482151976) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 15570526312) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852433461) (lf 8707908120375079010326) (lf 7852433461) (lf 7852433461))) (node (node (lf 810733704834072708) (lf 774698308261478416) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 6936804533563976614036) (lf 918828887084433452) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108003719927611542) (lf 1099009161364930670) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3375389) (lf 134156257230956) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 1153030369411907652) (lf 2483101701)) (node (lf 990895282651873428) (lf 864774698855563288) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575901) (lf 963875879145603136) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 118756651761676) (lf 1990887) (lf 1990887))) (node (node (lf 756688309946753156) (lf 86867056287774) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 57727112241161) (lf 1008892084881096732) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 1107970729880502284) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 9002839851673342902292) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 6346364587667236257808) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362461229) (lf 819747495990444072) (lf 4362461229) (lf 4362461229)) (node (lf 44535388905489) (lf 1071946881670430756) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986913369) (lf 11140726822) (lf 7986913369) (lf 7986913369))) (node (node (lf 87421443301511) (lf 8264952072126085890064) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107859607) (lf 8264952088618760306734) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 90169080578056) (lf 5973385241) (lf 5973385241)) (node (lf 3162407) (lf 9002839860469435924516) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3342701) (lf 1153049061109858372) (lf 13221666949)) (node (lf 1400995) (lf 10201464856) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 123152819290184) (lf 12953575607) (lf 12953575607)) (node (lf 7852564549) (lf 9003074034455920082956) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017446539126980612) (lf 107213927022636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104447402121) (lf 94568603549726) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333810761) (lf 738675560972320788) (lf 57730333810761) (lf 57730333810761)) (node (lf 130307430383788) (lf 1153049057888632852) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 9731932296) (lf 6641530507245635469328) (lf 9731932296) (lf 9731932296)) (node (lf 7583834153) (lf 1008898681950863400) (lf 7583834153) (lf 7583834153)) (node (lf 1089988771729391762) (lf 1071957876786708536) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17181819070) (lf 108864805060676) (lf 17181819070) (lf 17181819070))) (node (node (lf 7896026202252887867526) (lf 79172353982480) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 11677630510) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608356753915930) (lf 7231871349203642138632) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3506487) (lf 7231952430489609371686) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 8707908146763358076998) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 6420241642551826022428) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620231151800) (lf 15033303136) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 17181032462) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552966797) (lf 95668451278894) (lf 112711552966797) (lf 112711552966797)) (node (lf 3020201997) (lf 105563719991326) (lf 3020201997) (lf 3020201997)) (node (lf 44535388921869) (lf 972862741730230294) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211049) (lf 7969732112650693017622) (lf 7584211049) (lf 7584211049))) (node (node (lf 46732801155093) (lf 6420223621556246741008) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864357) (lf 810742495758942252) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151174) (lf 1098987171132375110) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 15838576720) (lf 3227913) (lf 3227913))) (node (node (lf 10330573028832560971784) (lf 711652308840333336) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719541) (lf 98961684234292) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101304989) (lf 9076680864566774104072) (lf 15101304989) (lf 15101304989)) (node (lf 3162439) (lf 9003056034351061729318) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 9003056044246666379320) (lf 1597573)) (node (lf 1269907) (lf 7895990173451506008088) (lf 1269907) (lf 1269907)) (node (lf 1548459) (lf 100063075008566) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 1153040260990173192) (lf 843877) (lf 843877))) (node (node (lf 84122371432583) (lf 783712101566103580) (lf 8781695132953935151192) (lf 84122371432583)) (node (lf 8486285992611741450374) (lf 100066027552796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125358017388738) (lf 9396248588) (lf 125358017388738) (lf 125358017388738)) (node (lf 7584161895) (lf 101165002326036) (lf 7584161895) (lf 7584161895))) (node (node (lf 96217938927759) (lf 117653516222531) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026049777679) (lf 94569274638376) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097415308) (lf 15973179502) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 134706416615604) (lf 107763145932836) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 47830433718291) (lf 7084333429808762830864) (lf 47830433718291) (lf 47830433718291)) (node (lf 9002857884217955877012) (lf 7896125292435443646508) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603545) (lf 630578719991365640) (lf 48934106603545) (lf 48934106603545)) (node (lf 3359007) (lf 17181868148) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 1071964470836330564) (lf 4630618117)) (node (lf 10551816850382935736334) (lf 1008889885857742872) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559221) (lf 963875880890449984) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 17181016076) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 92369916067880) (lf 11476770955) (lf 11476770955)) (node (lf 31338833158153) (lf 117658213859356) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852103) (lf 747682759824424974) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071986469458493610) (lf 8560172037099036901396) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 44531361898505) (lf 7084234350616960499728) (lf 44531361898505) (lf 44531361898505)) (node (lf 3154452497) (lf 864783493069537320) (lf 3154452497) (lf 3154452497)) (node (lf 62128917192777) (lf 891803996086911014) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986683961) (lf 130853024677926) (lf 7986683961) (lf 7986683961))) (node (node (lf 118207768879239) (lf 819734301850910736) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968418967) (lf 864786791604420654) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973286937) (lf 108860778528776) (lf 5973286937) (lf 5973286937)) (node (lf 3326247) (lf 8560172045895129923620) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3342703) (lf 1153056757691367492) (lf 1006706695)) (node (lf 88253503491431971867082756) (lf 711654508668895260) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819292335) (lf 13690896460) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 6124994650483552600078) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049483) (lf 94568939651116) (lf 95118293049483) (lf 95118293049483)) (node (lf 128105521160329) (lf 7084360459103108497438) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877828) (lf 891797948303196180) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13503521126143666995246) (lf 101165136543766) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12013707411) (lf 702640712344371216) (lf 12013707411) (lf 12013707411)) (node (lf 11216124825265393434640) (lf 963862686750916648) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 64327135043605) (lf 972885282054144068) (lf 64327135043605) (lf 64327135043605)) (node (lf 3162371) (lf 129755526299716) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 1008885487811330064) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655849) (lf 123156980039726) (lf 3825655849) (lf 3825655849)) (node (lf 1728715) (lf 9002758780282980319240) (lf 1728715) (lf 1728715)) (node (lf 3375425) (lf 882796791798988838) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 783715955024183312) (lf 1071975465952673872) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 7527046286976412385308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 10402988040) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 7305649321597894688782) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046286980976582794) (lf 12080144436) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 10603790366) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 11007123492) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584194641) (lf 747680006884605974) (lf 7584194641) (lf 7584194641))) (node (node (lf 83418980840614172431630340) (lf 8264898028930557345808) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 810742498443296812) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 127553751547984) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195149) (lf 2097232) (lf 3195149) (lf 3195149))) (node (node (lf 101715094462601) (lf 6641584554839210524696) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 112162266251316) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338079) (lf 8560181037701221892104) (lf 6510338079) (lf 6510338079)) (node (lf 3293511) (lf 7969876246530466807864) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 9076897063737167347768) (lf 1597575)) (node (lf 10478164980977407000588) (lf 7084360455804573614104) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564827) (lf 12214730806) (lf 1564827) (lf 1564827)) (node (lf 843811) (lf 9076842994153359736840) (lf 843811) (lf 843811))) (node (node (lf 92918464454789) (lf 85766739353628) (lf 9003074076237361938520) (lf 92918464454789)) (node (lf 2751782949) (lf 864776897878818844) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878448541828) (lf 882790748511567884) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807456308923179341512744) (lf 127553281785876) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671480971) (lf 14362001475) (lf 10671480971) (lf 10671480971)) (node (lf 131403384938639) (lf 783718701655769128) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040648847) (lf 2097275) (lf 16040648847) (lf 16040648847)) (node (lf 7986667575) (lf 127554355527716) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238650327059) (lf 7895990169053459496976) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424767508519) (lf 1008900880974118956) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401673) (lf 7305577260705321746440) (lf 5973401673) (lf 5973401673)) (node (lf 3490079) (lf 7969741127546529169444) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 8560262135479863541828) (lf 9463472261)) (node (lf 855771350710796430) (lf 112160387203096) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058205) (lf 12885819456) (lf 12685058205) (lf 12685058205)) (node (lf 8929278100447367282850) (lf 8707691942095406694412) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 783720904101576748) (lf 1155085) (lf 1155085)) (node (lf 7046897705) (lf 756691603649003550) (lf 7046897705) (lf 7046897705)) (node (lf 48933166964745) (lf 972862741193359374) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429720636300764741676) (lf 1062930883168305172) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5435957261) (lf 7895891089861657165840) (lf 5435957261) (lf 5435957261)) (node (lf 7583686673) (lf 105564391079976) (lf 7583686673) (lf 7583686673)) (node (lf 12396716465226405969936) (lf 1062940781927301158) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7047159865) (lf 108863999754296) (lf 7047159865) (lf 7047159865))) (node (node (lf 118209782145171) (lf 864770298930003984) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 95663149350958) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564376728) (lf 129751499767816) (lf 14564376728) (lf 14564376728)) (node (lf 3309873) (lf 8707755005684329529380) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1543626759) (lf 3375481) (lf 1071965570347958342) (lf 1543626759)) (node (lf 88255274414894044026257412) (lf 6420223628153316507676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564847) (lf 1008923970718318676) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 91268994875406) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743109) (lf 13087637548) (lf 95117487743109) (lf 95117487743109)) (node (lf 1044936279962468488) (lf 819741998432305182) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1679563) (lf 1071941933398343700) (lf 1679563) (lf 1679563)) (node (lf 16040943791) (lf 127553416003606) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161436819) (lf 6420178585559972954128) (lf 14161436819) (lf 14161436819)) (node (lf 12282405043) (lf 11275206696) (lf 12282405043) (lf 12282405043)) (node (lf 102762974708232082422267924) (lf 1098986071620747332) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3227907) (lf 13288210502) (lf 3227907) (lf 3227907))) (node (node (lf 48929945346057) (lf 1008885488885170192) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543157) (lf 100067638165556) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 828737103596027912) (lf 1810525) (lf 1810525)) (node (lf 3522881) (lf 891803991053746214) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 107212048302096) (lf 1062977062656868432) (lf 1122313)) (node (lf 88859811120685952419553314) (lf 94568469331996) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 882790748243132424) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 6789149494732342476814) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603766799) (lf 12886237248) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304812884133) (lf 8265105202209998159902) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 13154607172) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577896691) (lf 882787995705966614) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 6641602564839673528336) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025331) (lf 8264961094718503436332) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415255) (lf 135250333057104) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244303) (lf 134154915053656) (lf 3244303) (lf 3244303))) (node (node (lf 119307280490633) (lf 756688305919426584) (lf 119307280490633) (lf 119307280490633)) (node (lf 101716973658265) (lf 117659824472116) (lf 101716973658265) (lf 101716973658265)) (node (lf 12986944728738600517712) (lf 1153030365385375752) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457353) (lf 1153029269094957112) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 548871) (lf 3178833) (lf 1062950674377605176) (lf 548871)) (node (lf 7969822186296669536392) (lf 7084324427007554584600) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516157) (lf 864791191529979958) (lf 516157) (lf 516157)) (node (lf 1585320401323098192) (lf 1098953083654373384) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 40134926082057) (lf 89620398800920) (lf 1071986461069115472) (lf 40134926082057)) (node (lf 96218610196615) (lf 7084360458003596869660) (lf 96218610196615) (lf 96218610196615)) (node (lf 46734412161093) (lf 1071941932593037320) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 1153029266276384782) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961448974183116652550) (lf 5637734467) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1062944631225090188) (lf 6641602578033813061672) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 1007696) (lf 130305886822541) (lf 130305886822541)) (node (lf 16309182643) (lf 8707836062781040951318) (lf 16309182643) (lf 16309182643))) (node (node (lf 702645114753925252) (lf 774698306382430224) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 134702591025317) (lf 8265006130714777223212) (lf 134702591025317) (lf 134702591025317)) (node (lf 972895731106496662) (lf 1071984265065775208) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3408153) (lf 134155988795496) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1089541) (lf 3440987) (lf 8707755023276515573828) (lf 1089541)) (node (lf 121506572181645) (lf 8264961083723387158552) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548349) (lf 12885491776) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 90169349013516) (lf 1876163) (lf 1876163))) (node (node (lf 756683911430455428) (lf 86866250719262) (lf 9003083094431732973676) (lf 756683911430455428)) (node (lf 7046766631) (lf 918820091528314908) (lf 7046766631) (lf 7046766631)) (node (lf 15503909063) (lf 1062934733606715404) (lf 15503909063) (lf 15503909063)) (node (lf 15638249640) (lf 7969732111551181389844) (lf 15638249640) (lf 15638249640))) (node (node (lf 11745353871) (lf 917571) (lf 11745353871) (lf 11745353871)) (node (lf 1071961176664227982) (lf 810740299420041256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130855441318030) (lf 972867689868099620) (lf 130855441318030) (lf 130855441318030)) (node (lf 16577650871) (lf 17181212708) (lf 16577650871) (lf 16577650871))) (node (node (lf 87421443301523) (lf 7084360451406527102992) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104703966975552176150) (lf 123156845821996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287332377) (lf 7305586267904576503816) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260709) (lf 7305739405685070168100) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074117765) (lf 3195245) (lf 8707908145663846449220) (lf 11074117765)) (node (lf 319523) (lf 117657945423896) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 688200) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 1098955282677628940) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217707533) (lf 864785690750451747) (lf 42334217707533) (lf 42334217707533)) (node (lf 128104447402149) (lf 7084324430306089467934) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745221) (lf 698140415546802196) (lf 57730333745221) (lf 57730333745221)) (node (lf 1067481769849749676) (lf 9002983966861419020308) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 79724123619464) (lf 6198808649475800924176) (lf 79724123619464) (lf 79724123619464)) (node (lf 7583834157) (lf 11274879016) (lf 7583834157) (lf 7583834157)) (node (lf 16309215443) (lf 891813891691561016) (lf 16309215443) (lf 16309215443)) (node (lf 17248936127) (lf 134152767569976) (lf 17248936127) (lf 17248936127))) (node (node (lf 6715326495144419672198) (lf 79170474934288) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515577) (lf 112161863598126) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 7305649318299359805448) (lf 761931) (lf 761931)) (node (lf 3359031) (lf 9003056033251550101540) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3539321) (lf 8781623065464292442182) (lf 4765048839)) (node (lf 125906229469349) (lf 756690504942682140) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197728441) (lf 917588) (lf 141300197728441) (lf 141300197728441)) (node (lf 9003074085041038983332) (lf 130851414065166) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293049477) (lf 918829992434565166) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452171) (lf 7527136360068471586846) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 882790749182656534) (lf 1679437) (lf 1679437)) (node (lf 62129856946281) (lf 6789140491931134230550) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190509587) (lf 8264852992934283558928) (lf 46731190509587) (lf 46731190509587)) (node (lf 8929043885775664726162) (lf 783720900679024684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 1044943975603830854) (lf 65426915254295) (lf 65426915254295)) (node (lf 3547567) (lf 17181491270) (lf 3547567) (lf 3547567))) (node (node (lf 48932092846089) (lf 8264843990133075312664) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543129) (lf 864790092018352180) (lf 4362543129) (lf 4362543129)) (node (lf 6241820701) (lf 8560172030501967134728) (lf 6241820701) (lf 6241820701)) (node (lf 3260741) (lf 8560262118987189125158) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 8560262128882793775160) (lf 1138821)) (node (lf 253979) (lf 94568200896536) (lf 253979) (lf 253979)) (node (lf 1007679) (lf 12214403126) (lf 1007679) (lf 1007679)) (node (lf 140752589652184) (lf 8707836055084459556872) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 79791760605869319544422404) (lf 10201096216) (lf 1108016358136594512) (lf 79791760605869319544422404)) (node (lf 100617059360903) (lf 810733702350274588) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 698139315498287116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 82473304375316) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365063) (lf 112155823800387) (lf 87420906365063) (lf 87420906365063)) (node (lf 3154436111) (lf 774711500521963560) (lf 3154436111) (lf 3154436111)) (node (lf 1062962225558880396) (lf 15570264168) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443654372) (lf 1153049058022850582) (lf 16443654372) (lf 16443654372))) (node (node (lf 810733705035423876) (lf 94567664025616) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9002857885867424759972) (lf 94565516771372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 1108016360619688046) (lf 1777753) (lf 1777753)) (node (lf 3391773) (lf 135255768875116) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 972885277557784644) (lf 4630585349)) (node (lf 990895282651873420) (lf 105563317338136) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074925) (lf 1008911876090396736) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 129751768203276) (lf 1892547) (lf 1892547))) (node (node (lf 1138699) (lf 10603749406) (lf 1138699) (lf 1138699)) (node (lf 3825541157) (lf 85769423847452) (lf 3825541157) (lf 3825541157)) (node (lf 48933166964805) (lf 698140415144149006) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726091) (lf 7305793440084505690132) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973581) (lf 6420151563962208682000) (lf 1140973581) (lf 1140973581)) (node (lf 3154485265) (lf 7527091329569755938856) (lf 3154485265) (lf 3154485265)) (node (lf 62128917192781) (lf 1098968479434702884) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986913337) (lf 118758396592166) (lf 7986913337) (lf 7986913337))) (node (node (lf 100615985504407) (lf 810727105280507920) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669479) (lf 98967723868206) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 91268592222216) (lf 6510288969) (lf 6510288969)) (node (lf 3211559) (lf 9076626836764408348708) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3162479) (lf 8781713136357328388164) (lf 13221798021)) (node (lf 1466531) (lf 6346391615862070296604) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 15033172040) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 1153051256375050252) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321394720907) (lf 918828892922937388) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716168319113) (lf 783713202218582046) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933703852041) (lf 747682760227078164) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 9003074038853966594068) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 6715317483540607893520) (lf 1204243) (lf 1204243)) (node (lf 7583637521) (lf 92366493614120) (lf 7583637521) (lf 7583637521)) (node (lf 64327403610181) (lf 1098979474550980664) (lf 64327403610181) (lf 64327403610181)) (node (lf 16510730430) (lf 13153992772) (lf 16510730430) (lf 16510730430))) (node (node (lf 7896026205551489900678) (lf 9664266256) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655861) (lf 963865985285799982) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 747672310303211528) (lf 1810643) (lf 1810643)) (node (lf 3522871) (lf 828753596270444582) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 1153049061244076102) (lf 13355786375)) (node (lf 8412526040113757855906) (lf 6641602571436743295004) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140750441922748) (lf 698134917183275016) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274567) (lf 6125057700878335901710) (lf 7047274567) (lf 7047274567))) (node (node (lf 6346382602072256233604) (lf 11677491246) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7315234853) (lf 86867056328734) (lf 7315234853) (lf 7315234853)) (node (lf 59928551710789) (lf 1044920335768289302) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211025) (lf 8560027923010472411158) (lf 7584211025) (lf 7584211025))) (node (node (lf 29139004465157) (lf 6641584550441164013584) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325255864341) (lf 7527082324569524437036) (lf 64325255864341) (lf 64325255864341)) (node (lf 103366625961301253300994070) (lf 1107994370387132486) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3293449) (lf 15972810832) (lf 3293449) (lf 3293449))) (node (node (lf 84122774184073) (lf 711652309645639704) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974313) (lf 98963563282484) (lf 101717107974313) (lf 101717107974313)) (node (lf 14832738461) (lf 1153029265873731592) (lf 14832738461) (lf 14832738461)) (node (lf 3211591) (lf 1153049059096592422) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 9076843020541638803512) (lf 1138823)) (node (lf 1269899) (lf 8264925054926368129048) (lf 1269899) (lf 1269899)) (node (lf 1548443) (lf 12214501430) (lf 1548443) (lf 1548443)) (node (lf 876645) (lf 8707908112678497615880) (lf 876645) (lf 876645))) (node (node (lf 92918464454791) (lf 878297595318222876) (lf 9003056061838852423768) (lf 92918464454791)) (node (lf 8486322021408760414342) (lf 7527136358968959959068) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112163408068740) (lf 738675560435449868) (lf 112163408068740) (lf 112163408068740)) (node (lf 7584161865) (lf 107762072190996) (lf 7584161865) (lf 7584161865))) (node (node (lf 10671497359) (lf 7516880963) (lf 10671497359) (lf 10671497359)) (node (lf 96218744414351) (lf 7084333443002902364200) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040681671) (lf 16375832692) (lf 16040681671) (lf 16040681671)) (node (lf 134706416615604) (lf 108862657576996) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 30238650343447) (lf 783705504831881232) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 918828889500385324) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348809) (lf 78074452492296) (lf 53332287348809) (lf 53332287348809)) (node (lf 3408159) (lf 17181884534) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 1098986069003206724) (lf 2483200005)) (node (lf 10551960965571011592206) (lf 83570400493592) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559213) (lf 117660629778496) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 738667310071709708) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 107213658587176) (lf 13624254603) (lf 13624254603)) (node (lf 57728185999397) (lf 123155772080156) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874311) (lf 882790748645785614) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 891794095449096212) (lf 1941613) (lf 1941613))) (node (node (lf 5435957263) (lf 684626313029550096) (lf 5435957263) (lf 5435957263)) (node (lf 7583686697) (lf 7896071247040891846696) (lf 7583686697) (lf 7583686697)) (node (lf 53331750363153) (lf 91269867634726) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852597337) (lf 135251071254566) (lf 7852597337) (lf 7852597337))) (node (node (lf 118209782161559) (lf 8264961079325340647440) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505322663) (lf 8265006131814288850990) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509721) (lf 9127460872) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178801) (lf 1153029267752779812) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1543577607) (lf 3457393) (lf 972886377069412422) (lf 1543577607)) (node (lf 88255274414894044227608610) (lf 711654510547943452) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819292319) (lf 963882477960216652) (lf 12819292319) (lf 12819292319)) (node (lf 15638241477) (lf 6789077437138304417806) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093899) (lf 94565516730412) (lf 112710479093899) (lf 112710479093899)) (node (lf 828755251310133384) (lf 8264952079822667284510) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 99135164195684672269221896) (lf 85222083919892) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1648379043718709294) (lf 108861718052886) (lf 1648379043718709294) (lf 1648379043718709294))) (node (node (lf 14161191059) (lf 702640714223419408) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161132302352) (lf 117659019165736) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 102762974726248130400632900) (lf 1044942876092203076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3187075) (lf 134153572876356) (lf 3187075) (lf 3187075))) (node (node (lf 31337759301653) (lf 79172354080784) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655833) (lf 11677859886) (lf 3825655833) (lf 3825655833)) (node (lf 1728667) (lf 1153012773199069192) (lf 1728667) (lf 1728667)) (node (lf 3408193) (lf 7969876236634862157862) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 79169669586960) (lf 1098997064119550032) (lf 11208417415)) (node (lf 1368103) (lf 774704903452196892) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 738675560167014408) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 7969732108252646506510) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046286980775231620) (lf 100066497462326) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 112160789856286) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 11006861348) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584161873) (lf 7231952421693516349462) (lf 7584161873) (lf 7584161873))) (node (node (lf 86321931657363) (lf 756683909751963664) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593222676) (lf 98967589650476) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748119) (lf 129752774836304) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244301) (lf 127557845188696) (lf 3244301) (lf 3244301))) (node (node (lf 119307280507017) (lf 6715371531134182948888) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107875993) (lf 1008905279020630068) (lf 101717107875993) (lf 101717107875993)) (node (lf 6376054815) (lf 8707754990291166740488) (lf 6376054815) (lf 6376054815)) (node (lf 3342663) (lf 8707746009480191049784) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1153055657374416952) (lf 1204363)) (node (lf 10478164998020038606868) (lf 810731500642664472) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 918839882200711232) (lf 1466539) (lf 1466539)) (node (lf 106994141370981130044981282) (lf 1153049057083326472) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001325701) (lf 918820090991370268) (lf 9076897081329353392216) (lf 92919001325701)) (node (lf 22542605918217) (lf 105563585773596) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 891797947766325260) (lf 1630279) (lf 1630279)) (node (lf 15638249700) (lf 129752305074196) (lf 15638249700) (lf 15638249700))) (node (node (lf 11745222795) (lf 15033720928) (lf 11745222795) (lf 11745222795)) (node (lf 855780147877691534) (lf 95668786282536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15973564614) (lf 747687708499165220) (lf 15973564614) (lf 15973564614)) (node (lf 16577880279) (lf 129753378816036) (lf 16577880279) (lf 16577880279))) (node (node (lf 47830836371475) (lf 8264925050528321617936) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424767508503) (lf 94565516869676) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106505241) (lf 666607517010395144) (lf 48934106505241) (lf 48934106505241)) (node (lf 3522847) (lf 8560036937906308562980) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 8707836088069808390212) (lf 10000343173)) (node (lf 87421510402190) (lf 1008889885857841176) (lf 87421510402190) (lf 87421510402190)) (node (lf 12684992669) (lf 112157702848584) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 7969876222341210996748) (lf 1876069) (lf 1876069))) (node (node (lf 24740957888523) (lf 783720897659125804) (lf 24740957888523) (lf 24740957888523)) (node (lf 7046766601) (lf 8264898036627138740254) (lf 7046766601) (lf 7046766601)) (node (lf 57729259986953) (lf 1044920335231418382) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307900154029) (lf 1098959680724140052) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5435957257) (lf 8264825971336519286800) (lf 5435957257) (lf 5435957257)) (node (lf 4362444841) (lf 918826688061177896) (lf 4362444841) (lf 4362444841)) (node (lf 12396716473473078755344) (lf 1071947981182058534) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1693418338862694456) (lf 12348686392) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 100615985488007) (lf 8265006115321614434320) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 1008901980485648430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866687640) (lf 130851011411976) (lf 123159866687640) (lf 123159866687640)) (node (lf 3391797) (lf 8560262117887677497380) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617368583) (lf 3408249) (lf 1098987168514834502) (lf 2617368583)) (node (lf 99517413531813) (lf 6641584557038233780252) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564831) (lf 117655261069396) (lf 1564831) (lf 1564831)) (node (lf 15906676901) (lf 107761669537806) (lf 15906676901) (lf 15906676901))) (node (node (lf 112709673787525) (lf 810743601377476654) (lf 112709673787525) (lf 112709673787525)) (node (lf 1044936279962452104) (lf 8264961087021922041886) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15772262603) (lf 1107970730417373204) (lf 15772262603) (lf 15772262603)) (node (lf 1958119) (lf 129752439291926) (lf 1958119) (lf 1958119))) (node (node (lf 7748434236364146507923) (lf 6641539514444890226704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 7084333445201925619756) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400518164) (lf 1098986069473263684) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3293443) (lf 118760544075846) (lf 3293443) (lf 3293443))) (node (node (lf 48932092846103) (lf 123154966773776) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339638497305) (lf 7527136372163099492404) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321749) (lf 9002839845076273135624) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 972868784883367974) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852209159) (lf 9663963152) (lf 1071984262045827152) (lf 40133852209159)) (node (lf 88859811084653856798556166) (lf 6641611578635998052380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 891797947497889800) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 747675608838094862) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603750411) (lf 12885450816) (lf 25840603750411) (lf 25840603750411)) (node (lf 130303739076749) (lf 117658348077086) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 13154345028) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662547) (lf 972859988790345750) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339658901) (lf 6715389541134645952528) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322573477) (lf 100067101294636) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164807) (lf 17181139024) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293455) (lf 135254426697816) (lf 3293455) (lf 3293455))) (node (node (lf 119309428007061) (lf 8264898033328603856920) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288604825) (lf 1008905280094470196) (lf 106115288604825) (lf 106115288604825)) (node (lf 12986944728738600517712) (lf 972852292208951304) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375437) (lf 891813886658396216) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p32230 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a928e3c249008e09b238cc3e907ca2872389c4dd0a411b3638c86250e251b2636686230d9147163868c32a38702cc07751c1823a009214cc45708b60a628dfc455077546f631d8024a377054c0e448438fa6210a8dcc75710790966122803305e60962120c21308a242f412091b782a6062a8dac0b3025146ce05980f2a3631bf438a50dd842643742ed51af88fa197424ec507093946b612591ab8d1e0a628d4c5eb0c19469e227911ea34b174428f47cb90c61f2a8d1c47d0cc21272121c45b048508be108822ea34302cc078519f842e0844078519d849a0b8c012517d80b645f28cdd0bd07fe06128ccc39d0501427e22784688fdb044c0a547578eae1fb4250501d8cfa128623b84a0892b11f424a5013a03a1ce439b9012a03b407439e909ea32f11f4021849ca32b0d74212514b83ee452a8c9c72f0e5a403a8c8c41708460c0a8c7c24b0d1618f28c6c281231720ec3b4518982b615dc2a6518785921a2c0368294a2bb01a48ae518593621c344ec5183811a1e8e3d1918190d61daa3ddc85b0f7545fe34e827f107620f23dbc8690f6d38c609e8e30a2fb11dc250808d0fda21a43b4481190c620428bcc47d22cb010c24d47478bf21d4a1bec65b0d860df428386c50e8a459438c8423082e0c0c86f83870e02346467d87331a191c0633f86a086fb196c36187010e8e0df426e9178a2f70914880825c90c310b423147638ec621828bcc50d0bd61d4c38c90ed0b8145de19b8a6a891b11d4246517590d21fb28b9d1731e620a7478e517385660a9c78851718ba61764286516f800a03328b3c24504b1458e03580a48e030df432d86c30d8a039407582ff0a02036428482f922c61d1c3a282150e1e18b431c863b004a45bc350870095e701a403785208e031c048b38af300e21482579c5d708420f142c68af2a2cf01d418f9166a2df1d14380916f01320b5c16d83fd21e545be31685d722de1a7c16d516f80d601bc8b4c58d0b791c060398700981b19fc34f4af38426341467e8d0d19c21bdc2618c4b15e6068c60651679a0a343467c8cb10dee04dc18789a08e0301ec290437d8cb61d143a3837d0ba618343a98719217a1c3c31686a10dff346468487311a190df63a3865b0d8a1b0c38085010a120be4180860d0bb610943a986ff08d20df438847018e8e1d1432d86c30d8a42dc8b3862d0c761c0489085eb0ea61c6421b90d5084a0bdc23490bd21da0e241f686a1052645a28b6c4750c8a130c246516b8eee1e928b4d1691ee63dac3988f68a2d345ac8b48f590e623d4a8b5cf2f1d363ddc15386f714d22d3c0b58a00a2d345a43988f371d460a9c37b8551169d45a67988f1d1d3a0a742a889fd0b662d328b3c65b0e1d459632d84fd0a06458e38791618dfe176a8afc36b0c8e00dc12d515d85c202e4094515ba2b604f40978e60a2b7388c09b8e2aa2b3054c0c340f988be1d3207ac0f5001e03e2865c4572195455e393874aa2ab083c22481970471454e41a88370fb545461098240a29f177c2d185fca29b1d44229874c88e715c40c7c81d0f3106260c48011031d11c612480410cc60e1c1678272815b11cc2088470815702b400680aaa29701ac055475b809a125a3acc00b0eb61d623c4c8630f11452622e874ea28f195c24a514584960eb41658296a287191c12c51418af212aa18bc0b9062e04a289fc35d077944f6026818aa277054c0e6513988fa09240278024a26f19742818494a26b1974281849c909f21a44274cc19982176a899c665009e12623f4c82b0fd144c643587a2a25f1bf4394512d86d2100a895c55114611eae0aa84248ec31d843d540bb842e02ea894c5eb2243137428647678f3e180c3b388388f2b44843ca512785321a2c347874ea24b092c14c512382a6071a85ac5ed21694486437882ca23f0b84192511d8a3a3d7288dc3ff21e1090e1098127048544161089104a2331b943a6511784961a4414c5115887211ba889c43708d91dde42d8776a207084488151118fce1e0642987809093216c424510f8dfa1c3a886c5eb0a191f163b387c4a21721ac3f151098d220a5a003c0070002192435d848d1092216c3f2481990de2062883c78f105d207e41b881e903b1d8c40e51058bde440e21c822ea2031fa441587a8a16f17bc85b50ff8f82218c3c850fd8fc621ac41f50fb8d5a1b1287cc2e1064143de340869ea1eb0b843608263060943ce32a87110c5a1a7a354c6a90e6e1ce47a046a99e861cec7bb46a78d4e188435448579e8e3df439e8f868ecb1d9442b50f1886e11a2877c3ff08d143b61fd90baa1d70f14194c41f065143a6074822ea1cf09341278424a1cb0b8418450e38e5a1cac7bb50e18fae1e3e436878ea1bf097c21d8302a1bb056c12047bf90da1efa240c4810906176a86dc5930a8a156a86cc5450ae1435e1ae90d585c210ec21250d38a86176a868c43d02fe08b2867c22f045610f40c550cd86b60e92865c213035e0902864c6610935431e3d0883b90d21eb23eec7670fb9187e3ab883b0c3d43160a98024a187084c12150c18faa42fe43787948f3b20dc3ce50bd87f242ee21a8468a17310ec18250b7842203b485ac43f045d42ce319862b042609040d881af0e5108b6108822ca16308342f1842d043d181e10785f5088a08e2302c6070b861812857c6b50846176a856c4e30a3d) (ReplayFast.packedGroup 6 0x1bdc7dd51d788be430a867ce771f7e3e747e1805f219e024a8c9c1c9039a115c86150cf8ce2017c3d987f5219e3ee425b84a0a31b194c34f517f899a12d47dd51438d2212aa893c683095543a693a860ca19f49243998fc290df076490e486d80e2475a435c2a9231921a610890ce90c719c48bf485b8c82493a1bec6ad06f9215e12591268d531aa442b485980aa496a41bc6e9248920d602c91f68cf3019c33c482b80ce48ca414c72b2325209e1229142843f083410f4235841e08d211dc20f04751f7e2f790e884af091412b425d848a097212ac24504a9096e122825a844308341104223841a088a10dc20d04350876106821c891711d4245449188ea124211cc20f047108de10782368507091c141427b848e09ea251c477094509fe123827e84fb091c13e44a588ee12923c2c4c70f091f3e3ef87ce8f3f1f7c3cf47938fbe1e4a40ac83710691f4e41b88148f1720dc3c547718fa61dc23afc82b0ebd1fd641587f48eff20ac3bf480590b220123fec8590ff91fee43187fa8f83218c3e0475d90da1d72400c86d1001208e43788228f8f21bc3e3480b90b6202a3bac86b0ee91d5643487548b9b20a42e64825904e1732411c8230b991d7641285cc80171d7400547558eaa002a3afc75f001547a632d91e8876f01841db51f98bda18328e9c07923a50e5e1008396a313019c8fc43c388fe0f0a14cc24b0531461e125918684b3192c12c44838906462280ec0672039457e15b915e8eb711f43ad5283889e43c289bc47d226d44d623e9134a28f11f48a3431780e60c5a85ac2112169057e10a815e85d30934174429584960a52149c24b052508a61088228845708441154231842208c213ac24904e909ce124827284df09241374271849209c2148c24b0521125e23e8496895711fc2554367849e0d9a2a6c4830a9909b6124826c847f084c11f423d842608f224cc47d093149263469248a28b01dc8a2515788b2455a88bc07b222d44ce23e9132a50301840338e6ea4ff107c20d83bc8617069c0124307860e1054185527d8ba2148a93dc66122c949e60b082048f0b00e43c2517f854e45fa93bc47f0af20f0a93ac5d10a410e0e32e8382a1af115486b527380da0b2490547b58fa61ed2927c2bd249d1276155849ca4e31374288517f848e0c44376917ea4df010c8f0406582a201928f6d1ed0d3949b62ea858ca4d7092c1d7868f052549a626e851ea417092c9055267905e203e436880e8f0b11d43228784a25f1a3c1d7912e891f11d42474281848e0a0224ec2470ce21272932c12d011946ae03b824b077246aa931c65b221d498633784a08c2f185c34e51098496442292fc02b03c6023a92ec11f004947ae12391eaa2130eb4884525b8ce247da92cc6450cd61bb434e5257827202328ccc6fd0cc24662905c68f2415495635686c290871dc4421869ca4a7210c3b852518dca4522927c6f30d3949362f59246a47f07ec91f524ba31602228e8c07923a1492623f80790b0612aa004c009020d211e4358846a48f13742ed477990d21de2428c85b10a14916178864909ee4862921c7ad06a91ede12387b6a48307f491fc03f0151215636a87b50fa621528fdc65723f5126e23e8049093548f617884f7019948ee0e985bca4731a0c90851f7848e0a948fb52378ca61ab4363523586de15540ba5233873647e2918c1fd245f00fc052522d88a642f28fac06723ea47e2915c24b221148a60f780a8a3eb47d43da52278caa1c02912c47d0935488e2509221820e1df43f847b784fe0d5c3d6c7b70f59478e33e806723c5487e22683bb082611a2906c685059a483290ec0390aa2054424781a50fc21e0e4348782893b0e6c140438388fa12721bdc38306f6109290dc4dd0a45024e1238092a4331aac35d52178712062290ac15103494746341847f23a1484e3178631004919e623b83a10cf247e48f7d1ef0fe91276024849ca423195c34f514188fe1a048a043b78cea12821d9c3b3076e1092907c61522f90a5e1258296a41b195c352519987121c52049c67b2331024604880010125482e1d78296a41311d4017848ea27707c489d51fb88fa47ea903c67d22f948168f386c2a40704640a552018f1e1e5a8c0c51d02951f8e8c087e2844b08940c651ff805e4792368c6e90da147f6123867b07420a028fdc04d093547e6123867d050145163429144a31b091c0ed839b231a02428fbc30f04fd47d63e987f7203945660229158a3e7117c8a851f1a2161fba8f1d1e30f6947be41587b28eaf1d5c3f045778aee176a8f6d175107947ae188827ea3d31b148f3c6330e1d479623a864d0a9e123a8f1c7d30fee12828b2c47f22c91e162a8848e80cb11d403284b10ad619e43c281a4a19319848bc4e3788fa4322429c3a110a51fce01680291c6d1e163c287f28cf319e42b584a28edf20ac3b751e183ee477e03580a887871a3403784aa87830f0420c83c2a3bb00f40a091b2a3b71954352515f848a457a429c24710a5476622990eca3af07340e58011022e02928eac7b10efb216c3be51d38c7218b48e8c57b0955473e008800d038d473600681c890a719c403182808f0b214c3c2439785aa02aa1c9c39708260e4a884c07b2211446622e9118a39710a42158b76839f073c74a81e31e81073e0f081e71d35072e0e78019039547267ca8f2706e2)) (q (ReplayFast.packedGroup 6 0x41672d8f11020a00c473880651da640743fb87b50cfa018418a823f032a0e6442848898c9a123a18aca33062a068c428c30f05050416082928d1e2d06560ca8af1032e302a0cac19b03322b72082ce5b1ce2019408291f5006221448b9819490a30414032829b253d0c5611f89ec820b01940188e711e3201bc9498851015602a40958027008600f401f8104832b39dc8678abc820b08fc769805d062a222457888ab032a04140588e269113017478e8f11032606647138f15048e24240588ee8862b01744448f111c4e3c8495b80b1062a1dec0834abd93f62d040cc8abc9cef27ec5a0819b1659214678c8e7100ca01bc94984ab0cd20a6c42892a51e22017478e8f211e2a19144314e75861e09fa428ceef1dca3bc402f83150dd6185e13f87b11076214441e86170da939ce16680a88017002c0834e6f8086394632b849880cb00c42de80649c4b0d741c74c23861e45fa4e5c6810d49019678c928f00de449c95040319cb6019471289cb006200f47388c231ca608047cc8f171ca23c4c78882a31f6939461008e511e2d308e100803d1e2e39bc61180a11e263c6495c8f1c984701b40308f19014e0a6c78e866f026e1bdc25087f122ea202c41e853d25521a742738c231e2939be10092b0989710e4116406580ca38944e58e711896394e05086a69ca3018477392851dc9308e31f849887573bb4773873d1ddd01967288e71139638940368c4b014200c4729927303f6092c01e81d30a4a4a44345829707320eac1fa8ed302be4a1c78b8c231d4e3efc7e180651f65394e7898ed31e2e3c6c2b28b41057a3c72728ce25139600c401e8e711f7607ec7918e531ca239e47378e771cea19c4033856509461fbc88587851cf639ca791ce25139600c47388f19189602847cd8f22a3eb47d47724f9b9e2247d47cd8fbf054e4a027cdc56522e62d02791cf9b1e4547d602f8eeb1dde0a9c9444c4b9e3243a495a92b3189214ec6254fbb9c4a272c73892b09f6b0e6c8fa4e2580de0f0c8938e2504024a5c7894fab8a4613747cfc0b701e13896037912707864a8a4e5cf19139638927ccc2cd00da029a779c24b0049272e4e58031007a1c4c24b4e9386c6057a4e5c031007a4a52453cf9f1f560a9c7cc40319c4e3c649578031139639c41008e25114e3c542798e929dd33eec94c4e939e32272c93a912102922712453c06f0786449c8a183c11d263c4c78e8ef31e21041608288a7001538967128f17095a3c52712c06f224e3c542618f1c80171df400540318062396a4e3d1f1094500c678c8031255e3ed495d47579c4a3bbc7758ee90cde018401a8757253100c695780311e32272c7da8149138d3ebe40587e480634abc738806f0786450c0184ef387360aac59680a113693a4e7778ee70e663bca018c03103f63eba018ced31e36017478e8e931e2a389c788878502a200c423a80b1048e3eea7dad24500de449c7da8fb309863efa73dc7371cf54aee78c89cb251a39c40a492b4a5730af437b8b44984715945a08c23069a312a95bc05f048e3a4c7138ed302a200c40588758a56b2724959cf171e36159476952afa54a4aba958cf111e264ac41cd8ed2a5634ac41558f1ca56347d478b52af808649d49128497254f197493852a580864a5603792a4a51b01bc89351f7808643ae32b9224a19f115c11e4fbd89c202ea7d8cd250bb53ea622a90ea9ce339c47d846a38ca61a8a738d0cf00d63ea48938e71007a3ef478c50cf80d63ea48938e710086004478c924503ee464a7ddc7550fc13ea67d48fb180d639c400891929f373eec1538f9a9f533ec478c8e710022010c01e8fa91f7b07dc04d89c71397396c0988e26938f272487489cb138e164478d4fb19ce200440359193249207d40fb8fafa52a3eba7d4c06b1f6a3ec49249143232607d40fb8fa9219e3efa7dcd0fd25513ec69468fbb09863ec27dac4cd09823ed27d3d2a90c8a00e441f910b091d3c8e7dd8e751f3647dc33892ab107620f434e92a90c823ec41c18fbc9ce33c8c03592a700d63ee48938f231e320a6c16682d51f3239c47d3805f251212b47d286570e261262956c5990b6628ca955c05f061e19c413f52a98c8a1a72949c68909553ee69498fb8a54b12ac31092249f733c8c03592a5254e3c647dc829b1e260b2494f52a7815207d478952a5a4924a8e78e8f1b0e623c92950cf1d099a3c6a7e2c6f70dde3f127d7cfa91f5e1cc47d5529989e645b2946c4b7095a3ed2791c06b1e324a3405491e103de4a548938525251e19fc3518e931e360f1c32b86551e2a0e4c791855106de2fb2946c06b05364a3494c82cd224e4a7a940d2811cee4a247ce529f9cb63c5c788929d80c24a2292dd25b20394a66946806b1e324a540fb80a502564a64919529b8cba1262919ce5b1e3a3c5c030866f0dee48ca94cd249252f3c743998f24a52b3c6c39e8f1ca51b4a34949c1f70b794a462ea8520a51b0f1c0358f19251a449c947cf1b096a3c5a946c2d922863ee2945c0cf00494a2680e867d061e496a73dd2250cc239ea8eac5ed045545fe08391d504fd3ee68bf8fb9096e3efa943c47d004a034c24b5285a03a19f418782a324b71fdc3da827e9f3f0af41518f9ea49f1a2c14a5245a48a3ee42568fb2a48b130425a8fb0a19f3e7415590cea46712843f8880b243b15042fc85bea3ef) (ReplayFast.packedGroup 6 0x10cc0618220a7c340c470084b320b14f7e04b814aa7bb4b7429053db8a8a16542ad53d98cc609d2274c5cb09d215629ebc4a90a4d0c9e3728323864e106c19153b3887a4eca9eac0a105bd4f4e14283c0a76f1c9c9db53d1850a49fe93f8320a79f196413a53cd8bda43429e5c0e304554ef6229875127794f263478292a78f4c240a553c58a92057a9e1c44f21dd4f062548712a77f173c2c4460f8bda10e411684530ea2183c23653bd886a0fec23653bb80e60a429dcd24922860ef29dbc1b7077d0dde217825307c20dda9dac4e501754ece0bf8228a763197c13853af889e43b297fd2ff0d8d4eb6381854ca757169451853a9875a01dc89141558e0a05529d3c7510c214e9603b8290a74717b430853a18e361d029cfc4150822104c14283210e8a0ef29cec35b079e0dca9cdc5df0b4a17f29ccc0e322094e5e2d2855aa72b1374285539381420ff410553918a8a164c2b847c58f8a219a9bec4e526f94e3e14791be8d631134358538d87e611a29c5c5fd27132054432538784be0d7c1c6535f887e0384114817702fa0254050919d26bd4e1603c8208a6ff03749bf538385c20464372845d0649403e34c900ea7031a1434f537f81a200929bec10d01754dee12f82d6a6f3197491253778f8a205a9bac0e502994dce34c8740a6e317b485a822d008a03540bb80248c1f07fc307536f84ee0e8a9b6c7cb0f314dae14991170dbe14929b4c68b05254d9e2f6822ca6c310fc9b053658f26205a9b1c7dd10cd4d862f6932ca6bf03841148309060605f49aec65f04e54d6e0bf8390a6b3097c1c7533f886e4cfa9abc70d0e7d4d56253863ca6a716dc30753518e1a311a9a7c5b70c194d361c486cca6971664302534982d2087a9a3c395268b107c182534388d2106c182534188a61d44237533f889e11ba99ec44f06494cee2f68c4aa673066c1d25337885e1794065822382e6088a99ac3ff01594cce3a8933188a64452997c7630e854cb6070822ea6571e3c3c353298cba4c9e181932585ca1b0a991c65b0e2218cc3615321889a0fb485d531f809609b298ec285063d4c6e32c826ea20717b488153198bda08ba98bc44d07ea11b298ac651255d4c4e32c804104e14c4602a813301114a8e0f092a30f460242987c0450315431603890c4a61b19f413f530ba55e04e48c1415582aa0d9a984c0731e2d4c1e016813923064bb2982c13901214c0e33886470dee1a72980c047029922262aa88889e2701cc7894225808a08940c690e725154bfe3198714a3eb00ac26491f4a5fb011c13852fb8562193c1b880890f46096a967c04b259d4be60068272a5ef052c07a4225808a089297ac077075a0a5a979c04b0cc60e2c13952f18a0a4bbe0248496a5db191c95752eb8f760d52974c66f097e00b4421c64710851ace35982e8a5cf00bc04752e58c8e19ac3769245255d4996014805524c94b8e1619108a5c315ec8a146eb805219ac09d86eb1087210c04652df8cca013c91252dd8aea176a3d3c7a704b54b6e0f38090875719ac1d552d98ca212348b384e705d646ca96bc04d1c6d4b561768354a5a7193c95752d18a32176a8f5c67723d54b3e1688659259b0e1413952c986da4b2236cc6550d3d1b5e36b86190db14b2e328848ca593193c12d4b2386d62c8a963c675005204ec8be52c589be1ad2961c35d077d1e9e3d38174a5831a0c8ed52bf8cb21a9295ec6850d494aee3488294a57301b405452b78dee12dc34e47738ee6033295ac1f722c54ace2798b3ea1fb123487e869ca56301a40a081f701494abe01982ed22cd4a8e01c836b04b5478602082d323c14a86031839b05014a7e4088824a533198c139529786ba11541df52958cb24a3e34186a4a50f06ac0af528580d607d405452818cb209c2922d131107e1a72919c65722c9488601d865123ea0dac3f5876104b5487616a80a8a3eb154424751f1820a1e828f6c1950d3945fe15984c7219d1ede02f830f0ce21eda89ec041060d433e32891672202123a4e4c297052a09cc86b82708327064c3aa4963939224dc0cc89629f87010c24b4fbb808209b27dcc06f014d1e9e3c087a69f5f010c0534f9b82fe10f42f7822c9f3300ec323869d107e442c898848d22ce139c17591dc8eaf19c43ab4f238ce20ab413f45158ea611943a7450f8a1e174428a4f218cfa019c188925a927b00e449e4f17863a1a2c8924f13863a493a778c025037204a2777cfb906291ac61fa846885f30be435880b49ddb139c3614eeb889a11aa774c6010eba20ba1dbc061076e0c4c9104ee782a644f2772c35d07193b4e34782949d4f17542914e7b8bb2148273cd1f1076d39de31586c29ce31acc05ac0b505d1396e18a84f313d9302e22890c295e319fc3514add89e245b2519d16d13db3ebc29e493d8aa2122a484c459084922ae3c790b0893b018c24e48518e8a14923dac5b30b3224f23abc6450dee1a7441e883b25550eae25086eb23d9065641e8105a2ea4072032c5eb0a1500c672d810500da00c403282cd03290196082806d006201940cac0ab015200f40a440659e3239c40188065020a0654036914305923c5c78c8137075648cc78981df1e350eae09b8a330aca48cc78d4315806a4a620cac06d228606540548043007a1d5a0caceef00da450c775866f00c212843f8880b05920eac09b86f72439))) (q (q (ReplayFast.packedGroup 6 0xc242ec8211009a335c28f911714f6030446b821114f61dbc5c791430f5a28340b1807f0ebd1eb60e981b70112015c67546fb8bea4f9a30fc6eb082e108c18488970c8234543748d770ba617642eb90af004e325c637864b0562459c3d0883b0f5a187c64c805923d5187e35586e9192e192c01382b122ce1e9442486bb226220fc3d08783119a329434282cb224a504c64d8c97048a004c00a84170842013432b8c8f071a18f41b586fb118a187c339872119592336335869d099612fc2698c9d193e328c02692e12286445c6478c910ac20e6402b81d524291eb620b842306122c4a375cc930ba6176444b80430a26105c21183090c82345437486ab1aee1bac3d6864b04b21e9442488b1a8261aea42dc313025e0d523d6c043042e084c69184f716c22c34189809d025232ca375c0430dd21eb43758d228f5b0a6c02182b3053a216c27b8d570f5a34ca42dc6e9172d215604f8cdd02d62822320c6411a291eb634282948c83174c2ec8217042a44e428988970082105c21183090d561ba43d68641193a31bc324885519320a543488685193e3294259805b057e0eac6504855854a2152320c6e905e21904375c4f7172d19061788c7d10b634cc14a86910d0a35446ab805b097e190415f86eb1aa5216e18882a516091eb6374804b0082085c10a9139004e0a6c13288b105e2233463e8cd30272216c69983110cee01641aa87ad04fd216e14d8217042a44e416182c71a8a355c0f0866b119e216c9299304919f13446a948cd85e2084427b8649106e2d8453a8b6f10960c443f4848d092205cc6678c73058e132c66d48b185361ba43558041042e085489c8027193a31bc42a8c9905860b1c64d8ca5099619ac42d8ca1107e442c56e4855862219dc02c885504fd225e20b84230612176410a841d0ba6085c46e88b10492094489c9415004a144c23f88cd112e0bc4a008ca9193a327c64c93ff06420c4465282d318de12cc472489788fe174c2ec85130846084420e8ca71b1635646b488cf064234f418888e90196225a467c675006a0a6c16282c7190a361409c84b300b60234376925325512336688841708460c242e985d9042e085445891390a26233c124802504a2237420e940106423bcc94048b191ba105c2118309042a107410b940f1aee233c45883210496009423e941308fa329ca018d58916335dc4678215042e23049408ef31b1634ac1888d3d0496009431788cd052a361414d88b09de7230446785d9042a085c27a8d790a3e0c4423f8ef31a6d4a064608215042e329c65483111932092c012847d282535de6bb93fd194d35de17682f11a5533066608313061e34fa660c5d90ba6175c65a83111981237620b84230612176410a841d0ba6085c46e8d7728360c7c940940b049244e4a0a80250a2611fca0e8c99191a327464f805f251212c42598ca505a631baa0ec2f128462302a05c41d082e108c18488dd28360c7c6bb85d9042a174c10b941d05e2502c460802508fa144ca11c8cf09ee5086699830f196d507664c8c8d192e0c3c17788c0a81735dc178841708460c246bb86290bb2174c28888cf2816504a940c8dd0bb2174c94085112839507e23f8520a82b085410b9414a5030a6c940541b9aee105c21183090bb2174c288941aa503326414e82a7192e4a04652541d842a085c17888cf282613d489c8d37053a3c62a0dc215042e506c178941ca837085410b941b192e0bbca0ec8cf282611f401286290931506e28e8c9f1942085410b82492272009464e9413283312b44825417a3160232a0ac2710492189c01248d1888a118a467c215042e233c4688024a827504c27a84f11939504e65084f71aa55046a08829d056231e2a08cd1f054a31daa04d40905660a9c68f54099a520a7469d4d77842a085c6bb802528123564314940aa81f17642e98510a81717642e985110931502620b8423061209246958ca705da17642e984850a26500c4674d77882e108c18488dd194e17642e9847d0a2635646bb94091a5535de69e847f1ad219f423e8d59006a189c138829b1aee36141698c85027212cc8be4d77853634f423f8d6900ce19f423e8d59096219146bb87f5094135de33e8841256e35da46ec5d9042a174c10b824b004a11f423f86270a2623746538d591ad200d4a058d2b04e20a6c16282c7190a361409c84cb281b19bc8be540b88fa3564a04c2ed11a2500e2798d76916311f46ac865105da00d423f8d6911620b3464284b32805233623f8d6908fa356425888cc91bb174c2ec847d0a262374a00540785665016922882691bb0bbc46e540380b64c2aa00c62708fe11f4a0082f111a213dc27a8d52a80308541088c9d193e325c324827105360b0c16282c7193631bc652802f0996016c379866f0d3a21043b7808f03a607840c38c8ea7ff32a46538641082e108c1848215083a085c64c8321062223041778c97049244e40128c9d08fe327c03384b110c5230610a8217118222f401253fd85de325a9fdc199046d4fe61c3826ea7ef032c11053f58b4a275a3ecc7cb0fb14fce126824b063d4f662f19348838306ec0e0802487170e2c9ec41c388ae070c8a847158c5a188438a41af88ae06bc11e53f1836245429f7c5e327c54fb62f193e327d7441c30053e98bc64f8c8838602a7cf08ec9f2c7950c0149b69368526a7c7) (ReplayFast.packedGroup 6 0x1fa456e8ca0802b27b424640059926001409c82f100fa001c44b8027082e108c18485d90ba6144400a80c109ea504c6ba8d63009e0afc78c824525da1e843d4876f0a3a051c65d805504b24c42060c5d90ba6144409c82f100fa105c21183090181058e268851d1acd00562ec85d30a22001409c82f100fa225c20b842306120054060c14d1309005602d813909ea504c6ba804f0de60afc9748f18800b04e41788007112e009c20b84230612176410885d30842005412882450c960ac495787a10f521dbc1b78511000a11dc02d930b011212cc25c8d531af601341ca8cd706e229bc5b780c102c61d52002c5d90ba61444158864b255e1ea43b787a50eee1e84122867f02720bc403e8027082e108c1848005011209640a3851d0ebd09660138211130a252443984f528260304026875502c6335a002c00500aa033427a82588ebf105c1788423061217642e992110a26354427b8b9886df19546064259997614746b1401582720bc444b8027082e108c18485d9042a174c10b8259002a0a6c3af91390096196413282d10a260dbc3b684f71a8a34cc66981e100b202243b4883b012646c46b0476d842229d45b7876d0f5b05cc5c9476d96de10742108cd10e220f3c37e83bd16f50dbe2e985d90a262e6427b8d451aba334c1b78b768ebf0bc420b842306121eb42ec85d30a223c6436ac6f5172d187e24687e30119005612c82f100fa105c2118309002a504458a4015802a001a12cc007112e105c21183090c3e096400a867f052a0c3414b82bb078e04e4178841708421d7c3b692270f760e3c1a983dd160d096630f800702720bc403e8897082e108c18482c704b20aec09c93090ebe1db428e880b1e32349437a84f5097214f230fc61f058e0b2c690461f800e04e417880151e2601f412cc41708460c242ec85d30a22051c78c84f51309005633f92be800f225c0098015082e108c18485d9083a174c2eb90af0c3e0c84003829b04b20ac415f82bb0daa10842eb8c97194a326c32c8685241620da36ac5d30bb2225c2eb90af0846107430f8321000e0a6c12c82b1057e0aec36a8513064a105c184813928260bc408c8984906f18f49fc87088dab004c00a84210bae013c6948d210d0a195c905863d23b61c2212cc0070536108c20e861f0642174c2ec85d7215e225c00980150842096436a8485119a0acc1578c8318f61a1432b920b0c7a1c24960851e8dab096463782f1082e108c184841d0c3e0c942ec85d30a2631f427b811910aa261212cc423083a187c1928119112e01046bb85d30bb2010c289841708460c2420e861f0642001c68a82110bae09644668c9d05660abc6ab8d4524e645141cb8d6119ce35542c4856714f22e54062898884b3108c20e861f112e01046bb85d30bb2010c289803f000e0c841868027082e0c2412c8c9709ee261409e8f1884b31ba414d82af28260962339ccab072a15541b88b7084b31924355821114ea1aec422884b109a213c3f487610daa124412e86690ce605cc14b8cd1075e337a003c4230c3e0c3444b8027082e0c240038259106e2334177864b22ce1e944248847190e010c6ad4847919a192c17786ab0dd21aec42a8043282520de20b842306120c3412c85d90ba612142898837108e2156637813d1901211e0208cf4906f1924013821105de459c3d287a910921fa441b8ca9190e13dc01f8a75161a215424848378c92121435586e91161096601388c50dd209646378043008232746bb8c970c920d548b387b9a2621ee212cc6e905e20d543dc8847226220dc12c88cd919a013c0218c76919b31f40208d22918b17642e98ca9190e0bc402185131ab613dc586809d1309001e211841d0c3e0c841868897004e001c6bb88c50c96459c3d287bb0f7a0d5437486f51af1001e211841d0c3e0c8444b84170612176410a85d3042e44e428980070f7b04fc09c8ca0800f012c10b821522720c340138213000e233437488dd11ae0bc41aa87b90f7a211c3b788370112334c0e981d503c2339c6a288e5875a473a46ec6e9042e085489c808d0ed61db488587bb11b923366548d5b05e213dc5868265050a0b0c5b78b7b079e3532003c217042a44e400288cd000e02443b5876d22161dd43dd88e5195248f46ad48e58dd223761aa82f1193a1924a09848c800f015c02d8217042a44e410981d311ba001c0e481c711ca0eb466a81e11a8d239602b800725c623942bd81e103ce3362003c6e90d5632440038ce691cb1ba43558c9b1a8a001e17884f7000d237602b805b19ba35ac67881e125c63532466c00511ae23346ad84c51af1235e64e84c51941233637482f106aa1ee43ba9413019923160138d77192e34b409c86e906aa1ee43de88470eea1dbc41b8d23009a33343208089000a03343d6c4f51e31190610a821303a607840ea8d2119c60eb40e3461f8c82187c67a475f8272009c2ec85d30bae1d7c046930500b6015c0f38fb119c64744693475f827235dc01385d90ba6175c3af808900b6015c7d88ce3228606dc2888f1909ea28223afc1e103ce076c6668d2719c601348e88d2309663492375d2530119187e37586410c3e0a6ca0882b105660a543428c828c3f1bac63a861f0c8234543558d770dd2192c12c87a510921aec27a87bb0f5204e41aa831119f2504c09c82451aee225c01384170846)) (q (ReplayFast.packedGroup 6 0x12122c0510846085420b8217194a320c6ba8d3b02720a9453c8d87048a355c89c83031a520b6c176884d12d5091653c8d8700b20a9409c802909e61314046876b0ed2442c41d848d0c2a20d41224a7980b20a9409c8029042a085c377831123d61ec43d987bb0ede0d5404682ed098a34a489c8d5693db050c4b648e9842a0844025838503fe061246ec2bb1a95235e4728cee919f00a40178c9c90e721cc466c8cd13020cc44e048cd865a0cec4c6487392f626841a3899490b719d48be47f38bb2149a2a0c62b0d3d03368b580cc848b147465f41938162488a028c0050a82014410a82170d2a197489c819318de31dc64082ed00660acc97684b70f4a31fc3bb851d18e2001c27384948327105c2118217042a014434a91390606150410984d3057e134425f87bd1ae632843f98f191ac6091417692ed0a3a4a4c3d087a9028e32ec2bd876f10e6256c058805519d6064c988454180a2085410b854122721a5634a84cb119d1a5664084c318f915060288217042615046378c8718ee320437682ed05664bb409e87a50f76216c1aa8c71061a05340944541842a085c26982bf0996134425f87bd1aa635cc65087f31af23c646b1847d0dda0bb497687a50f521eec3b78355062234dc12592e1004a33ac026804f19ad09766c192591aa9014663a82bf00a200143de825d1946328437b854084bb31d412e869511d21bdc68246958bb2174c10b821504ba44e428680050cbe49542ec85d3042e085412e91390a1a31d43de80510d2a1bdc4668d5509e630fa466c05118ea1ef412e86950dee085c10a824908fe009402585d90ba644e42868251057e001446b8cd31ab62334335869d0c86357446e814d12ed237632f826504c24bfa34ac217042a44e46b98d791aa61bb446b425d98ea1ef4028825d13da33d434a88dc94130c7468f49ed857e1a4c2ec85d30bae3ec498392e500b2015402b8d6b1a6a32e46748f131e2e26261d682de930b35444628d2291d300a43de82bf0bb208542e9821722721434474940d1aa123a601488e91ac619bc02d86ea91d3092410a8211042e0c542798eef0fd6241459f8aa10cde1dc40128265260a012c5f5816919a9237615f930725ca01546c1851d19792336014883f1082442c3b79305009e074c41b88cc91af11fc01482bf11ba20fc420910b0ede235c18a9305009e074c41b8cea91bb496472d8d7891af085410b8249227200940258cd7062a334a466c215042e338c6759139062a339a34ac2bf25da4c1c97287a900aa015c3b7930503a620dc678851d195d150646688d7192e191c01685410ede210434e866b0cda32a434a8579252515062a0808d03a6015c46e48d7857e233423f8215042e092432f9139004a3274013804b191e235c2a0804f03a6237641b8c9091af1dac3b7910b1082222492c92a9195632a433686710d5a32b464c86fd231d233610a8217193e2334337805b2272327401786eb8dd64aa212ec02904b9233664b8c9f118b016c97448b1811a016c68048978bb2147a42ac06710c5213628e814690970acc97643898af244ba028c0050846085420b821700a20e246378c7d0cba44e41818c7705664b9487d8c8687130afc0028215042e1cf439b8731071244e434a92631956353c697930725ca016402a8d8d1a82330c1d78f168d2b0afc6568d31260e4b9402d80551b1e35bc28e8cc48a830244982813f19410e266ae92631ac1014600287370e620e2415f8050871332249318c8a80a30014398873d005e212c02887e1221645d441f92590a824aa437b8389109a016c25185a1011d1506002873d10960144885883f24b21f9440587310e6e19bc34a8540909b35ac423cd6f0e8a35c22a0c00510aa211c1c4851d027e051c9fa854090971cc439b876b0ede442c4209259005e191424684e7109a212c18a8caa90ab363c9318d8c8947016c2514389994235e4932851d1975014615f802f090a1e148f28cfb071204e4982808d03a6014402c82111a82485c6674051871204e4046805b260a07740e98215042e092c44b82c31162335402888549163084410988b0871308446478cab071206240e981f1011e015c64848978422084c09c9305011a074c0ee805b112e22c69d48189071233ca44bccd52212331a42ac47f0049213601791ff091a139c6bd884b8cb6498c92a8d8e908f35bc9318d6c908b08541088186906f0854109857b039118e610a82170c7246f23d6c2a903ce023a3d1c215042e484a3b6c5d90ebf19fc341851e8dab46243d987f50949074610a841d0842084c0e481d103f20ef2339c6572579144e3d1808886df04f4279898484bb0afca064005800a3442027c05703aa0222003c0b1025e0332002c41708460c2444b8007000a31d4027804319fa174c2ec80430a2600fc178864909ee030436a8cd68183030412cc09d130a04f468240c181822e34020821114ea009c58694091e260964504816902d612443f587610d36097469442598136456c4c240c1808200fc12c867f0182476a12cc21114ea105c21083950f5a2dba060c21114ea00fc02084170842027c16a8a09071a05a45b7404f804e176420b85d3084231bc0218041007e144c64e8d77192e013c652867f0182504c8ed809f05aa282464d838d07c62dba060cc8f192e327420b84210ce5013e15988270f52) (q (ReplayFast.packedGroup 6 0x108c10a84170422108410b8c93027a030414d82cd05920b14181819308fe009401f809d013e0e344a9836f09861dfc6698949125a05a44be436f9aae34a4176836e8327064c6ab8d291ace13cc01a82ed0ca2459c2568315a20212320c9c5d90ba6175c37b848b03260c5477787eb0cde1d844258fb083273544691866f1096191c92240c180a218d41258c87018223240c9848b896e130c6a841939192030431a88bd0d160a541868c93027a1b3c028824b190e09dc43c8d51091619bc030819290f3085c10a86350496235401288bd1e26324c09e85d90ba60144643850d09e6052443c48d581821bdc002863500a2092c64388bd15e2324c09e8423082e01041818e5b11a9232606080050c6a01441258c87117a2bc46498423042a105c10b847f004a010418188c911aa0c543f58761109633d246ac0410efe298c58548c98dee130c3bf8a631625030600286350bb2174c028824b190e143445e8af11e26324c2118215082e085c6ab84f31cf611fc0128041007e0c0c6948cdb05da194406048c1a83e009245ec0510c6a092c6438215042222f4460829b05920b1446488d5192e32946548c9d193600ec32384c324b220fc898825b22be0da4647803f0319235602886350496321c45e88c105360b2416288c9082e108c18185d90ba6143428f813d058a092c64385d9042a084410b821308fe009404e89530a4604a41868a7906de130c46a48c99942354c6bc8d751a923c6497284c7096235cc6b192770e6635f2460c8bd0bb2174c02886350496321c2868423042a105c1088217119223046508d791aea1bb444b847f25760094186804106063c64159884b14b62c343d280c525d5230602886350496176410a8217118201044c148c180a218d445e88c90bb2174c1258c870a1a108c20b841d060628cc013803f112e4aec1868325118204f453c811906dd29e66ab8d231ab6298c53c87b9109523066528c9d09862302531cd570566348a519c5d9042a085c4c1c02508fe147a464c2eb12f62324449497b80825052464c24b190e1dfc46484c3194a23561768d289193092c643877f042a085c04588c908fe0094013803f118204f417684f31a523f1451948c18422325c6528ca9191e194415986f70cd63e9c92c883f2262096c0b98a62917b014431a80050ca60b3495e489399420bb478c477f98ee32723b6ccf5055e33ea31ac051000a108c20b841d042e084c63883030efe22f431a83210252224c14d94090ca61db435248938256224c6408c92912725ec46046358efe01446828c71082e108c1818635171a224a464c5d90ba6175c64f82ed1f6122f63bf8635082e108c63883031a0a01444648b8d1179232644988bd99f20c4468a48938bb2174c2eb851d193e3ec46b382ed10961bdc3d487e9062a354446a8c868eff105c2118c710606341400288c90efe330444988bd11ce212c3d487e913060c54a1049838cba43ea473ccbf061e34ea45ecd1f061e32ca449c5d9246e45c491c85208eff3414464813d083a108c18f8635082e31c41818211130622f444982ed019602fc6928d1f1966239c02f9171020e1dfc3d992391a3e50249558d2893073414464813d083a108c18f8635082e31c41818051000a176410a85d3042e321c286898318de009463f940912f60bb469184c31a5125ee4bd809d160931fe2ec8c7e990f085410b847d008600924c1cd05119204f420e8423063e18d420b8c710606014400285d9042a08442e982170a1a31bc0128983281231fe91b85229307254c04e8b189193108c31a841718e20c0c6828051000a176410a85d3042e327c64c8c8d192e11fc14e852313060094021850d193a232491b87571949260e682841d08460c7c64c8c8d026e0c3c0a48874919317642e9850d193a48dc2618ca48c6b18d424f8417084631c41818d0500a200142ec85d318fe225c5c68c850a1a232425b84ad1aad2326a04813d042223244a9809d256633f24a9c9c512a6032c4c148c9842a085c4648024990b010c9bc48c9919232061768cf498ff127c2ec8c99192e31fc65289010a3d31fe14e84b718f706549814b958cba465a31ac417084631c418180050bb2174c23e86270c6a2e5263bc2ed1a4531c66828217042a44e42ec85d30a1a09240288041004a31bc6498217042a09240208025227233f4279941898df11fc6804beb8492010401242458846107410b821302521474190408b893e225a028c2450bb2147c122805101162e36480800495430a94903490587fa0b5a480c6531819235e14d88d68917356c2458cb691af17643decaf10a3d122e7898d328117176410a82110ba6085c1098ca5190635d46b380290f7a12e423b805b18e22e341768d29049244e42868d571542240448280bf004a012c66d848b0ed6023404582a50576074c0ea8d3b11ae352a245d10b0eb2059c2454b8d994a320c6ba8d670f7a31c402d84b90052176410a82110ba6085c6378d29049244e42868d5715422e344828025009609a466d8beb02d205cc04587e3091531be02d84b9005231ba638c05b097200a410a821709e6355c89c8d2918df0ac4907930a848b01441228d0c939733640f38cd08d23272c2c44245800a091432986910d3d2e5628686c6967f02348c591ea94f3354c69186ef25a9213602c924b23d509161228683231a) (ReplayFast.packedGroup 6 0xedc7d84617a35e34421c5cd110d5a001c0068049008e18741c584e701be185c88586a31aa20eac691813f0dee231230ec047001a001c17580dd0c2e44c44138cf48c2f185c3f792611a01185e10b821300b6016402a8d3519720c74094438b808e011402480070422084c07a812b07161dac046809100b6016402b81d31aa233546928d3519d2191495188e51a8d0e2e0038d1122620e2c6698d230c8e096c36383710cb635721c5d10b1a220edc66a88891ada196c36341638ec2209a081c01b020604ac09f8d631af219bc0038d1104221bb40b183ab233e03d40138049008e0bac69186472809058e337805b000e46e492c41038036001c10a82110426040c125838b076e35ac33586ed02c64964420876f011a0244029805703a633a40e383ad1a8e07848ac8cd482c7001c6888215042e354423e8049004a058c0298842876f001ca0643ab8a0e354a1c5c24b000e344410a82170002009c001802f005a00ac30b86ed02c60edc2508073004a11f44c28cd305fe0e2c6ae86430756354a0b1c5d90422174c2eb82171f62058c6a846178422085c6ad81631a5912861088217196e32cc0b1c50705fe03da081c1031a2a19c402c800706221bb430b4103803601f40038d111a6a34fc02d86ed118a347c32f81a505fe011c16e8275070e350469b86430755006e00380050036040c03981630c3a128464c8d351a7e4b1c69b44a1800e0014081807302c6006c30e84a100e2014c18a86710dfe233c014802b193e324433c8ca9191e215443586431936466465546ff800a014c18a8007011a1da441d8f230622001c338831522fa35aa250c00500a60c546528d3b1b0e00a459f4163800a040c039801b062a058c2508d67194a34ec0148aa08943006c0818163000a014c0068315000e12843d9876f011a0244014802b03a6211464744a1800e006c08181631a221ab40028053062a1bfc337917d0942233c01487f10cba328440586f71dda14f237fc0070036040c002807100e634d46748853108d058e0b18d75097e358a33ccca51922326465684bf0cf11a8e322848c8c3b187425f84b91ae918766b384d11ac5040e73d801b862a001403e80070846107403d8075063e006c8c882db028e25b44b5833112ed007669d8d3f24b234ca00dc07d000a01ec30e82dd00ea01e4029800d062a006c00e8cbf09a232ea00ec07d000e344400e93790d2900766528cef1a76239c6ba80290162133c0818d810ed223a40278cda803701d403c807b00a6001c00d8ca519de32fc69d88e714f1006e003805300f601e403a801d0bb2006c291401d997633ac6508d370d4600a4058830f14c5006e00d8d110d5a197c00e86890c7a01d403c807b00a6001c37b86ff196a32bc6468671005202343b4876f10762104429869d198a190c37e8cc28dff01ec00386a30ed220ec9558cf88d474994649461d800a01d403d831500fa001c30e88e70d4601d40a389728d471344348cd37061e32ea30ec41d000a01d4211807b063e0c5403e89ec800f344414d86a30d221ee446b81a5000a01ec14d86a30d22235c0d280050f7201cc34885d90a4e1ab4351829b0842175c3dc868b0dfe4bd415f82b11ace32fc6778d2908ee016c099865f034a0014652801d001a00a4058918f04e609c41c2838705d6336c384815124d60c34083877b0efa1dd43ac87f1000e187446a84e72266355a37fc2bf11b91a8e2ec875f05361a8a0d2c0470dfd002600481a48d231a4463a48d799ea0ae468647bd8cba12523b6c1ef01451bfe32f82ff04e11a4637f8cf900da1a4414d800512f61db237fc691054633ea348c29b161608045f5869124161bfc10081f50bae482c2c485d9251a1ef2348cb0b03ea080414d85d711ae21e432986912519235e46b887898df05040024beb853601a4036806f10f217645f54c23807a02a24bdc2ff12f52fae578852696172c2c5c6c00d007a00120c9c215042e064a587c0691cf52c2e14d80a915e7176457947a78fc6497a327c64f06e21e9a53cc02924ca02c4531c1030ed128ce168928e84f70a9418781db07364c448c5827a935325f406589a89307431c8b349538846105c108821701e203d4023830491ab12cc25048c9842a085c125807b0049186e328803b2306459a13fc5d90422174c10b80f501de01242854247853e02320cec215042e2faa081c2470ef220ec13f827b0206186c0ce875482c712e40b146eb8d2a1bac6a948bd8276324a45bd0c108c5224e03d92ba8b3f167c0cc8cec90f334341538cf88f730a9415f8d3a8eff212c31ac7b906a90dbe188924323d50c560028c93025e04e4658806918e9096601d8651062a4c52028c25900a212c42638d6484b335446ab84bb1aa901460288d668327189c31480248183017c6114051895e3602002c051000a18d445e80c1032635d41668af08327014431a824b190e03046a98215042e064c12c8041004a11fc6b184b1116e0af46a4920b08e235f43958d7a84b3030431a819300a2092c6438d530bb2174c2868423082e0c0c4498f1905662c345858487161d064e02886350496321c0608ca1000a22f435685d90ba614342118215082e085c16482c50606224c0c980250c4e1b1a0c9cf191a92105c1088421007e027466b838d04b20dac53780c512f903062ec85d300a218d41258c870a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x239c18e838512e602644b1438599ca0c3c657431d8d2212dc2668d64811701bc2eb806b0b0e084c4cb896d133a257404c859f125d014601880051a222404037808a80632e340ce8d110bae0edc1c1831d0f4601bc036806900d6161c018838500a219fc3f94385842e084407782eb233e139c003838907090c766888b8d042e0844077919f0d820e0c1db819d07562bcc31c80a7014a0c7423f88c905b20ff43888d171a1a1cdc684431da33e344410b821101de0bac27383b7033a001c028831d1a52355c1c4c65107110eae5c6919f1a22085c10880ef0d821a7a0cec3b908fe0eac5c6806f1192064c3d1819d09421a7c24544a1800e0eac1dc806f08fe2e344648217042a00940ce80051a220e0c3d184ab0af649dc210841d078a12842ec81410a462404686461d81ca1b0a250c005171a1a4c245814119fa341410984a10142130c45488f7110e065c67044a1883a108c18f88b51166130c348448b814a029c10082d88773006c63a83b91a222e345878005070612842458005000e34442ec852102320edc18e44a18426176410b852118de04a2245c48b1ac612c46a943b9894234321dbc211042e0bfc07743859aa234cc94e8cb6863b084410b80f109ce03bc17585d9042a174c2eb8213070a009418e864507123ec478c866f256e1bdc41e887d076e46d40828a090a3d0c762ec82131aa2354c691866f0dee191c34e887d107a0ee408291b51a660c7428f43858426092c73d91b5061a187432383891aa20e14699461d8bb2174c2eb8fb11a3e0e160338384871300ec1c444a19a22240444b43b99aa604dc65b43b79e3204dc65943ab803631d2122c03b0ca2459a045c5d900d2149a00ec0750489006e00e8d0100363444480808a871312348809166870b19f492d435783c644aa00ecd11003a006a12ec6512545058e0b1893102d625320b1c17302da24a200ec6832319006e03e8d11003600741c186951a19040e12480470049007600e8d0c80a70e0c688401d80363444108821702c60074013802f005a0eac07b82ff1e3100760b181030036097400e83b908fe014a00ec01b0206058c12e847f003a014e46480491aa50076081816304ba014c0038215042e007489c8f191af234dc3238384803b34cc1ab8059196e04cc0468cc10039014e003805300f60eda12ec1630206001c12e838900a60ede03a83b71a6d0e2612e816302060e241dccd3700b2001c28e83b7997604cca0b885887130974322848502c6040c003835719820e2402a801d071704cc046401d8ed21dbc41d88411e4600721c4ccb51af20e1602c886286af01f41228d79025619ac3768d3700b21baa12ec1630206006c12e8385025611fc4648047000e34441088357107e442c898861d01ea0bac4138f18870b14740998cba84bb001c081847f1192006c02280470c8a12840b1807d1a22084412e876b221644c430e83570a3a3c6441382eb25ed097623f88c9008a011c32284a1011a097428e8357a4b235e212ec0551975058e081801b000e058c1c2800d00920114023838b027e1bdc1db851d077219142509259255234b466e866d2546363c6a683af235a0c3412e87e50fd61eec3b8876106ae024412d846103a644b212ed25911121e146c6838904b912860068213107e210488591310ede123c046809100ae074c2508cc711ca20dc4e544a18c2e19021dcc2131a46334c3238d5b0cd61a7441f884122621dbc8af8091009e35140e988e519cd0ede37b8049027e011c022847f000e34441dc8d2319a632dc3238055011a1dac3b791311082096c34e83710cda19ac6ae8d61076e356a1dcc6f7027e011c022847f00fa001c6888211077245b4273814b01ea0bac33c876b0ede44c4420882724b24aa4666866d1112128233cc08d00aa32c21dcc2130fd6442c3b8883f011a0244954805500ae074c3368caf198a0ee48e7461782da096a250cd2d1a6234bc1dbc6ad0dfa196c8c7438b827e006c1c28045001a058c081800707160234048805900ae074c6678ce5106e078c69c438b80360e1402380450092004c0b18103000e1dbc420838b076e1dbc420876b221611fc0038d111a66007466786f70d5a1a2444492a91a8219b432d8d430dfa18f21dbc0070ede2104981438b9a46347c32286f70ce21a721c2c163020611fc00d80071a22085410b88c9070a139c283813f07160edc046876b0ed2442c41d916d1a4634cc1248859004a01d425043b7842a085c0298059004a092468f438b8036058c1c2813f020611fc46480070716344428384e7000e1dac3b7910b108245b49818d32870b040c23f88c902c6006c0038211042e03dc8cf82eb02560e1441387a90ede0e2e046805919f10e168cf812b1a22085c10880f705fe0bac23f88c9000e347c37b80590ce20dbc0468d2d0ed21dbc41d884110b24aa41c24163820611fc00d807d1a22009c017802d005623248d78162870b147425041639a46334c32f81a505fe09d41c282dc8207006c688810302c6009c017802d0716141c67e438b8422085c07b82ff2536348a0b1c0071a22084410b838b0c2e0edc09580f101de187417582ff0fd6058c78c43b78c2e0edc6b1461d89ce1a8c1d546178716001c09f86170ed622c230bc13f000e34442ec82110ba6175c10b910b2262185c67e916d09ce03dc17582ff104e) (ReplayFast.packedGroup 6 0x1e3c9f14d4d8e3a4ce2654c5490bb5176621e81831951120624085d89a971e646a4c78903d1188e311870e9a8f1c2c0b093da9a8b148c29284e326a9350e6a092fd071935061c68663072134fe400880f09f6172c2ab495d86ba2572174c2e9084934f601f81869a5b32cc6968cb316ca0d245e94ca78302329a0e3c071038d34ee1f4808103d934e602491c29a6f179c0b585ad0abd34d61f481ea9a67114c2344d318e3a15142c981a30ae134be1ae88dc9a5b0cf41978ba499e3114487642ab855633c46d84cdd8cfe3372695c5490b0d34a687084629a4f1c742a284738bee11ca692d32b03d934562f38d149a4746d400691a0930b261459c834f187134860d6823e9a3f1a049284d178bce10b468ac16b043d34261508f288dc71b8c14b831e99f706cc9c7437f883e0dfc1824cf982d64f6a679c43b04d233123a6c74d0e961b6c2704cf1857e0a947e84cef854637321cfce7d073e395226fc6e524a21a3c26f4ced896237c2675c51d0b1533a66eb82a71c3d339e1ae83ba99cb454403890c299c710ec0c180e70451337e0518cdf007e08a266fc03d0145335621d8cd499bb1a043a74cdb883e0c0a66cc03d014933561358655071d334603480a7199f003c09442c18a9a176a155c2c105560aa46dd42c19e620b046d746e79ef23dec3738f76999b1f1c3c64caba2a232ac8614cc7887609a40c1838c997f01ac0e64cb3996630ec65f83f916b60d3c6364cc5807a0c0a65fccbf196630ec9418cc48c7309ac31c4cc596b60cd45ea4cc380220732660c06d052d32fe659922d187532f601f83928a83194c2a086c29977065c1d24cb980ee49b265bc5ef24e132d6948858699670d44636485788be215a658c35f02a60e32657c7270e9d32b612f83069957069c09146b589c61b6c35a4ca984ca0e32653c265072532960c0838c994710b42504ca183f245423f5c24f0e0506c60d887ea993f13dc7f9497b8dca25ea64ec5dd21a1326e1728424861706b41854c9980d2029a2ecc123218503b607685d8992f08fc091c1232381324e225823a9923049492e4a63842a0d7c86a412194c630e208dc1210235258e07e844b12c5323e9dd936a991b09a48d04c8ba36a00348d948d591aa0e3412f826b0e1e18b439083bd077e322603b8294990f1c3c1c84c8182f6060c01245d3842213742f785d30a3d31fe20f832098ef11141f388b70da531c60bd854c90af215c03990c298df11643a74c4986720d445e94c19833607a24f8ca45034627c256fc41f082a0e3a08dc11b0049289e5138c1903322b7a610c3610e111e2e3c587da92f71174093911e8e070d7c01245d98bde08c2270c72512f5137e1908b8d06490ba626f84e105d1174e8a485db0d1a1c0c2bf872884ff174c2ec827f0a212fae02391c2971b01cc14b4b3f88ba447a587c36108492c2e0d1823495e718943108728957b09ac1834a79803e0732531c33d176d282632090d493db01b414849cb81720ba24e3c3790849267622f874e932f1b8431e498586960d445ac497b8e4218f24b9c2e52589258e2fb823a92bb115c212492f834617dc11c4929887a08b2480c25f05bd23de170830491d71d849af484d806e4bea1d3c4b1074d0d5e26483568b8f0a94426427b80b209ea274c5c709d11eb602c87ac91d3177c9cb48e7807645fa3dbc2a70f6d239633792b691c7130c777475789861d5a3bec4dd0ef91a462f9869091bb11649db48d78bee4fea027c02b009d235621e935a919f10c49a448c988764d62462c2b91189230601d90ce916b16bc95648b380be39d2422c433108922c62f59270915300ec965489780ce4c3241bc079106d222601c8888910f10fc996487d80f24b82435c2a725550c76374867506260c72395d0130e561ccc39890108fbf08443ef43ab8cbe0eaa42cc2d3262501ee03d914290ab11449f8485388ba1b8414490f8908f17842978602908b17a49fb48438bd2118c87093f69017178c21885b30c02441c9ec47f3a2660e0c18147f1850a46fa250c5e909411fae22d812704791f96346857f09551df6953850c8eeb10fc9b8476181c24eca3afc82d0c011cde3a991188dff17cc2f1860088e711cc11c46eb8836104418246d38bee066411c4695822e430a348c59121b119e622a931c8cdb117c3a54641883e104c12f83048c7310ec9a2838e87730ee4291459f8bde08ba281c767047512860628220881b169461043b9a36a01d428f43b78bc2180a1d5c04705fe09d21d4c4fd0a06176a1d3c02f0c8a19bc1d3808f0ed61da48859175091e164c25143a78cde00bc32285ad0b42271c2474385875210341d3431d8d561b4a14cc29922a1074602c8f22833b16d42d985a11891040e10a82170205022e32d9204803701e42bd81d0800f006c0038c7480630ffc16b40078062001c028c06918dd001e688819d000e01440378e7a80a32e3410a85d3042e00141c1860d00a211fc46480251a0a33f420e8423063e130465e8d39061e23ac29a88ec80a301446b28d6309823542028c0511aaa12d46a94051895e12b46b9400780622e340ce80070bb2085410b8051118232c420e824b27e6238c1878cf880a3108c20e85d7042601bc036806b012e025418f858716322af41c24031800e06740188005062a1074036842300d20c7c045805100de175c03585870426)) (q (ReplayFast.packedGroup 6 0xdfa1b0cd951c0613dc6f1435f8bc6177c4aa42c186be0b0200ac4f10c920052160c36105813e7621e87eb07220e3c1248c809b933e746e8829d1b913e7615882a51f3946ae8d58584a48b06448e342998d1e46ac14c51ff849247fa921c0df004948f61ae84590775489e1af9286a44704cc09b8db6a42f178c2f08aaa98df01cc6375215801e00340944c1f8a62307a909c99d08be49248a8520f901e155a905c5470e3e1622903c5e30bbe2ac2902c4110e9d327e64f9006a3ff092c16b51e58f1e21128edd05720e212fc6ff4c6f991e3b4c6374d9188764d1a09dc41908220e52098c13b026238ac0968db6826304c409a8d909c4701bc02080a682773984711813b1b2d471e2fa93e50471271e270874e87030e044e3490986ba24228e0c9f707a627e28dfc18102f2048a7dfcfbf237e0a8415c8dd0a37f37241568f9c9f7f3efc706829f1fcd46f68de8e2b027236da8dec13d027e3642616c5990b4a30b28dcc4ab0c5a15328d8c34512d146be1af91ae8aff15fc96851af82f2057a673c07100e6339a8d6c0c514e546662f08af6a32f17846155191887a0844381d0e70e06109273dc313061e3cd26c3ce7b1b0d463e2d289d88e1f18b4310870e93df16cc2d289ee920b097c482459f81c6167a2d8cbc10b6228628c1c59915fd140e2fa84450a0545fe45b823aa2fb112c37d440d8b5e10328b8c5a5130d45b62f085df18a945ae2fa844527cd1bf61c886fd190d39ee8a18e7aa2b30f4c499514386720d145b44c879a82321a89cc5f30ad944b61eb89b294f3005c53c4e7b93460cb4199896a9b0f270c59e8341066a2d7a65dc0a102951e7608b91d68657114c73d832b0f3a446465d8d870f3a446419583371975445622586d29b0f0d0c5b24cbb96220cc458d432ba2322f4c3ce8b5908a60cac73d8ba492470c24025935c8f3b114c88a8c01225a289c99a84530e9644646c3879c8f931c34491479d8e362c0455b8c1b14962f542238cbb0f921f342e1879d22a91f263e48cbaa25f16840cc8d4b0da544b688c812113ba267c2298e7b0662262a513c4510d29086e8e3931f0451048610d9119266204824f8c9f1144d1f2e22487caa2570f5c0f5511f8cc61c42884c6cd1f2a431e8638c00a20316e43544317862e0eca667c069199e029257ed101038d27c657e89f0997f039c4c2c17d04510ed62018f4a82b30ed40ac421b84360a6c65f89849b1707d48a84cbf8f82362a051c0a3197d440600f8019025105660ac90faa1ff0ff4132809f05ad43ee38283669aeb11246ba42238862179c11150e5852227b403b82029ab717bc0be90e48d6706a435940ed887e03b211acd5b046943be2289150955b05a455650e581d208aa86eccb319b134860918d21004943662a284870aad433e0b693da8f971e643e58cbb86b60f3465d4fb1879a0dd26b6cc59174e1ae463647df8422439c2f787df09ba4374240421b84361d4c6b647d98dca3ec21d1c35b088235e43ec83a2a02709848094d6da23235b2624c1c902b6176a090cc49024139f60b98ea08927124c2874d6d9892086c61d4923886235b46bd491f8e3a164c39f47c188a639ea10dcd8b21b243bc5ad8ab710ce300473e8453086e10c410d8c1b18b22c041ad83cf094211243c687c724a21b9438d936f21f1086e42990f504360f3c60d421b843605cc632421b9246247c170821b062a439421286bf0c7a1c14928421b98360d6c21880bd04361e443e090ce9cfb114c73e50ef9b1625ec86c50e1879a0e923e4c7c90f1e233a86ccbd5067a31b260cc5a11831435687f88cea19f0dd4863c70d18c942ee13186c1060d42be0228184a02703ac18147078e0e15241b34fd1879235e26e6cfd11b9a2f927e8c3dd079e30127e2c35b06e53ec6142845521f13ea62a587089f4f0d942124f29803e00440784f23803e03c278bc44d27192ab60b68aac9de7092412582d89adb05cc6b64eef807a03c2776c45121dd39f621b938c9cf710dc2374e758e4e494272dc19903d132be22c8cae88d711341f9846a9cab05cc6ebc70d06e937361e98bda9b1f0a147d44319850a19e4191841f063131fe6c786788fe308dc0c893d30fe21d1463f4d8f883e1fc26a4cd490f2136361ee84628d670d8c3f8431b86361aca6c5cba7069231b26c3c3f30159360632f8d80851f0a3c18f4d85860a011c6c1c65904e5360602082729afb19641834d7b8862179c0b9821e9af31104231492f889224ba6bbc78f043d35d60d185f7074a4db411c4d718caa1c426b7c44f08d535b687f83748147004400c80a29ad70c241828d69808e4a62684cd091e85359e02380450719330e6598cc301e51abe35785269a8700340c34d2d8722012c1c74cb3802e00340794ca584ca3292622c43d1889219e6598ba710ce0d1461d427184e201041c64867996634b41fc8866988b05fc6a193b2946b28d42da85ad188928d651f85a9146934b66968d6588ba42ea2e9c6e50ba5049e0938d6389ba1b942914d618cb219541c94afd8336065c57e4d5d8c6618ac3944d5b8f121e62433cba706822d6a3e7c7cf10cd3566347872886331d1418c499785ce4ed2138c38d1a8209c218cc31907791b7636e89969aaf18ac3624d55837e06e401246e38dc601dc18f4d53808a011c1c946e38dc60c92359c0b90d6535462d68c5c9a9f) (q (ReplayFast.packedGroup 6 0xa42a27c02d00ae023aa26c137020d512e5fa8b770d72300aa24c6530d89511e03682cd2481330634282cd1981091e02c8246a88b0b249aa54078de6192401d82ef280d1b5633e80670da9510e097877ea6a34d445f845d389ba1b948a485d32436147c392872728830494255528b842617b48fc857722a1488e222842d0bc6488c110447f87b611fa86bc16b0439298e0818304851f11f422a82e106ba435c531821725ca359c0128ce7051d490e20f841507191dfe15982ed0efd3b5623e80d324852c9623e80db251527e676a8db103aa3a524facb2513f20f744fa4b2587c60f9c5904a6794ce2c92081c47d020600128e6c0112399392639790889c7f3924a208e4309e238faa20c4f509ee40ba724d0731c9213cc81f543fa87e36ec1528f30a87f0afc1538daea87b0fc494b543b885a35e2a1cc115035d50de29d8604915722ac4174f39889a3ce2a1ac3ed227d50ce2d9941ea863114c3a7542f889e43e2a16c0e1060550ae3c7882f25f950a62198d149e730fb49614d4f9e723c9a684cd4f105d229e45382af1a11509e08c83229f9310d47e493b8a84b10e43584de1896e13446f05291a5223c62a11c1fd045913a62a2816b09d2208aa10c3f525053f2620c90ec9dd710d47754fa39f920a9c7d1541fa7a6265aa0ec2730609506e05e8148a83313cc2788e2e921b1c74348462f84020532313c3ff13a111f631786270d3e11f4486538f8ea63dd295fc43726814a8e7a792a31ed943060b080bd0439274621c846888ff4afc86088d088fb4e3c23f847d1e9e3d742588f6a938b274429789c4a82f12fc6f154159a2a05ac6925413900a20caa07d15308c547968f2882ea81b16ec7c047958f2a4bf2a05c5e70e1a436aa04c6930e8550163868ea0a80735eca00d3650ab54ffe2d5808703d94ff60c58228a7f7121c7a753f982c2312a9fbc5ef01c608c2775c3ed1dd54fd622f93f0a79717bc9e553f386b60f3c38e8d74a7cf3e841528dcaa7cb190446453e386ba0fb422683baa7b321149e9d1070c094ee61ca81ff071d3ce66e2829f1e714ede29d86029e373df47a0836d1e354cb6325932ca76b0bbc12253a9a55242f218cc459063145ee01d917a9f6b3ed47a444eb89d6208a9cbc45b21854e3e23f847d271e3d3425b8f52a71f12b42618f6099db132c676538d8f2220442ac446f886a11ba9b8c4f51ea94dbe2aa849094cf05b40b48a66964b2c9452f816b13e94db6036923e825b04b4044536b80aa04d4268808c8fc7015c3f152578c8e1a723f1c02d03b60ad4047456780b2495c3f1848c84b313cc12c448d8c9212322b2c69b0d2e2b022b1c5631dae159c7b245638aca158c7704e97a6d63a5c2a78ea0a6d7154c2a88f56a6b7192c9ad535f8c8e0acc472535da6ba2d6434b8b42a6bb1a6434d8c4c891f00ec247535b85de0abc8b3535986222f2a9a2c059054a4d12929c2ad0ce204fc37b9252a6ab0804054476d80d61db20e8c31103a14d260309260891b00d4246534780b600ac0f0808ea59b012c966530787560532904c64509964822929c69d24a64c1a9a2c6e906dd4ce60a981f30399123627b848ca5cf132c973486d8af607dc436533180da0b24053532d85de459a995c06d00820b14053531f93c21ae44e9531d887208a298ac16b1a9234524e3c455138d35e61e98d78a627065c8aa83cd1a9545ee328917a9ad30e1c6b4522980d600fc914516fa2de0222986c0e30a1d4c2e03480a4a4af00a41529256848f00b4123530780b20a940464c3f85a60692524c36d206d290603d83ba93a329044e6852913a1290629b8531187d28de5208a490b4628da8bdd17b0921271629a853b1389350e00c8d42940328045a2530581ca0c1a500ca01010625da981c6b916294bfe88385fea5fb16cc30252fba4ce17fa97cc1970892471a97bc5ed04614bd646792010da54bb634c83d50e85219621b86b0903f207c4324d8d88523632975c5f30b321802149c2930522188497c52e984da09bc0068621052d34c62fb8d30874f016c1d34757854e1d5a585c44916151ace1fb86b2994f0ff4653499788624f6208fc11f132d3ea61b28fa8a5cb108c00386b7082e0c22970c02d1e314b6601d92d89de301c4778486f88ea21ba96ac07927714b2e21e8c810fd60e526ecc42d1bb13f86159829d1fc13e9e10a8fa6a58f045c0a546398caa18e2962c57b256d489e91380f6a58337942618e0c9c2741dc82184c51c25489e00f818696f321145bc4dd99a520882677c179244d0aee15d8fcd054a376215dc2bb19dd45f607e917ca57f111436952bb80ee46ea430c44510c1324e07e8c92a56f01e425552b3802e003407752af979a16445e852238bea1e343c790bf105e08ec09b86029fcf012424c4d97a446365c09f8e609ba33f9c70682a71ba14ab631084aaa55710cc10f52a9883210441c752a7803e004407952a389ee38aa948c29d0562373a936c24924d9323621d8305191a0c2249bc5af0b6624da944c4cb205d2576109895c908710cc4215287990208b2940c42d044149b61268304978717842ef8bc2a4cb1adc00352278a92489a92ed25d14e60ce4536525d868a0cbc540525b85de0bb472251e7a26612543ad866107251b2e32d91e70d95495632a8659071d3f9e15282bf1fcd492e2ef8c3283d305ac0f4437f8876) (ReplayFast.packedGroup 6 0x1e843f092d91eb20e0c7d78f8f05aa192c99682ef1e9200dc12b8ea306da4b5c7c94e7b853a3c847c891f10cfe4b4c36c8f92936b0a744da8e7d00d64ad405380a51efe0b540f78e7b1e9139f67b2829d1cfa0b541cb8f7f1683162c2b18b409cfb3b8414e8fb4936b0a7413b806f1f72029416a8f491cfa3b841e0839b136a3bcc7c8851d1ee604dc7354ef39ee63b4614e8f211eca091c6e1806f0dde19dc0958137027a39ac719803d05b23d647cc8f891f72029416a8f491cfa3b8495087af221644c496c4e7da3a207bc7bf8e7ba4423a8a16cc06f04a209dc9198f89014e0294323886305b207d40318ee0848f04fc1238e67a31625ca247c29b058a0bfc79b91dd091e39aa732c7391e91397639e8f48870f0e1c94c41cd802200340e64e2f80824ae2713c21523ea4b926b8c82f28d935364cb910728d9349e1ee88e699eb0f741264ced885a1f543eb90bf0f1e181c0ec821e874710a41d14631889218c223fc42908fd33ae2f390d6998705cca054ca580724dba60cc4c319d925ce02c945c8edb00fc3b64919889a50d2476c2c926d9236625b934891031afc4b94481842612021d1c3c9074521ee53c8cc289bf117426f4421887a4a1a160c421058121d61eb8d4c856b0f5c60c425d856a097231cc6530c711d361fe8ca48e2f11643a6463ba8de1d2a31bc5370a762d12314c5df16a1093e8a8947323ad0936a078600819b104434a401391b2004c21b926d0d6e001c126824f08a61092009c0cd11b223f4009862911da18ec43a462986720cec43d40138492093400940cd819a236438b88fc819b2364124824d1102004e30e80cd0876004a30ec43f2859033631b8629049a0924181861d24d900ce01980cd22cd23ce73d8e6706223972473c5e91bb1238614e82b31fdd237e29593fa918717d4649853b0ecd228e22e84248e2f113c932463b86a20cf447044a1886212822cbc42d0bd2087a011c5970dfd004e479802300260634451948b0c5218ec38b8e7d123122e6675899c910324941a8888091330fbca4342f1a91a38bc17882ef1c4d223617688e68e2317d48aa45a18b421c7439f46318346349a233c5a128bd118e2d39456806300c423141858af21492018d3630e81008622986290c7622644618021086a10e423380310e220614a45888d1da223cc0b488a28063230c010843511b20ffca4586290c761c4431886a511e622e4129803080432364010824d049e109412482ef19e90616009802303f60612461c8c30492092c453829b0c6218a435048c391723bcc31886290d3d22660108899049223641778f2691330084126824f113210941248cf505de236244cc467086a092c31d82491186229c6b882490496522c44c48c388ce47fc45c4899a91e4f9a010c0070042439a018c24b049200c2077c4c321f900c67e382a71f410086010829b0c6218a412582490d4245ca010c031117210e421a88990c6e092c009824d0c7609240108ef3118635c4a2480ef02823d1478f8f331f1a0c7c732836d061e237a44cc439086a004c0118467233623cc314863b0e2209248e44031887210d4314824b0026008c31d824911720b5c018846723361c44a48824923922262a48c88d11e618dc31481690d8a3a7a018c24b049200c2461c637289218ec1248e2f1e8a3c7ca468d7111860db47c65265849a093c21b926d24ca1092a47c2b1053a3752a2fc5f70332517a757d48f29223adc2628eaea92312cc25c8eb0a91f36746cd84ad1b3d523617882ed1e3d522e479870d123143861ad90e0a913027c13082d6a90f0a1489f531fa63e263a3e6c8150f9925d6433897481e3005c00680f0a19b068c1e7871d08924332693c5931a4d22de45b8238a90b0d741f88390a90717a40628dd89e873d247a087311e850c963728324a90306642cd91c6a8ff045c11f423d88b6045411e43b78a620edaa3ec0fb167d51ee2d484870bca157aa3cc5a528ad469e37291a6a8ef113c85e54758b361802a39c10908f951ae21c85ed263251ac11654718be6515aa37c7230e3e18f2a36c59b0dfd51ae877945b1815324e2fa8c92a8d311443ef455b8b2215142ff92670ab5519e3a884530e952cfe3728b3ea8cb289c570478b83da1e2c2315463a17e181aa30d0c308fa4542a2fc4451a97352c11c5401a802087a694c42d07ce34a468a54038bce05cca0146db8dbe1b6c31e4983805a0a7c02c898305010bf617b82fd0849517615291ea8c3f00bc26280590c3d516e059804508f94b6e26492da8c2f430c208822e891f017c8f5438b806e442c8988617091d015602a838aa89f0754a27412d8d5a1a2431e402980aa00a409654599ee639ac09a8dc2a8af177c30054558bd61842a29c1a903663b529bfc4e30db6148a862c9090e5111f623e90c4938f11f44e3528788fa4a1a7cec47d1f394b2e23e92ca8fd711f43f551bf88fa46fa381c47d0e05464623e9190990311f46404d5588fa3552690c47d1a410c2e23e830a992f11f464b46dd88fa1b726a2c47d1a8932ae23e8caa8e9b11f43a64c9188fa3242091c47d0245046e23e811a89c311f4270477588fa1dd20e0c47d0381089623e8224a3eb11f49bf48eb88fa23aa778c47d1de1467623e919c8c7b11f431e402588fa00923d3c7a723e93b9e0f98ee6a56300f4958545180da07dc0508ed3077e)))) (q (q (ReplayFast.packedGroup 6 0x97479b8059009e3d6401792cf05a23a8c0ea82a5011e1dac3b4910b107622244b98f931f2235a45788e330ace3e3a046c0791e92097479b808d04fa3c9432c82d112e61c047c8408d9efe47447b2825d23c63cda03cc25d1e6e01640278f59005e0aa404680790f661dbc3fa87ad011e3dfc0ed8ee123a20ada046c04f0c963d6203cc25d1e6e013c7ac802f026639ac03c827b1dc101e612e8f3700b20aa40278f59005e04cc03e80ef1eca516404687690ef23dcc735827d1e4a474403c8f7f015e3a8c3d38615106902be124825d1e6e012c0a98025015e0c3ca26413381de3d9412e8f370a3a25cc7c840ef84fa3c94124825d1e6e0aa402c804f1eb200bc415889723123b84186839901de1fdc3b882d9011e023475181d30256012c0a9813302462bf2099c1331cd503be12e80ee856f40747b2427d84fa09760278f590d4e0b346e1864b009e3d6435382cd1b8600bc1658f49058e3c9414d825d0ed644c49ad824525923e3c17591e91f25097612e8ea3009e3d6435382cd1b8600bc1658f49058e3c9414d824b00aa1f8c7358ee128b63dcc12c8e3284bb013c7ac86a7059a370c1658f49058e3c947b982b7098a097216cc4b3268d0ade7b9813f1b850a56169825483c31cec7c9404f809e07848fd8f8884ab017c79241e1809e4b5c7c9873904aa3d240f0804f25ae3e4c321804d052a0adc02f8f370592370c016875b26f2139c7c7932d0de60bbc3d29131109220fc35d86190d390ade14a827d05920bb46e14295852a370c17681e1168d0a5602788ed04fb017c79b41e1809e0a6c0f08f4904fa3c9415c82a11b8623b479b427d8cca4b320f0c2b704a9041614d82bd04f903be80e8f3681230df47c9404f81de0952015c2bf0056134409f885b009e02447b28ee103c24b8c7a440ef81de39ac0828f891d4600dc16c836b1f1e0a5441f913110960e0c71942959f12187c6e18f8905660bb428e829486d7370c02f8f371f120acc01b82510de64cb43d491310ede20fc1769257289e19ac7708f911e26262498442ed89a23dca16ccf890c8e0b643d29131109220fc1768f8f0de60bbc1b5861f9eca186e9af8f7286d73e3c021851d1f224864273849685db0acc323865d1ee623948b28f6485b30acc4258827265a38cc1758f8f0a0e477214acf910cd61bb492b40efa5be3c9402f8f37020a3e24751803705b20c341898f91052a3e3c0778dc302660bb2077c1051f12461c0778f4885db04147c492df1e4a0acc7518037265a1ea43b786f300be3cdc02a804f118a134c7708f6510fa3dfa14ad2df1e4a017c79b81051f123a8c01b82d906263e44345830d0566191c32e83831c6604bc058884b05da00cc3d484e70ede12640068043052a44946e182df009e0eb477042d985b2370c099836b1f1e0e0c71994430a031bdc7b9436b85661bcc1aad32d05de18d216cc05f1e6e0acc021836b1c660e0c16c8f8f1eca1bcc99682ef0f4a49ec3dd8f9306aa04ac9988e6486d70acc323812f0162510c17680330de6139c94d8f8e85b30acc1c18f8f265a1e848ba88d91ee509f69aa8f48820b041412ad2df1e4904167b98ea300be3cdc01b8657241a370c158813f0ce60b2c7a4810506d6125491284e7009238cc17682550f4a1ea43bb876f22dd091e0a8864e820b07848fd8ea281df432439c8f9280bf04147b282471b86017c7ac92331f123dcc37b80ef1cd614747c8831104fa04ac0a0877f1c6509f602f8f59048e370c0828f6501de39ac28e8f911ee648cc7c4804300de094413b848b05b213347bf40ef848e370c0828f6500be3d649198f891ee61bdc14e830f10d6510c09b87b11c661eec1c1835505de3e3a02fcf7300be39ac0828f650c36017c73582471b860a7433b86ef01de0964719803d02823e644da8f8881df1bbc077805f1cd604147b282471b860a7468c84c309823e247bf8683251a4b142ba8ee125a2018c1b782eb05de0bb47c78e330a124772077c05f1cd6194401d82471b8604147b2829d1a3204ac7b9813d1c6600f413e932d048a3e3c17583492366139c28485010c3e3e4433b8ed101de13047c48f7f25ba4a3230fc05f1cd6041428e8f6484fb017c73581051eca1e8441d827d0c3714747c8427d9ee6017c73582471b8604147b2829d0cee0c4476891eb04fa130403183991efe21b4770405f80be04dc7b9405f848e370c30d8e33007a017c18781051eca01bc14e8f730eae3e24341861f0d8e09143d087a50ef21eeca268355015e1bd47c780130ca61b640968fa900491b1e0828f650d060bbc8c68f8e8c3f3dcc02f80fb053a3e44291921b0dde138c1b782eb05de3e3c32986c68c37194414e82ed025e02c401984f31ee5091e5508f590c9631ec7c48aa11eb2194402c829d1ee604fc123861f0c363e4427384f105d648dc7c74c7b95423d64328802d099631ea550c059020a3d9414e8aa11f1239ec8f5886b1f2214747354e7b805a1ebc898884b265a38cc1c18f8e9543041491c8f648c9713147b94105820a192c6e184b91ee5192e082864b0fc33d642568f728c9747dc32541058fc204146e147e19ee600b409f8aa08c973e24323864b0fc2370c0168c7ba4a63dca3f0c64b020b04147b9464b9f1212dc7b94105853a041463d8f88832b06544724105853a4a7473580691cf638cc01e81050282) (ReplayFast.packedGroup 6 0x1b4a31ac47b08ee06642b7455f886a46522aec55d0b8a157a30fc3a113050e0617a83808c37219c4ef4619919e3334870461588f211ec3ae459f88aa4f422b3c3d307ae0f3c50e45639e8e3a541c9855525be3cea08fc075224d02be057811e8aa305dc1864187808a3c8c0c3450185524542270c43928d1128e21f822e86531064194449d8a764fa2247c48f093a27940b98a30893b05a40b68aa2891f2a2450f816b17d9123635686ae858b1c242e785d50a2244ca02fc2c51c5d004e009805e8903004c713447d802618ea127c013049d11c6009945a8843004ca29412d802604b21d3c0130db50e2e009946e86fb004ca30436b802651aa147c013051d0c360098b248617004c76a42ed802611f216cc013138d0b1e0098420857b004c96542b7802646fa159c01319010aa60098d548547004c690429580260c2a13ec013192d09ee00986dc84db004c6a2425d802632aa12cc0130901095600987168497004c64841238026048a08dc0130235092600984e08383004c0e04247802647d2113c0130ee908960098ef083c3004c31e4025802600920e8c06323f9069601b8246832b17b49a74013802623f40ca892480431c74000401380420bac0094195868e004a099c43d0b3d047ea0c8e28820b038c2f781170c2d03be0718cb6815f4a8ca0c937081230f8438c408fa17e324a03cc43b1211016e13188f680ab09a43f5404fa28200be397800080170174058800a800301e47c4804f1eb200042618f72805750c43a940018002370c0278f5900f23e24017805522161a8c7b984f31c662b747c78091011e016c7b284e7241219140578f910cd61a7441e884110761dbc9b58e6b00ea02cc0778f2504920eac02382ff01ee32040e88ea300563cda077d131009e3d6403c8f890c8a096c38680ef1f25024603c8f8905360242057c001011e016c7b2851d28b2052c4e6408f80f214047c4405b80f23e240278f590002370c32282bf074e3dfc047866f00b620f442091750ede128c97385612475024615c81a51e49015641f876b009e3d640008dc3005e01e47c48645057e496402a8f911cd614740478f648003013c7ac80791f1219140488f65015e000441f808f91ca3dca000c04f1eb2023c0008f3700da04149208ea3015e01e47c48645221644c44448f93023e3d24100847113f60e2c792411f80da01e47c48d1922be3c9402086630e1e2722082c0011e6e02447b280af00f23e24337804f1eb20b1479294071f1e0b247a487391f2603bc41f861a81df442c89888a9048a139c17586ca811f01e47c480011e6e3dfc04782c91cb9023e7bf808f015e01e47c4809116824a1472e40af80f23e2405782b31e4902be14d809100023cdc03680791f12013c02082bd020a3d247bf8471250a23b42b18e970b16310a048c0011e6e01b403c8f89015e0244159810500823c92048c0011e6e01ec057857b012248ac44980ef1e4a01049958e2f270650f413640ef815e000479b806d012249047518893245601ec2bd80ef1c6600f4a228f49252e2c8a048c0af00023cdc03d80791f12013c7ac8d19058a0b247928f4901de38cc7b986f7023e3e4428e85171cd64b7409b8133101214f427887391f2e02447c74133809e3d6401d80791f121914898915f04b63a8c1b481fd044e062208fc0791f121bdc0278f590cd649647cc883d1cd6213c18986d681df013c7ac82591ee502be7bf80af00023cdc1648f4900f21cf47c440af9efe023c0008f3700f61584036824b009e3d6403c8f890c8a346491588930732115405480a7036e50f408c8ee10b1239ac02e854910de00947518225023d023e03c8f89009e3d6401e803f008238cc7518f250aa22232046c3632789017e01f9229004a055c2c4400180f23e2415380011eca3dcc03c8f89009e3d6432281948003017c79280791f1219c40278f59011a39ac28e80011f2202bc376808e811b013c7ac80791f121d5c7b9400180be3c940468f8f00f23e24338804f1eb2191428e8f9110c61bb492c8001107a43f441d84e7091e023e71988e31ee5023602f8f250082092403c8f890ce2013c7ac8645011a1a7441f883d221620ec2468e33011e3d9405782cf1e9221ac24e8e6b1dc20504a2d92b51d461e147bf40af80f23e240278f591c4605047b987571cd5023e0278f5900f23e24338864523da023603c86f31f1101e612e8f3704aa023404780791b86013c7ac865900824a547b280af1efe04cc75180ef040211c405486a51f2601a433f88891cd639e47c840ef80f2370c0578f7f23c23b84046808f04ba03bc79b413380f2370c0578f7f23c23b84046808f04ba3cdc96780ef9e920f041cd82a3165902be0778ea3259e02ba077cf7300f2370c04792951eca023412e8f37009e3d6480e87ef221624f427884f31f1e30fc71940af9e92023c97981e0811b0234047c0791b86097414a8f36811b09f47928659011a4a3c7b2408d809e1f8203cc25d1e6e013c7ac80791e9202342598f6500be3c9432c8a32811b097479b82a500f23d240278f5904ba3cdc04680ef1d4604cc79282d1011e01643d38649015d04ce02c8651053e1e9a077c0791e92097479b92cf04a902be5788f8e811f097479b82a51f22023403c8f4904ba3cdc02c827d1e4a4b3c7518e6724bd023612e8f3704aa023477080791e92)) (q (ReplayFast.packedGroup 6 0x33606685df1235033608780cc851b0f1c1e983dd07ce23ec47a8d2f111d043e1468031021e22bc11c87531a39043e146803108ee47cc3a9810e851b135411c88af23e6249c1468239115e11dc2b18f5e851b114c23b857b051a1bdc7ae44d5924e135434b890a8ba7145c2c640cd819a2472127c7530e9508e623d8479041e17d4774410f8cda15f42c1906a819b229408780cd006211d423d88831226248429885f30bc208e40b0891b25f6156211cc031124217842f9853108ea11e411c85ff105e200427d80c711b610fc1144239806224842f085f30a6211d423c80bd0ba504260d481b30619033611c824f019a05f40bb88af0212475a066c8af019a036c067860e819b0334114460f852a51fa127c10f047218ec33585f7041e11d430788db087e0384114891b02c205f412786348cd7177c2f0890e8c1f043c31d85f70ebe17dc107847b08f2208c307847519fe32548998cf70f7a0bcc689460f88ea036c127c49719fd043e11c80310bde183c07190d1045e4f2c6ad841308222484335824e8213043c0848024849f093c457466b8be605842b0847508ee083c48d863519fe340c68586cb1dce07fc52088fa8c1f08e430788af110642dc46d866b068a23fa335cd5b08a20972307c63b0be611d423d84771236220c2ef86cb11f619ac339871b11ea44e421e817f290a183c40d46cb88f611dc3b446738bbe11d423d84770cd61c6c89c881b101e1c342ab466b8bbe17cc300882d217e324c92888ee8c7700c4490463588ea11ec23c85df0ce1183e385920e847308e444745d38bfa504c27d42398472246a26bc53b25f90e164578a27110508e611c803108f611dc49088af0be6515c41688190ade06448f9427984f20e1211cc03108f611e410785f7033218d4410881d0f3e08e420788250bbe2482018c66b0062174c26b860f0b79135e45284d70062247226bc4d70ce617dc48d85e70cd611d423d847728ce1c6c2b6881b101e18ec4478559277a05cc47a46738b26246a26bc8af0ac6135c23b8f5c8c7b16f430944d78cd61d4448586110bd6244c2958926806319ac0188a2709ad00c601885d30b6e18f436d86728c7b18f4339c8ad0ba616dc445866b08ee519c3a891570afa15e447c81971dad18f6018863d0bd2174c2db858f08ea11ec2ac88170f26223c335803128524afc46d44d789ae220a31ec63d28aa244a31ec7510cd500c601886730d96227c31e94548d974ccc33546ad8bd64e9a339c6730cd6174c2c786cb0bda312c0b086ad120e14ac48b46ad88ea11ec2f285591026201435689268d9719cc44e852b114119ce33988a50cd6139c21c86d708ea3d3a339c8a50cd6135c48993991105135e3398913123619ac2e9858f08ea11ec2f284d7102615640b0933b0e32229226bc90b0d9619ac2e985b70b1e11d423c87fd100a135c27d80bd018a440c44246cb8ce6242c29689128ce7246c339871910261ff42e985b70b1e242c44786cb09ad1c662f385d30b6e163c23a847b0ab21b6e0b5888e8ce72294339890b0d9714e449346738cd617ac625816106d6174c2db858f08ea11ec33985590aba170c457890b111e1c3426b88f50ff242fc990915511f519ce2e985b70b1e204c3fe890b09ae223a2e9c5d30cd700c447f45d388ea174c273890b0ea23e047ad9147092e3e2c02184d31b89192e3a886128ba71b6c8d489030d2e192c2e989028c9711d423b866a8c2b11ec23b861489ab11d423b86728063135401889128ba716a448740318062163c8d44031924e00c485b834711b500c6018819108f611dc8d485d30c9616dc457891d088a17dc38c82388ba7158c2e992688c87337434f45d38ac6242c493869708ea11dc3ce86df110614e4810921120b1158e8eb851d24250a3623a84771e9a3d8466e92108063174c23d8031114a246c32888f48063174c48589270d2e192c01883c707a60f9423a847711f622ec1ae923d11ba0a3403d8f4d24223d82018d1f30ba6192c48589270d2e11d423d88a5115e246c2168643088a00c446887d70f1e203c10f855702c21c2c2b191a90d960fc438e88fa8ba742dc493833b068e174c45f4769834624bc38cc18f0add1c5e0248e368e134a4c38946dd9ab6117c12e46dba352244226ac4d5124d1b5e3ad92ef25ed1b1e3868f7c89af11d423b808309ad1a7624b8495001a4ab2338d29f0ab119ae7a88f7724723d7a332c04300de029226ac90b0cd6199448d869708ea11dc2f285a90d5a13543fd88028cd7199429586c726c20d1c4654665921614ac33281d30cd5199634e84e70ce219942fb888f0d9716dc48e46658d3a1b2c2f4820f08f611e4683891b10461992365c35110e20cec1a3889527062242363c52b0a6621da35dc5ed087e42d406a822d01ce1abe22f837c8d5b242c295847508f213e427d86b9017a42d446d46a38e3a403234ec351115e19de22f8695110519c633889128ce733fc68192391a1d19c6485891b0cdf14ac2d48f688cd7246c44785ab0c9519962f4842d08ea11e43c687ff044221146bd84f9017a236c47a834d0d6e32b445d464b914a246c325888e8cc717b421f90b508e208b2328c70d2805192e23a847b0bce05ac9c68d168c930d741f888dc8c8b173c2c346438bce246a30ac615103615ba31ec751113518ee2fb863510421e7c1078615081e) (q (ReplayFast.packedGroup 6 0x270a075c747006606c407588a10a7630f20e1cbb919262baa075c1c301d506c67ba853b027b169461840eb8e8e21c4019c747223200ca058c74d10f900ce2fc88ed1236163c465813d06be03ac01980fb22d625a2019c8ed123600cc2bc871280671d1c736891b027a23b42fc8d1b22ae06c448e84dd09ce10ec175824f0e92106420d86df12423c9c9dc90b90db21afc7c591610c8e142493a8e35222e02c44708032924333bc1358269074e21f42a384a9036a163248ec5f90b81246e3a38f81027a16944cd833b13ad22961c5874891170d4419c834b163904f609e86158bf21cda2e4c5c928f104f609e891b0bc6185445244938dbe0e9c35f8abc827b090c09e81c38bf203ae8eb811d038603ac0e091f28387475c8f9811d0382117c3a9824f01f21c8c38f83a70d7e124a09ec91b085a070c09e882f10721e3c3ee8ca31af20d44608413d8386246c216813d11161814a1b85311af2304209ec91b0fae1e3c2f19281027a222c302491b919617e439b83511229245e2e08f68922b0ce454149138b4a0932488c7270781243e2f186149217178c2ef8a98920f0f3c39f49038cb21a7a47fc339179523a62fc88e8914318144508bba91f33d747b584b1097e3d3c0218db691b7062474d8f690a6e123a0d8c8cb11f20d7c8c781b111b50ed62fa8600836323e48c788cb076a06c44e788ff0fae20bc3028535135e26844e084431b1923fe3c7895913b223f66bd89b091f7145c96e48f98e8e3dd429b853b18a123d696f830691df085465448ed938a1d1c7ba48e98b8206248c781631d3521f643e80d900490ed62fc83b491cb3e7c290416382c6255449d81691355228e17088a291c711146c648db92d217d430088390fba270c22288d99b1a26c2465c5f9216e27149c748c5a2b224d245fc3e7225922ee20185671e810ed63a983b4917342dc457c9c51ed122b621f822c91531d6c9778228913b0d949e243b5a2ae0ed42b3c5671139222e1a883391115229619c8ad2914320b485f8c9315d9159e2b388a0838b07140de8024876b455c1da487190e23dd2450c3e707ba286a448cf13112122762b3889c913f1704808489d944a0f8c5ec489ba38a2fa244ac3d7165522461ae83c48d7f1b0435f81e090fb21f4012488f8bbe2762446c2e10605222e2d28bca91134f8460c9417204121de06a8876910b4b442c348838b46181243ed19d1f7921de07381c090e314dc60f40bb8ba202ea437d2d10b1921b62148fd0908320e43ee8d8c902706d442044a381aa204a0c5c43f0b9e1524251822d01ce062a435c5a515d1218e9b493c92861216e254858a909714a48a748418356009241fc3e10d324cba41ed19d084920d618183070ca64c92415c28905b5209e00c800d031504be721812f1d11209645a8d511489208e69c9394904316a43868742903700642554817916a5032409c0e700491dd62d28b9a8ee350ac9f743df8e1a05b447441eb81020f7c0f5463b93b618ec5d1834918d518ee3ba863b13b61dc421b8c6b069e4f0c5ab463b8c76276a404c3ff100b1d4405647c986b60f3c3e44803a84a1f8621b93c30e0b0b843f043b387661c146ac411b88b61fd408d47ff834e45423fdc43104410ede64990bf105a17d41db47a78f1e1e9a3fcd3231ad51fde21b8eec84bb117c12e87f5887e32fa06bc0d722091fc62f78c4b02ee1f8e26e9251275a176a3f0c6e509be50ba3e5c69907c21d0a3d9d20127dd1d9e2fa876719251ec60bf82048f5b05f4073931c8f4f35ec630477593b618ec280875122321dd2018c15f0049002e018800a8eab00c43aa475980621d623cac6970e811e4e075824a8f0b22c49bc9128815f02bc951477fa5de1d6c8ea450193b6140431dc63b186d14062808c688eef1b347be46c7961e4312280c9db148e31ac3ba85b30d8e35941fc85008eeb276c3b8cc6b067a2f423a5c5df18c11b1e5fe86cd18c216ec36346778bc62ad231dc35118d51856911812f027a140a2d3c5a71791183e2d993ec8ba71bf479c4319850a0c62280c34f16ad0c6618c80fb0fe11356649853b0f2911ee79c92bb1231046e9cb9151034e046a22bc4570a0202cc861429599c64ecc059829488f311341f989d088ef1f2c8aa440f886e24241f6824904d62b7a1c2c3e704990a363a891188473479442340cd861a2612018c0cd0c76183c01840cd8c7600c411c845f0ba500c61c288ff019a10b431d828d0be600c41c2823908be093c48e872711f635e43ed881509aa50dc493428d80620e1411c845f049e1c6c066863b0bc6083423d847708f23ba4300840f081620b447f824d10320a343a544d58cee08e611c88ae88eb1164393824e870b08e445783850c762154307838523e6064442a80cd0c76178c106891d09aa17cc30a43858c76223c2d982390c7603341c289270a761814417880f08ea246a3b4c7271e7118d605081468473033431d85e30c6a135411c46358c6a18ea3afc0a1040d1d2e89c891c8ba74fc42e9447582d611d238cc42d034617dc45b46db88b21c843a746d7888a3762365c5471841033601880cd124119ce3a981208cdb027c3598099004919ae45c823e819b18d406640d781ae03a401246358b4a246a2e9c5b30ba5183e2cc85a51229174e2d2888a88eb11d423d85df0ab1033601880cd1241043e39385d3195d) (ReplayFast.packedGroup 6 0xcc488c8a1882cb29345178165149a28bc648833b1431196e48d841f0cb53246517938306a2250a644c211087e228a0c2c6e524a2183408c818489d313a44674c8198f6171497c46478c8e26625f9c45907da27425bcc3f316f12a9e5f98a8b02da2a9a5f9c16902d62fca63dc4490e3a11ca338c045244d13b627984ed0ce108363c6820d0f21204688c8bba89d305a46a4420d902208342744c6f82d60ad2634c33b06722782625c5f328e92b06565833f158121ce167887298830cec53d4c3f865a2e8a610cb0312f62f5a60fc437047e0fb47724c11886e08fc1f68e2497930d245664bc5810234d25cdc34312f12de622983191add205e2fc881692bb149438d8573893e15ca486c119050a0c9a448c601033620b440c890c847f097c21d895d05c611641ae8213193609ac134824905522674448823e96bf2c64576440f88b210ec1ae8211084a0b8c64d83ed198e103c7ce8f3900ee44fa5a2c3e3134d0b9e1738aa096830d741f7825f071a351c4644b2d81c20fbc12f90df24860b8c159809705164dea595c161164f166c72d4b25a2764542476c25f11da43041c946e3822a1b8c11e4b23807e053258cc44b29012c3e29a86048cf310ac2148b6e83cb0b9c33c41d7885a178c2fa844503ca180412681d7238d2bf6684860495bb1ae461e4abd87ae10bc1ad816d1bad05be1a4894282cb0d1c507400b82de05940054aa386a22b2a550c4552329051e0f6807d028d2a4e0858111004929c619f8b26943f0d1c53841e5885a079450f88d10f1a077ca3141e5a16210b450f81e511a12a3e5378347151d202e2fa880a95130cdc56149a18a5e14c44d04a3d8d722ae2491c09d05b5187621c80e10c3a248c98e4a33832e26ea48bca33147a16cc5198c5b122e14d46204a33946614bc2948c5094db0cf45d44a6786622782519ca31122d0c4e5198313062239fa523cf6f06223cb2520d41f14b128de36f8c88922f17e448b42398bea08e2519cfe3061e3a2a2b2c29b27761592518c5b30b5e4eaa455c52f0a6225020ebc1d711551c662248718819b00440664a1f8bc633b250dc0392469156e2f9855a859f450c167491d8dea24720d8c4310361043e2ea810e8f630fec3d84a1188764e1a506c59128e1157e226855e940f00cc31d49fb85c219e244cc455113119363268ca493cb0b4c94a455b8bbe156a45bc445116d193e10094508b430f5c2d04037806e193a4ebc1d314cd0a3e21d828e9393110c56949c78886111456843858b660e124dac5e3085a09324d5c33b1499262619d8b0292770cec1968aca926f0cc4503492795d60cc456348e9865a2832065c0cb130123065bc8a92915f2a0c1a38a6c90c71a5c43144d98d2e121c26c41c183824542167c16317720d245af4163867a0cbc5c440bba186106c05d861682ab0b3c33340338066058c0aa94210066058c3f081548e0f1c1c2ed4357800e0d5c97248638d9e1be20aac03302aa058a345d11711d2161a2c2c6830b0906ee02081ba85871cac84b41bb807e490c67941638066058c457843703761ac443141bb806606ec457816312f2114c21b86a7231e11a449d8201287d058e0b182c285230a44449926b075a16320c5cfe11e31058e4578927112606ec0198863195e1c9c3458c8911823ce4366818b02c5249e45780ab115e06ec4bc86a7287d23e60c88768907b43ec41e484d80ae075442648e9a22e46aa0b1c163031223e2457c989115e00cc0dd83ff07f242dc47447f3a2661fcc18248af915e262247cd1851d4122be01983ff115d187e33d861e915f06ec2fc89370b8222ba47bc2bf054a3fba44bd1ef112d22367058f0503aa3b0a391c6f3211504e670a81391c95196e32d83948e0b19f425242c38f8200ca144c2e121ea404c1448927049506ee0dd8705006650841614705806606ec3f082c286af1adc4a942c3806606ec0aac44f05c210dc73a92510dca1c1438f8723285e4a0ca3b82c3059223dc44686b70d7e001c2128155070617e44e285c106ad21c60ed8efe8c6f194c6be4629883e057c8ce45659b6e0a9479645638b9e16320ddc03310e227244d588711392275c35381bb287e18da0ddc8711392275c01986a71b6e3daca1f8629037615944e341bb88a621540dd8563140223e44da49d79e2631ba4e6c6ed1edd2726019843710e2365c055915b007a029c00b806b00de1c4c93a8cb528463bba4e3cb45136b0cf458c49ab99a2215405547678e6600022b2c5650ece1a5c58e49898066261621b8d3284c309846624871806610dc4388d329307097c4aad24321bd02360de808c92070b7448182d691b705b4750487180660ffc2fc85c110e123063a2858c9173132446041bba2a206ec091487180660ffc1fc88b910e2236a45cc03307fe22e4438c5b310e124f66c2830892773ddc1538f2e926b010c8d14357915e3d3c74c83571b6d249e7d381e0839f073c6cc8db103ca36e2492c6211ced248648e907d0dda421a48ec6e90de641fa3d5c2150f55246e993830691db097c56f90de90e317e4438833d146d232e8ad88a181e2336243ec5e114790a4688b93bb26d20a449e48cb890e3284c2d18a1090b74de4890474d8af649d23a3d1b500e2216a32fc3090cbe0c0a383c7070849191e29d8531178906c61ad81691f6103ae26984c71bc500ce30a80eb0066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4be45428bcd176634542039481238e23e45e8423f922e2864569831b047e00cc2d38a0703320e4422690bd072a0af44d1439590621e244d18bc5163d0e461ac819903962ec44c9853b1db108fe11f8a1886370c6c0198a0701da169c2f98d0902c21804416882f217e203c569892f176634241c8870b081d0e4686d8bcc86370c6c50c4359833216cc640431b8b66114c56985f50bde084421a8d0925f218045d9882d10620d7440c878905d20bdc2fc8501033216cc4d18bc507da114c5e68b1f0d221c6c2ed89192586056c14581c885ef08442af8caf1ce244120a3c081102e245c5dd8a19028e0bdc5694147887a038c9fb81610b622b4c2fa83e7179a177ca2b916b106203ec3c4814685ef075c54242b585ee0bd428740cd8bc64fbc3c7882f25d502060668081056a2ebc6788bba856b033404082b5144e2eea160d3890e810ade21b846a856b02045d782b701020ad215ec6050a762a0ca368bce856b286448b84350bf20af428084e1047e2a142f1946d105e20c44078789179a284c67c82b50e1630445d942bd806651a411fc9a317ae2da411f8a84856f02040668bba81031e7404042258b320892154c0c501862dba040c0811362020414cc33d180508fe29d8770835f2a449f68b768273229c7dd82aa8103117c34a808081f3475c22f89cb063642cc4ce40818102117c876823f019a02044e193f50c7616642fc843b08be084c3a9824f01f21b7c363841f027206bc1f882b70df904e622f82130876093c07c86df0d8e107c579910f23ae0adc37e83951942362c1c08138847f020422f90ed10e502063ce8080844b1a6413c408188be17e440b8435044a00cc8f98ce5217a064404082a913b61ed449589410d3209e411f893284f31c741ea82790f9e1d0211fc3ed047e307c51b86810b761db414c8fbe855302041548033140e0af460f8c1102c21c2c31142bd940e020422f90bd23e600cc05182c11476475c2b28a028553475c08e845f217a33948f98033086a17e43ef8ce3056618ec66f916d0b7622d42848a3b23220aa498e85f3078e17f442b82f510620af46e487630e1627dc48f89fc8103020421a86db0ae1020622f90bd19ca47cc21a86db122e137404083ed183e304451b868102c21db41c88299055629aa040c917140e166c22f90bd23e600cc2fc80a30b7636e4040835914d51b6e22f87df122d15c61af8a07189620bc4078571183e30440b0870b27b627622b8ca0706be312c41688190b3617cc4dd89d90a8a15c2311c5f3116a481c300882f101e436c52142c189ba293429d8a43066a0b0450145a187aa4dca1c8c70b0bc6281c1c893db067a319a1c8ca07101e35c21acd46d10621d8c3c4882d10321f1c2f986230a760cdc1ac8c1716660b061fc82c086b310d4223819b0e3a168415a887527221c2c0b0835916a20fe41c84623983a31bc633457183361c742b84225902e29b41128941066224b2112c21323ae47cc08e822514be06444c78959137616cc21983d7262a2762112c43506ba0fb42af82251a5a0c6c4e586db0c45297e21a8a5e94db0cbc536481790e600cc2fc88168ab749843a0450988a22742160c43504be156c20f8641058214241814a5fa8d2245a151c53b035b4f4c9f740cd8f3a308205dc1170d2a51fc20881a7035a0c3406680bb0545285665d8a5e942728640b58bcc8b4f284c2cd85a69427284c2c88a149a1702740a64b0f8b462c3a620c32d1881340e196833b1751308663489a318d2340c1198351184134262ef8bcc9a0711844394cff8b3218ea64ac59125fd28ee29d85311475205e3a988168ab7097c21d838d11920584385855a86e7177c521425186e60dd4128816105be32541054b1ba19a1f3c48f42ad8872086a018c09b03f600c20a2cc3902890a7e14f8dcb1f8e0ab47d042b981d62c6a150c0730a490a7e14f82a10572375214fcfed053e386a075ccff01d6246a67fc4c1099a133c6f34cf79ef236f40f18e9e99e73a6c74781dd1b31331670091db097637c258dd2c11bfd11f6863901e85cb106c172847c88b7116c58d8cc517a509ee08c827b064533b6341852499bb06cc0d482468b1b204c2c64ccd81423602410c7c5104109c610180a104e122ee477830a8d43170445d468187da0d7492a86a1257a1a0448c4cc38bce0d74772838f02c21c2ca004cbfa2aa11dc98987970e5a1efc0d846e399864ddc37147958b3a1e52585c1191ac5119e1f38466881331dc2048d74831f34c40c78b0a988b0fc4622411585c2045261cc11300491b8e2188e548d6b0b7c9c082d68447088c9b28cc288b72ce461c8337176d08f617286b4822b08f4a1c845b022a069c0d686e3048e18d24fdc2850d6627ec1fb8cbe998f02540124c4586ba3112662c33316b132fe088810b2912009265cc5b9040928de22c913f258628dc3a74cb782f206040124cb587ee31fa365c38b0d95255612f83fd12a92c6e1a6833b16350b8e171937c8e330f4c38c4cab8a8a164c3284ca9a8ce1d442be8612945b09a40124937848e44f40a646f98a561a5c37c48e9926e23a45164937867624da652c11327bd325e08f8522992b163ca04417b887a24a40bd830d045d0c9622781190649324608b814893eb1bbc7c2437f86fe35aa48dd03120e213247004091812227d20b2ca4b02ca29343a892bf141e) (ReplayFast.packedGroup 6 0x1c2c88044d987f632e21f5c459077e1c6c10c85610e8219dc417878f01f6178c0e983eb25020ccc19d80bd0c6a2c4a1f5c2190cee20c43b188330ffa20bc3c7882d103203ec2f988c717122e0c2a2856d093e03243898b80819320642f985450ada178c29780c90eb21dac3e887ef066e4c441f584d90ab5174e1b4862305ee17cc2b080810ba6460c3b993ed12d11dce1b4862301022b322e9c5e306d2188c17b856101620afc225877306ba0fc43ba87b319fe1bfc8e3882f03221e3c955832d02c2270c21a85d28f671ecc4b147758bc615843a0917d131d1dce22585e30ac21dc467f91c7034626ea3b8c5e30edb16648be4769952a11cc55a475d8eba2e8a0f2c347067e29a2085c3fd06ba0a143598cfb21fe009408581e48ec330dc0d18c088ebb11cc5bf45d987fa10f41ae86b305ce33ec2ec80248eab082c101858f2489188e31182be828f0fc40a347418b321dd237ec52f27b11b6e1a38aae8da718c4603468f8b4a29da33bc6ff141a29da323d3a124a1188e9d786148b1748ac2c582968bff0d7467d8cb705cf085c17345fb8c9a444450d446b937611ac9f48b7e8ad7000476c856b1eb9177629d8535139d17162f98b0b0c750afe48b836900ee2c2c15f458b8d1e162a15fc36900ee4464518836900ee17e415f94770ea50afe1b480770dca17e42e080ab0d4e3dec6dc8f77057e1bb4500449391c23e8a23dcd77105d101e25c9064871f0d14589435991ee33a2132c26519790ba621985e3043d099e4558a3b127108c655c834914f901de1ca82f7080e01dc118808117e627cc22583ed06ba10d42b088b5240e471c37d819101f64f8c79c86fd02c2350c3118ed30e160e3c133937f049108c6118807705ee0e54040835913e6112c43e8561116a0ba21acc077080e0bdc1ca8081273227cc225835888e724bc0d190bf105a4d2c97585c50bf631ea1acc561116a481c174d1c7034628a2118c07705ee0e5404089f3046242fc4168a0d148508c64978c93126501de17b8407072a020448b859b086a1584174844b03322c642e284730e360d6422684931e7224648e680770392007c10a870307da0d7421a85dd240e03b4118435986b20ba2235cc1d0a7626ea1accb190bbe0d6460b42e98ac217e42dd859b086a17fc1f6846b16062bec625882f101e0ba45a0868115860fa480742e988d6312c417878f15f60fb41ae8453122e10d42b08acd2852296410885ef12120ba4118864708f508c61188c870c6602d2323c21106ba1c8437e8c710bb517fe2cd85f308d62bec4488ae2880f0bdc1ca8081080e17fc4d58a2e8bff191c2ff8989240e2c62323c5ff12162d7a2ffd0b7122d101e17b83950102101c474844b0da642fc4168b19141a492c1968ba08927058422585f30ac22c640cc85c51a9611cc1e3871b25864aec89f42f7872a020406782f70c8e476457f89170bfe19dc50380e50896124c37d80fb0291191e1ca82f718d60cc45d145ffa73218ea249c5f910490dee9f5884485ef033c17b84e723b2245a17bc0cf23b20bdc1bd80cf072a28c448b9399240e112c2fc86fb238e03ec0c8921b0ed217042ff80e52416124a2ffc5ff149a0cc450745ff8bea481c300882f0f1e4be460b8b7f28522a521bdc0cf072a02041bd45b18e8a4f5a1bdc4530066245c21a84dd0b6208442f79105045a11a41bd8e71077116c62259207146216c447c91c68b63112c8be91c71466250a17bc0cf23b20bda2d3c09b198d0e26238820885472c0c4b48acd0546296217bc0cf072a020417b8b0313e6169c48b85b113de0e2429a8af487132b340728afb27321424302882f10660cdc3c7880f0eca2b0c1fc825f195a23b478c86b70d821c2c8878d372862218c1c445b1922e4e6452c45a786622c0a2b8c5351d710bde01982f7159a2c0c4b4853b13e61dc452c42f78066245c17b8b0313e625a4571853b07ae0cdc56183f91e7d03be2f780ef01c6216a2b2c5a51741157e05980248a13178c2ef8a548a03177c633446b8bbe2bea15ec70f0db104ce1fe80a104be240431c86b4819f0e5409982bd019e11ac19d85010b4a319a280c5f51572178c8b5860101f613be417878f28364a02235cc3d0bf21d4c61385351ee9103e2d28aae8817178c2ef8aae819303240b8821c826702041ca898915d9033e20580cf187e2e141988c34819f340c2fc8753026633bc0bf93b301b6033c1868813012a080c6e283fd167a1a9c15f8f8a88171d84099c133122d101e49d8926835b2b1c529886b03590af615e863a872b02c45d742718b4614dc2ff423f9342191a0a3c35d087a05fc9d9810904e102c60a391d901624abc040814701622b4c2fa8bbb17ae2f44222823f150a1c6437f89b5176620bc1a68347078e1e3c58f8b69216210ec12f81611dc908fe5eb8bbb06a2268c3b0823e87231e3c27b84ef0442102c3ae428ba16e21ca058c14701022b4c05885a5179902c65eb8bbb0bea33bc1c880b1178e2f0c423882f0f1e08fc1a6843b0ec22c7c54283fd0142097c4809281017a20d2058c4450bea3e6c54285e3136a45ac1e383d307ca0d1c07d8bb3163e2da41ae80a126f60a2c21d80b0872300cc11f42bd806621ca0a3c147175d08fe5dd8bd7068e2da20a3c081028e286411f891715a64e6415e431b8eaa1dca15ec5b30bea3424300882f0f1e)) (q (ReplayFast.packedGroup 6 0x9dc05d800915d6258429d81ac874709dc004895114e60e8c07a8a970a62031c71543a3817609dc529800912a22a7448588c31ac62a0217bce750c7509de17b827701760d144878aa284ef00240a383c912fa2634439834d064e49444b582770e360a141d1897e879300241e48873067e0d1c193925112ee09dc38d8285074626e21e4c1470d010bde17b83450dfd0bde0048677129108e64af85c912c9087e3c681e59af6276202ec3dd1225002602e8009017630cc2d2890b028e13bc0f28c3117060cc45da41e58bea1804417878f028e07946bd8be716d60cc41ca41e594e6174c54e405d801202ec585805d0b4a2ba454c8c31170608e4614405d9616002448580bb028e1b8c2fa8601105e1e3c02e8a990dfa2e0a02ec009121602ec58586e30bea18044188763105e1e3c0a3805d150e29cc54e8a9724a21c6c38683430e7e29841e7890d1181017637e875c801717d467a40098ca217d41ec8009242e01740f2821f00162e5c5cf8d7b0f1e20bc4258b8e801710b42fa812b05ee2e4c46988470a5e20b44178503067642fc3c7800b0c0d0bde2fa8d7b0f1a1e3c85f87d7105e0cec1a6860710da211c5b08b0d032232d45bd421f87b21944004921700ba07942228347043e314c1ee8842843f017490b85c903cb10b42fa814703ca2dbc5ba868f108d07962fa81470db618041a385a517f101762fa82f700ba29d453d8847105a20e485f87dd069a181c43681e480bb485c17b83c9068e103a004c65107b2102c3af80090b922e7c585833b16c500261ec865108161d7c34881d300120d1c585832d1795002e10f800b044100262f184e7088a17d40958d7b0b22168c3c6878f217e1f5c417832d068e181c11d886d0c06017429e88070ef21e0c004475f8d22051c3af8b710b462db23afc6910bc617d40a386db0c061d7c5fc853517d91d7e2d1834717dd1b6e21685e3028e1a3e416882f107242fc3c787dd0c0e087c468819102c20f1c3af868e8d2310b42f184450bea26d48e38601078e0644417878f24f2087a347c68f16ea0d34583468f868e29c2205c65108161a3c32886db0b4a102a0f2c19103c9102e20582f689b30cb41ca43d98176051c2c783d9242e1a443b984d90bea1804417878f0ed51dce3488a9e8ed71bf45c1875d9af62daa37ec84505d230a40b98bde8dc7294c5638ae70dfa2baa348c3d9242e163c32885f5088a180441c87dd1b1a163c90b85f5028e1a443718741828e2dda371c601105e1e3c4228bf48d23051c54846518176194434885c915f51a4605d8a588ca3051c56d43d987b2242c2c780bb028e13bc2fa8601105e1e3c32886911af630ca348c14717d119461ec8a73153a2c2c2e9c331150113be52984d995aa172457443d98b1e0f6426c840b888a17d420583dd1369102e1e485df08160d1c53b43c588b20f1226cc3d90176163c26c84ef0c0a172457c853515dd13be417878f1af62be41a38ac889b302ec52b80bb068e293a1ecc58f09b217d41ec814714de0cfc50a44d98176051c562834715b10f662f184d8879311142fa8429238e09340c883c907b2079226cc4ef0c010bde0a38a8e83cb13640f28cb5143e30720f2c1e514b505661e7871d0f2903361779006817703349fa91f32196064436e8159017618ec17b82430be645b44ec8bcd18aa305c298835b088e174a0acc0cd0dba47cc0c890cb08be4fd410981470486020407c86cd017618ec3718651087210940ac85910be6177c3ae87410a6217f441688190d220cbc38e8b7e8e83304c62d871d0a761d023aeca67131d1b8e040819108be084c0a386e3087210940ac8bc713462ecc298871d0e831c3484846e388be19462fc824f0e361a4440e88311419188e98f9088835f4e249cd40bb817603360d78623019a215461940cd8f3a06bc4ec863b156203345d04623848606bc3ce8623130e0cb44cd4623868a0ce45b141af835e090c04085c99af61e3c41785a50b9219420d7c1af0f3a2154311824324ba2542311c79d035e2154121925d0c4506be3ce81470dc61d0431d85f30b222834417878f1af606ba3a0c24301021e74865863b141a20c43b18a950adb1c342b646ff86a229ea371c79d13b62834417878f028e23f44ac4681868e26ba33bc34712ad188e4a4832d1295174e2cc83cf0e3a17f43e683a48adb0f3c48f455b86b60f3c37144d9988222ba1f5cb030a5e2bda17bc2430101051e1b48623010202c42ad83690c460bdc15f856d0b32174c26c83690c4602c422583eb05ee0afc8e381a30cee051c604832d16fd19de53e832d153d174e26c83690c460bdc2b080b10cee33fc2e94677a49618d619c888e8ba70da431180b109b245f446644d986d2188c17b859906d20afc2b686230162112c1f582f70ac217e437d91c701f606440d184d902fe2a5421a93171e724f8c78b889310a115b664e920687d70da4311808101620fac2adcacd065a2bb48ec82be87d70da431182f70b320fac1b486230162112c2f182f70ac20afc2fc86ff238e20bc0c8878f25560cb40b084d9066230f21f5c3690c4602c42e982f70ac20afc2ad875d06ba0fc42b0844b0bc61d048e381a30eba067c0c886fb020203fc1f5455b84320da431182f70ac21d0433b882f101e02c422585e3238e064415f85f9086a0fec26c81610eba2e8478b90db0d02) (ReplayFast.packedGroup 6 0x45b436482ad027a17d4110800900ba509460e8343166501763868601079e20bc41887bf0ec601743a18b5d0d2e2d1a09ecb0315f62bdc0e1870d0d723f2a083c00b0012041c05d80090016051c36680bf027a481c0b383ff01420ed4903842f105e20c43df81a10ec61124128870d15620f240b0875482cf002c05d8009028e02fc366813d240e0ed441781a102ce08865a8834318cd06863c78a951af6305a0b3c70d0f1e1efc6bd805d14d504f65818a5915f604f457183f511ba104c57a8f1705d104f63868173085e0f3c1ad83a306ea2b0c3e187bf07fe02843e9885f1bbe15743a184cb15e902fe56d8bfb08a6300c09e8a91017e2f74083c3f511ba104c35840bf8892177c2fa88f1025610cc1e48601238e1bec0b88167105e06843c78221017e1d643bd8331020d0f262fa847b0c0109461e7835b04a10ba652c8afb05d22b0a1d1c05d0f8a4bb21bdc11926790ba60b9833e84572ad4558824d1529002e0048147001608ac17484530c4e1b34156837b0745094e1298fca874731ac6338b5d0e1a09341f08253183a0fd47d6437b8012002c229862705d208ac1d1837b06862d421d1c34316ad0dee00484390d620d0c1268b3285d3002c00480bb08a6189c5818343158508ae0058009028e114c09ec62718060d0c594400b8016139c36480bb028e0ba409e822b147a2ac455c852f0d9a1c34844413d827a17cc57f413d94b2178427383eb027a2bea174cadb152208ae2fa85e106f504f697f9336801700240059399027a08ac62b83431692114c313422b80124e640a3822b18aa00249cc824d08a6189ca128c1d06862cba115d39917e904f6004800b273202ec57b400b828e1b349038009017617e4005821f0bea08ac30085c9105e1e3c174816118c24fcc60b83f5027a2f34225875501423eec2dc8f1a84572ac455a80bb0012051c005821f0d9a093454a83f504562ae478b83f5266a4e7c1988a84845708ac55c870d028e0e8c1988a5c87470f8412986991f5a4c6c80a422b96162aa41a18a64843f2bec2e48a588017481c56d85f515222ff43008473105e1e3c17481610d9a481c2fc8bdd07ea002c09ec3f5043e16e435386a880170e5422591c7032232e2004c00b1716002c206800b027a465c00481470746270c44d80c70a621814619882f1a7e121c61340098012002c20640098012002c09e80bb028e465c1d183c915da17d4300882f0f7e20044078c270a5208aa1e4c5f90016051c44d86cd0b723df21d1c00b027a30aa1bbc551040508ae6198be9085e121c386855728f6172c0b084fb09f202f4179822b0452104c9ce8c09036e1c9c46e862f277d0cfe38683e10d3620841bb424d8e1a0f3c58d423b8e1a436202ec42f04a60f22005c23b001604f40a3805d0e82178422285f50aca051c8e58cf480bb19e45b78b930bbe017211dc00b034702ec566400b828e0e8c2f081a307960d144d8918f0015068e1d181a3028e0f2c126842b088a17d419f83dd11a21f5485f823b01f632ea19fc5e108560cfc02e8b50849b178422285f508560cfc59483d917f616948b5824d01f60cb41e383d3072a31fc5ee43d9832206dc45b83d317b90f2e1d181a30176051c56d842b07ba0f6457d86cd0e1a3d1c1fb8ae315ea35e48a983ca87b30f742fc8afb0d9a1c347a3847508010f2e29488828747051c05d813d15ee10ac8b68bf518aa017622285f500b909c62f983a2834704f40a383cb22da068c5fe82710015068e09e916d0796068c2cc800a834711140a3859909b245ac8e380fb067e06440d18b29196a2f72005c42b088a002a1e5c147017604f457b85f90d9a2b6c57d870d0d922c0c3a986b921550e8e2cc8cf484e316942d78c4283872b6c1298ac2827b0f2c5c580bb07460f2c4e1813d24960f642fa81c304e2309a1eccaeb15d22c3c57241c3a4964edc618413d87b2103c4188763105a42fc1e580bb028e0d245f381c3186204f49288e750e1a1c6c4838c06881f0f641d183cb001202ec0a3840f0c7620b485f892f10621d8c2f78211185a0d245f381c3180e30c492887e30e1a1c6c359873f07c22cea207c3d901760f2c1a48aea87b30e8c4e183cb87960f64205c35117510f661e583a30176256c4c385f5088a0f648b8945687b3051c420897c87970d141e583a307b2463c2fa888f0c010f66222814710721f7446c43cb874602ec8d843c987963f121d1c0090473356c0774009847200240a38be904ef1724619423980122a7a10fc0a1035b0fdc14289030dc20e8a004c23904ee06b42fa800901f6111411d90bf121e051c10f89b0847302ec11c8acb04ee08e405d835112b508e613b81ad0176051c1a2823884ef002413b85f501f6111411d90bf0faa04641e48d8d217e20b42fa814728f22dc21e4c445065a36341ca4277835a02ec0a3827707922b142e48ac8879302ec26c85c9065a2b3a1d1c7250b3d09de08c8008835b002407d8147035a0e8c2fa8445047642fc3ea827708560d1446883dd12990e8e05d81ad149e0d144a241ad801203ec0a381ad0bea111411d90bf0faa363454842779b1a29ba0d6c0090176293c08c832d14a100261d185e304ee02ec0048147035a2b1c4c08b6b171217d429d8603105e1e3c6bd8b82835b0e8c13b8009035a17d41e4849d27d214dc61243c9828e269c2e489bc835b))) (q (q (ReplayFast.packedGroup 6 0x3fc29d8605105a20c485f878906fe35346498a8507c62cac07640ff95722f5c07f8b02833f00cc31d8d4d12d2268c4ac80ff889603b41f18161225d023e047803501fe067c29d8035034217bc10892fd105e203c10e92470a860f7c5e6421d8a7600d497e882f101e20b485f81a10bde084464992470a860f7c57d419f806a068404785ef042225a42fa92470a86067c23189d8833f20bc40783df13b103fe5eb8b0313c2112c07e85b30a021bea047c03501fe040429d85b325fa50cc151882d011e2a12080c9691016256207fc03501932ea455c8b0313c217d43074035806a289c0648035010211ec019863b0be603fc85b8267038622d42fe88310ec62934521856d0e1a28a43e58479140503fe064803505d20202064c03508f6097423d80350102002c86588550c761fdc0648b1f17ae268c29d8bb30b324d2c34c83e10e3a0b02064c03508f6002c3fb80c9020203fa0b3ca6b09422d2a080c081066a29ac2e48b5081ff47cc0c88855001618ec86589bb044a25e2064c9e1066a2d7201ac035143203242158035149a11544f940c9806a01dc217403588f6114c00580330c7617cc01a90b70c4e45b40648395047e2f342c885fd163e2f5c418870d107d032685b916d08a6189c06480ff11862a2207fcb03076e316a064c00b006618ec4b4847302cd00d6005847b006618ec01a839513462f5c542853b0bc60ecc5e6403588f600d400580330c760cf426c403588f6002c019863b09b225644b4835f001611ec27c89b107f6112c43f80330c7610dc175845308c24bac2398599105a20bc419883113761bec8e3878f101e1ff43b1835d01f603fc0808191033e0efc1dd871b047a058410e89d90a8a15640648035063508f61ae838d1a82097c1248893091a08f227cc00b09df17244ec44d980162ae4581877113c111ee004847b149a283c1a48a27128511ee004843109b211ec50c44d9801227ca23dc42b0012293422ac94306e6230a218c009028e10be1748a2288574e6413c4329827a0ca2207c82d217e24bc60e440d8d0a0f021f5d1ad17010f669598cd88797084c21f8ce50fea1ffc41e43c9867a0d241a78b04876b01ac0e443b38be632546bd420b89ba082c45d4389961609e21bfcafb06f717cc23185df0e1a499c867437588e627ca18cc10504f10ba64f585c9148509e60058916822b2bec5068afe819f007c18c40b1888609c2005c0092706002a011c5f5088a0dd2005c2e9001602c422990ed17e20024229911b05d217240118bbc816302c4613839506763142058c5c9188d008e6288337168d002e00493830012008c229911b21da002c1ca8c03066e2ca2005c2e900460024229911b0d4e002c2f185af0bea1804417878f086e11a44328461025617243fd80bd179a112c37d80fb028627b4100837b1e5e1a5c3db400b8012114c88d90ed001604541ca8ad9066e2aea005c5af001210dc229846922362194058800b019e2a248f993f510ae07e40fa8dd116ad033e58193f518d5002e00484532236219417485e3019e002c19b8b32819f16bca328b0316ba47cc34d819104f102c617485e301622b4c9fa8bd081632f5c0058bb280470ba400485f906fe0da406780b1004620bc3c78753071211cc1d98c3d18121a5c12a835d07e233547c543b385d2178c004928121620ccc19d80bd02c225545ae438980120da408a838905d10dfe2d782e90f3a0dfc1d98be904ee0ba21d9c5e30bea180441c87dd085a23441ee839507470cec601437f8b5e0dfc302853516050dfe576837f072a0cec56c43898bc62bb485892810666058405e895515850dfe41c87dd139236321bdc0a113da1a9c1878f3086eb0f748bf431987fa32dc508428f87e20a3a174c00905d210dc1ba8ab905d2002421b831906eb23ac07082290f5a0cfe0a1817701a230e218cc31900120ba4229911b22ed0c66542800905d221943f042e985d20024070843f045205dc3fa88eb028b03440a242e9953e2ae4174833b15090ba69c1800885c70fc42ff4139853604e215fc45524fd0ab620f837e84cf099c0b240eb8b1e03aa128c6250d9508865188a348417044c9e041c390fa05920d7c3951759068e0e982be80ef0da403b40b186d202c2068c0d105c506860e9891682b3117418c4013a482004a09ec41f0765045608a80808177496c78c400b8b5e14d42f9938b02b100260058ba100162ea42d281a1001204f421c80bb0016068c4c7870d0bea177c00488c328f22da441893c30ec61f2c58a41a3801602ec0d08147001204f421c85df12fa230c1ca93c3069e2c1a0d0c00b175204f40d080bb0bea002c2d280092732114c313870d17322c5429781af0f9506860058740827b02ec0058741034210c42b2813c8343002c53e40bf817e427a05dc1a3001702ec6338349001602ec4ec4167a84a26ea05dc0bb02ce0d2462841678176051c366853702ce1c347b84167828e0d2460140bb8016273c0a386cd0016002405d89b1230a114c0b386c9138a188a0b3c4390bde08b40b0833f0c4e25e205dc5a50176059c0d08af50bea4fb455241a182ce177c29b8afd0461059e00580bb028e25642198969136204f62ef81730791041e0d581b706cd01761c4820a8017002c02e85af188d02fe20a837a80bb1694005c1470176002400580bf0d9a114c08393990c4e) (ReplayFast.packedGroup 6 0xa548d980f9049e1b1c3878ca71b0d045600480b500ee26b412e832f16e502d60048077016a045422989d518c6189c1a78b4c822b002408a416f8012219a08ac11510ce059e00489d482b300246174115801204545f2413d80122fda05ac077024e04f403b80b5284a05620b1c00916e626b41a48bfe816b084408a843d02fe0d7448483f1190e18cc05a93b282b300245c3832f137d04f603b81270012116409e8115284a2f9209ec43f02fe0d741f888d4822b002408a4127824e002443389670c6226da093c00917b618c456b4115867226b207fc0090c3503260048c3a80ef01dc08a836b01fe03240588bba822b00245ea80ff819201dc07f833923e6475c331836b02c50416004867281ff01dc00490cb23e6306c0c8844706b60f3c38e83a518ca1f1c42e856c8193268c634807701020dac4e140818012277a03bc08100ee268c058c35117ad02066348077810201dca1280b081030a2c04040b180124ccc5808bd518ca306c07e818e811f002419540818102023c1b4807700121b249998d6d18b22c045ea8ba70d9a431c07e80c71c9a322c746408f90e60206004808118664ccc63240818102023c05893330012306c1268b0081630fd423c933300120da462c8c6d16b614cc36690c707c2402a047c009087e0da461d8c3d18564c642998c2725de226c3668487206d02064e1807780124ccc4ef4035a19626ea019c2111541008e21d83f105ce0b8c1ae8ee519f628b2005c24b0015002600480350c29002e92886e5065100260048395004600cc0058077074500ce004839518d2008e0048395010200d42fc8023001601dc56a8a1d0b6600cc58c92f917c611d45ec4033801200d42ef8be0804700241ca8081006a008c0d18be715aa13544d3402380120e540408035011e281c92589c30eda2bb2010c445139100260108023001100860048021034202c408281270066002431d837b179a0ce44ec40b1806600240d080b10b8a03241bf8afe819310a423f84450e960e12058c0330012068401085ef042202c42218d8d0fae1f6c4078815248e04542a1847f07be3182058cbd108fe2b4a019c035001216cc01983e303a60da42fc86cd113611d4201889e8067002401a8c3706f630ca010c0090066032401080b1004716cc0e98369006a17e401140b1956a075c3ce8afe806700d4010863b001216cc0e985f906d2008e23a86a0804303fc004c0090042008c50c93830012008401a8a2f12860d4452640238012008401a8a2f004609e485b82e8804710a4503837301610086011897b00460974903800b006618ec010842901622a142e48bcc80470084214800b006618ec09e815902ce42dc011919882cf10a42848023a8fa008a0acc0330c7610a4138844512d20d44581413d827a177c31a8bcc827b10a413880b1088a2b4a010c03500422eec22e800b006603241088c89087e4944372813d21f1008601a924b001600cc31d859913860da48be8aed08be032486583cb00423022064c03504ee2a7a004c43100120c640b34009801227cc01a8a2f11c617d43ed881528f2290a01ac0350712032401a897b019200d40198147886e494437280ed285e0d5c09e88a2819303240ac814718060d245bb4159828e26c2080d0e3000103260648243006903260ac80c9006a03b40d040c9819218ec080816f0a76056401a819f159a4bf441787bf1cea2b8c55e8afa833f14ec01a85b307c64bf44168831217e1d8c388819f24a21c6c9ab8c16833f39d401a40c9820205bc29d81590b361814418878901922f240ac83e3034217bc9fc8b2682df04042ee8101019210e40ac89690bea00d44c792fd105a42fc38889bb16f22e6a080c0c902b200d44f081010c762c0c2fa92511cea1c6c23b8c1c820304042808c4a82032c0c0cc859b0be610e401a882d1062103c85f878916f207ac5ae40c982b205bc064853b020105be0ac81d3006a05bc31d92511cea1c6c0cf89ef1481067e2fa847708d62a520b7c159034200d42f98d4d0b36181441690bf103229640cc88d701f6494437284dd0e3615cc2934159833e281c2f9816f02b208740e182670c0620b485f8943149a17cc21c803513e60dd45148b79069e280a10ec8030069067e0b78009122d05be0ac90b702cf0024526816f141d05660cf8917242e00d400484370066281c2f992eb105a20bc41890bf0f1e1d8c10e821f02ce29640ac876882cf1e3c2f98035001210dc2508af708e6304c0acc34f07ea4c5c0ac8166843f002421b8035140e17cc4b4892f13760fd498b81590012281c01a89790d3216641f08646843b485c50392eb105e278455c878f0942316a0cfc03501da067c4f9819f149a17d44a189eb093a283a0cfc035001203b6170843708a6469c92886e5024a50bc440828909be0b6418b86c114c5023e0a38009140a0cbc4984035806a074c0d08077011e4e640768a9103424e640e985f9180616cc0c48bfb02d62fc42e0857081db00d404781d300ee03b40d0939903a606243668ab102da5012076c1a12732289c405821e811f00d40d0808f09c203b4040819f140e08c44cb878f105e135c2e48c66833f00d40d0808f09c2020407fcd4d06f62ac2076c08f010200d40d084e109de2562047c08f072a00d40e98077180626c426a8ada811f023c01a80330c7635342cd81a1033e)) (q (ReplayFast.packedGroup 6 0x204400fcc3d003e036c1988b8b01ca083200fc009184e30ec0c1805d186e30cc2db8a2f003e2a7c0b580870f221e241278b3d1a16037406f80490169021e0048c3b0306017461b85b7145e309c00f8a9f186605ac61e869719d602f406d8d0b167a1a9c0438e9d007e36ea06dc00918761e14106405d81d230f42b080ef02fa036c1ae83f100ba116403d92d50775036e0778c33181217dc2b0876102122cf405080da80bb0024077817d07e20d7461d8c2703061a5c619845903921c8412c8745074e515402e8c2b23ce48f4295848703e608da12cc3f1184e1a5c61992690a4a42b461591e7021a044c124852b090e32dc11bcd61206101760048c3b030630cc308911924ea193c02e41c988b203bc0be83f1030630cc96181f701b505f6613801f153e30cc6558be881df309c34b8a2f033217dc0779115046e2eec07d86e504f103be0048a2f0ac205f412c8a9f1876060c30481990bee163c61387990f3e20740e487450dbe000413b80ef093e145c95b856f19c2434a077c5f7041e148438984db185614ac2f48d0701de3d7213bc00903921b7c3cd87650f2e309c0be8c3b0d2e28bc2b081830c12066411981130a3a146c13b8edd1a1a312213bc00902fa096454f874500021b3c61d81830c1217dc1078c27181a4844329850b185614ac2f486f91eba3d3c2b48390839300243cc881d0f2e1e3c613817d18761a5c517856104b22a7c0c18609033217dc119858f04ee2eec2258279022609f49348c2b0a5617a44228ed91ed64bd45c581cb237607243538be907de284213ec561093e047c2b78d0d0a864b4213cc183184e149490d8c2b0a563b648e88f6a84ef04644ae914884b3007c613417d801228bc6138c3b28aa4e8c6198c2b153e05f429584870eb63d3a127c3e927fd083661584971866309c46f8c3c8307002461d8c27235230ac619866f187905f60b58e99199605ac2f385950a8a17dc107820d09da33aa077c5690b9903a63ce8aec81b701740a5401f801230cc61d93611716007c0748c2b092e121c06d8c3c81d3007c07740db8a561ae43649032803f309c06d8c37003e2bb40be89c3001628bc8e681990106060c074803d185614b46d44183801228bc0418aed186e06648e68c3b23aa002461d804d007e44a46d28c33090e30aa0bec0090306036c006801118760c348ea817d0b79060e00491f91875036e0048c3b0bda18340048c3b01b6060c12740db801230ec61985b7145e2fa444d86cd02da002461d85ed1d42309c026803f008a036c6f58487224230aa06dcf71098a3d5a00fc009187647e42f6827704f2036c144801f045a104421f8695254e096200fc00918760a2422b82770d5e005c00f933904f90a262f6861723aa4c6408e841106f9036e0048c3304ee30dc61d85ed001e0034163889b0d9a036c30b91d5022e00fc8de89c281b7002461d85ed001e00341638be901b6011400588db145d09e68fc86dd0b7909de0048c3b0bda18348eb845f23e64a2c2be851b0e9d042638e85932722207c2d0405d8012045c57681191776044c61d814d016603ec13b8109196e0ff402e82030b6e30dc0c78c09187a33741988b8a8213002408b8aed022630ec05e80fb17d209e42db8c37031e088c6048a9f07ee04241bb42798012309c61d91a925de1b3444d85a91c2509de59e811917760cdc61e4271866e0ccc4e0426780de12aa12ec07b04a7146496e424f8bda24a2126c22b019108fe33f82be845708c4115834718d508f60048ab6846308ac1a3823d180508ae11582310f3a0f7455a8aff10c21e9c3eb422b8f3a08fc118822b049a093c5668afb0ab62b8c4fd834d1585093e38c8cab182e2e844fd834d16a10936655833b179908ae11f823114fa2964115833b069a2a144fd8a6a847f31ac118823d957232ac633423198062a44118879d15b508c65bb8bfd0e322f74118833b175d08c64fd834d1651089e123814c844b02849ba40b58d9230ac61980b5184e121c7aa421f80122e9a10ec12703d5086e10d82c30e56405439a90a484371c2c414872b21321cec80b41af9efa06bc7c341eb80121d4c88441d7801244220e1c1b7122106be398800081d70ae407581af1236131481e41af89a24a220d1c0090d9a11f20d0c009135a0f744df419fa22e0a848924163822a4ccc0b1419196a21c34594413f9ee204fc6e04167836a07f403785630459058e004811508a61b34863862700124d743538f86822b0454093c5ed00164d3c31d411b98d2268a08ac737010201de0648339006700245ea400b80ee090c004800b279a219c00593cd006601dc08a85d9188900ce004800b279a10f403b82e1023600cc433811586d2049c0b340b5987a2e2c35c8c2a8017002c99980b4801704540b180b50ac201dc00583450815045605a8c3d02c601dc08a83491715058e0b189c313c20d1c4c74163816a01dc08ac5610017084421f82270fea228c00c800a816b002405a8c0081f3002460040b581f201dc05a84392786158410887f1001210e410d8b5b174e1b246b690c70d9a094a07cc077016a158408d8146816b1cdc03bc077016a03e49e68bae81f303e405a8077279a0a6207cc0b5279a01dc4d840b5801201dc05a81af02de267a05ac077016a117c07c90ed04ba058a07cc0b508be475c8f985610422045421e8f9b2766) (q (ReplayFast.packedGroup 6 0x2f5c60e8c5b02160fc424386a716ba479c34d8f5283af0834628859d035e07ac2b0823103a6075c63386310a8a083c2168c1d18b60fc4243832d23ce2ea479d843b07ca330c12f8b5c841f0ccc5ae82251a0506be10681eb025606bc2168c7702c906be0d789e880f3467403c41eb83d608363ce8b0283d704ac10c81af03af0dcc2fb820f149a2ae49e693611806319c3668c5103ae08e462d41d78e1a164c2a284e70bca121c364877f0476357c828903709d620320d7c37303ae06bc60e8b030e3a0f4420441af83ae278455c93610bda06bc116816108ce2b2c1968ad1121a2b020d7c43d18062c0c0d78c6683af1e744f041cf886a4d0206ec0dd069a0d0c15141cd848e18da0c2c18505460cec1bd41c981920cec019418586620d1c0c241c7809239420e0c33706620a220dfc6f5211d06e63de88f4835f16541ed816d28bd06ae2f588231161068e9598708823b18846ab41118bd64e52013ca7b147a2aa200ac215035600540d18215082e084c549811100a2001478b8045038e06d40b240158346085420b82110426113c0d7812b152604440288027000a11a4022804902ca06d400a81c707da0eb408e89d6802b001c6398cd719a61bd400a41b5999231d40ea8ce0835f08540d5c1ab06ae1e4c97241ab81ce08449598315000e1adc13f931e823b504408e800d0205068e0d581a307fe1a9c1d18d0c8357105c9a041a3889e105c23440e7800a040c2118417000e1adc073411da822360c3dc8c83054e31e2073c953060a09fa06bc4510d2a0dac040845101ae45446728855087204ac08e88770452068c66f80e70481068e06b811d08a2454443b91bc823b0dac08e81a1867a0cbc150411d86d6090c01940e7807e00f498e40d7944e18ec00580d721de29e407381a30872138443d81a10451039e228843908d210e422880d7023a289c1b580e70101068e06b8a270c76002c22881cd22a1047667281a281af11448a88a270c76002c0dc81bf2326289c31d800b037206fc06b816506d6047498e84a323ba16ec0e783ed030104760df8a270c76002c0b2836b023a0acc0c041a3964a08a20d0c45118160bb48a840e781aa114407381c1025618ec005816502de06062dd819d07221dda0a2c1450581008e0a2802303460ba2011c181035606840b7837507ca0e940d786b300460d1c15f41a1820a06820d7c33b06f906060c081ea83570e240c0838907a605bc1bf41a383920f740b782e2830305bc1ad414587ce0322099c295033209f206ec27905120d1c11b405588761094381805501ba09ca01bc753006d004e009875303ae004c3a98133006d00c63a983890345004e4c28145002600c405083ff049a1fd4070843f067e08a2018c14507461a9c366803082f3247449086ef0dee42820a2c3fb07fa04269c183b28027004c0da81f50356089a01bc6a707463e2a018c3911f0d004e018801301a205340a580dd01c204640898025090233bc2a4803702124f14314810108260d940a2808d055a24f4149839104ee0e8c70d82a51fd905161ff8753223e0e447ca41098a9207fc2f88884820315249e2862908260c1201bc031029a052c08981190026249417f803707ee44948c682da806f00c40a58119029a0be418082ff01ba034408980250a9233bc00982910d4e1fe41c8829f04ed00c606880a10b4e080467785490b121a9c0188ccd074600da018c0a101a2169c04a923f011a026c2a4862904024f1420985870d4e004c3f9858b083223ac18481410be20c7c47785170062028408083730dce1bd437784c1209d04060808109066e0832018c313124206ba009c0d126ea025404d80a10b4e05e4312863306ca00c440993c50716004a018c0d126ea169c0bc854b028a02541b2803104722614126417982f24dd404d80e50c420604912912084e7104c66d4181a6ea026c05081450c4209cc04a80e50472137406885cf0302093421b8303083e106c234803183ea00c20c0c4a70b1a1a1c28f41798d7e0eda0a2c0e5029a03440728149022604640a2895508764b9426e809b0b4e0edc3f593790a1a173c8d7928519620bf422983b2828b03440c081790b4e05121dbc0e50a1e4b7c9824015898a005201bd27322e607ec0fa820103a63c7476e8e9d1eee05443668f870aa600da004c00915590ece004845a82cb00240b243a5801225d21d1c00926b90e5600489f08243002409043918012431a1c6c0091ad90e260048dcc870b0024505437f801226da1bec009133d0dee0048b6486ef002450b4375801227721b9c00918d90d7e0048c5886b700244df432b80123172194c00918090c6e0048c1a8633002451f431780123192174c00914550b9e0048b7285c7002451042d980122f92163c00914890b0e00489e68583002452542bf8012262a15cc00916f90a8e0048b86854300245d2429980122e7214ac00913fd0a2e0048b5285130024588427d80122afa13cc009167109de0048b5a84b3002454d424f80122a3211bc00916b108360048b4283e7002429f41c9801224fa0d7c00917a506160048bb683070024580417d8012313a084c009189904060048bbe81df04040d740e9801a00649fe40db8166050477740b59776007c19e89c2810f17b4868821c80bb51fc08b874d0c21007e0048c3b0306017461b801f1776021c3048184810f) (ReplayFast.packedGroup 6 0x3561b981a101a9121e184835111350e3e1c7834b069e0d045c4438f871e0d241a88b08871f0e3c59d447f88fe0d441a58b4e88ff30c41a78b3488fb01ec1e0428390760a0a23dc5790e9d11de9c1808088e749f4308446d89e613dc701446b8d9a3702233c4ab0345118e48483ef15bd116e34492b6858f067420582c688af16dc115436786ce3d847bb83d51ea500de01b820123523f0c35383eb006e08048d48fc30803100421184471ed110067a883bd1e9d0fae7bb8f5307363daa1b3c36707d6111c7a643679ebe0f6c7a8432b869a25e2138c271065640dc1ea907686570f841e7904284e341a4814839b20bd07d60fa832b12e209c44ca432b86ce0cf458b41f596760d9c4f0403784ee00dc1fa8475065600dc1f8820107761b341c89097251a47dc8349043079e41da01bc20104ee00dc00a83fb1f7607d4366839107760cac84b8cc108010cae218840b065510067e0829d1fd107d63538401010207d410080950b1600dc1fd8277002a3eec8b9440188020054144837288ab005410f440182de10020b3c4c902cd112e2658166888f131c0b34085810a059a21ec52d02cd10c62d48166885f16d40b3442b8a72059a214c4c502cd108e2618166882f12240b3407f80fe059a207c4cf02cd102e2ce8166881312fc0b34407897a059a1f5c4bb02cd0fa625c816687cb12dc0b343e1896a059a1efc4b302cd0f6e258816687ab12bc0b343cf895a059a1e5c4d302cd0efe2688166877b13340b343bb8d36059a1dbc69702cd07ae2db81ea84f3116413c40e9887e03a20dcd2ef037109c619a8270875f04ac04340cf8256087200cc019019d09463198250875b007c4e1439f8bda475401f8868873713040b34293a5be068a0efc1df05250a461cf82911cb20e6c7414291873a0a421cfc39f1d010e962d58166874705a422481970746170c65f43a387c606c4274872d0c3104d66dd8f6b026a398a1c4c9151539020e041816686ff0e447a3437d93660f744d2437b82f20dca103c20702c90dd6341816384a612aa0a3c14702c50dae1f38b4486cf0d2c1a7833517710d9604e809700490c160358304841308246a141e78dea1bbc80c41dd83ba0ac445c8efc83bf077c0f3887086b7080c0b2856713f103ae075816686b3094c8dc433f8a56059a113c22718610c0e18186f713990b4e16986a6866713d464f4319815e316c18c8f6d0dee3e0a18cc6f306310cb612985bc86333d4c7b586f509e2316a181c9f51ed50b8e6068ced0d3d0b0e04a87ec827b059c09e91271d5d077e6ff81df1b510a261a4834f05110ab61c8830284e705bc07c424f888a1e2a123c8cf02d23492090c2210b821b340c4839102423b1a11bc23707d20f941ea8a24846f091c8e04225917e23120f4c27302cd073e1188e3909e238ea0d1c22502cd05f624381678346309c0b38237154a05f46bd8c4682fb2fc40e7817c82cf05f43a8824f055a059c3c8878908a62fc462384351dd616b42368c0f078e08dc5528af5188e065c0f4424f82fa43bc6548751049e18f2156c24f1471059e0be875106d2093c11b818902fa059c75242a99e5242ba127c17d277a093c36693511f29093e3a8817c824b1374372925124d2148c09287e4846f05f49d18751184e068e62881a306762f020d5c34713c1068e0d1834718a1068e0d1835118a1068e4e79383172105fe0d592710346486a0b3c1612676123a0b1c94d018e2a2a0a3c2a9135104f611b813d1d62134475a413d8996131475d412180120b0c171817306310026004813d049d041e9b0811481db1bdc85140d586920dea00ac015002602041a78372802b048400980d5086e114c0b1816705c2469c076814724a2005473a871f11460d9c0838f290cbe17c4156870682cf0dcc00982a70101058e3fb82768243004c07f40d580261eb4090843702c6002c0bf93b321a20fec31d80d50ba233bc40980250f62080c0b380690b610486090832980260202184c30918050156240805485230e8472b41c581fe03e20d8d0d50361043e27281c5021d09fe09084610ea509660b7825884fb0b54353427384e609fc13e82911be50c7e04e9300837f3e3c37481be862b1c3455840bf851a02fa184c70d18cd02fe05f80ad017e494499f831526420ebc13b83091f761a9c24940bfa4a21d1405f83af284d02fe9288745017d0c561f98f17273e02b2184c3592636353a182d1cd01510c0e0c486cd00123a82180cb5d26062d2a061c0c707d6030c54b42f9867a0d445da42e999b244f215fd1a50c210ace2e0822120210ab62ea84e3071621ba09ec16b0279031e06280c714f90a9e19e803285431e74040425985b2096419487c902b10a7e21d83070cb60c0a14acf0f1c3e075476642939df237740ee9004852309fc25b8e0c84ff09cc13e84cd096a37d213ec4d1099e101a13cc249077909ce66291db09a612f482c424d8b9e1832123c3e71129089611288891832378211dcedf047636f2120c837036908ee0ea8e9e846f366c6cf84c31b4108c67fb900709e638f2114d2dd2371076667981d903aa078c76d41d99b7207646d142278216317a112c889044a13142568df4844b379c25c9024841f1744308420d8ba218320f5d3bf269d075e2db81af953a2acc085c1d702162c2c5eb410b83ae06bc10681eb18ce18c42b0823118a2))))) (q (q (q (ReplayFast.packedGroup 6 0x19641af847d18b602cc207843d13c20dcc08c851d023e094c1d78fb308020bbc9a2860d049a3f5c077868a84a70d7c23e8c5b087a27840a691d106be0dcc32b811f08fa316c21e89e10226127412986091eb512760c98045036902ce21e89e106e631f46f58de91bde13d46c9814b0166047c1f58a4d085e3794304825287d70dcc2db83eb0611124e6d983e91e9912262148dbc88fb195c1af83730ca604421afc33f0856195c329835f091202021afc33f09260d7c23e92bf08fa124c19f8b99093a480c1988bc6893b0b54402449388fa196432b86530caa0444247d305261a087c247812107f24ea2247c0a124061236198803288fb0cfc21586590ca611f404083ad06be4c141a3821e88fb0cfc21586570ca611f4244c11113a511f6329865702220cfc00f834706762e649c18bc688eb1bd4235c46b079e0fa46f4446ba04e10a46fb4467894a19f46e783df1fa9113e0be903a810b0e3c0428db3084636ea042c3bf0109110e75b837120bd10461ef842920b910067089075077e10a41f49095208248e483340859ea610a4042417b8bda05ea1f7cb35166e29841118b2087d74e4c1fe9385196d0f261e483cf07d237ba1e4cdfd085240b2011c02320be381c1ef9036862b0c5454843bb89561a343a443af8852103c81f43339e324b8401d8de28047008c81483e91bd5008e21480228217042c5aa4231881236da0e7c2310666073a013c02714fa1ae4555438f810a36da14ccab102d2078e5fd816b15210766839905b258a3c02077c0ef0bda06240b281d903c62a9c14c913725de0e3c67b42d9a1360efc83d42999ea210a47b441e39d720efc2148ec5228e3aca0ecc1e302ce0f2c2078eb1228e3aea0dec1bd208a41ec2148e14837b06f481d840f1bdd06f61cd81671c1503be14c85eb0c9206f4077860903b20b641bfcfc306690b6605583ef0af215ec037922f014a4b0c02084111dc907661a582d881df0a642f5864902ca07648a380ee8683104489f41d9837a076423082b906820fbc353434186ba1a9c15e87271132232443941d9837a0a642f5864902ca076499083410c120dfc89b875b25de3f0c67b842f18560e3e7b484f51c590dfe7a78f51074a26f421e8c28868307641a0829883b34c8414c85eb185605f461940ef892a1d6c7e191e70cc207641d880ee86973dd42148dc4868317ac16ccf5b1eea451c7e18f8b077e37120dec2d9053217ac0de82f70c120cd67ad82f99eea0f3c7b342d9853217ac0de86090c9205942bc857b05b24a5c1e0889305f23b8c7a581db1b890be617b82cd05450b661f781bd053217ac17b86090d4e0a8e7ad8f8b08463dd20dec649053217ac15182d9037a0bdc15c82f91ed23d4421483cf1b723d7c69e89e5094e492413e83179ac23b943528411059a44fa17cc649085e059217bd2ef1f86053216cc5cf0e4e162215cc40107d5096612c82b91ea60f3c7b042b988460f947a642a38bda0a669908474819306141b94077819201dc009828986e61cdc0c2407780ee032639b80c9006608f416084431a520c5a03bc07701010a163ce8183032e0c6a13fd39901c220d212ccf5d1e9e0f6c7b5415980ea0dd2076c6f501d903fe890877d22f2053206acdb507aa36ca067d0ed057a4aa2000c0011e861cd43998f76817301dc00a83730692087a03bc077025603fc06780b904fe09640ac82d919560bda05cc12b01fe033c11e4019803202e400a812b01fe0a8c1b980d506920a2422782e705320ffc4e88a7d0f920ae414281b7243d0a161b980d5050a0a22151c5b901730064402812b0b6e002c00c812304021d4405c400b801618ea0d6cded079e37ea0d0d03920c20f7c70440859ed6112c7a740239bf20f3c7034019820a06b404281a107fa0ebc011812b237a365c15e8d530166470c00c890500e60092149caf321ed06b604281a107fa04141d785b7004604ac48082f910e5068609581050b6e18ec1d7808500460a4c0d681a105460be609591bd1b2e0be45f5882a85f304ac8de8d97256634e423342a380460a8c08283af025616dc31d8d1f05270a4c1a882f88527300c1c48cab11fe30c20d0c12b020a16dc31d83af024606841a88c0305262bec9f98c14852732ac60e93f314ad068609581050b6e18ec1d781230526068417cc33d05f22eac655832e8343021401181a110a60a8e36c8487027d068601181a085272bac3698c3083770b7416f807b052506862158d971b6e3dac1818409223906461c8846a826f0d241a882a2810b021459e835116b902e609591bd1b2e18442f591191a45021601180850d4e0eec6dd40238256080405c8023075e04dc1c781bb014e3264037915b0e2603c209bc0b902561b340c881371cd2326401e81a0826f04dc7b8419183220d2c44d40b98172008e095802301fe0804366837e817302e409585b7075e027c04c915b049707d49498faa83eb1c4c47240b98b6e02640fb812301720ebc04f824b0dca49441e1851f24d2175406d91af03e902e609591b5025202e4095887321be07d636684870341069e93b847c834338c47b841238342090c0fa91f3034e432c42b91d70246027c87f84870d9a04fa197ca9d067a2a020fac12b111607d20d0c1a10486122440483c9065e2d9c1a08b1c865f0cbc19a8b1289134afc0d0c2430342005403b41a18486) (ReplayFast.packedGroup 6 0x41ca016c2a706e5006632c80031e320dcc00e86570ca6195414d825700320b3412d900b206e3f9406686e90f42423441d87452122024c0e880671e06474482f40198cb2000c00e86550032022480540198cb2000c32b82571e320dcc00e86550c420a6c12d8e0700464744781805703b6240c016807b0af2006419e925106ed096e32c801d0111095e32c8003003a194c32a80892111094e0578b98843b1cec72341dd89ee0bcc5cc41679fe640140b38ddc83b30aa481b41c584a63d3a0d2c1a51c0904de0958fd51fca3f747f183d506da0c743748fdf1cfe300c00c826526150356066825714923fca066c03b048a033496482ef2111033e78c833300464b24060cff31ffe0f7c6ee40898ea61704067839080ff03540b384071e9900b601685132659016609b80808043019c382401d8536195c00182d50596196478c801d0666194c0f8932d0f4220ec8ba830f1bc63f54810805923120e64233856115e61c740d0401d83ba01fc32c80031e320b2c16a86570ca6195431f91d1003a40cc6f18fd5206e3ac477e82ef0c3e213481c80190af216f200ec1dd093e01fc2c7865900063c6432986550c420a6c0e2801d211207640608ebc803b000c16581dd23a2071412d807f0cb20b5432b83331e32195431f829b265a0bbc3d4876f0fd2087404481d3003a12442de8579004215541b040219d523a4430f8ec0803b008400e808084b7016402b8ef4843b00640418164838b077403f865900060b5478c86530caa380c7038d9f05de0dc42aa917b004200740e241dd8cb2000c16a865706663c6416586530caa18fc14d818d03ba0aa410e8e031bfe4cb42a787a90fd21244010801d06e602043748e050a3a365a10ec1dd031a059c7ef9073265a1e8441d897320ea147474488b30cf641e43a281bc83bb063481790331bc63f5499682ef0f421ea441d876f12e640d428e8e8511664c4433d83a5207249240ee418d831a40bc6f18407204106360c6816707be415a0c6cdf107aa37fa03fc1ff031a19640018f1905360b5432b83330ca607c499687a122ea059403f85bc83e30d7c819407f8ac20b2c16a80030cae01fc6f88dcf00ce119a03fc56100060b5432b82cb00fe119c7ae41a5882240d20c6c003034a195c3299395031a000c68241a583fe17043048f74831b07fc00182d50cae0b2c3298159030e0c4c191814b1eda365c0c689e10dd240d20c6c2d50296365c040801d1331061e47d85bc818315540ea81a4803b00840be841709ce0b5400186590ca6195431f829b1e320c3c0c6801d0f5e44c4122825b05d602ec1b4895301ea32cc10e85ed224e100c12e8355059647448a088fb1b1e0c4c5e6401d861e00840be84e705960b5400186590ca619540c681f1003a03040c38f6902ce36da060c2cb05aa14740608609069503060be829b064e013c1fe81650182059c03f907523d63f7a060cf1909ce380c2368d9505de03045d043279fca381c4b9908c803b05f4010830f031a0b2c193801d04b90c9e16a82cb00420c3c0be818d03e2139c193818785aa000c32c86530caa061c31b80bb0262263a0c3d1d105aa03d40789127018216dc027818702ca3afc703836183aa3c0a193c17d0042063427382cb05aa000c32c86530caa0c9c439863701820d5602782a99c0e059c83b425d8a3a047c968857f02b216048a4866b10e61d1c31b41f1842217b40f8860d02b2365a0f8c5ed042207c403a83750c1907c6193811b0759063616a800307fe0fe40c686372666139c0b282a913b2020c14c8d9e831b139c0b286590cae194c0c680f501760d84041898e831b440c99d92a7261d03061fe81871b21013e2439184804306341fc865302fa0b541e392c7009e10ec02d8637017a04ac1d6802104b9013e0f880030ca603040be804f0d722e8212ec12b075a18dc07088e7156107c60c683f90ca6030400186590ea6139c8458d7f071a07243758a08831b030416a80030cae194c32a818d0722422401186e9230242320c6c65900063c641aa80c102fa0b5432b86530caa0dbc1af802309ee1ae412e8bfb075e01145d080e1031206342db81f11a550ebe221837107be367a1b7c00301820b54329804f029614743748f6e809f0b54701835f02ce013a1afd05b07be380a1aac0ef061f0b54001825284bb36541ef8e4084a736dc1ef8f5c81df329489340c182fa319a059c3090045013e68882d5211602cc83940038ca61954310835f06e611f462d843d13c2000c1cd84f108520f3c6888f63009e0b547078e21016718240a58ca506e9013e1b9843d13c20e6c27883cf1ec605f405980a1059a2934027901b213a0f5c8e8927707823052059cd1108520e6c7078e211206182412e814a809f025c7bc804f1e8900be05084928007195c017800305aa124a001c657005e000c166849280070d7c23e8c5b087a19643298657005e000c32b8653015d000e7aa8f2b13c20b5c0a0829b1e9a3c5472f867d061e03040018354805f0d7c23e8c5b087a27841b986590cae194c32a829b0166028404e809705aa0b345268193085e3d5c9468f5123a215e40178ff71ffa3f347d28ef70c120bbc03188fb06de3fe2059c35f08fa316c21e89e106e6195c32986550166103c0778a4d0296043408f85b707d6410a077c35f08fa316c21e89e10296074c32a86530cae)) (q (ReplayFast.packedGroup 6 0x4da015c165011e47640478015043e023c05c8081005602fc11e8015005203e406784152786042207cc02906e602e4040834304ee03e49ea410984ee4ba47dd943e819f023c05c802b064a0202014c0290d0a032606486a6805700ac019837306621152064c0030d3d023e39b802b82aa0322014c02900560604229827d21e100ae014802b01720424040402b800602e404081810d3e19fc31580cd01420b540148105005616fc16380cf011e060c13c40cf820a0e540e58efb130a0512014c18106e604140c88029019e000c34f80cd0c5619fc08e802b072a072c2df82c71e0e1ba4784402b80562292067c37304ee0d0c10f408f80060b54067402980521d4c0478003181a0334a18408f817202040148753017e0dcc0e0803280530634014818100060b5434f80cd047d00a60478028832302e47298080831b0324047ceeb011d060e1b183b4830302e40408181031a06440cd8183087209dc168827f0341060e0cd8181031a08f407cc277020a060c1f983f907fe0c6c07c83a3058106861b9848d043d066e0c881c906e5064605c80810dca509a0c6c181031a0b5c13b407f80fe36e47af83df1ea1063632c80b9010206340c8845308d210d498d831f04e90646144818d8cb2060413b89850ea64dec12a803083030a6c1b981811b5e0a746d686590e0236fc3778db683030a6c1b982b1054a3c4432c87011e6a1bbc796416fa60e0b6a0b3d17310f20e020aac0b9065104fe87580c78086031a082c2a1017302e40b2816f020a074c0c04105820a0dcc73a82a6820b05bc0e98373020a114c0b3813f13a210140c88349067a0b2401986e502a9059e0e9816f055a09ca0aad42f043d04fe999816f0d9a0e4403e813e80970b5c16e804b279d04de364838d1f19046e2f5820a8163046c19c80b0820f0cfc00c89e081df420481b844720ed0376178825281ab1a9c1fb8003019f0334206869e819b1a9c00190f6818f01240a640c1836e46da04bc64300061a9a046c197085e44aa045cfc302a9022635380031819021e21a83f9217a097c954808b2685019e23581f080b3080490e404f828200ee2878318805b141445d402981ba0dca00ec01d005241b41e7907c8053108c1ed905a803b411c81383e520650066215843d18b5000e00c80031ee9006600e80030cb2195c32986550c7e00643a8802d0c1200a4652803b013a064c7b680a102ca0b343ce812b1e320a6c03382ef0f421e9441d91750f76013c7ae815901de23ec189835307ce3cfa027c1650536013c7e7918900420e640cd856103963be2027c29b003e0f448c48f2c80770a6c0a5808903e2033c01180c10f42213c02c8f5c80531964001801d0cae194c32a829b1eda00a424f803b009e033c01187a1109e016602c81a50e8a1cbc0d040598d5619d4368404f807600a424f86550ca6195c001801d003200b432c8f191eda1d4431f829b059a019c3d0883b22ea213c02780590ac216dc3a28727004204dc112406785de0352027c2cd0052127c00c802d0ea2195400e80030cb20a6c02c874515e614941cc8069231248c47f28393009d0166166803b0052127c3298657003200b40888751003a1954928887327ca18dc01e92b50782159c04380db03e900ee014849f0c42194c32b8003003a196478c8f6d0c4a0a6c7f980c1059a4ed47e787a10cfa019c41d9175094a0a042b083990e521a8a014c003003a3cfc3298657003200b4088865900063c643048751003a195414d8f4f1ee234147ae803b23a205649648ed91cc21ea43b7802902ca076c6db82cd00b100a60e985b7010e4a348938db701e200a4715408982b2047c28e841d08f501668e8928d00de16dc48892310726159a02bc6eb0e9d00b600c86550ca6007400186590cae18fc14d8f19022200b402c805702ce0ccc0ec92c90f521dbc04482ef17322e840be873b205d0226819907325b6380a02bc11100ae02840b2842f1ed1015e98f805680b318fc32a86530cae1964001801d003200b43a8805901120b3431c808d13c2461480590891fca0dac3748165211a070c3a2837d073a4242046c01d011218e402c863f0caa194c32b865900060064016875123f2025c05081650312023421790048113195432b800303b2196431f801d02ce194c00c87511e9e1cec044408d82ca159c1b5808d0399016632b8003003a00643108059018e063495b81df040d031e32a8653003218fc32b86590006007401680590726031c94690e8818f000c32b8655023e06341389185028218da02cc6530cae04440018059023e063430685ed01b618da02cc01d0c42183487485ed251a449c95b8208805b1d440168059205e022678c829b05d609143d28849200a41dc1b690731ae6022439790790d7a1d143559074811305f46198bfb07a610ec2318c1680b300b43a880590862016e1a88c3280b304442178165020e10c462d8c31155e10b419c8ca317961e3c3ec87d71af23052016c1110ea204ac78c8059010e0594041842f0059016609580f500b202ec5cc40599c7e031c10e81ce805b41cc8178dff03ba43747214019803a19541b98019010200b402c8453011100b600c80810ca6041421b805b0059022685e8391069202e417382b307c60e1200cc01d0ea6114c00c80030cb2195c329865521e2015c1b9848f0719015e80390890e76) (q (ReplayFast.packedGroup 6 0x9407b821502ee4b442de81a3019a21ba059c10d0226042400a8481030e0094087819502021d6c0ab92d10346032409e8167196e1c3c05941678eb6055c0d1815d819a45a209ec475034a1ba40334101802a044c0ca8187021e04340128481021204f40809133065a147c0d185d50d4e3a4c0af825f05a21064878835a820304042de413d802a06540c384810212074c09b8203092e04f40ae86eb012e068c96887e50e9d05760ae82d10d4d05760a682fb05ea059c084801502f2068c62d807b25a205742128465035e089c0b8817d033e3d3c1df8db2833f04ac6f390490b8e3f620cac141060e44cc169803a830f004449b410f822612040868109002a00940ad92d1021e061c06686a71ca2019c0ca818b08ea1ba40d2419584be015a0c5d0f30165061e0dc81a2821f050418391e12266096207fcda91b4a108c6d540158f7a005449280c904b1005649286c9019203fc0878029002a04dc1338194802b043c01480c901fe04240cf8211002a10fc116816307060bfc0c381d100f6099c0c58d97039d0746254922f071d073e191831305b625b20cfc10f0052032407f81091a0a067c0b1c07502c5067e0148f6b26fe1b0c32e83b7071e232c4f0410f819203fc08486b7000e073c9c18149029600f413385750bb623ec087819f060623cc5eb41cf8226058a0cac7bd071d03fe3de8541057103e68e6916281bb4a3408f814a80cb03e41054037826e070a007c3ff006d00060078001013e04dc0708496801f03fc09b82b8800304dc0f781d101de029c02081d90572065409b81cf00020194077800f1dde1a0c0e780650d4a18dc06e41ef83a204dc03781d98d4e0d9a0e8c1d9026e03bc0e880371e7907668fb813701de07447b0873d026e03bc0e891f720ca038449a873920d107460218fb8801f003c00b80a6830b1a0c06440ff826e01360e880c9019a1612000c185020a15040c28001009a04dc07581fb03de076493181370d5100060c281050a8203fc09b820d041e498c00040ff841a083c09b8205030a04145ca8541043609c407f873b040d086e2c1821a841f06140828b95026e00dc16a82b8841b061408287bd026e0614082854101d501360269134841345cc18040ff841208341f080fe841b3fcc1ea8ffe84173d447af83cf1ed108268009005079e3fd2103c207205e408c1f2903c840f081c82b83db20e1081e1e7842320c9002635d800882230444004417b82f600220f8c457001107ae239800883c30e7c004417f82fe0022032c0650011077e3568008832b065400441dda49a00220edc2bf001107660f5800883af083c00441d1849a00220e7c20d001107360eb800883934d4c004405d80ba00220e1c64b001107061468008836f1e1400441a1a8ce00220ced4550011066e95f800883234cec004418da79a00220c2d34f0011060e9d380088303440c0044167a6c200220aad1d5001105168a68008828744a400441378b6e0022099c7510011049e309800882431834004411b8c160022084c6090011041e2f68008820b17ac00440ff87363fc207cc0f91eba0f547a740f987c20e6c7a640ef9ca600248d482f7057103b60768723210903a6207909281c346a400440bf819e01bc05f40d18012137408d80c0819f002405c9129017e0504949921a818300242f5910d0a22031c9bc40bf801217ac89081410e2502e600485eb254a1c4c0a080fe811f023c05c8e090846387205cc44b0852420a047d04b1bda0efc81c40819162002203bc50f015e2a9a02aceab039e2a9a019c611001100ae0049361024e00ac4138009087e0b842f6845d045e1eac2514031a7460022015c009087e4d9a014c019020e274a00ad0b50011004e9998009802a015400981d300520dcc0c486cd0722002476586f71d7d0056018845900aa005400981d301720204070802b017e11e44e8931d00661874074934d083e01dc3938caf249e0f1459180c080ef01541c8801303a60dcc08291bb0b760674785833702660a2a018c0550026074c03b8403006101de00a845321e2004c0e980550242015400981d3002a00a41b980b9010203849cc931d269a0e442e082f70442425c37b80ee80ab0154015c3730056072202ac02b002a00a4229922d00ee4c844c293a500aa059c13b405580ee004c0e981050172020499091cf00aa023c00a80cf053e0bb4891806b0285033e00a92e5020a114c91680772642261400981d30396473c237843b04d60e1c1bc8251193607841c586df0a2901de05c808126420dcc0098285019e1bdc76c4055802a02e404080e500aa437c20d90bd002a02e404080e500aa437c85d8077002a004c0e9802906e604143a982e5072a072c78786f71e0901de00a80b901022cb403b405580560ecc00a8985002a1f0405c808101a2005407c827708a600ac64780e525ca023c01487450292044c02a841f22e609ac13482b505fa0e1c16283a681f300a4181837281a302e4040801501ca4b94015843b00520dcc77583ed06ba113464d8a370e8a09243608178819f00a476e408f802a02e406880808057005405c8476802b068405c808100521b9458586c906f5004e0b2802b0172020411c801500520dcc0098155071a1b243a990a90dda428a009c0b90102004c00a83730dca061200ac16523b202e401580812732059400a86cd0722) (ReplayFast.packedGroup 6 0x4a4c01281ea80c7018c492826704b1018e03b8258808f04dc0a6814b008e068c03a929309561a343a4874f004a1074072811d0201011e09b8007000606ec0a680bd02964b7c17b80c71c6e4de402380e3016e18845c682ab0116042c6018fc91675011e0639224806302e412c4003800e00c435380d5000602840d981a90d6a05340a580470abd00c60038031007304cc0564031800e00c496f82f7018e38dc9bc80b9029a052c05b80bd01c6034c210806304064aa46738cb68063001c0118137006207dc0d38258806304dc0a6814b034601ec03a82bb05ba12ac34683c108423374492830100cd001e09b820103f205340a580bd000e0bdc01c806d01aa0fc40d180750a3a00942558031124a0074031406d800e0bdc100814b026e01b435381a300ea147401283ba80db00e400382f70402053405e814b026e0ff403681a300f614740b78025003a00c4031406d840204dc044829301d21d2201cc00704020ffc00fc2f702961a9c0d1851d0289001e0ef8201029a037c072800725be04449d883fd0755001e100814d01ca04140a5801f0d6e0e0c0038039034604740b14039823a032200fc20103fe4f2c09b8111016e00e4115801e80c704dc1158227039a300c1118c34807308040a6871703fe4f2c0a580fb017a07e41e3813707e204ec8a88227039a00e42f386d7160500e61138c07186a063c5754023826e008c01c8423079e3d841e78023026e00e472980808073108c24280dd00f60b0c0889293095605e4316862118b609ec278817d1fd64d648504023884610a4242813702561adc00380f709ce0414081814d0296008c06e807b00ea4a4c25592d11ba60c2c70c86690d1a0c440ad86ef011e03fc0f983a100c60a0c40340238206053407b84e708520f3c24281d30226008c0368d9d007219342aa87e70f02045c0fc8da702a205d41b483710756371a08bcd9d0296053427381d30406376c03885fb029e0c2a036c103090a044c0118429079e07fc6ed84850346194c87b872f00d9044e08180f7029a03948f4410381ee121405fc137017d03de00a84230852121409b80f71c3e03741e440f7802a04dc07b8103124a099a081c423079e41ba07bc015014204dc06e8af103b503a6084814b01d21a0c8e8811f026e058c0b28211031206d2074c13f01d20f3c24940e9827e124c040c4291b69007600e8081016f1bd40334081803a02040bc814b0a3a068c96f80e9016e0b6c16f85bd07ee4f1a074d2df010205e400e80e9026e05340a582f7017a4bc40718f1303e24a440c183ee81d316f405bc0d105ed020600e808901921a0c09f813c803b020405c80e9003a09f406680c9200e3e3c38a8e48803b344400e817900de4a4c05b908a81d302e40408d1101ee0074074817881ef020413e80cd011203247c787150dde079c39790a681733f0c06880b8816703442de40818dea1b34059808081db01bc47d929281d301bc94980ed016f042447d40b384fa033404481bf0dea1ba4804872f2119022e5348b4f04462d52040c6f31ed5019e0458081016e019a045c081011637dc70183e51c2d022e04583bf07d241b2045d07d0812416a040c08101161224701408b810210a47b640819a2202cc07b808b01020444024810121d603a2080c11109ba041496e80a881173d5434e80f70166129c08092c50eb6022c8a38ec903aa3c32080d14701d303a483e40f7816637a470b80b78cae125432b849b010102ce0598de9016e383c1de8e02816f02dc2bd80f70eb608ec04540f7816e15d468881dc816f1a7468880a881670efc7b640af8aea0772054c08103ba012491286250c42206c2a6408b82ca04dc34e407780de033a036c1ad08520fa48154065a0de0efc6fe405780ae038417b405785720614032405580da39ca022c33f089d00ee03e888d077e0a52012c03b0296052401e8497004a1a9c00182e2804b00ec292814b00de148c0a480b7007a00947538015008a03dc02a8165026e07f405081f70956057c8d786290c42104ca0e40558a4a052c0378523029202dc01e802524ee074c054805500ae098c2de857b113a09b202ac14b029200f4292806f03a602a493b805703a6097c0c44045802a05e401d8525029601bc2918149016e00f4012927702f604043668c0303fa49040a98fa902ca16f4184826d0cce022c02f83c1183a0f341488ffb1fa6402c3ab90148077011401d82f704b100ee01d80c71ca100ee01d80cd0202032434286a7021a04640598045022e005402a802700ee02f40a080f7027a062c0238c5b05ae0f1c1fc801f138e239a03bc14d015e216462d82f10dea291c5b0405580760334080810d023202cc022851f0baa040c0b2801500ce3e3c0a0885904fa0af41c9807700aa1cbc7674103802a0bdc08185a7040202840fb86a71d2646bc00e90e502720c02081c2f7002a05340d1813d019a1a9c0c582bd0202329c07b4045807602cc08681130212146402292d1042a01440038103004a043c09b807b192e248c104410f84820592022c03b016604340898109002a175c3f2815902c6188402280110932040407b804f0299040608492050459011608485d702260d6201dc113021200ec2ea85d702ae08a428f403b8eb602cc0868109002a011401f8051028207f417692d102ba00ea022c75b021a044c0a68471008a)))) (q (q (ReplayFast.packedGroup 6 0xd44b440458006118408a89e1088a01061a680030046274c4a38d2712dd00ae001804113c20d341a380b112f2263c1708c890056190486f83830006008c4e989e1002a0112020c05502ca000c4ac804112d10156001816513c201544c7805712b234a4220834d016226ec3ec897880af000c02a8009131d015600181aa80a70b8414383208047038426e81050096008c109857723e5008e001804b000227840288217083a025c0348d0d1a0a15e425483bf08461bc492881290046014c67e40518006012c26e8001020a077496e93dd024a333c0474031800200c2023c00b1855010e001800b022900fe001806f19b100b600180c30152274a010c00300410096012836900c61b340058189280900961b480630d9a002c0c48c5518ce2ac41f185e9069e2d4401281b11d5a0fcc60b402586d2010a011c00324361c4c26e81050a2214343be812d0cca31d42a3924680430ba405240078092157a002c8970041000e0028007004600b41b282150006015c05c81dd021200fc0768024805b00140038057021200fc10b810d09ca03b42914005807e015c00180050422041c196814a800b00fc0a5807500ae000c0168105000a0cb2016c03f0296147402b8051008e053402b8003021200b401d4047807e052c02b805502b204240234055807e03740a5807501a2015c0a68003090219c40874047807e015c8e8803a807f011c02b803f01124694028c0250065011e040803e80471a9c011403f807e0962011c057008e001c084804b007e000c12c80230aea01449684047810a00fe01f82f680831114694403f80ae000c059402f885a30f2003c1270076011c17c8f750076011c003805f005d001e02f803b008e3dd40038041025640b4743806100aa07cc403883b019209f435380cd0d0a00fc14d905501263f6a02ac6ef0112414a003c03b23c23dd4023800309ce39bc8168fb70b7a15842be905500b200fc157800700aa3f6c1ce86d480b3000c01d804709ce39bc81685bd0ac247847db806b00b245147ed805d053a1b541cc91ce808f000c2bd80b6808300ec95881d701820dfa01fd003079e3ff201dc03f00760614151403f866a00ee02f803f00821a4c0238dc500021a4c22583bf207635fc0368001007501b605785bc8083010470f819d228e0d2c6f740419eea010403684291eb501b60ce9146808310a401f800100e2010401dc1650eb600ea020c03f000216f46c480af008d00fe0de803f008201b4842840f1c3d01b61e583bd1c1501060de803f05b2385201fc11b020a451a00dc00b02c90046008803d03c1001e1e38041007e0004056809d003608dc048800706823b92034cd011a1a0f94682406582da05cc4f1404b800216f2002c215000a0c2c07340378026002c0c48a2300c600da021c00b0026062418a8169006f04cc75240318af6072a014d329060d007e21b8834803b350c917400d80020382001c0570003000c044818524d2451c000800e8007000c0008137009e021434e800d1a0a0efc63a4003800204dc7b5800300523434027800d010900060fb801f0016045409b91f3003a00047e18043254a321496f871324d2326403d80692612122a00ec13701124a3406680650052022a000c259026e007c8f9800104ce01bc9498031013e1e8c01b8029003900de084921b2242077409291b4803b080409b801c806301bc09b801f0402029c01e81430052007200fc00101de025409b80cf003e4a4c012401f81421a9c0184001a232000407780031ee9000601991f3006e00040828fc3003d00de01b8001826e00040e4849f0c8900de01b805f066900e606680890e9100de04c912700d9002e0058038803f003c3538cd104b2099c34481ea803b3cfc94683c30ece3daa007c01d030a0212005c1a1001e0fd41ff83fb003e002c01b8d5d15e6060c0cd86c504de041401480f50175007e01c83ff001e077c00f400b838600dc083800b031a06440c0888702ee4e640fe81ff061a007c0a58073009502ee8de80bb131d02fe1f18246817315242de40b78b7a015a016c5bd0af6068c01692ee8153032c4a8409ba34207d203fc07f038e07a203bc05701e212ac89386211fce03ac06d803d0495013e0278076811f02043899269009e3dac118911c803b00740e2408b826e18ec0fb856a81030224934407b80d21374082851102fe036433691b480bf06747e1404f809e0fa41df8f60801b041405483a926f2017c008800d045101de7ae82311ed501c66f783bf209901b67ba8f8b08460efc7ad92a51b89019e45680f302a9019626e8c9724d1018e0f1836902da0a6202fc4fd0f79006e00d926f029a0124912862509064bbc0a5807103260772016c4ff029601c4016401b80c6068c8e984830af601ec924801b00be116c0a592d102121d22031c05f03ee477c01e8c9103ee0c142bd825880bf452c0d1857b23a6120c03d924900360774014838e809f36ec1f28db4808f013c032804707d2387a027d08520c61024705404787ca0192017d02d07ca4132011c14b029201bc611401d89260f3c0404007a88e017c3428316800704dc00180dd027e008c01786a68007000c0038137008e02540fe80a10136013c96f82f71c6e4de48bc93cb0726188400e8297114e300c5988b55169e156c534404f826e011c031804f026e011c04a80bf04b2) (ReplayFast.packedGroup 5 0x2c00f843100b630c200fc00d0016008c61e8023003e05940238061000208641db8f7702ca0004026803c803f008c0058c3d016a008c0058083185617a400f80bf17d1007e1708219167e446400a80928017002c0b284370432007c8998031017600a2018c083003236da00fc00f00160594217843700320864119806d0176007c12c806f004201c400a8261056e00c403980a2803f0b4c00f4031846600c401d403d803202842058e4300ee00f403f4023888a00d488c801500ba0b8410c8c5b01360f746018093167d0036119800d01c202b403d808901321c4c01180598e260384007808b0152141c1db805902010266048851d009d01ee26e921b00f602640db40ad8dca4944934921b0d1a15e4a204025804a02da04fc27d015902060c2808080b331d40418a4c807f016462d8add1711008e04f8022804b01740594023807e050a00ec0250045000e001801c8183000c07c40678006019a05dc0031141006600c802280b7016c01140b988fe008a05bc32f004502ce1c480228163000c98540af80060f62055c42b004502a609a80228107020c01140a78006051a052c2cf0045028e09780228143000c31d409f8006199204ecd3b0045026ea4180228133000c90a4095a37a008a049c003191902460018cce811704c401140858006028a03dc003077101e645e802280eb000c1cb407380064572038c003014901b600180aa80d70d14011406981fa008a030c0c50045017e00180f480bb0d44011402b915200aa02cc6b91715015e091802280ab008c0018083015636da01ec003007a026a022c0151ed9008e001802313c201144c781c10662268a022c19b0047008c1d640418b1e0482015c17d1e9d008e00189d90056000c01189e104860cec4d14035800602c2011c00308c204544ac80030046274c4f08347131e00d44b48041008a18ec32489bb28761f5c3c7859702c225541954045800627841a3898f0e3226ec14780b08083000c4b489b111c61f5c3c781e4806b000c01180bd13a6010402a8045006a239a022c00308c204544a290cb00890106001802308c2045407a804108763ca4078805706ba0fc46b3919f00f1015e0018057088a118408a80bd008b253c1e9804480af000c222802308c2010405e89d311ce0f4c4dd80030046045407a8357078e10ec79480f106ba359c03c40418006008c230811501ea02f44f089d30082015c222805911ce0cec1e983dd134a1f644c840598006015c2228461022a02f44a683dd0089015e05e80550006118408a8045006b0f4c01a40458006008c4e988e712b101060018461022a02f44f080450082015622080358006)) (q (ReplayFast.packedGroup 4 0x2c004800d00ba2ae2006c00b00122a7a005c00d00022bb4005845f012e001a006c05d001730f400f800b001a02e42d6816b013a2d72006cc671a2e1e3c3eb943b006a1f6460e400b805e1e1c3c78d1518cd0016217800a800300040218165001a02ac00080430466020c0028561033236dc0608ed8800b003400386a7053602ac00a801101061b540028197089202340348234802b06147ae401181921a1479640018022003400082330106005400386a7030a022406492690d0a005c04f8dc4802f020c05581d3008a009c043801d285e018c0c48a7f11e602446cc40158156074c02a801701060edc0118045002a009c01283b70dca11740298097004236ea00bc081000d0046000800d0036017454f400d800200345268043157100360008ab90026041c02082110466020c0068db900a200c2006c083020e01040e9801100e202c400b806f0e2630f400c8c5b00ce0f9c0b0824f084e00ac633400b810607b2003c3b701563daa000c00b04320034000804b01c20032000c0e109ba041447780010052003c047818509524b7402c8c751a0a001c03c4029820a02bc9388c8502850036006821900be04cc01183b718b6018471a402380723e2a006c00d00ba007e0358ba8801b0864016801900be38d400a8c2b007e3912005c00d0046) (q (ReplayFast.packedGroup 3 0x4040274005812a000e00480130002004400b801503a6000c00283c7000e0324169870f07262b6a002c001002200540e9800314b200040088afb03a601b4217807d001205aca0a800508661e1c01b8acd0f1e0fe467580bd1305005e00080111605005600081d30006004457d806d085e00241b483e300ca1c343668ec71d5a01d41f98ecb076e295c3e48ae08023002422890ef1816035c0e98133034200342be8033020a036c00e8015010a3bac1d89113002100560cd922d002304cc06b81df0d92512c0538e4e801b070c004400b801a2bb2004c00900160036000805d1605002e0008aed0013002412180a48013) (ReplayFast.packedGroup 1 0x180570001000e001816480030014000800a800b006c001c005001a000c041800f18ea012487583830062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32230 : (runProg 6 (evenMask 217) (s32230,get4 s32230 0) p32230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h64 h80 h100 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32230 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,Z7698,(R u1 Z3 1)⟩,⟨Z611,(R Z4948 u120 120),Z611,Z611⟩,⟨(R Z1461 u124 124),(R (R Z5645 u62 62) u126 126),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6857 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z158,(R (R Z4042 u62 62) u126 126),(R Z7805 u104 104),Z158⟩,⟨Z960,Z5104,Z960,Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5998 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),Z7105,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z317,(R Z4553 u100 100),Z317,Z317⟩,⟨Z1141,(R (R Z5305 u62 62) u126 126),Z1141,Z1141⟩,⟨Z1960,(R (R Z6314 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u113 Z2928 113),(R Z7372 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z499,Z4802,Z499,Z499⟩,⟨Z1344,Z5455,Z1344,Z1344⟩,⟨Z2230,Z6630,Z2230,Z2230⟩,⟨Z3417,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3724,(R Z7733 u104 104),(R u65 Z29 65)⟩,⟨(R Z695 u16 16),Z4986,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5710 u100 100) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),(R Z6877 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z184,(R Z4175 u120 120),Z7833,Z184⟩,⟨Z993,(R Z5148 u100 100),Z993,Z993⟩,⟨(R Z1788 u39 39),(R Z6070 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7199 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z343,(R (R Z4703 u62 62) u126 126),Z343,Z343⟩,⟨(R Z1196 u88 88),Z5341,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z6358,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R u127 Z3038 127),(R (R Z7407 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z529,(R Z4822 u120 120),Z529,Z529⟩,⟨Z1380,(R (R (R Z5492 u62 62) u106 106) u126 126),Z1380,Z1380⟩,⟨(R u60 Z2252 60),Z6758,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3488,Z7498,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,Z7750,(R u65 Z64 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z5038 u106 106) u120 120),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1554 29),(R (R (R Z5759 u62 62) u100 100) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),(R Z7001 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z256,Z4316,Z256,Z256⟩,⟨Z1009,(R Z5204 u120 120),Z1009,Z1009⟩,⟨Z1829,Z6154,Z1829,Z1829⟩,⟨Z2779,(R Z7270 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z380,(R Z4747 u120 120),Z380,Z380⟩,⟨(R u24 Z1213 24),(R Z5376 u100 100),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z2055 u39 39),Z6438,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7437 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z556,(R Z4855 u120 120),Z556,Z556⟩,⟨Z1410,(R (R (R Z5549 u62 62) u100 100) u126 126),Z1410,Z1410⟩,⟨(R (R (R Z2294 u100 100) u106 106) u124 124),(R (R Z6790 u16 16) u80 80),(R (R (R Z2294 u100 100) u106 106) u124 124),(R (R (R Z2294 u100 100) u106 106) u124 124)⟩,⟨Z3566,Z7549,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R Z7774 u104 104),(R u1 Z101 1)⟩,⟨Z921,Z5077,Z921,Z921⟩,⟨Z1606,(R (R (R Z5841 u62 62) u106 106) u126 126),Z1606,Z1606⟩,⟨(R u113 Z2556 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z287,Z4378,Z287,Z287⟩,⟨(R u93 Z1070 93),(R Z5254 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),(R (R Z6234 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u127 Z2831 127),(R (R Z7305 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z459,Z4773,Z459,Z459⟩,⟨(R u93 Z1287 93),Z5422,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z6562,Z2189,Z2189⟩,⟨Z3328,(R (R Z7455 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z579,(R (R (R Z4899 u62 62) u120 120) u126 126),Z579,Z579⟩,⟨(R u60 Z1428 60),(R Z5601 u106 106),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2331 45),Z6839,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3632,(R Z7606 u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R Z7708 u104 104),(R u1 Z12 1)⟩,⟨(R Z616 u80 80),Z4957,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z5661 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2473,(R Z6861 u104 104),Z2473,Z2473⟩⟩,⟨⟨Z162,(R Z4083 u100 100),(R Z7809 u104 104),Z162⟩,⟨Z969,(R Z5117 u100 100),Z969,Z969⟩,⟨Z1725,Z6018,Z1725,Z1725⟩,⟨(R u113 Z2613 113),(R Z7145 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z328,(R Z4567 u100 100),Z328,Z328⟩,⟨(R Z1145 u88 88),Z5316,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1970,(R (R Z6322 u16 16) u80 80),Z1970,Z1970⟩,⟨(R Z2942 u125 125),Z7379,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z508 u106 106),Z4807,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1349,(R Z5460 u120 120),Z1349,Z1349⟩,⟨(R Z2238 u111 111),(R Z6670 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3434,(R (R Z7477 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,Z7738,(R u1 Z36 1)⟩,⟨(R Z718 u80 80),(R (R Z5000 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5718 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2510 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4214 u100 100),(R Z7845 u64 64),(R Z191 u100 100)⟩,⟨Z997,(R Z5161 u120 120),Z997,Z997⟩,⟨(R u103 Z1809 103),Z6086,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z7219 u104 104),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z347,Z4733,Z347,Z347⟩,⟨Z1200,(R (R Z5350 u62 62) u126 126),Z1200,Z1200⟩,⟨Z2041,Z6378,Z2041,Z2041⟩,⟨(R Z3049 u124 124),(R (R Z7412 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z541,Z4829,Z541,Z541⟩,⟨Z1385,(R (R (R Z5504 u62 62) u120 120) u126 126),Z1385,Z1385⟩,⟨(R u60 Z2256 60),(R Z6771 u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3495,Z7515,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,Z7755,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5047 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),(R Z5774 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),Z7017,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z265,(R Z4330 u100 100),Z265,Z265⟩,⟨Z1023,(R Z5215 u106 106),Z1023,Z1023⟩,⟨Z1833,(R (R Z6174 u16 16) u80 80),Z1833,Z1833⟩,⟨(R (R Z2784 u120 120) u126 126),Z7278,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4753,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1217 24),Z5384,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u109 Z2122 109),(R Z6502 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R Z7442 u16 16) u80 80),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨Z560,(R Z4862 u100 100),Z560,Z560⟩,⟨Z1414,(R Z5566 u106 106),Z1414,Z1414⟩,⟨(R u45 Z2302 45),Z6799,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3574,(R Z7556 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,Z7779,(R u65 Z115 65)⟩,⟨Z926,(R Z5084 u120 120),Z926,Z926⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5855 u62 62) u126 126),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2575,(R (R Z7079 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z291,Z4388,Z291,Z291⟩,⟨Z1091,(R Z5261 u106 106),Z1091,Z1091⟩,⟨Z1925,Z6258,Z1925,Z1925⟩,⟨(R u24 Z2844 24),Z7310,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z471,(R (R Z4782 u62 62) u126 126),Z471,Z471⟩,⟨Z1307,(R (R Z5429 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2203,Z6582,Z2203,Z2203⟩,⟨Z3351,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z588 u16 16),(R Z4917 u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1433 60),(R (R Z5606 u62 62) u126 126),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2338 45),Z6843,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3639,Z7615,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,Z7715,(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4969 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5676 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z6865,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z166,Z4131,(R Z7815 u104 104),Z166⟩,⟨Z983,(R (R Z5125 u62 62) u126 126),Z983,Z983⟩,⟨Z1737,Z6038,Z1737,Z1737⟩,⟨(R u113 Z2617 113),(R Z7180 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z332,(R Z4607 u120 120),Z332,Z332⟩,⟨(R u24 Z1155 24),Z5322,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1974 u104 104),(R (R Z6330 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7398 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z512,Z4813,Z512,Z512⟩,⟨Z1356,(R (R (R Z5471 u62 62) u100 100) u126 126),Z1356,Z1356⟩,⟨Z2243,(R (R Z6716 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3454,(R (R Z7484 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R Z7742 u104 104),(R u1 Z40 1)⟩,⟨Z722,(R (R Z5014 u100 100) u106 106),Z722,Z722⟩,⟨(R u29 Z1506 29),(R (R Z5734 u106 106) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2514 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4256,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1001 24),(R (R (R Z5176 u62 62) u106 106) u126 126),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1821,(R (R Z6110 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u113 Z2714 113),(R Z7249 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z357,Z4738,Z357,Z357⟩,⟨(R u24 Z1205 24),(R Z5359 u120 120),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2045,Z6394,Z2045,Z2045⟩,⟨(R u60 Z3060 60),(R (R Z7417 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z545,(R (R Z4836 u62 62) u126 126),Z545,Z545⟩,⟨Z1396,(R Z5528 u120 120),Z1396,Z1396⟩,⟨Z2260,(R (R Z6782 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3501,Z7522,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z87,Z3821,Z7760,Z87⟩,⟨Z883,Z5059,Z883,Z883⟩,⟨(R u93 Z1582 93),(R (R (R (R Z5784 u62 62) u100 100) u120 120) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2532 49),Z7039,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z276,Z4336,Z276,Z276⟩,⟨Z1030,(R Z5231 u120 120),Z1030,Z1030⟩,⟨Z1837,Z6190,Z1837,Z1837⟩,⟨(R (R Z2808 u39 39) u63 63),(R Z7291 u64 64),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4757,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1221 24),(R (R (R Z5401 u62 62) u106 106) u126 126),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2151,Z6534,Z2151,Z2151⟩,⟨(R u127 Z3300 127),(R (R Z7446 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z564,(R Z4872 u120 120),Z564,Z564⟩,⟨Z1419,(R (R Z5575 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u109 Z2315 109),Z6811,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3582,Z7582,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3979,(R Z7797 u104 104),(R u65 Z125 65)⟩,⟨Z932,Z5090,Z932,Z932⟩,⟨(R (R Z1657 u80 80) u88 88),Z5958,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),Z7084,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z295,(R (R Z4461 u62 62) u126 126),Z295,Z295⟩,⟨(R u24 Z1111 24),(R Z5271 u100 100),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1936,Z6278,Z1936,Z1936⟩,⟨Z2852,Z7316,Z2852,Z2852⟩⟩,⟨⟨Z477,Z4788,Z477,Z477⟩,⟨Z1327,(R Z5436 u106 106),Z1327,Z1327⟩,⟨Z2212,(R Z6598 u64 64),Z2212,Z2212⟩,⟨Z3359,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z594,Z4932,Z594,Z594⟩,⟨Z1442,(R (R (R Z5615 u62 62) u100 100) u126 126),Z1442,Z1442⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z6848 u104 104),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3645,Z7688,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,Z7723,(R u65 Z25 65)⟩,⟨Z671,(R (R Z4977 u62 62) u126 126),Z671,Z671⟩,⟨(R u93 Z1489 93),Z5693,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2495 49),Z6870,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z175,Z4138,Z7821,Z175⟩,⟨Z988,(R Z5141 u106 106),Z988,Z988⟩,⟨(R Z1761 u100 100),Z6050,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u60 Z2646 60),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u103 Z336 103),(R (R (R Z4666 u62 62) u106 106) u126 126),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1187,(R Z5330 u100 100),Z1187,Z1187⟩,⟨(R u103 Z2016 103),(R (R Z6342 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z7403 u16 16) u80 80) u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z519,Z4817,Z519,Z519⟩,⟨Z1360,(R (R Z5479 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u60 Z2248 60),(R (R Z6749 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3463,Z7490,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R Z7746 u104 104),(R u1 Z44 1)⟩,⟨(R Z747 u16 16),(R (R (R Z5019 u62 62) u100 100) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5743 u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2518 113),Z6982,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4306 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1005,(R (R (R Z5188 u62 62) u120 120) u126 126),Z1005,Z1005⟩,⟨Z1825,Z6134,Z1825,Z1825⟩,⟨Z2750,(R Z7265 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u24 Z365 24),Z4742,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1209 24),Z5368,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2049,Z6422,Z2049,Z2049⟩,⟨(R u60 Z3067 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z550,(R Z4845 u120 120),Z550,Z550⟩,⟨Z1406,(R Z5538 u120 120),Z1406,Z1406⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R Z6786 u16 16) u80 80),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨Z3546,Z7532,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R Z7770 u104 104),(R u1 Z91 1)⟩,⟨Z906,(R (R Z5071 u62 62) u126 126),Z906,Z906⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5809 u62 62) u126 126),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2552 113),Z7066,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z283,(R (R Z4362 u62 62) u126 126),Z283,Z283⟩,⟨(R Z1037 u88 88),(R Z5243 u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1844,Z6206,Z1844,Z1844⟩,⟨(R (R Z2812 u39 39) u63 63),(R (R (R Z7299 u16 16) u80 80) u104 104),(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4766 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1254,(R Z5408 u120 120),Z1254,Z1254⟩,⟨Z2158,Z6550,Z2158,Z2158⟩,⟨Z3319,(R (R Z7451 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z569,(R (R (R Z4887 u62 62) u106 106) u126 126),Z569,Z569⟩,⟨Z1424,Z5587,Z1424,Z1424⟩,⟨(R u109 Z2326 109),Z6829,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3616,Z7591,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4016,(R Z7801 u104 104),(R u65 Z129 65)⟩,⟨Z941,Z5096,Z941,Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5978,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),Z7089,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z299,(R Z4487 u106 106),Z299,Z299⟩,⟨Z1131,(R (R Z5294 u106 106) u120 120),Z1131,Z1131⟩,⟨Z1945,(R (R Z6298 u16 16) u80 80),Z1945,Z1945⟩,⟨(R Z2861 u64 64),(R Z7345 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z488,(R (R Z4797 u62 62) u126 126),Z488,Z488⟩,⟨Z1335,Z5443,Z1335,Z1335⟩,⟨Z2223,(R Z6614 u104 104),Z2223,Z2223⟩,⟨Z3382,(R (R Z7469 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z601,Z4941,Z601,Z601⟩,⟨Z1450,(R (R Z5634 u106 106) u120 120),Z1450,Z1450⟩,⟨Z2435,Z6853,Z2435,Z2435⟩,⟨Z3652,Z7693,Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3674,(R Z7704 u64 64),(R u1 Z4 1)⟩,⟨(R Z612 u80 80),(R (R Z4950 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1462 u124 124),(R (R (R Z5648 u62 62) u120 120) u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6858 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z159,(R (R Z4043 u62 62) u126 126),(R Z7806 u104 104),Z159⟩,⟨Z962,(R Z5111 u120 120),Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6006,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),Z7126,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z321,(R Z4555 u100 100),Z321,Z321⟩,⟨(R Z1142 u88 88),(R (R (R Z5308 u62 62) u120 120) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1967,(R (R Z6315 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u113 Z2933 113),(R Z7374 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z502,(R Z4803 u100 100),Z502,Z502⟩,⟨Z1345,(R Z5457 u106 106),Z1345,Z1345⟩,⟨Z2235,Z6638,Z2235,Z2235⟩,⟨Z3422,(R (R Z7474 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,Z7734,(R u65 Z31 65)⟩,⟨Z696,(R (R Z4989 u62 62) u126 126),Z696,Z696⟩,⟨(R u93 Z1496 93),(R Z5711 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2507 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z188,(R (R Z4182 u62 62) u126 126),(R Z7836 u64 64),Z188⟩,⟨(R u24 Z994 24),(R (R Z5150 u100 100) u106 106),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1789,Z6074,Z1789,Z1789⟩,⟨(R (R Z2677 u100 100) u120 120),(R (R Z7200 u16 16) u80 80),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4704 u62 62) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1197 u88 88),(R Z5342 u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z6362,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R u127 Z3042 127),(R (R Z7408 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z531,(R (R Z4824 u62 62) u126 126),Z531,Z531⟩,⟨Z1382,(R (R Z5497 u62 62) u126 126),Z1382,Z1382⟩,⟨Z2253,(R (R Z6764 u16 16) u80 80),Z2253,Z2253⟩,⟨Z3489,(R Z7500 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,Z7751,(R u65 Z65 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R (R Z5040 u62 62) u106 106) u126 126),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 Z1555 29),(R (R Z5768 u100 100) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),(R Z7009 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z261,Z4318,Z261,Z261⟩,⟨Z1017,(R (R Z5206 u62 62) u126 126),Z1017,Z1017⟩,⟨Z1830,Z6158,Z1830,Z1830⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7271 u64 64) u104 104),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4749 u62 62) u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1214 24),(R Z5377 u100 100),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2083,Z6442,Z2083,Z2083⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7438 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z557,(R (R Z4857 u62 62) u126 126),Z557,Z557⟩,⟨Z1411,(R Z5552 u106 106),Z1411,Z1411⟩,⟨(R u45 Z2297 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3569,Z7550,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R (R Z7775 u64 64) u104 104),(R u1 Z102 1)⟩,⟨Z922,(R Z5078 u100 100),Z922,Z922⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5843 u106 106) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z288,(R Z4382 u100 100),Z288,Z288⟩,⟨(R u93 Z1076 93),(R (R Z5256 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6238,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2832 103),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z460,(R Z4774 u100 100),Z460,Z460⟩,⟨(R u93 Z1292 93),(R Z5424 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,(R Z6570 u104 104),Z2197,Z2197⟩,⟨Z3333,(R (R Z7456 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z580,Z4904,Z580,Z580⟩,⟨(R u60 Z1429 60),Z5602,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2333 45),(R Z6840 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3633,(R Z7608 u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R Z7709 u104 104),(R u1 Z18 1)⟩,⟨(R Z617 u80 80),Z4961,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1472 29),(R Z5666 u100 100),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2482 u104 104) u111 111),(R (R Z6862 u64 64) u104 104),(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩⟩,⟨⟨Z163,(R Z4095 u106 106),(R (R Z7811 u64 64) u104 104),Z163⟩,⟨Z970,Z5118,Z970,Z970⟩,⟨Z1734,Z6022,Z1734,Z1734⟩,⟨(R u113 Z2614 113),(R Z7148 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z329,(R (R (R Z4583 u62 62) u100 100) u126 126),Z329,Z329⟩,⟨(R Z1147 u88 88),(R Z5317 u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1971 u104 104),(R (R Z6323 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2946,Z7380,Z2946,Z2946⟩⟩,⟨⟨(R Z509 u106 106),Z4808,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1353,(R (R Z5462 u62 62) u126 126),Z1353,Z1353⟩,⟨(R Z2240 u111 111),Z6674,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3437,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,Z7739,(R u1 Z37 1)⟩,⟨(R Z719 u80 80),Z5007,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5723 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z192 u100 100),(R Z4215 u100 100),(R Z7847 u64 64),(R Z192 u100 100)⟩,⟨Z998,(R (R Z5163 u62 62) u126 126),Z998,Z998⟩,⟨(R Z1815 u100 100),Z6090,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2682 49),Z7243,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z353,Z4735,Z353,Z353⟩,⟨(R u24 Z1202 24),Z5352,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2042,Z6382,Z2042,Z2042⟩,⟨(R u60 Z3054 60),(R (R Z7413 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z542,(R Z4831 u106 106),Z542,Z542⟩,⟨Z1388,Z5510,Z1388,Z1388⟩,⟨Z2257,Z6773,Z2257,Z2257⟩,⟨Z3496,Z7516,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,Z7757,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5049 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5775 u100 100) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),(R Z7021 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z267,(R Z4331 u100 100),Z267,Z267⟩,⟨Z1024,(R Z5218 u120 120),Z1024,Z1024⟩,⟨Z1834,(R (R Z6175 u16 16) u80 80),Z1834,Z1834⟩,⟨(R Z2785 u126 126),Z7280,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4754,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1218 24),(R (R Z5388 u62 62) u126 126),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u109 Z2128 109),Z6510,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨Z561,(R Z4863 u100 100),Z561,Z561⟩,⟨Z1415,(R (R Z5568 u106 106) u120 120),Z1415,Z1415⟩,⟨(R u45 Z2306 45),Z6803,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3575,Z7558,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R Z7781 u64 64),(R u65 Z116 65)⟩,⟨Z927,(R (R Z5086 u62 62) u126 126),Z927,Z927⟩,⟨(R Z1654 u88 88),(R (R (R Z5858 u62 62) u120 120) u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2576 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z292,Z4402,Z292,Z292⟩,⟨Z1095,(R Z5264 u120 120),Z1095,Z1095⟩,⟨Z1927,(R Z6262 u104 104),Z1927,Z1927⟩,⟨Z2846,Z7311,Z2846,Z2846⟩⟩,⟨⟨Z472,Z4784,Z472,Z472⟩,⟨Z1321,Z5432,Z1321,Z1321⟩,⟨Z2209,Z6586,Z2209,Z2209⟩,⟨Z3352,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4919 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1434,(R Z5608 u100 100),Z1434,Z1434⟩,⟨(R u109 Z2357 109),Z6845,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3641,Z7618,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,Z7716,(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4972 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5678 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z6866,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z167,Z4134,Z7818,Z167⟩,⟨Z984,Z5127,Z984,Z984⟩,⟨Z1757,(R (R Z6042 u16 16) u80 80),Z1757,Z1757⟩,⟨Z2628,(R (R Z7188 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4615 u62 62) u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1158 24),(R Z5323 u120 120),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1975,(R (R Z6331 u16 16) u80 80),Z1975,Z1975⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7400 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z513,Z4814,Z513,Z513⟩,⟨Z1357,(R Z5474 u106 106),Z1357,Z1357⟩,⟨(R u60 Z2245 60),Z6721,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3458,(R (R Z7486 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R Z7743 u104 104),(R u1 Z41 1)⟩,⟨Z724,(R Z5015 u100 100),Z724,Z724⟩,⟨(R u29 Z1508 29),(R (R (R Z5736 u62 62) u106 106) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2515 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4258,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1002 24),(R Z5179 u120 120),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1822,Z6114,Z1822,Z1822⟩,⟨(R u113 Z2720 113),Z7250,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4739,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1206 24),(R (R Z5361 u62 62) u126 126),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2046,Z6410,Z2046,Z2046⟩,⟨(R u60 Z3061 60),(R (R Z7418 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z546,Z4838,Z546,Z546⟩,⟨Z1401,(R (R Z5530 u62 62) u126 126),Z1401,Z1401⟩,⟨(R u60 Z2261 60),(R (R Z6783 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3505,Z7524,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R Z7765 u64 64),Z88⟩,⟨Z894,Z5062,Z894,Z894⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5798 u106 106) u120 120),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2549 113),Z7054,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z277,(R Z4341 u106 106),Z277,Z277⟩,⟨Z1031,(R (R Z5233 u62 62) u126 126),Z1031,Z1031⟩,⟨Z1838,Z6194,Z1838,Z1838⟩,⟨(R Z2809 u63 63),(R (R Z7293 u16 16) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4758 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1222 24),Z5403,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2152,(R Z6538 u104 104),Z2152,Z2152⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7447 u16 16) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z565,(R (R Z4874 u62 62) u126 126),Z565,Z565⟩,⟨(R u60 Z1420 60),(R Z5577 u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2317 109),Z6812,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3613,Z7585,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3991,(R Z7798 u104 104),(R u65 Z126 65)⟩,⟨Z933,Z5091,Z933,Z933⟩,⟨(R (R Z1658 u80 80) u88 88),Z5962,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),Z7085,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z296,(R (R Z4462 u62 62) u126 126),Z296,Z296⟩,⟨Z1114,(R (R Z5273 u100 100) u120 120),Z1114,Z1114⟩,⟨Z1937,Z6282,Z1937,Z1937⟩,⟨(R u24 Z2853 24),Z7318,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z478,(R Z4789 u100 100),Z478,Z478⟩,⟨Z1329,Z5438,Z1329,Z1329⟩,⟨Z2214,(R Z6602 u104 104),Z2214,Z2214⟩,⟨Z3372,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z595,(R (R Z4935 u62 62) u126 126),Z595,Z595⟩,⟨Z1444,(R Z5618 u106 106),Z1444,Z1444⟩,⟨(R u45 Z2383 45),Z6849,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3647,(R Z7689 u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,Z7724,(R u65 Z26 65)⟩,⟨(R Z692 u16 16),Z4979,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5700 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2497 49),Z6871,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z178,Z4147,(R Z7822 u64 64),Z178⟩,⟨Z989,Z5143,Z989,Z989⟩,⟨(R (R Z1762 u100 100) u106 106),Z6058,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u60 Z2648 60),(R (R Z7195 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z340,(R (R (R Z4667 u62 62) u106 106) u126 126),Z340,Z340⟩,⟨Z1190,Z5335,Z1190,Z1190⟩,⟨(R u103 Z2019 103),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2999,(R (R Z7404 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z522,(R Z4819 u106 106),Z522,Z522⟩,⟨Z1368,(R Z5488 u106 106),Z1368,Z1368⟩,⟨Z2249,Z6754,Z2249,Z2249⟩,⟨Z3464,Z7492,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R (R Z7747 u64 64) u104 104),(R u1 Z45 1)⟩,⟨(R Z748 u16 16),(R Z5025 u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5745 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),(R Z6984 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z244,(R (R Z4307 u62 62) u126 126),Z244,Z244⟩,⟨(R u24 Z1006 24),Z5195,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1826,(R Z6138 u104 104),Z1826,Z1826⟩,⟨Z2757,(R Z7266 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z366,(R Z4744 u106 106),Z366,Z366⟩,⟨(R u24 Z1210 24),(R Z5369 u120 120),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2050,Z6426,Z2050,Z2050⟩,⟨(R u60 Z3068 60),(R (R Z7434 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z551,(R (R Z4847 u62 62) u126 126),Z551,Z551⟩,⟨Z1407,(R (R Z5540 u62 62) u126 126),Z1407,Z1407⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z6787 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3547,Z7533,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R Z7771 u104 104),(R u1 Z92 1)⟩,⟨Z907,Z5073,Z907,Z907⟩,⟨(R u93 Z1593 93),(R (R (R Z5812 u62 62) u120 120) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z284,(R (R Z4363 u62 62) u126 126),Z284,Z284⟩,⟨(R Z1038 u88 88),(R (R Z5245 u62 62) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1871,Z6210,Z1871,Z1871⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z7300 u16 16) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4769,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1255 29),(R (R Z5410 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2159,Z6554,Z2159,Z2159⟩,⟨Z3320,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z573,(R (R Z4892 u62 62) u126 126),Z573,Z573⟩,⟨Z1425,Z5593,Z1425,Z1425⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6830,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨Z3618,(R Z7596 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4034 u120 120),(R (R Z7802 u64 64) u104 104),(R u65 Z130 65)⟩,⟨Z957,(R Z5098 u120 120),Z957,Z957⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5986,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),Z7092,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,(R (R Z4507 u62 62) u126 126),Z300,Z300⟩,⟨Z1138,(R (R (R Z5296 u62 62) u106 106) u126 126),Z1138,Z1138⟩,⟨Z1946,(R (R Z6306 u16 16) u80 80),Z1946,Z1946⟩,⟨Z2893,Z7346,Z2893,Z2893⟩⟩,⟨⟨Z491,Z4799,Z491,Z491⟩,⟨Z1336,Z5445,Z1336,Z1336⟩,⟨Z2224,(R Z6618 u104 104),Z2224,Z2224⟩,⟨Z3384,(R (R Z7470 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z605,(R Z4942 u100 100),Z605,Z605⟩,⟨Z1451,(R (R (R Z5636 u62 62) u106 106) u126 126),Z1451,Z1451⟩,⟨Z2446,Z6854,Z2446,Z2446⟩,⟨Z3654,Z7694,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R Z7705 u104 104),(R u1 Z8 1)⟩,⟨(R Z614 u80 80),Z4953,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1463 u124 124),Z5658,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6859 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z160,Z4051,(R (R Z7807 u64 64) u104 104),Z160⟩,⟨Z967,(R (R Z5113 u62 62) u126 126),Z967,Z967⟩,⟨Z1712,Z6010,Z1712,Z1712⟩,⟨(R u113 Z2605 113),(R Z7129 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4556 u100 100),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1143 u88 88),Z5313,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1968,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1968,Z1968⟩,⟨(R u113 Z2934 113),(R (R Z7376 u64 64) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z506,Z4804,Z506,Z506⟩,⟨Z1347,Z5458,Z1347,Z1347⟩,⟨(R Z2236 u111 111),Z6654,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3427,(R (R Z7475 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,Z7735,(R u65 Z34 65)⟩,⟨Z714,Z4991,Z714,Z714⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5713 u100 100) u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2508 113),Z6918,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4183 u62 62) u126 126),Z7840,(R Z189 u100 100)⟩,⟨(R u24 Z995 24),(R (R (R Z5155 u62 62) u100 100) u126 126),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1791 u39 39),Z6078,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4714 u62 62) u120 120) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1198 u88 88),(R Z5345 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z6366,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R u127 Z3043 127),(R (R Z7409 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z536,Z4826,Z536,Z536⟩,⟨Z1383,(R Z5499 u120 120),Z1383,Z1383⟩,⟨(R u60 Z2254 60),Z6769,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3491,Z7512,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R Z7753 u64 64),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5042,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5769 u100 100) u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),(R Z7011 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z262,Z4319,Z262,Z262⟩,⟨Z1018,Z5209,Z1018,Z1018⟩,⟨Z1831,Z6162,Z1831,Z1831⟩,⟨(R (R Z2782 u120 120) u126 126),Z7272,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4751,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u24 Z1215 24),(R (R Z5378 u100 100) u120 120),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u45 Z2084 45),Z6494,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z3242 127),(R (R Z7439 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z558,(R Z4859 u100 100),Z558,Z558⟩,⟨Z1412,(R Z5555 u120 120),Z1412,Z1412⟩,⟨(R u45 Z2298 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3570,Z7553,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3863,Z7776,(R u1 Z103 1)⟩,⟨Z923,Z5079,Z923,Z923⟩,⟨Z1639,(R (R (R Z5845 u62 62) u106 106) u126 126),Z1639,Z1639⟩,⟨(R u113 Z2558 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z289,(R Z4384 u100 100),Z289,Z289⟩,⟨(R u93 Z1077 93),(R Z5258 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6242,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7307,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z465,(R Z4777 u106 106),Z465,Z465⟩,⟨(R u93 Z1299 93),Z5426,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2198,Z6574,Z2198,Z2198⟩,⟨Z3335,(R (R Z7459 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z581,(R Z4911 u100 100),Z581,Z581⟩,⟨(R u60 Z1431 60),Z5603,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2334 45),Z6841,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3635,(R Z7609 u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R Z7710 u104 104),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4962 u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1473 29),(R (R Z5668 u100 100) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),Z6863,(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z164,(R (R Z4114 u62 62) u126 126),(R Z7812 u104 104),Z164⟩,⟨Z971,Z5122,Z971,Z971⟩,⟨Z1735,Z6030,Z1735,Z1735⟩,⟨(R u113 Z2615 113),Z7164,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z330 103),(R (R (R Z4584 u62 62) u100 100) u126 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1148,Z5318,Z1148,Z1148⟩,⟨(R Z1972 u104 104),(R (R Z6326 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u60 Z2962 60),Z7383,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4809 u120 120),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1354,(R Z5464 u100 100),Z1354,Z1354⟩,⟨(R Z2241 u111 111),Z6690,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3451,(R (R Z7480 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R Z7740 u64 64),(R u1 Z38 1)⟩,⟨(R Z720 u80 80),(R Z5008 u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1503 29),(R Z5732 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2512 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z193 u100 100),(R Z4227 u106 106),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z999,(R Z5173 u106 106),Z999,Z999⟩,⟨Z1819,Z6094,Z1819,Z1819⟩,⟨(R u113 Z2708 113),Z7245,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z354,Z4736,Z354,Z354⟩,⟨(R u24 Z1203 24),(R Z5353 u100 100),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2043,Z6386,Z2043,Z2043⟩,⟨(R u60 Z3055 60),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z543,Z4833,Z543,Z543⟩,⟨Z1394,Z5516,Z1394,Z1394⟩,⟨(R u60 Z2258 60),(R (R Z6779 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3498,Z7519,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R Z7758 u64 64),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5052 u62 62) u120 120) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5779 u100 100) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2530 49),Z7028,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z270,(R Z4332 u100 100),Z270,Z270⟩,⟨Z1025,(R (R Z5220 u62 62) u126 126),Z1025,Z1025⟩,⟨Z1835,Z6178,Z1835,Z1835⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7282 u64 64),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4755,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1219 24),(R Z5398 u106 106),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2133 u106 106),Z6518,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7444 u16 16) u80 80),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨Z562,(R (R Z4864 u100 100) u120 120),Z562,Z562⟩,⟨Z1416,(R (R (R Z5570 u62 62) u106 106) u126 126),Z1416,Z1416⟩,⟨(R u45 Z2312 45),Z6808,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3578,Z7578,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,Z7782,(R u65 Z117 65)⟩,⟨Z930,Z5088,Z930,Z930⟩,⟨(R Z1655 u80 80),(R (R (R Z5864 u62 62) u120 120) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2577 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z293,(R Z4406 u120 120),Z293,Z293⟩,⟨(R u24 Z1107 24),(R (R Z5266 u62 62) u126 126),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1928,Z6266,Z1928,Z1928⟩,⟨(R u24 Z2847 24),Z7313,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z475,Z4785,Z475,Z475⟩,⟨Z1322,(R Z5433 u100 100),Z1322,Z1322⟩,⟨Z2210,Z6590,Z2210,Z2210⟩,⟨Z3353,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z591 u16 16),(R Z4927 u100 100),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1440,(R (R Z5610 u100 100) u106 106),Z1440,Z1440⟩,⟨(R u109 Z2359 109),Z6846,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3642,Z7620,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,Z7720,(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4973,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z5689 u106 106) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),(R Z6868 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z172,Z4135,Z7819,Z172⟩,⟨Z985,(R (R Z5136 u62 62) u126 126),Z985,Z985⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z6043 u16 16) u80 80),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u60 Z2633 60),(R (R Z7191 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z334,(R Z4651 u106 106),Z334,Z334⟩,⟨Z1167,(R (R Z5325 u62 62) u126 126),Z1167,Z1167⟩,⟨(R Z1976 u104 104),(R (R Z6334 u16 16) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7401 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z516,Z4815,Z516,Z516⟩,⟨Z1358,Z5475,Z1358,Z1358⟩,⟨Z2246,(R Z6723 u104 104),Z2246,Z2246⟩,⟨Z3460,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R Z7744 u104 104),(R u1 Z42 1)⟩,⟨(R Z745 u16 16),(R Z5016 u100 100),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5739 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4274 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1003,(R (R Z5181 u62 62) u126 126),Z1003,Z1003⟩,⟨Z1823,Z6118,Z1823,Z1823⟩,⟨(R Z2731 u125 125),Z7251,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z360,Z4740,Z360,Z360⟩,⟨(R u24 Z1207 24),(R Z5366 u106 106),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2047,Z6414,Z2047,Z2047⟩,⟨(R u60 Z3062 60),(R (R Z7419 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z547,(R Z4839 u100 100),Z547,Z547⟩,⟨Z1402,(R Z5535 u106 106),Z1402,Z1402⟩,⟨(R u60 Z2262 60),(R (R Z6784 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3506,Z7525,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R Z7768 u64 64),(R u1 Z89 1)⟩,⟨Z904,(R Z5066 u106 106),Z904,Z904⟩,⟨(R u93 Z1590 93),(R (R (R Z5800 u62 62) u106 106) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),Z7055,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z281,(R Z4354 u120 120),Z281,Z281⟩,⟨Z1035,Z5236,Z1035,Z1035⟩,⟨Z1839,Z6198,Z1839,Z1839⟩,⟨(R Z2810 u39 39),(R (R Z7296 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4761 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1224 24),(R Z5404 u120 120),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2156,Z6542,Z2156,Z2156⟩,⟨Z3317,(R (R Z7448 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z567,(R Z4884 u106 106),Z567,Z567⟩,⟨(R u60 Z1422 60),(R (R Z5579 u62 62) u126 126),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2322 109),Z6815,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3614,(R Z7589 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3994,(R Z7799 u104 104),(R u65 Z127 65)⟩,⟨Z934,Z5093,Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5970 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),Z7086,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z297,(R (R Z4463 u62 62) u126 126),Z297,Z297⟩,⟨Z1127,(R (R (R Z5275 u62 62) u100 100) u126 126),Z1127,Z1127⟩,⟨Z1940,(R (R Z6294 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u24 Z2856 24),(R Z7324 u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z483,Z4794,Z483,Z483⟩,⟨Z1330,(R Z5439 u120 120),Z1330,Z1330⟩,⟨Z2217,(R Z6606 u104 104),Z2217,Z2217⟩,⟨Z3373,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z599,Z4939,Z599,Z599⟩,⟨Z1445,(R (R Z5623 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u45 Z2386 45),Z6850,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3649,Z7690,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,Z7730,(R u65 Z27 65)⟩,⟨(R Z693 u16 16),Z4980,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1491 93),(R (R (R Z5703 u62 62) u120 120) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2498 49),Z6872,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z179,(R Z4151 u100 100),Z7824,Z179⟩,⟨(R u24 Z990 24),(R Z5144 u120 120),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1763 u106 106),Z6062,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2651,(R (R Z7196 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4687 u62 62) u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1193,(R Z5336 u120 120),Z1193,Z1193⟩,⟨(R u103 Z2022 103),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z3009 60),(R (R Z7405 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z524,Z4820,Z524,Z524⟩,⟨Z1369,(R Z5489 u106 106),Z1369,Z1369⟩,⟨(R u60 Z2250 60),Z6755,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3465,Z7494,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,Z7748,(R u65 Z62 65)⟩,⟨(R Z771 u80 80),(R (R Z5027 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1532 93),(R (R (R Z5748 u62 62) u120 120) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2521 113),Z6987,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,Z4314,Z247,Z247⟩,⟨(R u24 Z1007 24),(R Z5198 u100 100),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1827,Z6142,Z1827,Z1827⟩,⟨(R Z2759 u62 62),(R Z7267 u104 104),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u24 Z369 24),Z4745,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1211 24),(R (R Z5371 u62 62) u126 126),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R Z2053 u39 39),Z6430,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u60 Z3072 60),(R (R Z7435 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z554,(R Z4852 u106 106),Z554,Z554⟩,⟨Z1408,(R (R Z5544 u100 100) u106 106),Z1408,Z1408⟩,⟨(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R Z6788 u16 16) u80 80),(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z2292 u100 100) u106 106) u124 124)⟩,⟨Z3550,Z7534,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3858,(R Z7772 u104 104),(R u1 Z99 1)⟩,⟨Z908,Z5074,Z908,Z908⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5838 u106 106),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2554 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z285,(R (R Z4364 u62 62) u126 126),Z285,Z285⟩,⟨(R Z1040 u88 88),(R Z5248 u100 100),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6218,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2829 103),(R (R Z7301 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z452 65),Z4770,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z5413 u62 62) u120 120) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2160,Z6558,Z2160,Z2160⟩,⟨Z3321,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z574,(R Z4894 u120 120),Z574,Z574⟩,⟨(R u60 Z1426 60),(R (R Z5596 u62 62) u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2329,(R Z6831 u104 104),Z2329,Z2329⟩,⟨Z3619,(R Z7597 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,(R Z4036 u120 120),(R Z7803 u104 104),Z141⟩,⟨Z958,(R (R Z5100 u62 62) u126 126),Z958,Z958⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5990,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),Z7096,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z308,(R (R Z4546 u62 62) u126 126),Z308,Z308⟩,⟨Z1139,Z5298,Z1139,Z1139⟩,⟨Z1956,(R (R Z6310 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u113 Z2921 113),(R Z7354 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z496,Z4800,Z496,Z496⟩,⟨Z1337,Z5449,Z1337,Z1337⟩,⟨Z2225,(R Z6622 u104 104),Z2225,Z2225⟩,⟨Z3385,(R (R Z7471 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z606,(R Z4945 u106 106),Z606,Z606⟩,⟨Z1453,(R (R Z5641 u62 62) u126 126),Z1453,Z1453⟩,⟨(R Z2456 u64 64),(R Z6855 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3656,(R Z7696 u64 64),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3689,(R Z7707 u104 104),(R u1 Z11 1)⟩,⟨Z615,Z4955,Z615,Z615⟩,⟨(R u29 Z1468 29),(R Z5659 u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6860 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z161,(R Z4082 u100 100),(R Z7808 u104 104),Z161⟩,⟨Z968,Z5116,Z968,Z968⟩,⟨Z1723,Z6014,Z1723,Z1723⟩,⟨(R u113 Z2612 113),(R Z7136 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4563 u100 100) u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1144 u88 88),Z5314,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1969,(R (R (R Z6319 u16 16) u80 80) u104 104),Z1969,Z1969⟩,⟨(R u113 Z2939 113),Z7378,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4806 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1348,Z5459,Z1348,Z1348⟩,⟨(R Z2237 u111 111),Z6658,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3433,(R (R Z7476 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z35,Z3737,Z7736,Z35⟩,⟨Z715,Z4997,Z715,Z715⟩,⟨Z1500,(R (R (R Z5715 u62 62) u100 100) u126 126),Z1500,Z1500⟩,⟨(R u113 Z2509 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4213 u100 100),Z7843,(R Z190 u100 100)⟩,⟨(R u24 Z996 24),(R Z5158 u106 106),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u103 Z1808 103),Z6082,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z7208,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u103 Z346 103),(R (R (R Z4715 u62 62) u120 120) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1199 u88 88),(R Z5348 u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6374,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u127 Z3044 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z539,Z4827,Z539,Z539⟩,⟨Z1384,(R (R Z5501 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2255,Z6770,Z2255,Z2255⟩,⟨Z3493,Z7513,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,Z7754,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5045 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),(R (R (R (R Z5772 u62 62) u100 100) u106 106) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),(R Z7013 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z263,Z4325,Z263,Z263⟩,⟨Z1019,Z5211,Z1019,Z1019⟩,⟨Z1832,Z6170,Z1832,Z1832⟩,⟨(R Z2783 u120 120),Z7275,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4752,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1216 24),(R (R (R Z5380 u62 62) u100 100) u126 126),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 Z2121 109),Z6498,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z3246 127),(R (R Z7441 u16 16) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z559,(R (R Z4861 u100 100) u106 106),Z559,Z559⟩,⟨Z1413,(R (R Z5557 u62 62) u126 126),Z1413,Z1413⟩,⟨(R u45 Z2299 45),Z6797,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3572,Z7554,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,Z7778,(R u1 Z104 1)⟩,⟨Z924,(R Z5081 u106 106),Z924,Z924⟩,⟨Z1645,(R (R (R (R Z5848 u62 62) u106 106) u120 120) u126 126),Z1645,Z1645⟩,⟨Z2574,(R (R Z7078 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z290,Z4386,Z290,Z290⟩,⟨(R u93 Z1082 93),Z5259,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,Z6254,Z1924,Z1924⟩,⟨Z2841,Z7309,Z2841,Z2841⟩⟩,⟨⟨Z466,Z4779,Z466,Z466⟩,⟨Z1304,(R Z5427 u120 120),Z1304,Z1304⟩,⟨Z2199,Z6578,Z2199,Z2199⟩,⟨Z3339,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z585,Z4916,Z585,Z585⟩,⟨(R u60 Z1432 60),(R Z5604 u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2336 45),Z6842,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3637,Z7612,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,Z7712,(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4964 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1476 29),(R (R (R Z5670 u62 62) u100 100) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6864,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z165,(R (R Z4115 u62 62) u126 126),(R Z7813 u104 104),Z165⟩,⟨Z979,(R Z5123 u120 120),Z979,Z979⟩,⟨Z1736,Z6034,Z1736,Z1736⟩,⟨(R u113 Z2616 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z331,(R Z4595 u106 106),Z331,Z331⟩,⟨(R u24 Z1154 24),(R Z5320 u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1973 u104 104),(R (R Z6327 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7387 u64 64),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4811 u62 62) u126 126),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1355,(R (R Z5469 u100 100) u120 120),Z1355,Z1355⟩,⟨Z2242,Z6694,Z2242,Z2242⟩,⟨Z3452,(R (R Z7481 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R Z7741 u104 104),(R u1 Z39 1)⟩,⟨(R Z721 u80 80),(R (R Z5010 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5733 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2513 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z194,(R (R Z4247 u62 62) u126 126),Z194,Z194⟩,⟨(R u24 Z1000 24),(R (R Z5174 u106 106) u120 120),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1820,Z6106,Z1820,Z1820⟩,⟨(R u113 Z2713 113),Z7248,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4737,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1204 24),Z5354,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2044,Z6390,Z2044,Z2044⟩,⟨(R u60 Z3056 60),(R (R Z7416 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z544,(R Z4834 u120 120),Z544,Z544⟩,⟨Z1395,(R (R Z5519 u62 62) u126 126),Z1395,Z1395⟩,⟨(R u60 Z2259 60),(R (R Z6780 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3500,Z7520,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,Z7759,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5058,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),(R (R (R Z5781 u62 62) u100 100) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),(R Z7030 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z275,Z4334,Z275,Z275⟩,⟨Z1029,(R Z5228 u106 106),Z1029,Z1029⟩,⟨Z1836,Z6182,Z1836,Z1836⟩,⟨Z2787,Z7284,Z2787,Z2787⟩⟩,⟨⟨Z406,Z4756,Z406,Z406⟩,⟨(R u24 Z1220 24),(R (R Z5399 u106 106) u120 120),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2150,Z6522,Z2150,Z2150⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z563,(R (R (R Z4866 u62 62) u100 100) u126 126),Z563,Z563⟩,⟨(R u60 Z1417 60),(R Z5573 u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2314 109),(R Z6810 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3579,(R Z7580 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R Z7786 u64 64),(R u65 Z118 65)⟩,⟨Z931,Z5089,Z931,Z931⟩,⟨(R (R Z1656 u80 80) u88 88),Z5954,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),Z7082,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z294,(R (R Z4415 u62 62) u126 126),Z294,Z294⟩,⟨(R u24 Z1108 24),(R (R Z5270 u100 100) u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1930,Z6270,Z1930,Z1930⟩,⟨(R u24 Z2850 24),Z7314,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z476,Z4786,Z476,Z476⟩,⟨Z1323,Z5434,Z1323,Z1323⟩,⟨Z2211,Z6594,Z2211,Z2211⟩,⟨Z3357,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z593,(R Z4930 u106 106),Z593,Z593⟩,⟨Z1441,(R (R Z5613 u100 100) u120 120),Z1441,Z1441⟩,⟨(R u109 Z2364 109),(R Z6847 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3644,(R Z7622 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,Z7721,(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4974,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1487 93),(R (R (R Z5691 u62 62) u106 106) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2491 49),Z6869,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z173,Z4136,Z7820,Z173⟩,⟨Z986,Z5139,Z986,Z986⟩,⟨(R (R Z1760 u100 100) u106 106),Z6046,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u60 Z2645 60),(R (R Z7192 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4659 u106 106) u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1186,Z5329,Z1186,Z1186⟩,⟨(R u103 Z2015 103),(R (R Z6338 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7402 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z518,(R Z4816 u100 100),Z518,Z518⟩,⟨Z1359,(R Z5477 u120 120),Z1359,Z1359⟩,⟨Z2247,(R (R Z6733 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3462,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R Z7745 u104 104),(R u1 Z43 1)⟩,⟨(R Z746 u16 16),(R (R Z5017 u100 100) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5741 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),(R Z6951 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4276 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1004,(R (R Z5185 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1824,Z6130,Z1824,Z1824⟩,⟨Z2734,(R Z7257 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u24 Z363 24),(R Z4741 u100 100),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 Z1208 24),Z5367,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2048,(R Z6418 u104 104),Z2048,Z2048⟩,⟨(R u60 Z3066 60),(R (R Z7421 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z548,Z4844,Z548,Z548⟩,⟨Z1404,Z5537,Z1404,Z1404⟩,⟨Z2275,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2275,Z2275⟩,⟨Z3545,(R Z7530 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3829,(R Z7769 u104 104),(R u1 Z90 1)⟩,⟨Z905,(R Z5069 u120 120),Z905,Z905⟩,⟨(R u93 Z1591 93),(R Z5803 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2551 113),Z7057,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z282,(R Z4355 u120 120),Z282,Z282⟩,⟨(R Z1036 u88 88),Z5242,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1840,(R Z6202 u104 104),Z1840,Z1840⟩,⟨(R (R Z2811 u39 39) u63 63),(R (R Z7298 u16 16) u80 80),(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4764 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1226 24),(R (R Z5406 u62 62) u126 126),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2157,Z6546,Z2157,Z2157⟩,⟨Z3318,(R (R Z7450 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z568,(R (R Z4885 u106 106) u120 120),Z568,Z568⟩,⟨(R u60 Z1423 60),(R (R (R Z5582 u62 62) u120 120) u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2324 109),(R Z6817 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3615,Z7590,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4011 u100 100),(R Z7800 u104 104),(R u65 Z128 65)⟩,⟨Z936,(R Z5095 u106 106),Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5974,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),Z7088,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z298,(R Z4474 u100 100),Z298,Z298⟩,⟨Z1128,(R (R Z5283 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1943,(R (R Z6295 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u24 Z2859 24),Z7343,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z486,(R Z4795 u120 120),Z486,Z486⟩,⟨Z1333,(R (R Z5441 u62 62) u126 126),Z1333,Z1333⟩,⟨Z2219,(R Z6610 u104 104),Z2219,Z2219⟩,⟨Z3375,(R (R Z7468 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z600,Z4940,Z600,Z600⟩,⟨Z1447,(R Z5633 u106 106),Z1447,Z1447⟩,⟨(R u45 Z2395 45),Z6851,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3651,Z7692,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R Z7731 u64 64),(R u65 Z28 65)⟩,⟨(R Z694 u16 16),(R Z4981 u100 100),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5708 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),(R Z6873 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z181,Z4155,Z7830,Z181⟩,⟨Z992,(R (R Z5146 u62 62) u126 126),Z992,Z992⟩,⟨Z1765,Z6066,Z1765,Z1765⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z7197 u16 16) u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4702 u62 62) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1195 u88 88),(R (R Z5338 u62 62) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z6350,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R u127 Z3037 127),(R (R Z7406 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z525,Z4821,Z525,Z525⟩,⟨Z1370,(R (R Z5490 u106 106) u120 120),Z1370,Z1370⟩,⟨Z2251,(R Z6756 u104 104),Z2251,Z2251⟩,⟨Z3467,Z7495,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,Z7749,(R u65 Z63 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z5037 u106 106),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1534 93),(R (R Z5757 u100 100) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2522,Z6994,Z2522,Z2522⟩⟩,⟨⟨Z255,Z4315,Z255,Z255⟩,⟨(R u24 Z1008 24),Z5203,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1828,Z6146,Z1828,Z1828⟩,⟨Z2770,(R Z7269 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u24 Z372 24),Z4746,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1212 24),(R Z5373 u100 100),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2054 u39 39),Z6434,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R Z7436 u16 16) u80 80) u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z555,Z4854,Z555,Z555⟩,⟨Z1409,(R Z5546 u100 100),Z1409,Z1409⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z6789 u16 16) u80 80),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3564,Z7546,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3859,(R Z7773 u104 104),(R u1 Z100 1)⟩,⟨Z920,Z5075,Z920,Z920⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5839 u106 106) u120 120),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2555 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z286,Z4370,Z286,Z286⟩,⟨(R Z1041 u88 88),Z5253,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1905 109),Z6226,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R Z7302 u16 16) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z455,Z4771,Z455,Z455⟩,⟨(R u93 Z1286 93),Z5420,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2162,Z6559,Z2162,Z2162⟩,⟨Z3325,(R (R Z7454 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z575,(R (R Z4896 u62 62) u126 126),Z575,Z575⟩,⟨Z1427,Z5599,Z1427,Z1427⟩,⟨(R u45 Z2330 45),Z6836,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3620,(R Z7605 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z150,(R (R Z4041 u62 62) u126 126),(R Z7804 u104 104),Z150⟩,⟨Z959,Z5102,Z959,Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5994,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7099 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z314,(R (R Z4547 u62 62) u126 126),Z314,Z314⟩,⟨Z1140,(R (R Z5301 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1957,(R (R Z6311 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u113 Z2927 113),(R Z7370 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z497,Z4801,Z497,Z497⟩,⟨Z1342,(R (R Z5452 u62 62) u126 126),Z1342,Z1342⟩,⟨Z2229,(R (R Z6626 u64 64) u104 104),Z2229,Z2229⟩,⟨Z3388,(R (R Z7472 u16 16) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z607,Z4947,Z607,Z607⟩,⟨Z1456,(R Z5643 u120 120),Z1456,Z1456⟩,⟨(R Z2457 u16 16),(R Z6856 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3671,(R Z7697 u104 104),Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32230 ok32230)
