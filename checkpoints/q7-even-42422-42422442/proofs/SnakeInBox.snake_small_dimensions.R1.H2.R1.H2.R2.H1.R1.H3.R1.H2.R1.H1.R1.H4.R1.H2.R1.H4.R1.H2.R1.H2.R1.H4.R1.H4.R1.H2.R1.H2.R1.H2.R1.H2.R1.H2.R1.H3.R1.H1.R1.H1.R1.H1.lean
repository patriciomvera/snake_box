import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s25964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 130303739125901) (lf 85222083837972) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 1062930883168223252) (lf 130305886822541) (lf 130305886822541)) (lf 13577312605488510992464)) (node (node (lf 900803497552822404) (lf 1671244) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1482805) (lf 96767425691696) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 8560081973902582349860) (lf 6510288983) (lf 6510288983)) (lf 1693418338057388088)) (node (node (lf 99516339626131) (lf 131952938975276) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717040857240) (lf 17181925456) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510288977) (lf 96762392526896) (lf 6510288977) (lf 6510288977)) (lf 3293449)) (node (node (lf 972861642219094152) (lf 1130511267736879112) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1153027620231151792) (lf 675616914617319436) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131957033582792) (lf 1108004263508508752) (lf 131957033582792) (lf 131957033582792)) (lf 3227973))) (node (node (node (lf 2483101701) (lf 117657945423896) (lf 2483101701) (lf 2483101701)) (node (lf 26941189316623) (lf 137998776270870) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192777) (lf 7231862349700968775702) (lf 62128917192777) (lf 62128917192777)) (lf 7986913395)) (node (node (lf 10537246859) (lf 98967723868206) (lf 10537246859) (lf 10537246859)) (node (lf 134702591025301) (lf 101165472202808) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008925627905540248) (lf 8560172045895129923620) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 9445872513900345000124)) (node (node (lf 47832446984211) (lf 112163608428616) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056371) (lf 1130534364192292972) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 8707746009480191049784) (lf 1990891) (lf 1990891)) (lf 3211543)) (node (node (lf 990895282651873420) (lf 140747891343368) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1468220762355195910) (lf 8707745985290935238668) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 139104396091627) (lf 9076897092324469669996) (lf 139104396091627) (lf 139104396091627)) (lf 3342673))) (node (node (node (lf 13221666949) (lf 7896017195049270280216) (lf 13221666949) (lf 13221666949)) (node (lf 7010555477762724118670) (lf 1130522264732368932) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832836805) (lf 8560172038198548529174) (lf 14832836805) (lf 14832836805)) (lf 7986896951)) (node (node (lf 148437156880390) (lf 109963377180726) (lf 148437156880390) (lf 148437156880390)) (node (lf 93696104730989123407855638) (lf 1130522266879852612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1663131) (lf 1062939679261327396) (lf 1663131) (lf 1663131)) (lf 141304359002337)) (node (node (lf 963870386017198214) (lf 139654889193596) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12953559213) (lf 6493992579054663139336) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 1153051259327840312) (lf 16443613413) (lf 16443613413)) (lf 3260711)) (node (node (lf 125355869642884) (lf 137998105100300) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729796874309) (lf 8781388847497343172622) (lf 57729796874309) (lf 57729796874309)) (lf 9298226494919463764140) (lf 3309929))) (node (node (node (lf 10134610055) (lf 100066027552796) (lf 10134610055) (lf 10134610055)) (node (lf 11879702701) (lf 137999850012710) (lf 11879702701) (lf 11879702701)) (node (lf 65426915254343) (lf 9076861016248450646038) (lf 65426915254343) (lf 65426915254343)) (lf 1144050111280234678)) (node (node (lf 11812307080) (lf 138552156323916) (lf 11812307080) (lf 11812307080)) (node (lf 1515577) (lf 138004547862598) (lf 1515577) (lf 1515577)) (node (lf 16980353229) (lf 9076861023945032040484) (lf 16980353229) (lf 16980353229)) (lf 3187075)) (node (node (lf 31337759285257) (lf 8265105225299742343240) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575599) (lf 1044909887320539144) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 9076861041537218084932) (lf 6912794663) (lf 6912794663)) (lf 3359031)) (node (node (lf 11745468587) (lf 1130493675953225742) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 8707538824106122330132) (lf 1663051) (lf 1663051)) (lf 16040943791) (lf 3408249)))) (node (node (node (node (lf 155659) (lf 85772107743256) (lf 155659) (lf 155659)) (node (lf 130304007577741) (lf 1130522263658627092) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 1062930883168305172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192107241)) (node (node (lf 11476770955) (lf 2064508) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 972874286937866288) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288969) (lf 9076590807967389319204) (lf 6510288969) (lf 6510288969)) (lf 2072827)) (node (node (lf 99516339658901) (lf 100067638165556) (lf 99516339658901) (lf 99516339658901)) (node (lf 516139) (lf 1130537661385048152) (lf 516139) (lf 516139)) (node (lf 123709958095064) (lf 1044931877553176624) (lf 123709958095064) (lf 123709958095064)) (lf 3244301)) (node (node (lf 1269787) (lf 137997836746760) (lf 1269787) (lf 1269787)) (node (lf 1459221259950293061) (lf 6789140486433576091660) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 16040960235) (lf 1108013059601662032) (lf 16040960235) (lf 16040960235)) (lf 3211591))) (node (node (node (lf 4630618117) (lf 139648178307096) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 1130538756467507222) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271053890756684) (lf 8560027923010472411158) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 9224480056519836713138)) (node (node (lf 11610988677) (lf 117659421818926) (lf 11610988677) (lf 11610988677)) (node (lf 9002857885867424759972) (lf 1130522266074546232) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810643) (lf 9076680879959936892964) (lf 1810643) (lf 1810643)) (lf 14093884496544902529118)) (node (node (lf 10256777044238889312262) (lf 138551887888456) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9224227824150015983770) (lf 1130538762238869612) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852597349) (lf 1062950674377523256) (lf 7852597349) (lf 7852597349)) (lf 3490077)) (node (node (lf 6510092317) (lf 698140415009931276) (lf 6510092317) (lf 6510092317)) (node (lf 1646665) (lf 9076861010750892507148) (lf 1646665) (lf 1646665)) (lf 132507057823949) (lf 3408225))) (node (node (node (lf 1543577607) (lf 94568469331996) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715618958) (lf 1130533259848810532) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564237461) (lf 1062931982679851030) (lf 14564237461) (lf 14564237461)) (lf 7986798647)) (node (node (lf 1171591) (lf 138550679928886) (lf 1171591) (lf 1171591)) (node (lf 105015777091735) (lf 1130533261996294212) (lf 105015777091735) (lf 105015777091735)) (node (lf 8389402717) (lf 140748494864420) (lf 8389402717) (lf 8389402717)) (lf 141304358772929)) (node (node (lf 13745439023113) (lf 8855337969871575646252) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058205) (lf 792708305905909768) (lf 12685058205) (lf 12685058205)) (node (lf 16443547813) (lf 1062957271447289924) (lf 16443547813) (lf 16443547813)) (lf 3457325)) (node (node (lf 1324114368627269638) (lf 1044920335097200652) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57730333810761) (lf 828740401459822606) (lf 57730333810761) (lf 57730333810761)) (lf 110621361578709332567834670) (lf 3309933))) (node (node (node (lf 1122313) (lf 139648446742556) (lf 1122313) (lf 1122313)) (node (lf 12953460909) (lf 1062940781927301158) (lf 12953460909) (lf 12953460909)) (node (lf 65426780905495) (lf 7231871364596804927524) (lf 65426780905495) (lf 65426780905495)) (lf 7986913385)) (node (node (lf 12013723795) (lf 139652339056726) (lf 12013723795) (lf 12013723795)) (node (lf 3825655833) (lf 135250333057094) (lf 3825655833) (lf 3825655833)) (node (lf 6510338135) (lf 882796791798988838) (lf 6510338135) (lf 6510338135)) (lf 3260675)) (node (node (lf 5973155865) (lf 698134917183275016) (lf 5973155865) (lf 5973155865)) (node (lf 17114325167) (lf 1062924286098538504) (lf 17114325167) (lf 17114325167)) (node (lf 16577847527) (lf 130849266335814) (lf 16577847527) (lf 16577847527)) (lf 3211577)) (node (node (lf 15772016811) (lf 137998239318030) (lf 15772016811) (lf 15772016811)) (node (lf 1663115) (lf 738671707447132180) (lf 1663115) (lf 1663115)) (lf 9372026984762366017710) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 1245208) (lf 1204357) (lf 1204357)) (node (lf 6936768500368374268044) (lf 1130533258775068692) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14899822734) (lf 8707908119275567382548) (lf 14899822734) (lf 14899822734)) (lf 132507192074417)) (node (node (lf 7453250302387237781643) (lf 100067101294636) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740197) (lf 1062946279485440048) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272279) (lf 828752496758816804) (lf 15101272279) (lf 15101272279)) (lf 2072701)) (node (node (lf 12147957909) (lf 105565330604086) (lf 12147957909) (lf 12147957909)) (node (lf 1548459) (lf 1130533264412213352) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 9076770958549554233392) (lf 843877) (lf 843877)) (lf 3244303)) (node (node (lf 1269899) (lf 1130531058946473992) (lf 1269899) (lf 1269899)) (node (lf 1459221259950268420) (lf 7969732107153134878732) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 1941613) (lf 8707908156658962727000) (lf 1941613) (lf 1941613)) (lf 3342663))) (node (node (node (lf 9463472261) (lf 109961363914776) (lf 9463472261) (lf 9463472261)) (node (lf 105015240155303) (lf 1130500274499485732) (lf 105015240155303) (lf 105015240155303)) (node (lf 1990867) (lf 1153011674626949142) (lf 1990867) (lf 1990867)) (lf 139104664576181)) (node (node (lf 13758734477) (lf 100067638165556) (lf 13758734477) (lf 13758734477)) (node (lf 9002857885867424645268) (lf 1130534360702631992) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827027) (lf 1044925280483328036) (lf 1827027) (lf 1827027)) (lf 141304358953183)) (node (node (lf 118207768879239) (lf 131955086458956) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389140541) (lf 1130538762373087342) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 1062950674377605176) (lf 7315693605) (lf 7315693605)) (lf 3178789)) (node (node (lf 1297089473536032792) (lf 1130494775330652172) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 40136939708425) (lf 6493992582353198022670) (lf 40136939708425) (lf 40136939708425)) (lf 132507057627309) (lf 3514795))) (node (node (node (lf 2617368583) (lf 105563585773596) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446959) (lf 1130538757407031332) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443285653) (lf 1044917583902015510) (lf 16443285653) (lf 16443285653)) (lf 69826975031351)) (node (node (lf 9597722761) (lf 123158187999296) (lf 9597722761) (lf 9597722761)) (node (lf 135802102669463) (lf 1130538759554515012) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369885) (lf 9002983975657512042532) (lf 8389369885) (lf 8389369885)) (lf 141303419248833)) (node (node (lf 3825410071) (lf 8264961099116549947444) (lf 3825410071) (lf 3825410071)) (node (lf 16980091037) (lf 828737103596027912) (lf 16980091037) (lf 16980091037)) (node (lf 7449944167) (lf 1062957271447371844) (lf 7449944167) (lf 7449944167)) (lf 3178801)) (node (node (lf 127005875364007) (lf 1071941932861472780) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906181) (lf 8560172033800502018062) (lf 128107668906181) (lf 128107668906181)) (lf 16175194347) (lf 3309935))) (node (node (node (lf 9740205143286557491204) (lf 8265042150715703230492) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1080969475564880044) (lf 1130537658029604902) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1108007568621101266) (lf 8560036937906308562980) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 7986815033)) (node (node (lf 29139004497941) (lf 138554572243056) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543129) (lf 138003205521488) (lf 4362543129) (lf 4362543129)) (node (lf 1843423) (lf 1044926379995037734) (lf 1843423) (lf 1843423)) (lf 3416479)) (node (node (lf 101715094462601) (lf 738675560167014408) (lf 101715094462601) (lf 101715094462601)) (node (lf 11806208975238779568176) (lf 8707908112678497615880) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1908841) (lf 1062968266563715142) (lf 1908841) (lf 1908841)) (lf 3522875)) (node (node (lf 59926672416805) (lf 738675560972320788) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 828743699994705940) (lf 59928820162573) (lf 59928820162573)) (lf 62129856946225) (lf 3416479)))) (node (node (node (node (lf 80273610948740) (lf 100065759117336) (lf 80273610948740) (lf 80273610948740)) (node (lf 8707709974640019669132) (lf 792718756635082774) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130856783528078) (lf 1153055654958497812) (lf 130856783528078) (lf 130856783528078)) (lf 141303419347121)) (node (node (lf 9887652997285959254020) (lf 123156845821996) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103916265447573) (lf 1107982275759226928) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441666201) (lf 9076626836764408348708) (lf 119311441666201) (lf 119311441666201)) (lf 14020088513050138345532)) (node (node (lf 12147925125) (lf 109964048269376) (lf 12147925125) (lf 12147925125)) (node (lf 1564843) (lf 1130537662458789992) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 9076861030542101807152) (lf 1925349) (lf 1925349)) (lf 3178773)) (node (node (lf 103914386137229) (lf 1130534357481406472) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369609413) (lf 9076536751577721241612) (lf 15369609413) (lf 15369609413)) (node (lf 68727060930605) (lf 1153056759033544792) (lf 68727060930605) (lf 68727060930605)) (lf 3539277))) (node (node (node (lf 10000375941) (lf 7527046284777389129752) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971431) (lf 90170355925028) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443449555) (lf 8560117995003019984918) (lf 16443449555) (lf 16443449555)) (lf 16980549813)) (node (node (lf 1171471) (lf 131953475846196) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 107762541969476) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728715) (lf 1107975676206039076) (lf 1728715) (lf 1728715)) (lf 9445881521099733975230)) (node (node (lf 819738705199775878) (lf 131955757547606) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094009373) (lf 140754334695542) (lf 4094009373) (lf 4094009373)) (node (lf 15906709733) (lf 140749837041720) (lf 15906709733) (lf 15906709733)) (lf 3326245)) (node (node (lf 1315106070263537668) (lf 1130504670935449612) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 57730333745223) (lf 738668409583337486) (lf 57730333745223) (lf 57730333745223)) (lf 9298240007368016167116) (lf 3342691))) (node (node (node (lf 4765048839) (lf 131951865233436) (lf 4765048839) (lf 4765048839)) (node (lf 11216124835161333678124) (lf 1130504672680280102) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1098997070428668052) (lf 8560262110191096102934) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 140204310323383)) (node (node (lf 96766553849992) (lf 112163608428616) (lf 96766553849992) (lf 96766553849992)) (node (lf 9076653869361651925142) (lf 138003205521478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 8781695104366632828964) (lf 15101304989) (lf 15101304989)) (lf 9482770506746634698944)) (node (node (lf 48932092846103) (lf 9372026953419035902006) (lf 48932092846103) (lf 48932092846103)) (node (lf 4228309039) (lf 8560172030501967134728) (lf 4228309039) (lf 4228309039)) (node (lf 7449927751) (lf 8560262135479863541828) (lf 7449927751) (lf 7449927751)) (lf 3326257)) (node (node (lf 126456052375686) (lf 1107970729880502284) (lf 126456052375686) (lf 126456052375686)) (node (lf 127557845983428) (lf 1044913185855504398) (lf 127557845983428) (lf 127557845983428)) (lf 17114734831) (lf 3457393))) (node (node (node (lf 13490004103) (lf 1474612) (lf 13490004103) (lf 13490004103)) (node (lf 12148170899) (lf 828759098861748272) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568621101206) (lf 7231916400593078714404) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 7852466233)) (node (node (lf 10182836931263069331460) (lf 98967589650476) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 106115288719513) (lf 138004547862608) (lf 106115288719513) (lf 106115288719513)) (node (lf 2089183) (lf 8707691961886615994416) (lf 2089183) (lf 2089183)) (lf 3547567)) (node (node (lf 119307280490633) (lf 792718755695558664) (lf 119307280490633) (lf 119307280490633)) (node (lf 141300197695665) (lf 6051198665889813790732) (lf 141300197695665) (lf 141300197695665)) (node (lf 1080992019110461640) (lf 1099005860212703302) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3522881)) (node (node (lf 90673421238057828838834188) (lf 1130500273425743892) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871749) (lf 8560172037099036901396) (lf 130305886871749) (lf 130305886871749)) (lf 62129722695761) (lf 3539325))))) (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 97318390243469) (lf 137998641971220) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472097464516) (lf 1098959680724058132) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 13577312605488510992432)) (node (node (lf 1138699) (lf 1753174) (lf 1138699) (lf 1138699)) (node (lf 29140480991253) (lf 138000521019440) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348761) (lf 8707655926492527198244) (lf 53332287348761) (lf 53332287348761)) (lf 1693417238545760312)) (node (node (lf 10537312403) (lf 138550008840236) (lf 10537312403) (lf 10537312403)) (node (lf 105565532897432) (lf 1130531064315183192) (lf 105565532897432) (lf 105565532897432)) (node (lf 12986944728738600517712) (lf 972874282441424944) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326217)) (node (node (lf 972878684850667668) (lf 85221278531592) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1153027620231119024) (lf 675616915288408076) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131957033566408) (lf 1062977062656868432) (lf 131957033566408) (lf 131957033566408)) (lf 3293509))) (node (node (node (lf 4630585349) (lf 123155503644696) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060967) (lf 1130522263792844822) (lf 61026184060967) (lf 61026184060967)) (node (lf 12396716473473078755400) (lf 738672806958759958) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 16577896691)) (node (node (lf 11610988683) (lf 100067235512366) (lf 11610988683) (lf 11610988683)) (node (lf 103915996881045) (lf 138001057890360) (lf 103915996881045) (lf 103915996881045)) (node (lf 778333) (lf 8707745998485074772004) (lf 778333) (lf 778333)) (lf 9445872513899808129212)) (node (node (lf 10256632912558071889926) (lf 117661166649416) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1400987) (lf 1099008061853302892) (lf 1400987) (lf 1400987)) (node (lf 133056612319460) (lf 101160439038008) (lf 133056612319460) (lf 133056612319460)) (lf 3227927)) (node (node (lf 8117414155484147122316) (lf 140754333794312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1468229558448218118) (lf 1062926485121712140) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 132507057873101) (lf 1153056760375722092) (lf 132507057873101) (lf 132507057873101)) (lf 3277145))) (node (node (node (lf 13221798021) (lf 8264952076524132401176) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715651750) (lf 1044925283906158628) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16443482329) (lf 8707745990788493377558) (lf 16443482329) (lf 16443482329)) (lf 8523800663)) (node (node (lf 11745222795) (lf 112162400469046) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 1044942876092203076) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956932425629850) (lf 1071946878650286116) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304359002305)) (node (node (lf 963870385950048390) (lf 7527082324569524437036) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559197) (lf 738665111048454152) (lf 12953559197) (lf 12953559197)) (node (lf 15906676933) (lf 107757508804676) (lf 15906676933) (lf 15906676933)) (lf 3309863)) (node (node (lf 125356406513796) (lf 85221547048972) (lf 125356406513796) (lf 125356406513796)) (node (lf 44535120437257) (lf 9002749776382260445198) (lf 44535120437257) (lf 44535120437257)) (lf 9298240007367613317292) (lf 3342697))) (node (node (node (lf 11208351879) (lf 109961632350236) (lf 11208351879) (lf 11208351879)) (node (lf 12953460911) (lf 1130522264866586662) (lf 12953460911) (lf 12953460911)) (node (lf 48934106488855) (lf 1153056754604359702) (lf 48934106488855) (lf 48934106488855)) (lf 1112522164304265398)) (node (node (lf 1204243) (lf 139651667968076) (lf 1204243) (lf 1204243)) (node (lf 31339772813337) (lf 130852286480454) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832738461) (lf 9076897052742051069988) (lf 14832738461) (lf 14832738461)) (lf 3195139)) (node (node (lf 48929945329673) (lf 9372026971011221946454) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114341567) (lf 1062924286098456584) (lf 17114341567) (lf 17114341567)) (node (lf 16040927463) (lf 118753162035270) (lf 16040927463) (lf 16040927463)) (lf 3408183)) (node (node (lf 11611234443) (lf 1130504671069667342) (lf 11611234443) (lf 11611234443)) (node (lf 1679563) (lf 6493992585651732906004) (lf 1679563) (lf 1679563)) (lf 17114718439) (lf 3424633)))) (node (node (node (node (lf 1161938600137375748) (lf 6641530511643681980440) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 103915460010125) (lf 1044920335634071572) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097415308) (lf 1107966880113098772) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 141303419363565)) (node (node (lf 13624254603) (lf 2080894) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 1130522265537675312) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288921) (lf 1153018272636338212) (lf 6510288921) (lf 6510288921)) (lf 2089211)) (node (node (lf 10537345173) (lf 105565196386356) (lf 10537345173) (lf 10537345173)) (node (lf 94905178124558540946620442) (lf 1130538760896692312) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 140752589668572) (lf 1062946276331094064) (lf 140752589668572) (lf 140752589668572)) (lf 3326221)) (node (node (lf 237595) (lf 972862740790706184) (lf 237595) (lf 237595)) (node (lf 1459208065542299652) (lf 7231862344203410636812) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 15906726091) (lf 1071986461069115472) (lf 15906726091) (lf 15906726091)) (lf 3227975))) (node (node (node (lf 2483200005) (lf 94568200896536) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943850287122169870) (lf 140754333909014) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271053890756680) (lf 8781388851895389683734) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2007157)) (node (node (lf 13758472325) (lf 131953073193006) (lf 13758472325) (lf 13758472325)) (node (lf 9002857885867424759956) (lf 1130531062167699512) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 1153029267752779812) (lf 1810635) (lf 1810635)) (lf 14093884496544902398014)) (node (node (lf 100615582834835) (lf 139651399532616) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362575925) (lf 140753326931995) (lf 4362575925) (lf 4362575925)) (node (lf 7047258181) (lf 1098979471933358136) (lf 7047258181) (lf 7047258181)) (lf 3211553)) (node (node (lf 6510092313) (lf 738675560435449868) (lf 6510092313) (lf 6510092313)) (node (lf 44535120453701) (lf 6051198666989325418510) (lf 44535120453701) (lf 44535120453701)) (lf 132507057823917) (lf 3440993))) (node (node (node (lf 2617319431) (lf 95667980976156) (lf 2617319431) (lf 2617319431)) (node (lf 1450033) (lf 1130534359360454692) (lf 1450033) (lf 1450033)) (node (lf 16443449493) (lf 1098960780235685910) (lf 16443449493) (lf 16443449493)) (lf 7986667575)) (node (node (lf 1433743) (lf 139650191573046) (lf 1433743) (lf 1433743)) (node (lf 135802505339063) (lf 1130534361507938372) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321693) (lf 8560262117887677497380) (lf 6510321693) (lf 6510321693)) (lf 141304224686305)) (node (node (lf 31337759301653) (lf 7896125292435443646508) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980091061) (lf 792708306576998408) (lf 16980091061) (lf 16980091061)) (node (lf 15369543845) (lf 1098986069003124804) (lf 15369543845) (lf 15369543845)) (lf 3506477)) (node (node (lf 1324114369164140550) (lf 1130531059214909452) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 48933703852041) (lf 828740402130911246) (lf 48933703852041) (lf 48933703852041)) (lf 13503521126143666995246) (lf 3162479))) (node (node (node (lf 1188963496369373188) (lf 7084369465202851627036) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 132504104607917) (lf 1130533259983028262) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441748119) (lf 747687702794911780) (lf 119311441748119) (lf 119311441748119)) (lf 7986913369)) (node (node (lf 14161207443) (lf 131956428636256) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542169) (lf 138005219033158) (lf 35737953542169) (lf 35737953542169)) (node (lf 8523620447) (lf 8560172046994641551398) (lf 8523620447) (lf 8523620447)) (lf 3318163)) (node (node (lf 48932092846089) (lf 1130480481410842632) (lf 48932092846089) (lf 48932092846089)) (node (lf 1144019871287656622) (lf 1071931485487497224) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16040911015) (lf 134148203872326) (lf 16040911015) (lf 16040911015)) (lf 3359035)) (node (node (lf 1053937981860438154) (lf 1044920335231418382) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1679437) (lf 738671708118220820) (lf 1679437) (lf 1679437)) (lf 1974385) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 94568200896536) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486564) (lf 1130537656821645332) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15973564558) (lf 9003056024455457079316) (lf 15973564558) (lf 15973564558)) (lf 141303419363505)) (node (node (lf 1155085) (lf 105564659515436) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 1130533260654116912) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384969) (lf 7969822192339821985828) (lf 14564384969) (lf 14564384969)) (lf 14020088513050675347548)) (node (node (lf 99516339626117) (lf 109963377180726) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548443) (lf 1071984265065775208) (lf 1548443) (lf 1548443)) (node (lf 876645) (lf 8707908134668730171440) (lf 876645) (lf 876645)) (lf 3260687)) (node (node (lf 1286173) (lf 1062934733338279944) (lf 1286173) (lf 1286173)) (node (lf 13758963909) (lf 8560027917512914272268) (lf 13758963909) (lf 13758963909)) (node (lf 68727060930667) (lf 9076843038133824847960) (lf 68727060930667) (lf 68727060930667)) (lf 3391821))) (node (node (node (lf 10000343173) (lf 112160387203096) (lf 10000343173) (lf 10000343173)) (node (lf 97318524477583) (lf 1130504672546062372) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728659) (lf 8560081966206000955414) (lf 1728659) (lf 1728659)) (lf 16443662517)) (node (node (lf 95118293049477) (lf 105565196386356) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 1130537659237564472) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 1062939679261245476) (lf 1827019) (lf 1827019)) (lf 141304358887647)) (node (node (lf 118209782161559) (lf 138552156323916) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 140754334629998) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 1071957873766563896) (lf 7852564549) (lf 7852564549)) (lf 3195173)) (node (node (lf 1351717) (lf 792718755963994124) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 6789140487533087719438) (lf 48933703852103) (lf 48933703852103)) (lf 139104127590605) (lf 3162467))) (node (node (node (lf 4764852231) (lf 112160655638556) (lf 4764852231) (lf 4764852231)) (node (lf 62126769446957) (lf 140754334023716) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098999269854691524) (lf 1062931982679932950) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 140204310421719)) (node (node (lf 11879440525) (lf 131954281152576) (lf 11879440525) (lf 11879440525)) (node (lf 135801968320663) (lf 140754334285892) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843421) (lf 9076770951952484466724) (lf 1843421) (lf 1843421)) (lf 1157564759124345056)) (node (node (lf 5972893719) (lf 7527172400960118521908) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 8560117987306438590472) (lf 1564735) (lf 1564735)) (node (lf 7986815079) (lf 1071964470836330564) (lf 7986815079) (lf 7986815079)) (lf 3211569)) (node (node (lf 100067236438150) (lf 1130534357749841932) (lf 100067236438150) (lf 100067236438150)) (node (lf 119310502109321) (lf 78070694854670) (lf 119310502109321) (lf 119310502109321)) (lf 132507192090799) (lf 3342703))) (node (node (node (lf 1188989885655097350) (lf 9298077833243826683932) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1466419) (lf 1107976778201088038) (lf 1466419) (lf 1466419)) (node (lf 999917878962176150) (lf 8707610890496253411364) (lf 999917878962176150) (lf 999917878962176150)) (lf 7986683961)) (node (node (lf 29139004465157) (lf 139654083887216) (lf 29139004465157) (lf 29139004465157)) (node (lf 11511056563710617616408) (lf 127553751547984) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 17114603743) (lf 9076861025044543668262) (lf 17114603743) (lf 17114603743)) (lf 3449251)) (node (node (lf 119307280507017) (lf 1130493675550572552) (lf 119307280507017) (lf 119307280507017)) (node (lf 141300197744825) (lf 9076842994153359736840) (lf 141300197744825) (lf 141300197744825)) (node (lf 7584161865) (lf 1098997064119550022) (lf 7584161865) (lf 7584161865)) (lf 3350935)) (node (node (lf 59926672416781) (lf 1130493676355878932) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 828743700665794580) (lf 59928551661581) (lf 59928551661581)) (lf 62129856913489) (lf 3441021)))) (node (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 1130511268676403222) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395977) (lf 6125057705276382412822) (lf 53331750395977) (lf 53331750395977)) (lf 141303419314353)) (node (node (lf 9887797112474035109892) (lf 131952938975276) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134702859493557) (lf 140749300785200) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101272265) (lf 882795691616272420) (lf 15101272265) (lf 15101272265)) (lf 114852565098911132447113276)) (node (node (lf 6641530511650192507012) (lf 112163071557696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056383) (lf 1108013062084804712) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 882806686732550200) (lf 1990885) (lf 1990885)) (lf 3195157)) (node (node (lf 846763051944411276) (lf 1130537656016338952) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13758931077) (lf 7231916387398939181068) (lf 13758931077) (lf 13758931077)) (node (lf 62129722466349) (lf 8781713156148537688168) (lf 62129722466349) (lf 62129722466349)) (lf 3178833))) (node (node (node (lf 11074117765) (lf 7084333434206809341976) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971407) (lf 137999715713060) (lf 131403384971407) (lf 131403384971407)) (node (lf 14564352149) (lf 1153022669743390742) (lf 14564352149) (lf 14564352149)) (lf 1135041812513980596)) (node (node (lf 1215997189164187654) (lf 138550545711156) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 65424633159703) (lf 138001863196740) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 140748494782500) (lf 2056403) (lf 2056403)) (lf 9445881521099197104318)) (node (node (lf 963853893275631750) (lf 139652339056726) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107757) (lf 666607517010395144) (lf 8389107757) (lf 8389107757)) (node (lf 16443580645) (lf 8560262128882793775160) (lf 16443580645) (lf 16443580645)) (lf 3162407)) (node (node (lf 99517413499013) (lf 882790748511567884) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 7969732108252646506510) (lf 48933166964745) (lf 48933166964745)) (lf 9298240007368016167084) (lf 3178857))) (node (node (node (lf 9597689991) (lf 138548935098396) (lf 9597689991) (lf 9597689991)) (node (lf 1369155863667154990) (lf 1130511269750145062) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1098999269451923604) (lf 8707836062781040951318) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 140204310192311)) (node (node (lf 9530605704) (lf 131954818023496) (lf 9530605704) (lf 9530605704)) (node (lf 9076626847213796245654) (lf 127553751547974) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810637) (lf 9003056033251550101540) (lf 1810637) (lf 1810637)) (lf 1157564758318907584)) (node (node (lf 1677893641) (lf 7896107289032050409536) (lf 1677893641) (lf 1677893641)) (node (lf 8523341879) (lf 8707745983091911983112) (lf 8523341879) (lf 8523341879)) (node (lf 7449927719) (lf 8707908145663846449220) (lf 7449927719) (lf 7449927719)) (lf 3375413)) (node (node (lf 1035927981531652230) (lf 1130538755796418572) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118760746287240) (lf 8560262105793049591822) (lf 118760746287240) (lf 118760746287240)) (lf 140203907735727) (lf 3482023))) (node (node (node (lf 10268778629) (lf 1490998) (lf 10268778629) (lf 10268778629)) (node (lf 16308936883) (lf 1130504673351368752) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568553951382) (lf 792723699068698660) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 7047159865)) (node (node (lf 86321931657363) (lf 109962706092076) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288703129) (lf 138004682096720) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843297) (lf 882802288686039088) (lf 1843297) (lf 1843297)) (lf 3178761)) (node (node (lf 119309428007061) (lf 1130500272620437512) (lf 119309428007061) (lf 119309428007061)) (node (lf 869299194305118384) (lf 7231790286609372577804) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131957033582820) (lf 1108013059601662022) (lf 131957033582820) (lf 131957033582820)) (lf 3547567)) (node (node (lf 97318390292621) (lf 1130504671472320532) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 8707745989688981749780) (lf 112713566560397) (lf 112713566560397)) (lf 62129722695729) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 130304007577765) (lf 85222083919892) (lf 130304007577765) (lf 130304007577765)) (node (lf 990904631520952460) (lf 1107966880113016852) (lf 990904631520952460) (lf 990904631520952460)) (lf 13577312605488510795824)) (node (node (lf 1006739467) (lf 1835104) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 96767425773616) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401673) (lf 8781442902787499622436) (lf 5973401673) (lf 5973401673)) (lf 1024123)) (node (node (lf 12147925139) (lf 100067235512366) (lf 12147925139) (lf 12147925139)) (node (lf 105565532881048) (lf 1062968269717995608) (lf 105565532881048) (lf 105565532881048)) (node (lf 141302345490649) (lf 1044931877553094704) (lf 141302345490649) (lf 141302345490649)) (lf 3178765)) (node (node (lf 972878684850667656) (lf 137997836664840) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1153027620096901296) (lf 6125057699778824273932) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925227) (lf 1071984262045827152) (lf 1925227) (lf 1925227)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 131951596797976) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060943) (lf 1044920335768289302) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513262256791060552) (lf 738672807629848598) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 16577880275)) (node (node (lf 13758472331) (lf 105564793733166) (lf 13758472331) (lf 13758472331)) (node (lf 134702322458773) (lf 101160438923291) (lf 134702322458773) (lf 134702322458773)) (node (lf 778315) (lf 8781532974780047196196) (lf 778315) (lf 778315)) (lf 9335178535360133824700)) (node (node (lf 10256777027746147745798) (lf 123158724870216) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 2056363) (lf 1130537662727225452) (lf 2056363) (lf 2056363)) (node (lf 1876069) (lf 972878680487936056) (lf 1876069) (lf 1876069)) (lf 3277079)) (node (node (lf 4362313753) (lf 698139315498287116) (lf 4362313753) (lf 4362313753)) (node (lf 12027736550504451858438) (lf 1044912086343876620) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 132507057873069) (lf 3318163))) (node (node (node (lf 1105927) (lf 9298023787849274884120) (lf 1105927) (lf 1105927)) (node (lf 8781442908838841073806) (lf 1130531060825522212) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832836757) (lf 82468741365782) (lf 14832836757) (lf 14832836757)) (lf 8523800631)) (node (node (lf 1171595) (lf 117659958689846) (lf 1171595) (lf 1171595)) (node (lf 101717107957911) (lf 1130531062973005892) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 1098968476817162276) (lf 1810525) (lf 1810525)) (lf 141304358904033)) (node (node (lf 1253401) (lf 7896071249239915102252) (lf 1253401) (lf 1253401)) (node (lf 16980123837) (lf 747672310303211528) (lf 16980123837) (lf 16980123837)) (node (lf 15906676901) (lf 972885277557702724) (lf 15906676901) (lf 15906676901)) (lf 3326247)) (node (node (lf 1368103) (lf 137998105182220) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 9076536752677232869390) (lf 57730333745221) (lf 57730333745221)) (lf 1957999) (lf 3195245))) (node (node (node (lf 11208417415) (lf 112160655638556) (lf 11208417415) (lf 11208417415)) (node (lf 132504104607919) (lf 1044926383417786406) (lf 132504104607919) (lf 132504104607919)) (node (lf 65426915254295) (lf 6494001601647080685604) (lf 65426915254295) (lf 65426915254295)) (lf 1144050110474928310)) (node (node (lf 1543675923) (lf 131955757547606) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 138004682096710) (lf 3825655861) (lf 3825655861)) (node (lf 16980353181) (lf 1153056755543883812) (lf 16980353181) (lf 16980353181)) (lf 3219847)) (node (node (lf 3825410057) (lf 96767426125872) (lf 3825410057) (lf 3825410057)) (node (lf 12819292335) (lf 1107960283043250184) (lf 12819292335) (lf 12819292335)) (node (lf 16577798375) (lf 127550328799302) (lf 16577798375) (lf 16577798375)) (lf 3424567)) (node (node (lf 15772000427) (lf 1130511268139532302) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 6789140490831622602772) (lf 13758980235) (lf 13758980235)) (lf 16040911023) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 7379400274593406222360) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 1130531059751780372) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040681615) (lf 8560262109091584475156) (lf 16040681615) (lf 16040681615)) (lf 132507192107185)) (node (node (lf 11476787339) (lf 95669054717996) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 1044931880975925296) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973286937) (lf 7231952429390097743908) (lf 5973286937) (lf 5973286937)) (lf 2056435)) (node (node (lf 99516071190661) (lf 109963242962996) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564861) (lf 140754334449752) (lf 1564861) (lf 1564861)) (node (lf 140752589668568) (lf 1071953475720052784) (lf 140752589668568) (lf 140752589668568)) (lf 3162383)) (node (node (lf 1286299) (lf 1130522262853320712) (lf 1286299) (lf 1286299)) (node (lf 11953940561512800755716) (lf 738667309400621068) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16040943787) (lf 1108015258624950352) (lf 16040943787) (lf 16040943787)) (lf 3260743))) (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (node (lf 97318524510375) (lf 1130494776941264932) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396716473473078755400) (lf 9002749780780306956310) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 8389566517)) (node (node (lf 11611119757) (lf 138550143057966) (lf 11611119757) (lf 11611119757)) (node (lf 9002839869819446395028) (lf 1062950677531951160) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056413) (lf 90165322760228) (lf 2056413) (lf 2056413)) (lf 14093884496544365527102)) (node (node (lf 118207768879251) (lf 117661435084876) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575917) (lf 140754334613612) (lf 4362575917) (lf 4362575917)) (node (lf 7047258149) (lf 972878680488017976) (lf 7047258149) (lf 7047258149)) (lf 3244321)) (node (node (lf 158336117080088) (lf 1130493675819008012) (lf 158336117080088) (lf 158336117080088)) (node (lf 48933166964805) (lf 6051207674188580175886) (lf 48933166964805) (lf 48933166964805)) (lf 139104396091597) (lf 3473761))) (node (node (node (lf 4764803079) (lf 98966515908636) (lf 4764803079) (lf 4764803079)) (node (lf 35737416622125) (lf 1098968479434702884) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832672917) (lf 1107967979624644630) (lf 14832672917) (lf 14832672917)) (lf 69826975260727)) (node (node (lf 11745222795) (lf 112163071557696) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 1098986071620747332) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369933) (lf 8707836070477622345764) (lf 8389369933) (lf 8389369933)) (lf 141304224686273)) (node (node (lf 48929945346069) (lf 7379562416274619760686) (lf 48929945346069) (lf 48929945346069)) (node (lf 12684992669) (lf 7231952413996934955016) (lf 12684992669) (lf 12684992669)) (node (lf 9003074085041038983332) (lf 1107993268392083524) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522861)) (node (node (lf 10847144912193109417990) (lf 1062934733606715404) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874249) (lf 8560117990604973473806) (lf 57729796874249) (lf 57729796874249)) (lf 13503584177088541540398) (lf 3244399))) (node (node (node (lf 9740205143286557491204) (lf 9298023790048298139676) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16174686381) (lf 1071947981182058534) (lf 16174686381) (lf 16174686381)) (node (lf 122610110881943) (lf 747687703466000420) (lf 122610110881943) (lf 122610110881943)) (lf 7986913337)) (node (node (lf 7748434236364146507923) (lf 138553498501216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 17181139014) (lf 4362543157) (lf 4362543157)) (node (lf 8523604055) (lf 91264834388006) (lf 8523604055) (lf 8523604055)) (lf 3326211)) (node (node (lf 84122774184073) (lf 698139315229851656) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 1107960283043332104) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 135247849717830) (lf 16577781927) (lf 16577781927)) (lf 3391803)) (node (node (lf 1417261) (lf 1062934733740933134) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 7969732111551181389844) (lf 59928820162629) (lf 59928820162629)) (lf 62129856946281) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 95667712540696) (lf 1204359) (lf 1204359)) (node (lf 8707655931444491223180) (lf 1130538756333289492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130856783528078) (lf 9076843000750429503508) (lf 130856783528078) (lf 130856783528078)) (lf 141303419347177)) (node (node (lf 42333143932939) (lf 112161729380396) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702591025331) (lf 1130534360165761072) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564384921) (lf 8560118002699601379364) (lf 14564384921) (lf 14564384921)) (lf 14020088513050675347516)) (node (node (lf 10537312389) (lf 117659958689846) (lf 10537312389) (lf 10537312389)) (node (lf 2056381) (lf 1130534363923857512) (lf 2056381) (lf 2056381)) (node (lf 1594336947366314084) (lf 8781695110963702595632) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3293455)) (node (node (lf 1946329101) (lf 1130533257969762312) (lf 1946329101) (lf 1946329101)) (node (lf 112713432342661) (lf 8707601870102859120652) (lf 112713432342661) (lf 112713432342661)) (node (lf 68726792478797) (lf 9076861052532334362712) (lf 68726792478797) (lf 68726792478797)) (lf 3457357))) (node (node (node (lf 11074084997) (lf 117657945423896) (lf 11074084997) (lf 11074084997)) (node (lf 131403519221927) (lf 882795697320525860) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 828744799506333718) (lf 14430134419) (lf 14430134419)) (lf 16980549861)) (node (node (lf 112711552966797) (lf 112162266251316) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772698647) (lf 1130538758749208632) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056415) (lf 1071946878650204196) (lf 2056415) (lf 2056415)) (lf 141304358887615)) (node (node (lf 118209782145171) (lf 139651667968076) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074909) (lf 1130538762775740532) (lf 4094074909) (lf 4094074909)) (node (lf 7852564517) (lf 1098979471933440056) (lf 7852564517) (lf 7852564517)) (lf 3227941)) (node (node (lf 1315079681447600132) (lf 1130500272888872972) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 57729796874311) (lf 7231862345302922264590) (lf 57729796874311) (lf 57729796874311)) (lf 139104127590573) (lf 3195235))) (node (node (node (lf 2617434119) (lf 117658213859356) (lf 2617434119) (lf 2617434119)) (node (lf 1369129474381430828) (lf 792724804284579878) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 990910679371776148) (lf 1098960780235767830) (lf 990910679371776148) (lf 990910679371776148)) (lf 140204310421687)) (node (node (lf 11879440521) (lf 138551351017536) (lf 11879440521) (lf 11879440521)) (node (lf 7010591510958326464662) (lf 10402529350) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305037) (lf 1153040262869221412) (lf 15101305037) (lf 15101305037)) (lf 1157564759124345024)) (node (node (lf 31337759301641) (lf 8855337975369133785142) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592303) (lf 882780298453483528) (lf 4362592303) (lf 4362592303)) (node (lf 7047274567) (lf 1098986069003206724) (lf 7047274567) (lf 7047274567)) (lf 3244337)) (node (node (lf 126456052433063) (lf 1098963530625744908) (lf 126456052433063) (lf 126456052433063)) (node (lf 128106595131529) (lf 1044913185855422478) (lf 128106595131529) (lf 128106595131529)) (lf 140203907735783) (lf 3375473))) (node (node (node (lf 1188989885655097348) (lf 1409068) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 3691421747) (lf 1130538757541249062) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 8781397866791225835556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7852597337)) (node (node (lf 10182728842672787832836) (lf 139654889193596) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115288719541) (lf 138004279394384) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827031) (lf 828759093828583472) (lf 1827031) (lf 1827031)) (lf 3482023)) (node (node (lf 119309428007063) (lf 747682759421771784) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115557171377) (lf 9076861008551869251592) (lf 106115557171377) (lf 106115557171377)) (node (lf 13282160193960349040712) (lf 1108004263508508742) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408193)) (node (node (lf 59926403915789) (lf 1130494775867523092) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 8560117993903508357140) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129856913457) (lf 3473789)))) (node (node (node (node (lf 872488965) (lf 109961363914776) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 85222218055702) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 6493992586751244533782) (lf 62127843418185) (lf 62127843418185)) (lf 1153054011731837160)) (node (node (lf 9887797121270128132100) (lf 138550008840236) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101716973625493) (lf 140754334122032) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272217) (lf 882795692287361060) (lf 15101272217) (lf 15101272217)) (lf 141304224719085)) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 1130538761970434152) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 882806687403638840) (lf 1925351) (lf 1925351)) (lf 3277077)) (node (node (lf 990878240020267148) (lf 1107970729612066824) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026932878649892996) (lf 792710504929165324) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 68726792233005) (lf 9076861061328427384936) (lf 68726792233005) (lf 68726792233005)) (lf 3211601))) (node (node (node (lf 13221601413) (lf 7379508360984463310872) (lf 13221601413) (lf 13221601413)) (node (lf 131404458746023) (lf 90170356006948) (lf 131404458746023) (lf 131404458746023)) (node (lf 16443400389) (lf 882787995034877974) (lf 16443400389) (lf 16443400389)) (lf 2023543)) (node (node (lf 148435076464646) (lf 139650057355316) (lf 148435076464646) (lf 148435076464646)) (node (lf 93694038668630720082395158) (lf 107762542051396) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728667) (lf 972867685371740196) (lf 1728667) (lf 1728667)) (lf 9408965512754617893054)) (node (node (lf 963870386017198226) (lf 131956428636256) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389107741) (lf 8707529810309797806088) (lf 8389107741) (lf 8389107741)) (node (lf 15638241477) (lf 9003074058645175894072) (lf 15638241477) (lf 15638241477)) (lf 3211559)) (node (node (lf 98967590576260) (lf 1130511268005314572) (lf 98967590576260) (lf 98967590576260)) (node (lf 57729259986953) (lf 8560027918612425900046) (lf 57729259986953) (lf 57729259986953)) (lf 8855504637150434525356) (lf 3211625))) (node (node (node (lf 10134560903) (lf 139648446742556) (lf 10134560903) (lf 10134560903)) (node (lf 1369155863667154988) (lf 91269867552806) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1098999269854576788) (lf 8707908120375079010326) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 1144050111280365782)) (node (node (lf 11812323468) (lf 117661435084876) (lf 11812323468) (lf 11812323468)) (node (lf 9076653869361651826838) (lf 138004279394374) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2072797) (lf 9076843009546522525732) (lf 2072797) (lf 2072797)) (lf 1157563658807279808)) (node (node (lf 3825410069) (lf 9298077853035035983936) (lf 3825410069) (lf 3825410069)) (node (lf 8523341871) (lf 9076680864566774104072) (lf 8523341871) (lf 8523341871)) (node (lf 7986798663) (lf 9003056050843736145988) (lf 7986798663) (lf 7986798663)) (lf 3391797)) (node (node (lf 3154485291) (lf 140754333827084) (lf 3154485291) (lf 3154485291)) (node (lf 127556839309448) (lf 9076861011850404134926) (lf 127556839309448) (lf 127556839309448)) (lf 16175194287) (lf 3506545))) (node (node (node (lf 13490004101) (lf 1572928) (lf 13490004101) (lf 13490004101)) (node (lf 12282388627) (lf 882802294390292528) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 792723699739787300) (lf 1777753) (lf 1777753)) (lf 1693418338862825560)) (node (node (lf 99516071190675) (lf 112161729380396) (lf 99516071190675) (lf 99516071190675)) (node (lf 105565532897460) (lf 138005084799056) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510338129) (lf 882802289357127728) (lf 6510338129) (lf 6510338129)) (lf 3211529)) (node (node (lf 119309428007049) (lf 1130504670667014152) (lf 119309428007049) (lf 119309428007049)) (node (lf 9445602264933595545776) (lf 6051207673089068548108) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1080992019110461640) (lf 1108015258624950342) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178821)) (node (node (lf 130304007577771) (lf 882790749048438804) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629957) (lf 81369229738004) (lf 130306960629957) (lf 130306960629957)) (lf 62129722499121) (lf 3383707))))) (node (node (node (node (node (lf 90119) (lf 3539327) (lf 90119) (lf 90119)) (node (lf 103915728511117) (lf 137998642053140) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062970472097464460) (lf 1044916484390387732) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 13577312604388730732592)) (node (node (lf 9597722763) (lf 1966192) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864357) (lf 138000521101360) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973401625) (lf 9002803831672416895012) (lf 5973401625) (lf 5973401625)) (lf 1040507)) (node (node (lf 86321931657349) (lf 123156980039726) (lf 86321931657349) (lf 86321931657349)) (node (lf 516147) (lf 1130533263338471512) (lf 516147) (lf 516147)) (node (lf 141302345474265) (lf 1062946276331012144) (lf 141302345474265) (lf 141302345474265)) (lf 3195149)) (node (node (lf 972878684850651272) (lf 85221278613512) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1613893) (lf 6493992581253686394892) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 1099005860212703312) (lf 7449976939) (lf 7449976939)) (lf 3162439))) (node (node (node (lf 2483134469) (lf 138548666662936) (lf 2483134469) (lf 2483134469)) (node (lf 61026049810471) (lf 1062934734277804054) (lf 61026049810471) (lf 61026049810471)) (node (lf 1513271052884082760) (lf 7969732112650693017622) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 16577880243)) (node (node (lf 10537246853) (lf 112161863598126) (lf 10537246853) (lf 10537246853)) (node (lf 6936804533563976614036) (lf 138001057972280) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827037) (lf 9002893903664964468772) (lf 1827037) (lf 1827037)) (lf 2089087)) (node (node (lf 84023517546404981246148614) (lf 131954818023496) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056347) (lf 1108015261108060268) (lf 2056347) (lf 2056347)) (node (lf 7315726437) (lf 1044936275599605816) (lf 7315726437) (lf 7315726437)) (lf 3391773)) (node (node (lf 6509797401) (lf 1130484879725854732) (lf 6509797401) (lf 6509797401)) (node (lf 1468229559387742214) (lf 1062926485121794060) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 139104127639725) (lf 3375457))) (node (node (node (lf 1006706695) (lf 1277980) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651726) (lf 1062939682415673380) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16443449541) (lf 1044917583901933590) (lf 16443449541) (lf 16443449541)) (lf 7986798679)) (node (node (lf 11745222791) (lf 131953610063926) (lf 11745222791) (lf 11745222791)) (node (lf 105015777091751) (lf 1062957274601717828) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321741) (lf 1107975676206120996) (lf 6510321741) (lf 6510321741)) (lf 141304358904001)) (node (node (lf 1677910037) (lf 7527172396562072010796) (lf 1677910037) (lf 1677910037)) (node (lf 12685058221) (lf 7231916385199915925512) (lf 12685058221) (lf 12685058221)) (node (lf 16443547845) (lf 1044942872669372484) (lf 16443547845) (lf 16443547845)) (lf 3391789)) (node (node (lf 1324087980348203014) (lf 972862741059141644) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 57729259970569) (lf 1153011674090078222) (lf 57729259970569) (lf 57729259970569)) (lf 69826572574767) (lf 3244397))) (node (node (node (lf 747680011046158471) (lf 123155772080156) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 16174686383) (lf 1130531060959739942) (lf 16174686383) (lf 16174686383)) (node (lf 52232641372183) (lf 6789149506826970382372) (lf 52232641372183) (lf 52232641372183)) (lf 9372058511608756486326)) (node (node (lf 10134659219) (lf 138552827412566) (lf 10134659219) (lf 10134659219)) (node (lf 4362543159) (lf 138005084799046) (lf 4362543159) (lf 4362543159)) (node (lf 1826911) (lf 828753596270444582) (lf 1826911) (lf 1826911)) (lf 3227907)) (node (node (lf 5972893705) (lf 129752774959212) (lf 5972893705) (lf 5972893705)) (node (lf 17114325175) (lf 1044909887320621064) (lf 17114325175) (lf 17114325175)) (node (lf 15638257831) (lf 129749620490310) (lf 15638257831) (lf 15638257831)) (lf 3178809)) (node (node (lf 11745452171) (lf 85221681184782) (lf 11745452171) (lf 11745452171)) (node (lf 1925323) (lf 7231862348601457147924) (lf 1925323) (lf 1925323)) (lf 17114718383) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 7895909108658213191704) (lf 1138821) (lf 1138821)) (node (lf 130304812884109) (lf 1062934734143586324) (lf 130304812884109) (lf 130304812884109)) (node (lf 15973728458) (lf 8707836061681529323540) (lf 15973728458) (lf 15973728458)) (lf 141303419363561)) (node (node (lf 13624270987) (lf 98967589650476) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 1130531061630828592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691792317210438467608) (lf 828752496087728164) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2056427)) (node (node (lf 10268876933) (lf 123157382692916) (lf 10268876933) (lf 10268876933)) (node (lf 1548467) (lf 1062977065811017832) (lf 1548467) (lf 1548467)) (node (lf 140752589652184) (lf 8560262124484747264048) (lf 140752589652184) (lf 140752589652184)) (lf 3211535)) (node (node (lf 1269907) (lf 1044920334828765192) (lf 1269907) (lf 1269907)) (node (lf 1459221259681832964) (lf 738667310071709708) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 9224444023324234301610) (lf 140753326932048) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293511))) (node (node (node (lf 4630814725) (lf 105563317338136) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221931) (lf 792723704772952100) (lf 131403519221931) (lf 131403519221931)) (node (lf 1761491) (lf 9076536757075279380502) (lf 1761491) (lf 1761491)) (lf 16980549875)) (node (node (lf 13758603405) (lf 139649654702126) (lf 13758603405) (lf 13758603405)) (node (lf 9002857884217955877012) (lf 1130533261190987832) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810587) (lf 972867685371658276) (lf 1810587) (lf 1810587)) (lf 141304358953199)) (node (node (lf 100615582834823) (lf 123158993305676) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575901) (lf 1108016360619688046) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 1044936275599687736) (lf 7315693637) (lf 7315693637)) (lf 3277089)) (node (node (lf 158336117375000) (lf 747682759690207244) (lf 158336117375000) (lf 158336117375000)) (node (lf 57729259987013) (lf 6125057700878335901710) (lf 57729259987013) (lf 57729259987013)) (lf 139104396091565) (lf 3490145))) (node (node (node (lf 1543626759) (lf 100066027552796) (lf 1543626759) (lf 1543626759)) (node (lf 62125695688749) (lf 1130537657895387172) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443482261) (lf 972859988790345750) (lf 16443482261) (lf 16443482261)) (lf 65428660084791)) (node (node (lf 11745222791) (lf 117660629778496) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 1130537660042870852) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241755165) (lf 8781623046772594769956) (lf 6241755165) (lf 6241755165)) (lf 141304224555201)) (node (node (lf 1677910025) (lf 7896026217641687826484) (lf 1677910025) (lf 1677910025)) (node (lf 16980091053) (lf 828737102924939272) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 1044942872669454404) (lf 1892455) (lf 1892455)) (lf 3457327)) (node (node (lf 100617059360903) (lf 1130533258238197772) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745161) (lf 882783596988366862) (lf 57730333745161) (lf 57730333745161)) (lf 140203907735787) (lf 3285391))) (node (node (node (lf 1188989884648439812) (lf 7527172387765978988572) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16174817457) (lf 1130534359494672422) (lf 16174817457) (lf 16174817457)) (node (lf 135804250415255) (lf 7969741127546529169444) (lf 135804250415255) (lf 135804250415255)) (lf 7986815065)) (node (node (lf 1220629) (lf 139653010145376) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 17181925446) (lf 3825639449) (lf 3825639449)) (node (lf 15101321431) (lf 1044926379994955814) (lf 15101321431) (lf 15101321431)) (lf 3350935)) (node (node (lf 101715094462613) (lf 698140414741495816) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543153) (lf 8707836055084459556872) (lf 4362543153) (lf 4362543153)) (node (lf 1108016365787996326) (lf 1044953867785797702) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3473723)) (node (node (lf 26941055082509) (lf 140754333843470) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 8560027921910960783380) (lf 44535388872717) (lf 44535388872717)) (lf 62129856946257) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 98966247473176) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486540) (lf 140754333892628) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15973728398) (lf 9076861015148939018260) (lf 15973728398) (lf 15973728398)) (lf 132507057856689)) (node (node (lf 42334217805837) (lf 117659287601196) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447589) (lf 1098975076504469552) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622509769) (lf 8707691955289546227748) (lf 123709622509769) (lf 123709622509769)) (lf 14020088513050675216444)) (node (node (lf 12147990677) (lf 139650191573046) (lf 12147990677) (lf 12147990677)) (node (lf 1564851) (lf 1099005862830047336) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 8781713125362212110384) (lf 1892581) (lf 1892581)) (lf 3326223)) (node (node (lf 85837127663780156267462668) (lf 1071941932593037320) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13490495621) (lf 8781388846397831544844) (lf 13490495621) (lf 13490495621)) (node (lf 68727060930637) (lf 1153051261475323992) (lf 68727060930637) (lf 68727060930637)) (lf 3490125))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (node (lf 96218744414351) (lf 1130511269615927332) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564352197) (lf 828744800177422358) (lf 14564352197) (lf 14564352197)) (lf 139104664461493)) (node (node (lf 7527046286980775231620) (lf 117659824472116) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424767508519) (lf 140754334187576) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826971) (lf 1098968476817080356) (lf 1826971) (lf 1826971)) (lf 9445881521099734106334)) (node (node (lf 118209782145159) (lf 123159664394326) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107765) (lf 140754334679156) (lf 8389107765) (lf 8389107765)) (node (lf 6778560549) (lf 1107986671322398776) (lf 6778560549) (lf 6778560549)) (lf 3309861)) (node (node (lf 1315106069726666756) (lf 828747552983023628) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 44535120453641) (lf 738668408912248846) (lf 44535120453641) (lf 44535120453641)) (lf 139104127393965) (lf 3309923))) (node (node (node (lf 4764917767) (lf 123155772080156) (lf 4764917767) (lf 4764917767)) (node (lf 1369155862660497452) (lf 1130500274633703462) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1098999269854691476) (lf 1107967979624726550) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 140204310323415)) (node (node (lf 11879424137) (lf 139650862661696) (lf 11879424137) (lf 11879424137)) (node (lf 9076653869361651925158) (lf 16844980294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 8707908128071660404772) (lf 16980386013) (lf 16980386013)) (lf 1157564759124213952)) (node (node (lf 48929945346057) (lf 8855401025763917086774) (lf 48929945346057) (lf 48929945346057)) (node (lf 8523358271) (lf 882780299124572168) (lf 8523358271) (lf 8523358271)) (node (lf 7047274535) (lf 1107993268392165444) (lf 7047274535) (lf 7047274535)) (lf 3309873)) (node (node (lf 126455515504774) (lf 1130537656284774412) (lf 126455515504774) (lf 126455515504774)) (node (lf 128107668906121) (lf 1098956382189174798) (lf 128107668906121) (lf 128107668906121)) (lf 16175194343) (lf 3408241))) (node (node (node (lf 10268778631) (lf 1425454) (lf 10268778631) (lf 10268778631)) (node (lf 12282405043) (lf 140754334040102) (lf 12282405043) (lf 12282405043)) (node (lf 1108004270019068054) (lf 6789194542823244169252) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 7852597305)) (node (node (lf 10182836929063844724740) (lf 95669054717996) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107974297) (lf 129752774836304) (lf 101717107974297) (lf 101717107974297)) (node (lf 17114587351) (lf 8560118009296671146032) (lf 17114587351) (lf 17114587351)) (lf 3514795)) (node (node (lf 101715094446217) (lf 1130494775062216712) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197728441) (lf 6051171644292049518604) (lf 141300197728441) (lf 141300197728441)) (node (lf 132506789404873) (lf 1062977062656868422) (lf 132506789404873) (lf 132506789404873)) (lf 3473729)) (node (node (lf 90673421238059478307651596) (lf 792718756500865044) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 882786895523250196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856716849) (lf 3506557)))) (node (node (node (node (lf 1409359877) (lf 112160387203096) (lf 1409359877) (lf 1409359877)) (node (lf 26941189349415) (lf 137998776188950) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192781) (lf 6789140491931134230550) (lf 62128917192781) (lf 62128917192781)) (lf 1085498367919587504)) (node (node (lf 9887797121271134789636) (lf 139649520484396) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 134702591025317) (lf 1130511270958104632) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564270233) (lf 7969876235535350530084) (lf 14564270233) (lf 14564270233)) (lf 9445872513900345131196)) (node (node (lf 47832447000599) (lf 138551351017536) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466523) (lf 140754334580840) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 8560172056890246201400) (lf 1990887) (lf 1990887)) (lf 3162391)) (node (node (lf 990895282651873428) (lf 1130538755527983112) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1468229559387750471) (lf 792710505600253964) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 110016382146554406048989228) (lf 9076870070726705397868) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3244369))) (node (node (node (lf 11074183301) (lf 7527082313574408159256) (lf 11074183301) (lf 11074183301)) (node (lf 131403384938639) (lf 137999715794980) (lf 131403384938639) (lf 131403384938639)) (node (lf 14161584277) (lf 882787995705966614) (lf 14161584277) (lf 14161584277)) (lf 8523800691)) (node (node (lf 1215997189164187654) (lf 105565330604086) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 93696104730989123407855654) (lf 138001863278660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056395) (lf 1044925280483409956) (lf 2056395) (lf 2056395)) (lf 141304359002353)) (node (node (lf 7896026202252887867526) (lf 139654083887216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559221) (lf 8707538817509052563464) (lf 12953559221) (lf 12953559221)) (node (lf 15638241445) (lf 9076861034940148318264) (lf 15638241445) (lf 15638241445)) (lf 3227943)) (node (node (lf 125356406571173) (lf 85221546967052) (lf 125356406571173) (lf 125356406571173)) (node (lf 48933703852101) (lf 8707601871202370748430) (lf 48933703852101) (lf 48933703852101)) (lf 9298240007368015970476) (lf 3228009))) (node (node (node (lf 11208302727) (lf 94568469331996) (lf 11208302727) (lf 11208302727)) (node (lf 106114751783085) (lf 137999849930790) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 9076843001849941131286) (lf 1761367) (lf 1761367)) (lf 1144050111280365750)) (node (node (lf 11812323464) (lf 131955086458956) (lf 11812323464) (lf 11812323464)) (node (lf 9076653868811560468630) (lf 129752774836294) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810589) (lf 1153049058962374692) (lf 1810589) (lf 1810589)) (lf 3162371)) (node (node (lf 5972893717) (lf 8855355999663247949896) (lf 5972893717) (lf 5972893717)) (node (lf 12953575607) (lf 74772159971336) (lf 12953575607) (lf 12953575607)) (node (lf 7986798631) (lf 9076843027138708570180) (lf 7986798631) (lf 7986798631)) (lf 3424565)) (node (node (lf 7181033515) (lf 738675560569667598) (lf 7181033515) (lf 7181033515)) (node (lf 127557845983368) (lf 6051207677487115059220) (lf 127557845983368) (lf 127557845983368)) (lf 17114718443) (lf 3252619))) (node (node (node (lf 13490135177) (lf 1638472) (lf 13490135177) (lf 13490135177)) (node (lf 16308953267) (lf 1130511270421233712) (lf 16308953267) (lf 16308953267)) (node (lf 53332287348809) (lf 7969786163542802956324) (lf 53332287348809) (lf 53332287348809)) (lf 1693418338862694456)) (node (node (lf 10268876947) (lf 123156845821996) (lf 10268876947) (lf 10268876947)) (node (lf 864792845495992472) (lf 138005219033168) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510321745) (lf 8707746005082144538672) (lf 6510321745) (lf 6510321745)) (lf 3227913)) (node (node (lf 828746454143238280) (lf 882790748243132424) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151800) (lf 7231799293808627335180) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108541542600) (lf 1044953867785797712) (lf 128108541542600) (lf 128108541542600)) (lf 3195205)) (node (node (lf 95119232770189) (lf 1130511268542185492) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 1044916484390305812) (lf 121509793800333) (lf 121509793800333)) (lf 62129454063665) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p25964 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c162ae846107493c0e11a8e169d073b8c7414f01885e11ea103c2b3060507ee10381fb06513bfe39c8cc49dfb37943c44efb8452330a77cc1cd1dc73b8c3a24ef78ee61e4275ec151056a048c75e81ca9deb0de46644ef38f4a1d0a778c14502fa05dc65e8beb08c6039476a4eef8dc21df2741c1cb1d7e07241598cc7043a15a43578e8d0a4314842f4446d80ca31b4656856100ba2d0c1dd804502ce3a0a235c46d08d6130a776ce450f753bae0328c6d195a15840308bb9000208840e487450ee61e441d2845f08c204f4774c2d1198d3b9e11181c89dcb14cc1c74ee38ee61e441d14479851203da23bc477096211e223ac49508e93b8631185470a453b7e00480bc9dbb015c1d784691db73b4476981269db3049c00280709d7f0aec75f4ed78cf619d464882a119893b561d281251da70ac43c64ed18aba11a41d24ecf8f4a1c02766c17305bb017404042db85b60c5c16e4ecb8a7615fa727c69d1c9e16e2764c73f1d8f1f7c3884ec58022003409c4ec3801a04ea760ce7100e13afe2ab805503953af63a082b18f9e1c92156c2b1061e0ab275dc4f508e13ae626984ef0a113ade08584df08ad3ad6278850a9be713e42ec86b682830da46f9413d8282005409e4eb3807606f2758c3e308213abe073811a9d5b134c2e1c49b0a1116fe2e185190b7d1dee3fa87498fb61d223a6c77b0e993aae26f819c887f10fc2614ea98b1217a2753c6230c753a963118ea38a8e18ea750c4d30a113a7e073813a9d37145c28c85e89d2f063474d47c38ee61f0a3a3ce970e8d3a762a187ee9d37137c0d04e9989ea130a332c68b0d121b5a330c6610a3e1992686cd0b1a1a17b46844e978fe21ffa74ac1031d153a4e2b681da8a1f129c255840e8a1b143c253850c9d2313647194771900e0c2c3bd87709d1f0b0440087658fca1d92746c5690d5e197a745c4df1b4d3a2632f865d05a611ca743c18d03413a160f180189d070e8c72a80729cb3013472c4e81856e072a73fc36106f539f602680211cb139ee37d86e18dc21e1c1d14629886218a273cc561074539de02c83a49ceb15ac29146eb8e861bac3c783a69ce7072c738cdb50df539461db8e509cdf0f542bc4e6d89e21042735c56b1cd3017c0eb4e678102016c06e4e6580de1cce3998e638fd61bf23aac7df0ea939862ba81c91cbf36d43dd4e5d8fd21d42728c3fd1ca201ba72dce450f3539661d18e5780de39563c38e518fd21bea71ccafd0cd22bfa71ac3cd076a2612509c1e104811ace559828514250ff639d87870396192c1d243f98a82182c34e85b91c720ff42dd83f91c6a1b5435984470a1138d636484471c690fe6200869d0a82182c36e86d306c60d0434583f9064609a41bd82111ca2010c0e14e538ac615ea728c341053e0de41084e4f888637fa71fc00b0e621fa436f4e398a82182c34e85b91c7e38e2726c35506e1392e3f987e38cfe1bce37987e29c930cc434a469389921a4a723c7311c8b1fa43c34e43895e130420246ef8dde1e12720c2b712251a5634286949c7f1504305869d0b7202c42dd4e3d80b61042349c6850d2538ee34283370d2938e626d8dfe9c6f14ac1e0838c87f31a7430583f907fa111c71a86b3087a130a71ac6d31c6713c42844e31850a14b401581b89c5f18e43504e2d89b60e4c2024e2b8d1613dc32d86b89c5318d431785229c4f1a1c32186a89c4b0cec2ce86989c470d8c35d46a389c21a8a710c6890d421a8c31185410a451b9601a8549070b0a7c0e14383870a0c341c146e380161b943714e1f9b5a1e9a6e9c25f1ba538761b486bc9c3714b40db4e19859a076223ac42f08e9385e2b381d69c2b09fc1944e1389b6101a708ce111a5a34bc3378d369c2338446bf86731b11384633d86711b01383e073813e8d7b1a2c35e4e0d80860062705c4db098538263f5871a9c0f1eec3e5c7e90f9538162a580430739380e3d287829c031fac39947398c46198a118c6ef0e7102460c88090845b08c411683288f471f3c3d14dff87c610126fec56d03b137ee07381389bf30d340cf4df7822a040c00c410f81fe043c00c419f89be067a6fac4db08a9377e0c68dde9be71a2c27c85e70d7537c61a183809bdf1e04384c7df0e1137b61a283809bd706346ee4de98f9e1c723e3c7df0f8d379e34486a29bcb1fac3bf47278e4e1ea26f1c7f10e8d37866d787a89baf06346eb4ddf89c637761a181a09bb71e0c3d28736816b138c05a4dd789ca375a6ecc77f0fd61ef26ebc35103411fee31683370d2d1fbe2c485ba8fb31f6430245838ebe1f943f945818b02145c2c146f78dee1fda378c7ef0b321bc43eb86068fb31fec3fe87d48deb1bd43ec4dc5867237126eacdad0fd9374e1a0837a9b970cd46e54dd185f636aa6e7c433003137360f082169b771a146dd4dcb8d0a134431686968e4f1fc43934dc99b7e0dc23aec7f10eb9371e2cc81f69b8b13442cc86989b8709dc0f083470651370634282ed0c5a0dc434a8dbf9b5e1dd26dec3490212369a6ddc4d10d2d36e608881869b6f1cc46dac7e90e751de640383710df31be43bc47b38dc21ecc28a474f8fb61d3a6d9c0e7003136c621784569b5f1fc43f74dad8ffa1fea6d5c33f06f51ca61a38212816b063405a834d03411bde37b87289b530d44272819f831a042c0cf4da7831a067a6d2c3e7081d) (q (ReplayFast.packedGroup 6 0x1645c78029089e0c0414080f905423cdc66283a51dfa3b9207cc56100b22e3c0148beb032a03e438e87cf0f1a0e9422f813c889f01641688ef7198e088c7828cc30f121fac3bf8ee5198a332429d860f1ca503d665f8f07168632b412c87b507aa32747888b8f005201f403f83d7197a28f4612805708c620342b083a50f121e343f587cf0efe1c6c3928ee5198a03d45f582a106020c14159812701c6046c2278ddc81eb00a4072819501e920366568cbd184a118c65f8c6d0ace0764167880c9e2332b412c87b500fe0f5464e83d7197a035c0688c7d1772014c7888c6d0ac208847b38c251e8e3bdc18082811f4237ec5f54fa180a600b47728cc51f420e943c4878b0fd61f7c38d871101ee002405d4fa188be118466385650e713bde2b082b305a2073466387451dee3c127a3cbb900a63d1a7b3c05308c60e9476a878b00121f7c38880ba9e2332f465685671c32076461282cf08c6203623b88208f6b1ed46128171010200cc018880c8f6b1ed4636856100b23c445c78f67010200cc406cbeb171e28f40ca8eab10193d9e0be8177197a2fac23180e5004a06541d287890fd61c6c07a4f1180623bc404047b58b02159c70c81d90afe3b2c61282cf0a4a14e46628057198e3304310855d1da21e243f587b51e22332212ccc9104b23d9c7d04fa38c1233027d0c145010200cc7cfc15d17d53d9e1eb816919793d2677983a48eb33ca474082b31ece331a12ccc9104b214943ac83d707aa32f464e852f1e9233027cec05901ae03545c78bb9010a08a41d18f6b817e3b1c3c54f498ce6332466386151f0d1d66648857f0ace15946368cc7056e3dac796425999221d6412c8c251ed60f5464e83d7197a2e3c7a48c7d1f3719e43398cc9198a331c7ccc61b1f1f14ec7c3c5650af53d2633c867319923314663853b0c4615947a4857b0a461e0c2f586150b0a1e9466087c903e60fcc2cf4f6b9f1e01ec4184f638cda33127a4c029071d09666488cad023a015c12c8c6d0ac20ad479683d7197a118c7b583a49e77159479d4f2d8b023d246488c7d06de244c7c689188ba70c741204259995a015c3ac8b8f1922159c7c481d903ae3274159825907ae32f42318f871e5a2faa0f4c57b0a4607a42e982469e5b0f5c65e8f89193a159c5c78679198a332429d844f0af63cb430a8c7d1982102c0f983f311fa078410a42599f123274014856703ae08742c0857f0bd614e466083f3071a1e0c3be87a50fd21d5c3c38f6318fa07cc1b782588eb31d646564f418efe1fac02c8f409f2719b46634759806232443ac8c6d00b215847c98c251f1e0f5c65e86730cf2331c6648cc50aca14ec2bd85eb0c36183c63e8cc306de088c7cbc1c904b6397672e873a9f1f3b347c78cbd198e19e42b28ecb19893e5618882409f2731b42b0805919220ad479487450ee61e441d28463197a3e461eb887e9f1b0d7c16a830f06f51d66018856703b21d6461282d3198e3e3c1eb8f8c9f1f3b347c6c67319791d662b381d7043a015c43f83d7197a118c33c8cc9198a14ec2bd8f2d18fa0dbc2f5825b0eb21dcc3c883a50ab23e2e78d8cc29f13159c798c3d51e613e1e01680e5071e049c3be8f858fd21c7a7c1c2b503950ffe01e83fe9ebb11242258f5d19393e0614c83049eff11bc168813c8fa31f4410e85ca9efb3c147798e809ef70f8c20a4f798b0e167a7bbc61119853dd62bd85810a7a0f6a7b9c45f0cc13dc67a485809edf08cc70b4f6d85763b447b5cf291de73bcc3c743ff88020e721fdc3ff07f6130a7b4c071003e2faa7b3c46f027d3d962b082b305a23ca4612874508c61dcc3c883a49e4301c437e87eb0efe3c827b1cf031ec3330c7afc55907453cce7998cc09ebb14cc6624f5b809a3c127acc6170af53d5e2888e589eab059c0394f5182ae01247a84f5382ae157476c4f5180463d3e7728e6300d93d360b38cbc9e97111c6624f498c36332276cc04d08c60e943c3878d0fd21f3c37d87251db13bd677a83029e8f1dfc3f58f409e8b0a847a1c15b17d53d063c48e789e1b3c340364f3f8a7215ea79ec04b1d03157c7404f3b8ce6331a03ac5890b7901ce039800100e93ce616781d89e6f117c2318c251c1f05bc7074f358ac23962799c61519913cc629e857e9e5f032c06f4e639cc61dfa790c023071d3c1e65f8cad1e0e32fc0268f1d00de1c043d287431e420acc7948c6d0ace1c0c3b987911e5e30947688cc71e6215646618cc90d5e183c2bd851b0742117c32e4f319e3a3962797c04d1e3a01bc38087a50e863c841598f2918da3c7c663855d1cb13c4628a860f1e213cb62b3861b0af53ca62b081ca9e43013478e806f0e061dcc3c88f211e513cae2b38e189e5339e46364f2799863c963578cc89e4711241c78c9c9e43159c0ec4f1f8ace0b4c0ec4f1d8046007c5f58f1588923272739c155056a39cc0394f07995a013465e8f0719223c5463685671c32076461282cf02ae331c0398e551e093c5665e8f1519593c6e3078cc89e2f08840e44f07809a05ac339867900e633246638cc50e061c042b286230ee61e943c887431e2e31b478c82d31e0e309278cc6631d1a117c661855907493c5e2b081cb074a0acc22f86629e2b01340b38f0e9e271e3c77981c89e23161c6614f0f80e63c363818f0b8ee61e4473c4f09995a32f4783c4630741) (ReplayFast.packedGroup 6 0x1174292853d0a72327466087d11772203611080c08013002409147d181a22e3c01483f30721117607c8c6d00b2324461287b50e8a1dcc3c8856108ba1ede6638469074d117607c8c6d00b2324463e8c250f6a1cec3f4875101ea0ea465f85650af211745dc82210ed717ac38dc36f04b5117607a83a9197e15942bc80f918da01646488c7d184a1ed439d87e90ea207ec5a1840b8bd603445c7836f04b6097411181f31f46330a0fdc0f5075232fc1d88c9d0a7a15fc2b281fb198d03e665f8567029632f407c80531772032c0eb414b81ea32fc1dd83ad16863e2464e40f9997e03d41d48f71192232fc22e8cbf0ace324407a83a90816309465f8567192203d41d480f916863e242bf85811d96327429c8cc519821c6c040803300622fac1568b8f05120fcc0a581a1107d1c6e662851b18fa32440bc8beb055a0dbc14488b307061b1c24a865c81f3324407c80f488bb1174663871b0a763d8a38dccbf0ace03d42edc3a90afd11e63fe876b061507ee0fd8c9088bb3c7c65f440b998e3b2c7b141fb888e3d8a0d0c4db081503e61d88f1d02aa327403586fd0fd61c6c224844717d63314072847881eb03d40228cbf195a03e40d0805d00be309463685611de207ec22e8cbd08c60e943c687cf0e4a054c09482b31de911761eb880d0b0107ee02f8c6d00b62ee463e82210ac20174612804503f632f41bac1531ecd07ee63e8bb9184a08842b08ef107ae160440e814717d607ec0e682b305760c041818cc7053215942bf851b0cbe0a4e1b186c7070107ee39e873f0fd61f7c3bf87110176000c77e41a1997e03d45a1845d1e9a32fc07a80f916860a4c6368cad0ac2176c3e88ddd18fa11740308045001a0054009815b17d6112c6628ef516863c742b08a3f147a0acc16482d1058a331c3108ec105ea0dd408d8329088a3d7477e81a10f0607ec3d287b70e8614540e68585043a07aa760c5611df22ee451f8a3d043a08a4661861104e207ec06d4ddd80c22ee40228f170e761fa437d806f1e3a3bac65e445d8fa201845dc85db195a0a4c6368561168603e4022845d197a377463e8ec10f0e1fa437d8cbd168632b40368023193a14f466483790c360c0c7298efb1ded3b0665e8cad1e0a3d7c6638cc30aca18447ba4ddd80c22ee40228eeb1d823c5a22ec45d19591f465a18c25029e0a4c6128cad18da158402287d1197a118c1d287870fd21bec41ec07316851f465a18f1d052632b463680451e191c7e311865c8bb705146568b4301f201142ed8175026204bc0b78cbd17d6007c03687030ee61e447828f5f198e330c79286608bb732b41498c6d1686011461285db168632b42b08cbd08c60e943c387e90df6051403945db828a117678e8f0c85272d0c07c804500ca018c22e8065184a1f4465e8063177203e42b38cad008a118c0ab8a3f147a1c7c2ed800317d620f4180830303aa0a4c14c8361043a0ca411c8cc31ed63d7a41ec2b3059e3d4c66347d180ca30940a780f91e3a01946128567195a011438fca3f147a01b438187730f223b447af8cc719860b3c180830303aa0cfc1b0823906520a4c13d8beb0cc6117c2ed445d984a159c5a18cad08ba3dd46128b4308ba32f40a287d101bd176e00f8edb00d911760a285671e3a01b43818edb0ee6117c2348791198e3d7c1678cc30cc619840ea851b0bb615ea07cccad01f2017c63685611922017461280450e3e017c02e83d718da324422e8c248e3f32f4231883c81f33244656804516861c7c07c8cbd1e1231b46ee8c2508da32f26eec4631bb93c266568b430e3e03e465e8065184a118c648816b008a3c240028ed50ab23c2c6614f09995a2d0c38f80f9197a01946128c9102d6011403687030ee61e447844f0b8ace3c6c7ba40f99922011407c806518da3c740b28f0c81f33c746488045184a3c2c07c8c6c9e17055478540f9992230940aa8f1d008a01b437e80f90fd61dfc77e4f078a72162430485bc9dfb3d7479140f9808a1bf438187eb0ee61dfc3c880f907a232741c78edf8a220e8a76dc7030ee61e441d040f98ace3b2c07c471f995a011438f806518da2d0c0a28f0e9db311a415c8eda8e3f32b438f81848fa317ac78384630ace3d643088cc1198615642c38ed9074a0acc3c781d50f4a1f4238fc04519222d0c6128efd18da018c5dc8567028a3c7403686fb0fd21c3438f8f1100c62ee402282b31dbe048a788c1d5043a0302785c0711ce21ed2783c53d0a7632747a88cc49dfb15847394ddd8ac220f67a487b5856a3ca212cc05904b23ca2254c16d0101117615a8f2c88b31164254845c8e3b01647be42599e161d1207ccbeb192233141568289107903d66568f07168632fc12c80f50e3a30947958c6d0f6a0f5c1ea8cbd193a158402c8145147a01f40af8beb01ce03e41d287890fd61dfc77e8b8f00523b9466282a11d5e0c1426f8ddc9dfb016406b80d118fa2ee41108ef702711ed638e8c25028a3cac63680810022158402c87b5074a1e3c3d287431dd20acc7624ee980b23ca2406c5611f3a3dda3dac45f02751c7638e83d702a632f238ec145010200cc227c14717d503e622f84611dd204fa07accbf1e0e2d0c65682590f6a0f5464e83d7197a01fc7888b8f005203d47958c6d0ac203e463e80d51f3a330c2b186110af614ec6628f471dc903e67958c6d0ac2))) (q (q (ReplayFast.packedGroup 6 0x197276dcf1d00e13b066488b43009a1e0c3b9870302ca01ca740c6a70cc1397611a8f609bbb03d433b8efe8f071e4407a846d8aaa0e8a09fcb43027e11b422f8783195932fe65f80f48f0703d41e781678aaa01341d281670f05058e00f816300e10336066801888db03d45a1813f079e11f42b88cad07be15540268ddd0f9a03d41e7892308c2331c2318c2505a211b479b47cd97d6058c3e64e1d88c60e926eec0f5027e32fe33d8c90907f14ac1c7483b8aae3c5a221c671198d096e29585510bea15d209fccbd04b6324409f8c6d195a2d0c2218c25107e3d0c2218c2504b6324409f8c6d195a2d0c02680f5077a112441d8c9d004601ba41fc0f5077a01cc41dc04d01ea0ef42aa86fb0fd20ff43abc1fb198d110e6568b43029e20ea12dcb43195a110c07a857104b60f7407a86b18cee3d2a12dc0f5077a0594418413f995a110c5a1804d01ea0ef42aa86b1192204fc22f83a50f1e1e943ab883f184a019416681d90606074c2b5836d043a330c2fa825a907f03d4656855516860ef4026813f08be0e940a787828dd715b479c413f8d6232446568b430dd604fc61246eb9686053c3588c91195a110c5a1804d01ea0ef43c18ed1198e15b4167830106061ce4331833f0c4e1bac15746b1995a2d0c3588c2502ca013407a83bd0f0619dc3388cc5198e3324311856d05a63c62358c04d01ea0ef42aa81550f99110e5a1804d01ea0ef42aa81450f9910e612580f50ae228fc51e86770ce233146638cc90c4615b432e86b10d5e330c2fa89270c3e150429184390886162c261413f90760b340ba8065027d20ee02680f5077a15543e6c783074504fe09f80e71e851c063e087a50e0201ba3e2c5410b121a742dc47c38e061f0c2ba47b78f861c0a3dac5e71c391e0e07a83bd0f0e1fa437d80728e7717ec2ba46eb81ea0ef42248f5d193a11760118f208883112c662414d81ca0534093443b82ee117220bc43b0985102e26d845681f318442be40f581f201146568cbf08162d0c02e805f00b630946368bb90ac203d42b185651986331c11484690576105a07ac0f5075232fc2058b430dd616046568f31193a0eb465e817d0e7631f4220826f040d1cee2058b43197e03d465683a90afe14e4660858101f2016c5dc805f18da01147c5859f844215842cf87d30ee61c5c06046eb995a03e42058b4300be31b42b0805d184a011465f8c910f6a1d143b987910dd615943db46eb81f20114656840b16860174612805f18da324415a844118fa1ed43a287730fa6016c5dc82210ac21baa220ccad01f2102c5a1805f18da158402d8bb9008a03d41d48cbf0b0217ac308861719863304114858708820732375c0f5075232fc2c0857f0a7233047c5859f8b0e17c42e5440b81f2011465680f5197e0eec1d88cbd193a3c742248beb0816153c2b3856318da330c2cf873b18f9105e37581cc88270f8c26142559e06052e20984b3082d03e665680f5075232fc07c8255197a0eec1d6814b1686327463680371e6201642b080810aca05140b88177198e30945f5846101ca0aec093876b8e4a1f3c3c683a684ab167c12a4741817e1c363f4870c8b3f32fc07a83a91ee10e463ef87cc84ab03d41d48cbf18fa09540be85810bb602042f58beb002200dc0188c9d171e0e442a785670ac615946368cc3198e088c2cf8059184a1d040e6873d0fd61f14799876783e614bc1f98f788e830acc09c459f80ae039415d8469039a1d043e78725028e049a1c8c0f5075232fc2c085eb0afe149429c8cc103e60fcc1c887830f4a1f242cf85871f15095663e80f5197e2d0c02683b11e3a32742248beb04aa153c2b3856318da330c39dc22303921cec3f486fb0eb3056c035425584aa2d0a3a8ce5d04ad07ee0ba8f7e81f332b465f8c9103f632f47cd8c91197a32fc79d80f5075232fc65e83ad193a14f42bc80f918da158402c8c9118fa0dbc2f58f9704463e2a0fdccad01ea0ea465f8f7103f5176e0bc845d80660202220c5cb0e8a1dcc3e9440b995a095665f80f50762327429e85da83f703e4636856100b2324465f8c7d03f62d0c22e840b0a7233042208bb90442072439e873b0e7e1fac3f487df0efe1d44388825507222fac07380330c4b006404180be872314f464e8525005a0e4212ac36f04aa166c12d4441997e102c29c8cc10a7a327407c81fb168611740b98c6d192231f431280e70066110400c80d10e7a020c5c787eb005207cc1f987070139189665f840b0a76331429e845d03f62d0c64880f507523e4c0b9846f0942134c22d84330275102e07c81fb168611740b98c6d192231f42b0805901ea0ea465f840b177208840e487450e761dcc3f487910ea21dac2bc8565074e117c09e813b01d20b5c1af836506de20ec74f8f9e881707ec5a1845d02e628fc51e840b01ce00cc00c808f1d3e1114235444180b21d62205c0f903f62d0c22e817318da324463e805901ea0ea465f8beb0882189466382b71d021cec3f487510ece102c2bc836f02ba147c2b182f3198619b414082231992331431d825b0d3a17c4660462582e6159423785790942134c41f86230c4a116a41fc65d10171b143e8c4f30a1511065f58c91147a111c66282ad08820344144819d171e05740ca880a88bb03e40fd8b4318da324463e8059197e30943da873d0e7e1fac3ef877f0e22) (ReplayFast.packedGroup 6 0x2eba09fc31d06320b5a09ac301067e0c0a07accad03f601646368053177204fc14a805d089e03d406280cb03a604d400c40f581ea1104227813f0ae200dc24983d8889f172465681fb00b231b414a813d059a113a220c5c9195a07ec02c8c6d027e0a5402e844119220b3476280808b9332b40fd805918da0a5409f8171089f110464844398e1a1df2165c081058b004409d421b8a82393a10ac2150622086a14ac1fb184a015c65642378e4a1f3c389422f878a20fa0fdc0f5195a0b2c0fd83b9075e32f464e8447198a19dc3348757192107ee1658439028a32b409f80f5089e32440fd8cbd0cde19d46638cc519923be416886230b9231b20fdc44f19220b2c21c814501ea32b42aa813f147e28f43c38e0f17d60a5463e86b1193a00b40fd8cc70cd208dc6648cc518da0de4181830505920b1414d832901ae03547ce8b8f1772330c0ca80850c2608bc2c6827107f207b466080991cba0ff638586ef07190a56165844f1922383c5f5878701ea32b42aa8711198e19a46648cc5088e3274016823718da1f341fe8cc30fd21df43dd838d0e7615d41f58cc10bd61f1211bc2cb089e324409f80f50cd23314664805d0872051451f8a3d059a0c0c18081d303b20dcc1bb82950ad608da388c787089e324416580f5195a155409f8ef908de0b4463686610f9a3c9a227c2cb087203d4656855505d211046368ee31e51110607a867b1bba32f2165c439184a113c21c8145195a03d43a28c7d088232f477d82ca888303d433d8ed719223b6466442cb8e8a31f409f8c250872051407a8cad0aaa28fc51e871118da11046488f6d198e33241bc8efd06060c1413b82cb06523e7466185690c261abc2c6822f0bd11c463a28c7d027e3b4c3c587df01ae03543888e8c8e8b32b407a874507720ebc78a8cbc8e8b309407a8ef118da1d14294852b1d8233123a2ccad01ea10e42aa87830ee61d14794811f074a1e3c3d287c11d063322778c13f01ea3bc46488ef9198e19a43378cc5089632f2778c0f50cf6110465e4ed3995a3b4c7788c909dff129c6e1c4ab08210ffe2a183fe85870d946e1423d80be39ac2b58239047a0b0a77ec3771f013bc609f8ef9198e10e40a280f5195a15541d28ed108be2d0c612478781ea14a42958787198910e6656813f01ea10e47788cbd077219ec33786751922331c6628cc902ee3be43118c6d1eca172277dc3af1e293be602f86ea9de310e409f817910213a0e07a85550f9a15d466185eb1d053bae3b987449db30de41824e0f827e03d402e844b198a19a466382d108de383a220c0f50cee1102769c0f50ce2331c33b8cc50c4633242aa83a508be37f47b04ddd8ce2331c2b6846f05a63772746cbb9171e3a0604280bc85870764161832888871e2c3ef8711017910e607a8cad0aaa04fc5f58439088631b476c83b90cde19d46638cc51992188c74085c902e23bc46124e8181ea0ee42aa82b305a23094231814d1da60e922e4c0f51d1a330c2e48c7d0fa70de418145c98aaa17d411187cd0392144c3a287730f221f4c1d28e810b913b6e0ca809a9db310e409f8cbd02fa2042740c45f1d013b561f184069cbb04fc1f980d7171d37f62b48eea8f9b088c2fa8e608d6300dc1e98ecc8a4316246d24443887203d409f805f0dd6331c3e6813f0872017c65680f502fa110c1d483af010200dc64e4443827e10e402f86eb198e2fac07a8cad0aaa110c61280e508d23b52221c0f5027e017c3758cc70cd233140be8a3f147a0b340e981d906020c0c2b5833f052a0d8411bc329046e052a21cc521192203d46568439075e1ac464e4439992203d46568555087230942218c6d0ce2331c77181cb056611bc09f81730279110e09f8439184a03d402e8c9108861dfe1698dfc887332445f58cad027e039476c8cc70efe31b402f8439195a15b40ec81d7056639743c687cf1df110e65f580e5192204fc07a877f18da10e441883d3193a3b74663856d1db607643e782b31df31c94091443997d632443bf8c6d093e324463e849508713bb677685748eff03d40ba86770e7a33143f584470efe327477bc52b005a0e3a76ec2b91db93b6e07a85550f1a0e8a65fc4b908f52d0e166813c907b15b40ea47cd8cde32f239cc3e3081d059e0ec81d7058608b209fcb4301ea04fc1de8cac827f1ce422f813f197a2d0c07a816719591ce641e813f197a2d0c07a866f0cea331c6628cc90c461ce46368557009632fc61282d11d1a330c6568ef51772018470787cc997f03d43378cc70cea331439c8c6d0096055c65f816300e22fac0118ec188a2327265fc0f50e7231b42ab87030ee61e4470e8cac8e7315b41678738907b04fc290ccbf19791136290865c887f113421f4787888e32720bac5571f0504fe5a18cad009a3b0407a855502ea117c1d287870fd21bec77b878f0f4a1d0c09f8c7d1db611bc41e8cc70cd2331466483791df631b40e582b31e8a0bfa77bc14502f63da20baccad1d823be461281751dee331c5a1804d01ea155409f8c7d0cd2332466283791df631b41fe87e90df620f40ad844b17d53bee16683029df33bdc6638cad1d822d0c0268ed108d21e1c3f486fb029e01c441a801f02f62faa77bccad1db607ec7604ef59ebe08a47894edb995a30945a1814f1db539ee2aa8e7a9db72d0c02687830ee61c0c76d4eeb8d5e)) (q (ReplayFast.packedGroup 6 0x3e3443e49618ad6076400c827d01d91fa60d6803101ea1fec29e839d09b6052c66385631d96115a2bcc2db1dbd06b60a282c501ea15e44b08179035a1fa45bb8bb517560fbc0ca8eff033a37fc43747e98af225843f4817911b3052c77f8cc70ac63b2c22d47e981ea0b142bc896102f205140be81ad16fa013c5ef88d917262e345bc8b890aaa03941d18edd0fd21e2c3c68b99170a3b1c158805f0182048c10e82b31d25236607a857912c20b140a28179035a2df45ef83ef1dfe37fc46c4bdf809e2e2c6508c9b010a155422183a296fb2df46118c2117be021401483ef00a6026c38287091c8a1e0476941ad8c4a3c640278f1b07562e2c5f38085004a065405e870f0e261c1c397809b083606b278dc04f19362e34785802907de021404d87050e1a02f278ccc230756308278ac4b908093c2625985089ddf00a46e985551ddd3c0e02f8c6c92c33c540bb80f50af22fb4162814b0fe2258403b80dd18da3c0c7844f158af23b02789c46308ca32e2788c76d0f0115e62bc887e9e1f0e742a384569e172e340ca8be897bf2df40ca8bde97233a045c84961983e323c4b08c929e073c0c15a8cbd184d3c2660d8c6b18de2586280846312c13c0e49282591be714046574dbb9b7637ca30dc61b0b01388e0a585631e6115e671180370a7a0e7426d814b0ac615e43048ed49dfb03e40a54efb991e0ecc6494ee3984e0ecc6114e23858a03d4711805f1dc6393a711c0f501ba3bec5de8e2302fa111c5d9867717853bee16280f518fa3b8a77bc3e501213bd651c8a3b09853bce61483b518453b8e3fd817d1ca205e40a28ee3076a014c6148b9318e22fbc15a80e5010a009409182b100153b7e43d888b10f2220c3288ede9de319c45d94ee38ff632c472884470cee32da76fc2e519313b666f2838a9daf0fbc1c64ebd80a62e146348ebd010a02f43878ec71bca1e2c769cedf07193b2602e813a8c4b2edc1d58bb4858b3b2402e82c50c4910e621c80bc9d93189401b803302e63b0677f8cc708a93af65c283ef18d13ae66ec8e5c9d57397c72e4e8d991a0fbc5c44dc79b8e32c41e08c9a993b014405e8ec70e7e072c77485571961319e72e852b005a1ef4438cde5071d1896312805d01ea21c40408ecd02e21fc46498c8f0a020ecc4b0846119321bbc64e8c6690e33b344384e8997ca1d5a41dc05110753a0e2ab81c89cf328fc12c4e5d8a5615d2728cc95076a323a727cbbd076a2eda717ce2b177217fc66483ab07fe3282715cc7b076a3202438c62500ba03d43fd8871010205c45d98c93192a323c63b80530a02389e2aa85ff07462f9672d842a90e31fc407a87fb1dfe189402e808101ae05c40b68b8919262f940ce81950a0221c2712c1710101388e5dd83c917793866028822103923b240604e0f8bfe17dc66c4df3993219bc64a4ddd9de63ba26e9c3ef1c6d371e1da83ab1941371678987569b87150c1ce4dbb8ce619ec66e4cc98bfe17f466b4cc7896212e42084cc5920e1602648cbed0ff633140fd83b318fe2eec6378c911999331663d8c6b176e32cc1b7822100a217f47cb854f1e61330e0508018920f1b441c14863817e3b240e447fb8ff632bc1da8cca8c4b017407a80811d9a05b443180dd120e1bbc0a587f10ad6075c0ec821d0256330c5f68cbd177632bc66980530aba0e8c3c58ec70c49330e77f8019014a0fa41ce84110a8e12c422b490781ea052c3f88907197a2eec6378caf18fe330602987570ac208847894cbd8a022492656c60f0b0132763ab878b0eda10ac2f58580920f2fb41ff8907177631bc6578c7f199a014c648c56106de08842fe8f96920f14043fd83b30ac614f463d8c6b176e15f411085dd120d31f60a58c6d846a30962b581d690c7017406b808102da3b3407a814b0fe23bfc0ce886301f214f429d845897db2fb465783ab193d2fb61df83b31935218e6128bed1722332c6578195076a218a612c5010ff624925f5c67119112ee663d85ff19612e3e2788eb0947f0acc09e4a3d9bd2002a3fec5390af11fee1e483b319611fc671984f11b85157e2af8e508fd715b4744459f80a2167a3f4c5571d791f362ab87cc8e77149c39d444d8ad211323f2c5591de90fe62c483f88fbf0cec6e340f98ac603e23b3c5f10ecd1f6e0258f168f9f01647b647b98d0a38923d8c6891c5d1ebe2768e268d371a1434d41978316065a355c6870d551aa634386a88f4b1a146e2479f8d0a1fea34bc6850d2d1a6634286988d5b1a1c3564797878a3bda3cac7b10f5d1dce3d887968ddb1dcc37647178ee61c5a381c7730e051e3e3d2878e8e2b1e9438a47938fb61e523afc7e50ebd1ba63f886e88edf1fc43c947618ffa1d82397c7cf0e5d1db63ef879e8e5b1f7c39647078fd61c1a36fc7e90dbd14563dc851486171dbc18546e98eda0c2a005c6e900151b9e373800a8dbf1b7c00546ed8dda002a3e2c18d1d551ed60298f5e8f0f124475c478387763d6a314c68d0c511dfe3458df28eaf016473c46a38d121a8a3a2c3611ba51c963458e228e23019470c40ed831e03b235bc68b0d6d1ae634586b88d771a2c35d419b831a066a0cec18d0339068e0c681a28b1f1a3c2c746a18d121a8234fc6890d3d1a9634486a48e170cf46dd46ef80ca1dfa2e4c4f90f69113e0328f2a8883018c7b7429586ce38aa0fdc05300b2) (ReplayFast.packedGroup 6 0x30b407c83a90eae1e2c76387d307ae0f5440687570f223bac63f8c790a0210941f68c83039a123c60e41cd8ac2014c0e68229013632123e9c0f90752081c66080f90752081c3ab878b1d8e1e246f2807500a632043e98c7f07a631e429583a91b8d1f4e03a8c8101f20ea410380f50eae1e2c3b6847d0a020f64212842b07d617ac2fc85f31906321464585430b1216e434e8675190d0ff62978085005207cc1fe809c88730884028808500520fbc05f870f1bca0e342888862840f31ac61680f901ea081c1eb8df3195e30ac07c8c2d040e0f5c1ea805d1d3e3b02103c07501f20ea407a8bef186232c463d8bb917ce397472f883a839b28fc0e6409b8ac614e4304857a80eb01d45d780f9075203d404d8bbb07ae0f4c5de8bb7176a035c5c441fb8ce219dc5e28bc30af22f1a04dc075175e03e407a8501176e07ec04d8bb3040e10e45d6848f88c6054c41044398a020ea406b8b7708722ef41ea8bb507de109221cc09b176619bc5e287d3178d081e2b083a9028a05c45d68463091d026e33d86790ce62ef45e18bc51f322f1a03ac0f501f201d404d8c6b07aa31a41d480d7170a00a475e409b80a203e403a83d70752026c3ab878b1d8e236461680f9075203d404d807507aa035c28087570f223bac3c5876d1d8e1584028842508560fac2f584390fe20fbc1f68b950a72394c2bd8b970a3a08a42de81cd04d2081a3f8c051171602141f880bf194608a429c8e53194910e63f88e8d07de0fb421c47f1991a140433c86730856329c65485eb1f1d10e65ca86730a723e1c5cc409b81f201d41ea83d7075203d46578c9b1be630b403c80d7171a02141f7809b1d3e30aa0bac837185d04ee658867b191d01d607c80f502ea04ec3f8805300ea31c463783d318d210e406b8b8480eb014c07a80f907521d5c3c4878b1bca3b1c46c83d31722328406080bd172608a4001807519b12e4607c83d307521d5c3c58ec70f1237940298dd317212f7e1f68e369723308406b8bde91b3035c5c847f182ea03e46188c6b00a232c407a843901ae2e32376cf11084d04ee0ba80f9075203d43f880d70dda014c46c813b18e23bbc5c2413b81f2014c1d487570f121e2c3c88de51d8e04ec6e9c52b1b8f02f4001838e91b3236463783d318d1236602980d707521d5c3c58ec711b20f4c7408b8a8ddb31ac61887f100ba01443768cb09863374c65747f1875205cc0b88ccb18de324c33b80510ce2334466a8cd30af2333c3f28cae82eb30b423e81750916121c3f8893682eb03d423e817497273a045c941758a0205d2616c07f01f12fbe658866f0cea371c65c47d385a21f4a212c7571cb6109204dcb8d00523c2c04d8def07152e265c48b768873021421c86248ddb388c5c6413b80ba035c5c9808502763a7c0718bef004a1bb2216c76d085930ae23e8c2302a605d241bcc2b186215e461641758fe220da02ac05502e9388e042862500521df436f80e3027537662788eac9ba70f4c64d4dc7996e32ec2bc814a993b20ec2ff8eaa98370e8c2f98eec97133d04312460d8f760826722875680eb0e2c1c783eb07da149466b82090c1a01d246cccaf1cf231ba460c5891dc11f2e72d84268e2f041407646258052374a2bcc6231bf910a608f88c0874f37641c440f981f221fa162c0530eae09560428442826b109c2ba83eb11b103e607c80f5026a09545d7805f0e2e189212ac2c5026a2eb42bc80f901ea01547278bb70c4a158429e8bed07d6167c2508581178a13ec2f58469074e396c214413581f204d43e5805f010200c412a80dc8f9704d402f80f901ea371c38bc0370101198e18682de826b03e409a8579058a03d425084fb09a61c5c1d587cb0cc62e247118c68971303d41d5856100a616047118c79044203045c48ec70f161cfc1d3811f03992fb601b8be98a7a0e723e5c0530b0217ac78c8c1b006e14f47988561073a167c2b183eb185e30ac21482290f3636d472287cb039a0e9c32885cc8e2f03e42bc81350942134c1628c2318d6198c63d8221009e16042f584a109f603d438b8b89028e2fa42248c9b07da32cc30a8cba971320545bec5dd0295198e30d8eb4826b03d45c482c501f238ac09a8e508c4f12cc285413581f203d42bc8dc7088e0b145f680d716fa02147798be7009e371c64e80bd05660aec763878b0e7e07241148135074e047c4084135996a32e42b48135060211243318627055d38ae7798c9182a220425f6c0f51c5638645f3c5570ac232c25c4cc6b076a31c25becb93076a2e32431c22110c515e607c80f516fa15e45dd83b3176d2df65f6803716f3017c040459f8aca15fa2bcc0f5058a1fec5f680370a7a0e741f58ee316f215e406e83ff16fa0ecc6378ccd0b3e333c2b1857e96fb013c07a8c6b1be632cc11087a18bfa1c5e06084290e2e1e825bcc0f51dfa1fea475c3431b4d2366292839c8f47309c2308c2e81f303e443f448f874a1e343d1848e8fd30ad412c40f981ea03e45f6817911b2371a2bccc7f076631ea0d6c5650e3d03e62bc817902ee06b407a87fb0a7a3bec1ff814b01f23e2464845799c461fa403b82c5029605f422382ad035a00c407a849d16f20e7428d851701ae38bc47585d90bba19740eb857891d723ac20d88de96f3052c1628cc701ea39440d680311d6213e406b80a51c560dbc4b085790cc2)))) (q (q (ReplayFast.packedGroup 6 0x75c0e182c30381081e2a581c2804b0354012820719e502664068c60804b03545ee82c51b1a035c5d483a11b2a095460b815f032a14040128d7d010a01443ab87890f163a243838ec70e5a17ac04c80bf036207b410e836d04e1109610181c0882f0de46d143a1858a095460b83a107a60f5c6b08d7d1b3a00b429582c087f30fbc49043a1858a21fa1bbc38f1ac10b166c683a9058a367430d8da2858b0ed46be42559afa0ddc6ca80d517ba014c06b8d8d17520e841628cf31e0609543da8d9e858b0ddc6ca8d8d074203545ee80d7058a2ea21d0c3ab073f11246b0437781aa2f741bb8c611afa014c02e80d71b1a2ea428083b3010a0e7c6798f031b3e1ed43c58ec70eda02fc215821d0be6385c6ce439f8766014c073816d00ba15843ab87911dd604e415981ca86ef363406a8bdd01ae2ea40428d7d009e0ecc231844307410b067a0838e85630efc6c642998cf63672141c6771b4108f6017838e83f7155c64e41db8dfa1bec7008db5037206dc0e481cb06660a0c0ee83590dd21d8c16041998ac201641118dc4826b15541da83a30f1639143b687bb0269053611f856b03b5049e11f8c2481f33ae431240e3888a105a03ac0571c390016002807501f20ea45db8c2d06ee2eb402b81fb1776118c1cf8ef9178a3b443c682b1029627844ef805f0ad63c0c11e81d9056605345d58033053203740a98199024e038c08d439f800a2edc1bb8bad03f62eec2318c2d1766056441a41fb81f201d40028c2d13c2277c1eb8bbd03f62ecc77c8bc50cd22f0c2e68bc683f7001407c814b07ae07ec5de4377985a00145db807500be03e407a86ef178a0ddc5dd83d7177a052c2b581d9059a3bc21bbc6ef178a0ea41bb8bbd089e19cc5d943778dde2f1423085010aba017c1bb856b03b20b345d9816910690dde5e085f317ca0e7a1bac2f906f50a6e1f585b884ff00a41f78237884e1e743cd8de51c8a3b4a0bac5ff0be6321209dc56d03ad04a622882a8824709fc31440c181da0062002c075000a3be409d805301f20ea409183d7089e03043c583a30742191c3d1846319a5030602f856703ae087476380c0824701d40028ef90276014c02f80f90752048c1e9814b0ad639ac0ec821d059a04a41d183a10aaa191c66e412980a61e243c58de51d8e203405f8c291842000c41f4123800a04ec029807501f20ea42128123199631fc2aa83a30f163b1c094821d044a39ac6674129901a309c0b88b428247109407a8075000a3be409d805301f20ea4280848f148a290c66e81230cd608f466d8cdf05360ddc03f830482471fc4640400581ea04ec03a805f01f20ea400283d70ace0f540eb81d9043a0acc10381230c7a1bbc0a585c5013604a464f8c7f184e333440683ed0bfa1c343cd84268253014c280812918ee323464b83ed0f4104a6029867902d205d4231880d046e04a2091c0f9075201d409d800507ae0f54103856701ea014c0a5809b0246327c6698c7f199a15741f685fd0f960e8a091c09b0a02048c64c8c77191a325c78283ed0bfa10b43c541238cf219cc6718ce50a76183c2bd40058276014c03a805f01f20ea41ba83d3084a144c64a8ca119020fe466e856d0dde075c0ec8c29043a0acc0a880c10e1e1c4c7638de505621e2c09183a3000a14441c743f981f20f4c65080f50276014c1d4855d0cda0e8c66d8cdf0f161db40a583f91992335c1f684268a27109407c807500be04ec1ba83d301ea0ea435385130b091a9e029855507461e2c763856d0dde075c10e880d0a2630722c2cbeb18ed0dd607a83a906ea16146dd85010ada1bbc0eb821d106e3254640836f0e5d0dd61258c6d06ea324c66587d30ce21ed4669878b0ada1bbc76386a686eb36ec2b686ef03ae087441b8cd9185215641ba48378aaa19ec1ba8c1e8a27014c2aa85ff07461e2c72283910f7639742ba8cab191a144c2948671106e329c65485791949161602980f507520f646498ccb18fe19c433b85550bfe334c6688cd5074615b477085790f1616146678391106d123e713848e90c712dc2608410906f08942e5472f9852054440681af0e5e1c4a3f8ccd91c1e2f943da47d398fe31b466746a783ae309c10e880c83d314742dc413b80ea03e41d480f50fa604ec61887f1070e14ac2b88a3914760f640f4817d1df232e43348cb7197617360a5823d05360ddc18241e98bfe323c3388677197232dc65d856d0c4615e432e81e91969022604481ea83d31a9c2a882250b9a381c2ba413b8fa6092c03a805f027632c42b381d703b20d94616883703d2323a41bc44f1df220da0f4c6790ce632dc65c853b0c4607a209dc0750ae204ec3378ef9197120de61181531e262082406c04f01811fc665883d7195d1f4e2128c7a891f19ec3378c771df23222212c075040f017c63e41cd8c4a0fbc3764075839a2ebc07a80f900ea081c5dd8bb707522ec41eb8bbd0bfe0f4c5da85610c1a3972103c0f501f20ea40e68baf00ea2ec45db82070a023a22103c5ff0bfa17dc5de8bbf01362f020e6c20700a603d403a80f907520734632842518e20f5c1ea8c6f18d21404247842b0f3a1e6c6f28e4507461ed42888c7501360e241f68c72891f03d42fe85f718e6026c63a442580a60ea42aa85ff07461e243c58de51d8e1db4215850118de0f4c6e98c68839b03d403a820700a6) (q (ReplayFast.packedGroup 6 0x36540b587410df610e40394741804a2dd411280470e811cfe2ad87da8e370a1c39f46ff817e34646cf8225004a2dd402387690dfe1d5438d85f71b191da60128b7500de01ac0b581611b2a305c22482c68ec714dc1c6473f8a6a06e2397c5371dad02fe2c280bf1752367c0128b751afa1c4e2ac801d1cb11b7e13b82d883630ea42c04179804a05945ba40bf9b1a367c0128b7502f234fc05f8cf308822f740d887131b2a05ac36f80728e2700945ba844117ba011c2b38d9f036a3584011806f0dbf1bec72287b51af906d629e83d10afd06c601281b116e902fe69f8d9f004a2dd4025855b01a62f7411481c90e7e1d0c7638ecf017e000c389806b07860f2c0b08d611b2a112460b41b1876e35f20bcc4170b0a367c0128b750362080c6708021036a33cc220844f17ba31846be816702f106d60128b750b0a06c41018ce1004207b46cf804b0ab601bc0128b750096008437e86fb1c0236d40da81cb05020acc17e41b18dbe1d8c0d8872f19e51d8e0128b75003600840e08ce08e5f367c0128b750e26034c5ee46df8b0a00945ba853f0dbd1cae29e8d608dbf338401086de8e27156c02582290e0b01bc73881c88dbf35f433ccd9f004a2dd430dc5591cb1183643886fc8b0b00945ba8445841635f221cc3cb1b190b1e6b083c31b1908b60128b7504170edc6c64179808e05e20d8c44f18c211046cf8d7d02ce2f740128b75008e36341db817882cf00940a78b74817702ec10181c11d66145c28c829102ce08b400981d503d60b1c19441798f6a395403640bb852e082a012cd7d036200c405d81791a7e05f401285550ac2367467983d716f100960d88031017605e469f817d004a346421c8d9d07ae03440408bdd00be38646794439804a3464222843900be016c6798bdd107636d43dd82371b1910e60d88031017605e469f817d010202ec1e98d8d0c36358211bc5ff076a15d20d8cd8d004a02ec0bc8d3f02fa06c401b83d31ccd06c60128d19175216146308d6100520fbc11b81b117ba0214027860d00be35f467983ab087118362c28c61175202ec0bc8d3f02fa009468c843b0102305c01a80e519c207bc36f8705013906c605d81791a7e05f42c28c61004a016c21d8081182e00d40a381b119c108de05d80251a320ea41eb8d7d1b3a015c2ff82368b0b2ea405d80251a321ac46b0858507520f5c6c68d9d07de18942ff86ec8b0b2ea405d86b11ac2009468c8ecd006a338410a81ef1b1a0b061f781a111f905e630680bb07ae19e45ee858505c2009468c8b29164e03740188ecd18c232440bc8e19182e33cc160856719c23b2c14286a7855a21e233cc0d11752016c05d860d07ae009468c85db182e19e40ca8ce1042a07bc142885f11f20d240cd46799752305c0ca860d05c202ec5948b27006a0b0429f848f038607046798c6105b60d1c15a819b10c118366ce860d1b19191e1048cf28c370f040128d190bfe03e45d48e5d0f7639141d1805301a22f72306c0251a3202ec33b8da1088e35842c283c10bfe03e45d480311cba1efc3aa860d19c215240e081ed06de0972306c585004a346405d86771b42111c6b083c10bfe39743de8e011c62112c60b45858b0a36742aa8d7c8b0b3634306858519e5183605d83d70a9e0b845948b2700be3e241608d610bb63b2c6708c17055a0a1448683ab1af916162b08d7c8a27009c0f781b68a2300b414281b8891f0f5c01a8ecc888b02ec29585291ac2111c6d043d98a92070a179c1111b61056609680ec817705646be8d95088a02ec6c6416980ba389205dcb27165202ec67082c119e614fc0b48d7d1b2a009468c85011d1217ac2fb857d0ac6367a160c03500be0b0a14cc53f038105a66c68d7d0532358403f8079075202ec67080351b2a009468c8b29164e0f64161853f19e6070c1608d3f19822f740688ba9034205a41f7883285830a646b083a901763384372829d1b42305c299802d05810a661ea81599b3a02ec6708d950cea368433d86e51a7d02ee6ca80251a32056405d80d11b1a2ea401381ef1afa0ecc14c83d51b3a14b42ff8e1b0aaa0ac670087bd0ae90a666ca80bb1b1a034401281b3042a34645d481ef1afa0ecc47d40bb9b1a2f740ac8d950a0202ec0298d7c817702ec15882991b390ac66ca80251a320f247138d7c853336545f684db1c6635f41d9892482db10bc74c40bb804a34641d483d51afa389c6ce4009809e1c347c28009017505666b08d95056236540ac816d00fe363414c8cbc82b305b40bb81588533134c22a84b10a1105b60b68c611b2a054c40841599b1a05b46308d951a7e05646b080251a320efc408807f06de140448c8925198a0a620d8cd61036634645d48215034207bc1f7883882db35846ca80251a3201742478511175203445ee8d8d077e14042898d3f06de05a42c2872b0ed206c40c9860d182e05b4179460d805e14dc1c782850b9b1e1411881b885e73abc6fd828105660bca2c2c02f0a6e21c2289c1711ac236546c683bf00ba144c679844f07b20202289c0251a3233046be41b186de05a40d84511804a3464017853703de06dc39b8e03071e0ac46ca448f836636540128d19006600c403d8c17175208540f7815f105511161d98d8c888718342ba420b841606f2216c43301d90e8623183b307490b1601a82148587159c29f825583b2) (ReplayFast.packedGroup 6 0x135c46c473389b21cca5eec0af03392ed626b8bb4978f13243cf479b8ffe36bc3cd4bc5868a379a5e1c343033d0dfe19f82fb06fd2f0603181d2977f025c0fb4bbd86c61b0c1bf4bbb86c2098c1bd4bb98212066a323c41f0c8d2ede2a281c0972b0d845ca4bb58d9e379a5d9c4cd0d311dc6343864504ea1dc43554bb1839e0c023e8c4d90fa12ebe26b86cf1d692eb6725870a8fa31b243e84bab89b23ad237bcb910dee065a5d4c3431d152e661fb84a50a050a3613a82e505192e5e0578dde84cb0d841328380972b098c6e84b9383ba093c0fb4b918b3a133434d4b8986a2379a5c2c4cd0f7123663658eb48b570fa446c45a58b5616942914b7780f603823f8c4ed0fe12dd6315870a9687190c594c3570d550dd61af8374907318b441c4b278a061e543f3439f9b5a0a4e275839e84d709ac14947db869a02b40cd80fb020e0b1c255807700323a143ed80d5012128fe26a850893bf02a44ef436983c2098406585e706d2091a4f0c5c70d59277e051801891b3031404848618a1a142427986d49077372434b483984ea1f4e19b87d2906f151c1ce41d58ad607523f4c34d0fd120d626b87329057073c06382408fe3190c35547e989b20b1a3edc0ad0336085c10881070fb315140e147d3851e1d7c3f986968f9710bc23947c3815a375a3cdc70b022218ac15547939e12101a3a7c4d30e67127471942bf89e2134c285421f843e0afa308c4d90c211cae3fb87950a051bfe2d8867f8162085a323c7d90d5918463688eb48b07160c14745858ffe36bc3cf455b855e0c741094513822e369a288c67f0de6200222ec26306c20e02222c361048d105e32886aa873f0d6c32286aa86ef372c316830b8fe61bcc34142f58fea1e4c1fb42c7815a3a1a161c35f05ea36aa151c03f03790a0e44d809710b106fe29f81be845f13646f5422b8a6e144a105c1610a221ccc03941cb80c236ca0e4c561039106c6732851282f315f4194414d80c6053205dc52d00421bf437d8e011b6a386c0dc8e830666077405d4167804239943c640bb8aae012c74181cb04ea0d64115874f061500966be816719c2000c05d812719e615842c280251cfa2dd20b3c02516ea11140b38d7c82c7007c0b18e63045d059e0128b7502ce305c00f80030176049c79a8cf282cf059c6ce8003036200945ba80bb024e33cc025803f0dfe34fc10580e705061bec0bc82a300e10a0e00180bb024e191a0b3c02516ea000c05d812719e6012c0b38283058e305c01f82a5053a36840e1852905850b1e0b380030176049c679802516ea012c1bb428382ce000c05d812719e600945ba804b1a7e0e7c15282828547008c00e8d611752021c7064167804a2dd40b381651a7d059e0128b7502ce0a740ad8c1682cf05140b38c610546156c60b42a3836202ec01f80e7054606f400c8e85010e085c20b8304836300945ba80bb00c231840a780bb00c235f40128b75036236741de820b0006049c67982c7004a2dd41de804b053a0e7e60b8377803e3c32163c02516ea02ec6be81b11b3a0ef40068003024e33cc02581c30a4a0b0e2a5845d1ac1082e00180bb024e33cc63087e91a7d06c629f80030e56394a093c063024d02ee0128b7504162f7402380bb1ac2008c03786fd1bca3b946d0838f017635840d88537054a3382105c02516ea0b1c05dc1b1017611246ca40bb836236341cf80bb004a3d545ba40bb8df639140d880bb19e636341cf820a84e3152c02181c0845b00ec0e0420b8eae35f20d8cc17036236740128b75017633cc16185570f3635f20d8c02516ea007c05d8cf317ba011c6be85610362346478b87431d9e082c03741b1804a2dd46be801f17ba011c116806f000618440d880030c221bf46f2802516ea007c13885250a7a0dda3d1c03f0dfd02ee05d802501bd1e862a5804304a90a8e01f82a3037a0d3475742a5807e152415281c28f37007c72c478d8a5a144a306c60d00dd1d061af8dd08e57183c6d146798eaa095a2c6c555077a0084296870c8afb16340f542719ca6000a05dc003046a15ac5ee86791b3a18440ea8d7d0afa02ec37e8e011ca6000c308802516ea149428c853f0a7617a46708da109f20d9c01081b703720a1c35c81ed1a7e0de4138457d804a2dd41d483b10e5615f233ccbdd004a2dd43c68679017700945ba80470e822ea405d8ce1004201ba05dc003046a15ac0128b7516522c9c101803b03ae070405d80650a9634fc6308d6102aa008c038478d804a2dd45ee8047004a2dd437d8e451afa0ef423647698a5a15442fa82b10a251d0600e804700dd1cfe00e85510be61c363e1806e8587009433c8b748007000c6ce802516ea0b0c33cc3cd1b19156e012815b16e90b0e6be8d8d004a2dd40268d9f0006367405f86790a5614a400f8d611b42114460b40bf8aa2306a001cd7d045a367c6be80bf1a32000c0cc8cf28007156c6b08d9f1afa15640128b7500062ca45938063058639f467042c380860b0a2adcd9f1afa15640128b75004639621cfc02516ea0f2c1e1839f1b2902662ad8ee6800702fc68c8d9f004a2dd45ee8225000634fc3a08db50e1a1cfc679844f01311d060018d3f0e8200945ba80470df616140374741804a2dd400d8021003e338460b86ff8a7e10e614e81c2800700945ba80bf1a32367c37f80030046007c6b08c170892))) (q (q (ReplayFast.packedGroup 6 0x2661118751013119e615a8904817302e443143cb878a21fa160c3b507822ae213fcc29024e218a0ddc78d036319e439a413987de06ea03ecc29027206c413f82c100fa1c1c26084b7095e12f44df8ef515b61e3439b8e030c4a0f2c55c407d84fe06c46148707079601f41da875987562b0a03ecc2700fa21fa1e5c18f03220f2a383c22b06260c8c1608211036214e43ac8f070c1239bc72143cb806e0062160c191031e0b040d8427f8362063c0c8827f058300d400c427f938606c409c83230626084407a81ef184e06340198c6f140907361d7887e83770eac014842704fe1e74003809d8e0e02720d8c139039a06c411584c1096e026c20741b1831e06444e4898f15e62b6c00e83b7009a250c0d881ef148638341e58ac2836327244c78af315b6250c02683b7003a13040c7818d095e06440d88a431c1a10141ee8ac310de251c00c803f0376282c4a980f1058106c602683b7003a06c24a1c04d076e00740c7819107de2b0c7068a4303633d5c0d842c1858201b2419c2110b7d1e5e0378e71013105ee0c7818d007e0a740bd811a8f07007401189ba8af7159c2bd4769804200744d542af809a395c3c141cd839a0abc4c383b513050abe15781cc8e0316341e383cd157916364c383c112fd0abe1e683bd15a9073609c81cd0b1a270c2ff82ae8b1b15c40c781910b1a383434ec3dd10fd163609c81cd0b1a130425b84af097a3bd40b387690096011c5718a5d024e279a311cab903b628d2157c18f032226fc1578555009a38344dd80230e0239722c6c01d18490abe4d589bf03b701342c641cd855e265c09c85f503b625fc4b481cd130d0e5602c87cc855f08ac4d0860b03b625fc4b48571027213042578987080a17fc1f783dd12bd076e4b4813904560c8c0c7831303223834108897103de1da44cb858903b6182c4d041db8a86063c0c885bd130e17fc4a48395003105be0b7856b0ad229ca0b7cb2f0ada29b20b1c04b00dd055e2c48e7482730abc5468833027219ec53c4139984e04e441982af151a08ac0ab8a550dd62a220abcc2f0036051417089650312155c0ab8a1902e205bc4bc89f7079e012c039816314fa010c33781db145d04e641982af151a063c311813905a22a22311cc2710660abc4a1415782ae0f3c1e28979006e29f20abc557185e11f41918313095e12f43378a9902ae15d42f58675152e2a6c2a086230d3a18ec08c829f08aa08441cd85be82af1ef43e08de51d9e1e5c4bc815700e52a263378a9892872a0400d8a19151a15541dc807500ae1e243c88de50e061e5c4bc815700d91e5e01b803314fa1e5c4fb4833855e2a346138833128625e41e68a84928700dc53e83c1150920ce1578a8d184e30bc00d8a89136613040c684af128600dc01a803314fa28bc4fb8a85080a18941f78785046206e47188a7902fa20cc078886492870abc5468c27185e006c5448979160a250c0374c2f8a5614b453e8043145d250e37e8e011bca006c1c78a7d0086250c5174c2b871e29f2582c04d1501250e0dc8449088e27dc1458a9682d701340b580708f630acc77442af84561d6429c82af0af51d6626084b70ac6103a204c3ab10fd0f2e03782c19db21bf2157c615153508ae1898323042e309c1158a9113660b0453e83cb008601044d98a91145e07d44fb83130646085c26084af063e101c54283f1088e2a5c157828b12850f2e01b8979151210241e58a848813010c51781f5072e23ea160c22b13662a44613852f07e60b040fa8409145d1cbe2a4845a881300d44bc840907622a02204c03f13ee00d44bc801b071a1e043c287090e06102403680071db5102601f89f7006a056c4bc42c1895e13041c38409045626cc54883130646085c615422b985e309c1158993006a0c4c19182170eb22b1c4e687b105822bda115cc2f06260c8c10b8c270eb22b1c4e6801b04562c3c56f83c7184908ae5638b05158e08ac523853f18d21bec722872f15be1d5c53485670af617ac13f8af698d301bc397c04d15bd08ae11587371c062c143978af6960b0f0c57b47598036010c01b80410f62291c4c98a0f072e2c1400d8adf009a1d62035c049029201aa582c6fd1c0206dc29a8b23088e2c1456f83bb11f50216042809c985f0c4c1918217184e30a463580e118d207cc0c68037006630bc4fe8c6f832a217a617c4af098200dc2048c2e98d3006c4b48037006a00cc4dd87b1135631bc4e4856318d231c41eb8eca98e312bc25e845498df386c39b8e0317be270a386c04d0bf6149c1de85550e1931ae03480e098d312bc25e845a87fb0fcc1fe47c98f92380c1c64c619c021d4a618c2cd1d8930be0f98c2a985b089412b4c2b87e623f247bc22311ed30a626084b7081d1ec661487b1139930a60f781f3148d1b861d486e0984f063c0c88018984b155472c42b18562386a3d8c1f1135516a626e834b0f61168e2d185a90a452fae24a8bea883313d465f8418984713ac46b4b679a9e2d9c1d88d64984303240a54c1f889210125c8c3510d410bd626682f517212e262728b8897cb13945f24bef865a09345f74be7815e306a124c4e517cd091612483190489306e08587c497730d245dc4c178196177413382468f73131c39587b897df07740fb4beb821611525f3c10917c91b060578dd68a17135c27986c10a152f961a88da691b3) (ReplayFast.packedGroup 6 0x2c0214cc28b01ed08ae0258e8282f7136c1f1816c829b063c0c8814c82df0a2c0dc40bf80b202fa0b3cde5118101f60178870808f011c43140618a560f143e64047808e059c0b7898300fa262c030896f00c625d42b0804512f2000c4c383b303320e843e789970f22267477585690392087443789a082df01f40238167131603844c3816f12fe0efc1ed887e82df063c0c8803d0031059e431805b0531026e29b809a82930f0443f407d808e000c0a4816f00fa03841ff858d10fd01f60b781490006059c03e83ff10fe0b0456a83af157905be0b78047131e052400184c1096e38f403e83ff045621fa0a4c17b0536052204dc02f0135100602c87e48537130425b820d81a210420bdc16f008e03844c789830aaa0ea4001818f031a06441ee803d0802006405b8045089207b4106896d12e200ac213416f8006130425b816f0c12103a0b7c04702f60f5c1e88979053605bc2b18f3f00050a6e00185390af505ee0bd8580841700bc29b81b682f7000c3048c2882df260c4c3899712fe25d41d5819881370e346ed81b6808f011c614407583522022023c003013601a40018075008e0ea41ff8701008e01d400183a907fe2b0c1e18af2829b00ec00c4047808e01d40a6869c82cb008c306414d8006063c0c68191007a10041ff80b703da08345218021029a299400c8adb008a018c032806f13d6289437e86fb1c0239140db87b51da214d45898b1b02de1ff20a6c02100d2012c03786fd1c0206dc29a8b17088e0f7a023c07500d2000c614829b008e006c0118021003e05ec0c68191016e083451a89f107fe11241ef4047808e309456a4047841612bc37e806f00e6013402580470092279c52e8a1d029a0b340b28aa0895f380434e8069000613040c684b7095e12f40c8840107fe02dc1ef844703da083470d8ef5149a01342aa852900de1edc11b469d80d21a72105c0030b1202a4055820a8c4717fc0ed420b807600e401e86230dfa01bc039804d009601240a28ab9140228e452e8a1d0a56082c6188aa08c47000c700870713fa188c51a85eb0a5a06e42de828b0a822b32383cde5107d0a6e001818d03222a04026829b00de1bf46f28e010e0e1c4c05b803d185e30aa389c3eb08022a1471b8a7c8e0f000c0f6820d1c3628ba14dc18d03220a6a213ce1b1c8e0e8a14dc01b0046008453e8a2f0802083405b417b90fe10041ee407580fa218c03180750e0e05ec4d78a5d0e2629b20bdc07d10c6018c03a870702f60a6c3c1801d003e26cc4df89d1134a0e54294845113a90a6e2ab807d008a01bc37d8db51d060a6c1118e5915010a6e2ab8e5915c505ee03e8045151a27245328b13003a1e5a03ac07d10c6018c383807515b62724532801d1e6901d6431870700fa0184022817b0e863b3c3c7806f0f06007400f89bf13522694224855500ea271a0bdc86302f61c1c3b480030b1201f40308063008a0c4c25789050aaa39641d18783003a1e2c2a189b313861d643b685ff0ad221bc710829b084d24164318769000601f4030806314ba287475f8ae90ad221bc5764769818e01f23acc9c9135226bc4ec83bd0f9d05ee001860b00fa218c0308063008a01a45768759003a007c3b489c9135226bc4d283bd0aaa39cc4db817b07be21fa3acc07d10c6018c001860b15da24143ac8f3514c924162aa83bd1cb12306295838c90df1624357860b0bd11ff64608b168e0f1c1c1de8759876e2bca383cadb079a2b521d2c03b07491bae0218120845708ac57946178266060a220c6170ace1ff21d2c545041a070214cc0d101aa01f213fc0d5082108ae3ac8ada831300d40904167898212dc71e4149898212dc71e807c824308145db400380062bda05dc3b110fd000e26084b70006104205cc039016d025673281b6800702e45238095139a03444c98021031e064456f83b710fe02ec026806f14d21bec0318e45003200f401c8ac707ba283c29b820b155a113c51381270dd63b4400140bb8172291c04a89cd01a2264c01083b71e6902e604a89cd031e064413f8a69024202e47068ac715be218c068899300463cd205cc095139a00ec05c854b0292289c05d84251521052626084b70822016c4c981210292053c039414984fe29a40908942817302544e6803b098206342578191080602dc1018a91017602e451340bb95be048413f8a6900c233044f640b9812a273401d8ac7008a048413f811d017227b406889930e0e21fc1ee853f0176070a090c905075202544e6803b15be0ed41d58b0f158e0a640588bec8177008c3d1829f141e2c8c0a48f4e812b024c05c89ed12be02541158a68812b02ec4378993017227b426084af0126101c0c7818d032202547068ac707de219400c803f1291025600e804b00de1bec7228db50dfa13042578093080e06340308adf144e158477483a50242220442380950dc502ee4378993003a02e44b38189148e110458783cd0a5a254c534804b0e7e01bc0b380ba92a702e44f680930457018c115806318da30a2220c0b913da024c4a98a690882018c03e495392a6257e4378905920a264a4a9c86f1326012c00e894300dd21be05c89ed012621ba07cc3c101f125260ca8a0e870b0e140e1829d08ad250e37d8e450eae2b7a482c3b715bd21be02d80d504551d461db87128e0f29a45138adf155a2bdc2b083b71ce5)) (q (ReplayFast.packedGroup 6 0x19c459c4b918cde2c2a5bacb75076a0f0455d4b7595ae0ebc55f4b0b96162aa25afc67115d52cbe530805915ad2ca6347868d0a96148a591c73b0cee2c9258dc5550aae297a337c67b0cde2ad258bc66915652c2e3388b0a962714ac2948ace8ed315843b48db704152c3e02c8ae2960b07c40db4af780a208845714af398c20972576c34303352ba678a845a95c7155c7304adf89aa3ad256dc3e31c150f6614f83d88953017401984a895ab17dc04c4acd850a0a1c60c4ac78b62283a561c2b31b6a3ba255ec20304e11f262b08e768ecf0fcc01487c90ecd2ae61a18e969207166c48144d189a2140c6f0870a937f09d44df4381868a1b3c1c04aad86c61b4a482ce4b12092a86129837095370d1436686a295330bb43bc45b38b6618d4352406380c6385a3cbc1110f2d05ae010816a82df00ac0b74a978646011c2c88313042d2a4601080f48437111c10d477186b61dc22afc0590abd2a2642e81a7105107e60fc8a858a262a064088747834e211a36bc48b10251a5e19d86968d27004c00680b682b303f40ac43539b5a257a0fcc4fb10e607e436b8249147107e617d8db9067e09bc07082fb06f60c5c1a9831901260b0c5ca86cd10e62a245cb83e30dfe044424a8a81054e0aac2c881b30c5607e442d889d1192239c47a88ad0672105c0ee874683f31a4c3f687f51b5a1d24542833d1522227c45781dd03f12a463f8829311892a26289826f067e0bec1bd83170d9a11f41a988730222125424f82ab0c562a24546c4eb09d223a2544c87f0c662a24281841b11c22a343f68dad11c61fc446e4a8d8e162192544c7a70f5236b46d78a850e1623d43f888e6950b21543f8885c825304a41534a8182221ed453ec447055529e625a84bf082929ce307814a8b4b13d423941e58a4607942d24a4d949a116a536c4e50d4929a625a84bf081d299619f8e7e8f23301c0ca8ba48c530d243c84279886609e213dc27b0c5104060808da694bb15142e046df978204ec36f4a5583e207bc5d342a98a7614fc154415988660562526ce050559256e244895a8e2f225c473859d11b902ae055801884f309e438b4a478a2628e20acc27902b121ce28986c7147118ce26484cb098e21ca314c6330c5128e651c887c948723340d48852947306a4423455b868e156a03ac0751036069c4284075835601d250ec87d05ce21ea14bca1d10f90a4614b8290946b132426388e0944f106c3dc495d8992131c4ae46598cb20ca2512c31d01d90b0605782c0943b21dc12688749433122c34042f58b3a0cec17a4a0f87c602c47094975883a25d2505c415098610c40ec477986ae1de43f847d9842e00fc3ec4a0586020e0a500c2f90705179626e8e290d4107460e885e50489269631689a493fb137c16349f79d660a8c0cd49f18ae621fa4f6c5490c751e0e26f878282f3005c13e817893d7144c17f49e7861a067a4f0cdbf1c991a562cc869493b316642e546958c5a1a523f7c7ef0b1227224eac5450b7119562d385b50ca9274627c85230caa178c35e49cd866e1e2a4e4c5170bd126fe08f89be938f09f416c49c39b5a1fc2460c65b0b9108ee1b388c0811b08ec04649bf86b619447478416937709f419449b7807626ce29f81c2935f37543f84133826613d423a411b8066046a4d5c5170c75081e0218206935314ec31d49a589a21f4a1ecc03b07b126866d68b28933b0cb40fb49979bc607da3a3c74703f1264e2f08035054d263e29f853b0559262e1c98df4930f15042dd43e787ce05b24c1c4f70d7917861538979038107662f085e50a4501960ec8065048107660ec82468afb0f8c71642a185421832046c08d0af925fe217845b08ae124c1ff422d92f208b41534979854e1524155469b867607dc3bd869a8b5b13742d686a48947128c34c496f86c625ba4bac5730c0d128e25186ac8e331c6407b4971897612b422a496f8d8e20fa150c2a117c907662f281d9048118de1a386370b6a1a7a3e6c6cd0b5116962d287cd0a4525b61d78b5e92d309dc16a496789ea103a4b2c5650cbd257e1ae87f092a707943e64949848e09042b5894380be0762276c4ed0a691e4626f87908833019420c490586621a5a460c65b0d7908562d8821490e30bdc13b85388ffb13741a587fc8f2f18e43cb486f84e614e241fc5d902251a8e2d686a28ffb18e4352411389f21aea067c495085e3ada066c0cf01990406080811300311f966d78b748fb7044415647cf8dea1dda3e6c3e70b1d196613c80188cab196432a47b589b6100a0f5c08d03d51e5e1c9849f08b10a4614883288f23045c0d146558caa148a2bdc4df0af51e3e3a48bee884b00ec21245138692144a3c5c59717651ca60f087288ba317442eb85228e7f12dc3ed43bb879a1cfa14cc02b053102fe1da80be82d70eec0b542af87760aba11bc555046d07ee1e081fa8a6b0d744f0416f8a6a05ba3c1c42f17d501ae00f806a8dff09b437f476980a23c5a20bc35b082d1d8e26a8ed48eb300bc3b147138ad221ba0e4c05903911c1e1a28bbc858f0d34163451389be144a380c0571da1172e1988dc0844b17c42ac82250b0e172a34ec345176918362728b908b1b0f545f6457b9b4e3a1c0438df68a730d2c08886390555105e2768416896f02b45dc44af8692067a213c2511c990e863668dec8583138c743429b8cca) (ReplayFast.packedGroup 6 0x4e42978165005a25a400b868f0d1a1a243458429084a0e9c4e285ed07e6281c57d8933126a1df42c985230f6615a431f8afe8853155409c8165002e2a1c2fd8c66846f059400b85eb046e17ac09c852f02ca00b44b480170d1a2bd41f68921071a0f743c080350f8e07040f68f790ba22c521d3c52f0aaa15d43de8de517be281c4e2413982ca25a400b868f0d1204e457c85450b7217ac4d38af5046f1554633413982ca03bc4b8816501de25a400b84ad0976116c2a489ed046e12d434684bf0d1e005c2a481390926124449089250a46107c49385d7081d04e64f685490d1e12fc34684b506361a2c19081390c7a0e9c49d8645122a0b5c73a840e874f18f4347868d06361a2c19086430c96245c16b838b9cea29a209cc549002e1a3c344829b074a16e42e085eb03da08141c5813913b50e2e346868b035a30c432e8a8f14ce15a4612429b8d162c440d68024846f1a3c344868b0aaa319c2f585f30b722cb45578b210da619c43c38579004905964b48017097e12d425686890d1612ec1d382a508a60a6c0b2802907de248449a838b0926126c3be8de5125a36d43de86430a66182421483dd091e155407c82370bd61b4c13f8a9c8c131a3c34686890a7e148c2b285770b720092299c0170a6627e4247c68b163a30c433087b114cd059614d83a7054a12ec256845312d2005c34686890d160594214848f0b220fb4490893507120f74249849b1bca24b43de86430a66272c58f8b1d01ae1b4c6fe861e8a6715542fc8e5c891f0a940b28429002e123c21c829d0a8a0a8c4e78b1104062a4c56c8236891f0a9424781650a660e9439d89b88a672abc33b8b10891f2c941d289d6885314ac2998b1882cb0a9401f89b3022227e4214860902ca0e942998b2488531e8c29f8017096a0c6c345832109760f5c247892b1062167c23d82d91246244c21486511451059600b8609074a05944ca49f98a7e005c347868d0d121a2c1f68921126a124c24d8523125a15942bb86430da62ce214dc3a7054a12ec256845312d2005c57e853305362bd429f87a318ea2be44fc83f3138a10945438b2313120596026816493f31a3c34686890d16248424d8523160215dc369429b874e0a9457e84bb095a114c4b4801713f22be463e8a87053627145d9c0d717650a6e1f9892109360a6c580867706f22a9a63ec9f915f215541528afd0a66005c2fd857515b31ef43dd8de51c8a2b6263ac53f0d1e1a244d385b8976725a400b8689084a080c29f83dd125224842ce88fa964727e4152801716463e4457a4b23954e092c57c831506361a242aa8b230bf61efc3aa8a1586f60dbc48f891b0b3a0972503c029176527e61528afd0d1e1a242a285b908722a9c4d3867715e9269e30a8b008c37066459046098a7e005c347868912d6273c01185b90c12186c4e9473b8cee272a1d3ca07134e25a400b84ad0976116c4b885490e760e9c50649a787da0fbc50883a5134d1cee3458921126a124c49681ad0c8628521d3c68f0d1215541d389a701f217ac2fc85b914210e9e2958017074a109450889f907da0e9c39d4c6b8aca2fb2559c6750cf62aca0b0c16100e12cbe722868f0d1a148c2b6875714b52b661c7800108d9286e346868b0ada0b3c32f4979895a12ec22d46ff85ae390221cc03f08710ec658f8669166d005e1d480170dfe38144bc8a1b076e0ec455f4a1b93120eac4c04979802e0ea437f8e05130a2aec1e18ad68dff1bfc25a89691652158c39c4969897e12b420283a508051bfe37f801710d7264456e83b715e91bfe00b86df9c6a26241de8ad6802f005c02d84b5097e1042116cc6f1c0906f656e8ac507562bd200bc3a9006a020418a8321002e1bfc6358206802f0ea401a8ad9002e020418a832118ea176c0be86df13be08b40de46df806a0ea404084bf064a2b6463a817d0bb63b345ba868f0d1a0c5418d84ad0d120c84048840501aa030c1bd8c730dbe25a44c9897903da085c29185b90bd62cbc43583ab14be2a8c5418a1f056a0dbc488486b862a0c6c1bd84ad1b4e26f452d8a7f13fe2a7c50d819506de0ad44354b2f95ea2a1c5308b2f0ac6026457d4ad9806a0ea419084bb003231c437fc3a9064a0c5463a82711c0a1bfc2c08ad918fa2b5c1dc8af498fb0f241d98adc95b32b6458183b515e131d663a8c7d15b20eac5784c7d877e0eb456b4c7595762afc1d98ac098e70c9418a81bd0386151410b4c719d9a176c0764c6b888e31aa637c4bf095a1bac55e840698db19c43348a9f13da2b3a4cdc669133531ae2ed817d05552ef65de8ab30cea2aa25afc56d15462d7c56e4c6995562a7c4fd85f918cd318654f8ac50cee2b3a53ec44914f930c6346868b0ada1972538ca6113da29c429483bd009a08dc3e08ecf00de007c22489f4985f26241e4898c98572b5c1e685750bfe2a0a4f6c68d0d1227b23dbc5750f6e058a614c6fb1c8a3dcc3e449ed853e27b2612c199162930662f8809897db1a34345865d0cbe117c1598bec97df190c59c4bed9bba1f225f5c46f0cb92ef633d867716112ed600e801f134d2ece1f9838c966b2b4c1d889a2962f0c5418d86890d162ad61bd86d492cb1a343458964878b0f1456083c115e1234655483b91545215e42b8ab50cee2cd242bc671162d0f161e283c9157d208e03a882311a2069442b4ba7956e))))) (q (q (q (ReplayFast.packedGroup 6 0x297c3df87c11cea1d547678ae504ae30b4035821d13d2287c1668bc082c701bc4c2401d80de26140378029165200742b38b5e803b058c037802904e207b4594801d15ba2a0c52f856300962b54572401d82c601bc09080291652153c00b8ae1074a27045418aa314be0074152867104462bac2b48ae482c701bc09080290dd62b82037c121005201bc3758995024200a455e86eb139e0074594854f002e3962037c68f00521a342a5838b024200a4594806f02c607ec5498a8f074a158c4da8751152907ee00b8029165201bc0b181210a9e07ec2b1856916220e941068e5883f707ec09080291652005c0cc8b21162a0e942b28237166200742af416382ca2642037c01702c601bc4bd897703322662037c57100522ca42b78121002e1a2c02681fb04b201bc00e8237074a186c54942598df62b0c6144237936a06644e941fb824229ac53783a50ea226c20b1c571024200a4594856903f6058c5358a5714ea0e9410682af14c629c43388a5882c700a45948569024209640268017046e058a12cc5710052152c00f820d074a0094508867108722aba11bc0171cf50836014854b003a2ed421c825883f700a45948569040e267c338897d053e266a090c0291652153c00b84bf096a048411b81fb132217e42938985081e15ac221897683f700a41388591064a0c540fd8217040712fc25a820c83f700a45948165005208b425a84ad0b8600a4090822d070a0f7c0fd8b290d121a2c3698a690ad2080a1efc6890d160f4c36989a2870b00a41368270840b15a45344203974e2c7a090c59100522ca4034812104060814116857707bd09664e589db0ce226e2102c02916520594014854b0d1a174430f4203824201a40148b29040a080c1c2816507be09621c6c04b18310e162fe85ef151e158c54a4203824200a41168b2902ca080a102c5f9040a096600b8926840b15c4090820380d20f7a0fdc0290a96010c25684bb070904e621c8456824300a4344868b02720f440fd8121157a31bc24d86d3040617e458f420392620fc44ee4121824217e40148b290a9e005c29385750f823b3c0fd8203127a09c42c88325062a085c03980ad0e8d048601481fb165229a42b4856b02720f4409080170d162b745478a67163a17f449f89390ca20962101c49b027107ee0148a690a961a342e841bf864a0c541368216827300a425f85911c0a09c425680b1080d048600b887f00520e4c2498e04808b155c2ff87b6807f088c1524029805201a41028969007e005c55d804507ba048457083a507f22702090c03f15760114102802900d20f744b48017010b0fb44904045805200fc55d8023040a005c29f808515c214bc1f6838d0f021f1c09081ed0272011457241398bde3de2090c03f157608140428ae107da00a401180170a5e0e343be8db50a7e1a3c34681bf0a4615942b383f315d6297c5738f3d053e2a8a014c23700510116347868d0089021601f89690242185457740458ac6148a014c205007e005c55d898515ba00a457083ed0bf201144e086ed0c49011606b8205007e2aec56e802915c2005c54180451382021452f81fb01a227a2042c13914d101162fc852b0ece0ff42998ae5024e27a2014c03f157608144b48017074a0114090820313822a0c2f581ed00520fbc31287811bca1c243de808513d214cc093825b15c914ce58d80f8891f176c22d442982fa02021f9c54f0ac615945728aeb0b0e18843d943a780962b8a152c04b0e09081601f8ad684071a3c3448a5c827312fc25a83f282431a3c34489d4808b1a3c3448545040a170201fc969002e04e455f820313fe0a9411b8ac50aaa2c4c01f89bd074a2b242fc85750f761efc7228755024229fc1d38439053a145c15181ed04ae08743ab846d14b601140eb43a794fe0c5418d8689142a2a7a1c7c05308d9048609c803f137a0e945d98ac8807f04e411b8ac5040627fc01f8abf12d20e3c53f812115920fc42fc893115a6184c534438f812608dc09c820313fe0a9401f824b18e60a746304203827225a4347868904062b242a285b914d2182c569420381de04e455f8969002e1a3c34686890d16164411b8ac50aaa149c2fc85750f760e3c4948921124e16741f888fb137a080c30f8429165e39d456883a714b510a625684bb0e5d0e3e09c8237158a155400b8abf07ba0e3c28b854908522b442478bed14b5123e5678ac501de3be433b8c68885304e411b8ac50a4e155400b8abf0bf215d43dd8969097e12d4344868b074e29a452d83f3824e10421c7c23702722b141c78c6d15a10e9e7228db51dd21f2432786510f6625042ca8934871f04e411b8ac50a4e2afc347868d0a4615b42b48a5b017e2b2a11bc53f0d1e1a3429181658ac629a20b0c60f14d104e64b480170d1e1a34344868b02ca00b409c852f046e14fc0b083ed124224cc49a838d0a461df42a785630aca15dc49885ef0b262cc431f87b282c308dc29f81390a5e059401680ef002e0e9c4b8838f13da1df43c28aa71c8a1c0c0b08989006a0f5c766859f14421c0457f4161809a05821d3c0ef12f108de0b280ef095a12ec39781390a5e05940168969002e1a3c34686890d1608dc1d38af507da24cc49a838d1262164c291877d0bde153c6da8b150f6639d42b48a67163a193477443a7846e04e44b483a707da17e449843a78aaa) (q (ReplayFast.packedGroup 6 0xbbc178890a82af15140ab440b80223b0a1fec8490352224a1fcc1e104c2091a1f9c421036614d21efc4f30d6d0f562758534877f02b410843a583660a4a1c8c6c30e490e2e3cf84810e550e2631684d0870b02ec5b442cd83ea07bc68542b7802e03d40f88a8684d70c9413542af876a0f345aa42a59baa2e1214fc2fb02a90a6e22582a685333ae41c442718d8637b2135c0170425099603f80de84b31b4c22e416384be058a12ac34306f508f6198878a846f0ef45ab422d869e16bc34f4225815e18a2106c6cd0b5e2f120d1c351034508162718bdc83f70cc441d41d780fe061a0dfc5cd047906ce70f850283331354719419785f629920b1c361142505561378382829b14c4582413983e21da2092c34104d5048627b84c281ef0f1c4b640e584c60b0a05ec5170a3a16f2038c05f087501260248070812b01340108094810714b42ba407180420554038406f8686099202bc33b0b32132434c404f834a2042016c573110d00ae269850909623c3c22a40098012002e03f887e801301bc03f814501a2035c018802d001200ac24e817302fa12540b18083014a0284051804f00ae31440058c0680af0ebc23e8057186e30fc223867718a9015e44288751106220451c857308ce0e0c44386cd00a71ee4444404f97a62ff46b28d2302723112015c14500be00c40278ef902e2048423b802b1ac635b42328882805711dc090802b0772360423488828057015c6038d0917b235fc01580e5075a118c0928d4f0e421c8c1ff8e090dc60e446c18299010608946c38d85087a2582027c19703050026016806f00fe035c01880091d9a05c4377804f00a60f2469286711ae9014e6b78d270ce635ea027c3b3076a0eac6ac8d0f181a34ec1ff802b06de36442fe853103e22bcc5824009805a01bc03f814501a2035c018800900a605f40b18083009e0eac0d980bd001630e46208285088e1a9a05ec1b317f22fd422382ad18260a1c43c400b80ae00ac07286e700163b1c6f480f7050a02f45e6404f97fe311c5ea8d2700560a14072804f147a03da029c009005a01bc03f814501a2060c77c80531ade05341df83ff1a8d014e1d98bdb181a31646c9805301ca11a42ae876b0249053623b805f01ae00c46bb8d6f188e34146bd85fd03e2119444b88e50146277c30f843312c10026068802d00de01fc06b8031076a0f041e48009029a351468183ff0a8e35c41ce81f1016221d20a6c17d02c6111c0418bcf187a2fdc68d813981ca013c0158e3f1c610026016806f00fe017c06880d7006200240a6817d02c602941ce83c1076a04e20b1c05f003210cc6388961062e0c7413e824703a5053622c839d014a373c205400987920ed400481831df235cc3348d748013017c28b81d7043a250c159814502fa0ed40a68bf1186a2f2469580090e6205ba0a6c6771896300c5eb80090e6238c209ccd4b0cee346a016c06f00be0344018802d029a04e2016c02d00de01fc01880f502c63b340b881978dde38420b1c07f0332017c01881970a9211640be8163075e347433b8d5482c7348c33b8d6a805b01bc03f814500be0344018816301ea301c5ec81991a9e00b40df817302fa065c6288d2f0a2e1524072894303ae361c159821d0512002438c41bf9a9e35fc1d68d6482c703440b18138833338140588270832f07040e1827913bd058e01880d100be01bc0a6c14d02c5059620d8a4282c7005c0a58eff198e15ac12a87a10e5d04e600284950ff501be03f887f00be0344087808b01460294088810b01de024c20884e709ea01bc27888848243314462283b9189d01be44088751106211c43c841b098e0ccc23f81970e4e140a014c38306f60d14369401d8b1227242dc4017802e007457880291652081c0908aa7053e2bf433a866b00dd0486339867b00df2bfc2b28af480d72adc33d8b1e803f19dc5598b08802f005c0148207062a0c8453e4017803a00a45948207053e005c2b68e3900522ca400b8567003d005e00e80291652005c0b28af4802f005c00e802915fe081c14f866915f9007e00e8af4802f00a4103829f002e00a43758abd003a09c4344868b045a126c0df86d31601005e0148b290ad2159400e8017150e2b5c57e8a6115ea2bec2948394803b00a4103827100860c54190801d003e0f4c22384491c0a08b4155817d0102016c05880dc803f00a45948205003d00fe583867b155d007e00f803f0cde007c585803f803a00a42a584ad097601aa00fc01d0052152c25684bb003e0f4c01f806b8dca04e201fc01d0052007c1ea812116221bac54783d316062b74594854b002e1a3c3468aab00d60e2c533401f803a04840148b29040e09c4021801706360c84702822d007e007c5708add15062a8c2d885630aca159c5728aeb05ae297c2fb82b712a9007e25f84b500de044400f406f862a12d419084bb0556111c03785650b0211c42d8829b155e19cc583406f95562a3c581806b14ce15b43398b1c80d71c740cc8b1d0ad22c5201fc0291c0a00742a58043097e12d425d86e50872102c0be801f9c7a020200ec1210052152c037801d0872058c03580291652153c00b8ae115ba280c37585630ace007c5418ae5007e297a035c1630052152c00e8439040e0a7c03781211652153c13881ed002e1a3c3468ae115ce280c3758529003e2a0c2ff80451856) (ReplayFast.packedGroup 6 0x26e00b809b02c2292204dc1f103de273a039c017064a0c5410883ff04d5002603580170012291457a8ac50a6e01cc0f6809b13220f0c04a8adc81370c941258315002e08440f68a450a6e00bc14c8a67036e1cc456e83ab041101ce0358009158a2bd400b8a4502d6092c02484bf095a1a24345887f07862644039807d14f203444e5840503de0fbc44a407d8c161fba039c3250636032c123860b00f900260b5824b0092005c00480f5157e14dc04d8afb16ea01ca04dcabf002e03d434786890d16182c03e8989078e026c0f685bf0fde261c1f5821d15fa1d643be8db5045606d204dc3c70c16005c07a802f0d1e1a24345809b1c360fac398801d0b7236d410e854104562bf40dac669048501f61018017064a12fc18a84ad0d1210144194009809201ac0b58149001101ce03e825a801317fc00b8a370a5a01cc0f789bd0012296c0da8981079a008402241b594b6005c51b852d16ea2bdc06889e48013005c51b807303de26f405f89810062017c00440bf879a21fa039c017146e17fc05f8981079a008470d87350e6e1d543b68ecf04ba01cc0d5842a817f0c941258315002e06d41088a370a5a17fc0e28acb0532296c05f8aba853300c419084bb00e2017c0b480ed13bd0716192824b062a005c10880310976182c14c81c50ad61c44038805f0146258214cc6890d1602c400e41c594b6005c51b852d043a2aec5ba8b0e836b2dd447d416b80d605ac5628b75002e28dc56481f1064a092c18a821311f505ae035816b095a12fc2018017064a092c18a8213038a06d42a9855716ea090c1f6894703e2294450d8a2c84872bfc50d8a60838b005c192824b062a084c0358a4515ea07c41f68894836b2dd40da41bf806202020dac5fb0a5e005c0b780f507da0a62004c009010105be2fd852f005e07c4158416b802e2be45248b110bfe14dc1e0816b0aa6155c0128a1b14d505ae72e807d80fa1ef20b0c1f3135901ae02481610b0101260b58aef00920aa40358b1f15de05ac14d853d096a1a2c25d859f167206fc515847b08d224ea024c16b00d62c7c5778049096a12ec0b7856512ca071416881b508e505be0b58aef096a12ec0b7847108f60a6c0dfc6b113460edc580416f95de01ac58f816b037e2ce40b78243161a0c6c1908645122a0b7c2b381b5836a0a6a121ca2b16720c6c190824314ee0b7c15d891482df05ac0358b1f15de01242278a770c8a3ba439e8e0102de0aa615c8b0c82df05ac577816f05372b4c1d58b0082df005c0b78a52837f01ac58f845f038a06fc59c416f888e112459b816f142d0716346868b0aca19720dfc06b163e2bbc0b58461161a2c0453483ab0ac606d4569416b8d1605ac22f81bf14ee30c45f7892a837f01ac58f81bf1666158c0b5845f15de005c529868f0d1a1a2c49585230a4a14f4569807d0e7a3ba415986510cce2ce20dfc5c514d105ae534892300d62c7c5778049002e294c347868d096a12ec2b185230a4a14f4569807d0f121f2453b844f143611ea035c06b15de05ac1da8b0082d706fc4d1804902d6286c53b801714a614b45778bed0ad22ccc1ca8401153a03544f741bf95de06ee1de887e82d72ce443f8aef0ae20ebc0b58ad2835b0ed443f416b888e0ec207cc223037501ae586887f07922c02024c049156e01ac4b28b390cda19cc59b829b161901ae55b80170d1a0c54344868b06422c7c0358677174e2c3459b865f0a2e0eb2024caef02d61a3c3468049163e159c0df8522809305ac55b801714a603e44d180210d1a12d418d868b064212ec1de852d035a28ac16c80490dfa38043f5837d037106b60b582d3174d05ae1598ab7002e294c07c89a300420c6c345832114ee0b5c16a8aef1dd21cf43a18e011d9e1c6c0b58b37161a0df423781b9035a14b458f41bf956e005c52980f9062a0c8429d853d05522cdc59a8287121903e655b832506360c8407c8a9d037e016c02f805d13de090453b8a2b05aa088433c41bf838a06fc1dc84ad09760a6c2208f89091d1106346831b0d160c8416b82d50aca2faa14dc0170d1a0c54344832105350ee60df81c5002e0c54346868906420ee414dc29b13510ee64b28b39156e19b459b41bf956e07141be81be875b0a6c753437d802e294c1438285166e112c50b41bf963e0714577801714a614b41be844715a600bc1d781be86fb2c7c55b8677166d07160e28a77161a2bbc43f82438d1e1a341dc83ad163e2b4c2b3853d0a45071655b80f9153a2c340e2831506360df41928aef08ee1104599824304460ae41b7894c88ef2c3455b8673167111062b48bed05730ecc58042198a2e197207cc2b908822c7c5d38b010d1e1a3423b8a7701ae3c0c2b6852313ba086459985430aa217cc07c8ad288ef005c529852d15de02fc599856917d9110615c844114ee2adc577847718d62ce223bc31b064218f437f444181ae110410c42b996020ae456983ab15dd0ae6580847705722c341d98aee857314f455b801714a60c5418d83210892111c358859f054e2b3451582d916720ae44844477963e0ed45774467878621fa10ccb2d1602005c5298325097e0c54256840713ba08641f881f5128d10fe21f8dfe88cb0d8c4c14463867a025c37b41bb83de06ea1fec3fd11311166344868b0da902ae05280aa8887029c661443d887220bc176882c8873))) (q (q (ReplayFast.packedGroup 6 0x1f2a14cc10f00320e6c22a41fb8c5a09341aa81fa85231f3c30342879bb221fa024c26100910a1603f818084ff137c6fb845a84d7135c352420994aa082212ec17b0b19096e1968aa084af13242c28292848f136440542218faa1f5c6d68daf0945071e278873880a3088402881c684870bb419885cb1c760c1c2c1423585da07ea0d8c17d16f105360a681f1036108ce2788ada845710c456d4229899218b4725879e837b0bbc316830b037908561a88a6c840f081c0d0404f908e013c43e404986ca078412081cf0d120d3c02489df031e26ea024c34f0d120d940f08a971c2a0122104c2cd173d021624a8084804313740104203899e118a0f7c4eb168503de1e080f683cb0b8c4df412984da04a204ac6bf012901ce1eb807283b713842d94017802e28c20bcc18f02f104061a48100838b17440f241bd86661a520dbc25313b106d61b389d08347005c148416f90c605ea0b5c4f7003f0d141b1801e82c310bc24985a4803f1b0c00f839082af1afc351413b8992222209ac34f0b6e19fa094c0b1042903e61a683be81db127475040d5883a21fa04fc4e5034502763fa87f90e921be44ce830906e1026e26a8792812b168404a86bb094e12cc6f383110b1d025618683191bce12ac2c740858c720bca041c4f51d6101ae13b82f7055501861958a9880ab0934726401f803e1ae2025c6570ca6148a024c1e107f209841208dcd02ae0842022c4f70d6d00fe31682ed120900e61da84231cb611b2013c0870072072a010c63912fe1ff200fc5691bce1624710401b825604bc055400984ce0912003c049000e006c004801f10fe0c8418a86df0ae2009c223831b0d1600fc1bd86b10cca0b540108856807f0c8436f8571004e111c01b831b1d9a0b5442b86890d160084332826f0da500863c38660803f21fc01080070036002401f8571004e00dc02f831b0642020402f8173003d00fe36f801a8043006c01f86df004200fc00d8007002e01240048b170bd60c5418d837b0cca246424e883105e228cc55181db12f900fe02480070012006c43f8571004e00dc02f8021062a0c6c1bd8665093a0202010c235046629e200fc13b05b2074a004c0090036001c34684b50d1612ec3f58b908013006c02a809d0012006c003801700aa1a2c3448049062a0c6c1908b91177a008400f8ab4804311441538ea4803f17ac00b801f0cf626345458a4114c614b4010804515e1007e5c88017155228cc53d897d14b22a7c29683a70aae012c030816f043a2ac4389803e8013006c003801700aa012403580830bd61864309803f0a4e007c519897d14b22a9c558800900960eec4f180d31371007e01f84bf095a007c33d845115e22b04201808481070124344868b0da612d4256850880d7001c00b80f88013155c04187bb1c8a14b4004838f15c9015602a8049012a1864003801b10fe0f1404d845100d5026e01b84bf095a026c06b8406812b001c00d887f012a12a418d831506f6035404f88d106de19ec545409f802e0c8418a82a7063612b434484bb1222242c16b80ed013d035618a80170642001c153831b06f6006c09480d5121504a617388d0812b0c6c19082d510f6234404a82b514460f2451040f9862a0c84153890d01ab03e404f40558036001c00b8315095a1a2419084bb01aa015425482a701da2e4207cc68d095a1a2425d863b0a8e1152076cea508a90156076868f0d1203e45548a631446015439e8de51c0238c45048451158200bc10581ed130e2c1c5ef8af081f30c8400b868d062a1a2433d80f9054e3a8c4b840f988a20f2c54f40ed802e28cc33d8a4081ab001c5de801a80d7007c468401b80d6006a04fc017013e28cc527828913e5027e3598287051627ea04cc8e106762252039c05f0bb5006e003801b00e62b1404f887e80e7005c55583150642026409480728133005c5228287050a2c642288a0c80e72a3c00b8a4500e623e40f881ef0131006e06a801b10fd035625a84bf04fd027e1c380268133272c1ff8b10801308a40288ae2800f21fc024806b000e02640048a8f013e006a004c00700d6012404c80090dbe027e25f84b501aa105204cc09906f2184c22c409d985e0f341e78af08133002443f402796ea06f200dc6df10d500265478a87076a2a0a003c06b00921a3c34684b5063612b434484bb04960024039801b006e03b42a183ff1b8616ec1f585eb0c1621fc003805f00e202040be850908ae18ec6e88664800f04d400b84bf096a12b425d8161000e03d452283b51de9001e01381ef013e299c111809904ae001c04e8752813f07bc013878d0e6a1c2407c80950892027c0ca89f482c32c5457d83b515c904d64e589c5076a2702076c01b097e12d471e8009003600dc25f84ad064212ec0b4843b010203b40be809b0156101a04dc4ad09763c3a04aca610792298a00dc24b001201cc0358049002e026c0b0809501ea33245228a4912e628ec026870d003604d204ac0950dbe23ea04acaf51622264456e8531076e02520b0c24b00e61a3c34485430b76182c534409b849601cc00b868f0d12026c2a183ff0b7617ac305816101ea25cc51d89ad0ea2292a0b0c1ef139625ac0ed89c08137092c00b816102d6026c5248b110c462b8204dc16b013600f400b81f10bfa291451d804d026905ae00b897303e226520b0c2b715f1) (ReplayFast.packedGroup 6 0x22342cd8dd70126063420f84eb098e08ec28187a90ede0fdc1f0816c8113011403e88ab083e13ac4568089111a08ec3dc4089808a069c4fe884a808b01f40448a810042083403e88f315021f0c44f859b1bae024c20f83c904221f7402285c504ed084626387950ee62e62106c8f311ea27f444f83cd03ba093c3fa8749022e1f7a044c08909d62a0426387c3041a107c1ea85c71006201437a8795008a1b5c281420d80fa221a044c4eb1502131c044841f07aa171c40188050dea1e54022850313fa1b5a044c07d11e20d74275868700422a041a1818d09f61b4c4fe85bf11360f2c0ee859d06761fb45958b2d1b5a11e414986ad04e6231c2e2835f01120ca203ec021042201f410b8be501de1b34306862b041a2234457826f05360e0c1af82e10542228c450833304ea0a3c1cf875a80fb00841088217115a22bc4fe888d170a1fb46d6829311460d7c03e829a842f205410ac1a71095084616982151501023613786cd068a08b42d7821707b2084a044c4f5011a052a03ec26f05860d0c4fb818d085e137c55c8e9511d60ef40448443042204dc61085a500fa183c2e8844b08921532200c4df0a2623ac45e80ef10710ffe44882570a26223a169ca8107f20084444888b06ba13ac43a8b850fda36b435685c50096137c16988ea87f327f454041b389d606cc35440f9868602b407c87d915d907ae14d826f06be2812046c08d1b4a07aa1fac31907410f9e272816a879f122c41343cd91ea2e1444f43cb91e22e1444d43c9891620a21dfc3a511450ebe244848b10390cde19e833710990d560d3885a85ab165c481423b89162052010c021047606ac40f404180820efa12fc35b075d08ae24982d480430fac01041d38bfa074a04fc4b9013d068e346822a82031d140f0836104be2a5c1a081a2813b0cb404e405586aa229a010c23b0356008427e83cb00ea2054413805506aa20a408085c50d5a1ffc6d78bc70a26205a080c14b1842143c0628101058e0f221e5c021083e08ec0d58825042a01d21a8c35506ae22ba11dc8cd004208ec171c41b10fd08ee01080750a0208ec40d88d5085e124c2898ebb116618f4183423b80ea08ec10ac35109ca06341de821504ef0d44610857b029508ee01088cd083e234a10ac5d70bca38a43058214844f139436d8b890c1a15041e640458b360f2a010c227035601d440f88150042209c02a8829008a13ac5c282b70f721fb433989a080ab209c27d82e310320b9c15b804593fa204a010c81517ca1f0c4098045105213ac272868906aa09dc40386f900aa0bb40108816808b205411d88190f86204c12681dd065a375c049881f008a0b9c35f8055104a1dd42cd899680ab0cb402a43c99026205c17682b786620ada168c0dd01c20ae60648080844f13ec113807505720b8c611881b119a235424587b9057b27f444942b9844e01d434484e51bae2f94050823b18460ae445288cd11ae131c1ae85030f4e36b413b42b988fa10bc6fb81370b4909de35685c505a508ee3e18dd706a21a2427a83670cb608ec0bc82b90885089e1e488d709f60b4440d882312ba22fc45288d506b20ba434283cf0dba176443982ff116609dc6998aa50c5a09d419b87ed0fa611e43b08147044e0af21e7c8cd11aa0f3c469859713fa16fc4f58d40879f17646108d3905fe052c28780c502010b461e484fb1036208c2728dd70f86229446688d701260284449848b098e011435f88d30b36093c1688503094a0fdc3cc876f0e9a1f5c5c98605066617144598c2102010b463d487ad0ede1bd41fb860507c20b42022c7c309ca06345c4860d0a8201141e6c3bd0b7901163bf865300890f2e127860487930f2426388cc879320bc1e3c8bf078b122c1d2c4eb07490ef634783e686e304b41de421186be0dc20d1c1a3042105b634484dd02d904863458120878313dc11d43bf9b861144352419189ea064210dc21b08b507a628b81e883ab34340e98d830bea362a0e9c5f10bf6361204acbc103aa074c41e8418809712fc4b34045812a012c29185d500890ef624c85a4810b137404243a78992132c43641238d4a048c1d3434d869a369a1ddc3e3087d027e09b84f7013d09de459879f11a9033e3c18837019d08de13b82de82632d9c07b82371a8504b6098812c8773171431e8464825b04b400c43b1852619141728510846308c428a43af8c8a3a3c14943ad85e20bb442043a78b6a169c291439592c619144ab4391922a191449d438f85ce109a035c34700d50e1e3d2837d8ef61f7a1bcc63d0575065e12f8196820f165c2cc894a8167041c0598aec86e31a3470a434986ae23a2195c5730d010c963648ade86430d9c362883e86370e1c1fa430b89160c1e177822885ef03bc5d442f38c8a231211ac62d046909c61b18270841b139410641c5845a16bc31b86310ba207142bb861c82831b240a0406f8da201ba171c3670cb60aea04ac5cf0129064624a84db03210aee27c82ba85ab10bc04183e31316009c71642d3831a05b461083e91bed0b462e28966822f024c55c409f8cb611ea010c1170042027a00fc4e5003d0b361b186c705350aee35c86bd0bb21b7215cc1371e010ade5c2824d13c1007e27c801e825f04ac09784428563137400f42a99bee1f1214dc26f1be10a6610280af183d06461f1816d085e06440c782990262)) (q (ReplayFast.packedGroup 6 0x1e6c149415585f60cfc5e181111096048c43f81851156055413786c70e82374445788a3062e0a4c15587e50ffd061624484c900ae16642b984210fea1fdc37a87950c0e140c12584eb1ba20d8c457410d80fe0bec0eb80830932043406281848493264c6dc41d78932075a0e0c215114a06a4257884a8233085419b88ad057a0bec3838249067e0d0c42588af1156132c08c82c504d2228c6e883a50632107c09a88a68233092442584cb11560bec38388af09f618e43fe88710a721f6c45183170a8a0e9401484250382107c08c88a6866f085445288ad03520cda1a1c8ad0902021445443378492212a10ac8a1066e20540048b9704290cde19b800910290cde27d822510450cce0ab82068657147c4d543098902256a115c24f0611068e4e187a682c305ec003822b02c1012e0bd81a3009506ce32181b2861313ac2e3859b0c8d081e1a582068347175c1f181a30ba2168c1cc87b48367171c20f81b2840f18e42d485ad0db504a605885b1040e04a2183c0af01b90bde24a8616818301ec0bb80c085eb0f8c26d8e131d3a37fa174c12b138d0a1e2718286848b0c3c3314143802200340a141d983c6006204ac0cb03b20912033c15900ce01dc4ef406781460564096809500ce277a046c6cd02aa0fd404642d380fe0382162c26906e90a8605885b705410af6366829e8563264c0bf427d84fa03fc21642a58ffe21bc374412380fe048a150c4e11da90466270863902320e6c574429b890a0caa14ac0c501920064055839b080909de27c80cb04ed01b61d4806c850f13d4057818d077509de2f38f7a84e7174c16f41338c7a04ca087c10f030108ee0648018845b032c132418583960612091c49f030d048603b801880cf0324033411386ce0d3c09081130bc6177c2f24121845a178c2ef86af069e13740908122845b13e41b3834f0d7a195426e86a512a6048207ec0fd021a00620f1c1e30b55089e15287f0843f277c16280e0841b1fa402741f78b3a2e143c787f483d725d414341b58c8a0b940da8275043d06d619a877082db192c114416b823e230a090c62f0c6a06d2004c009110104066ea805680a7120c080401f9156094c44640098356048443e80090a261d1a004c0090e8e007c09b800902da13a4241896f02d6014c20f888680a7120c274805282d7131c44e888f02d6226a0b6c897042e0b34472859b083e007c4738b850fee122c0b641e589f20ac2090c12113fa01d2090c009026e2a144fe8125024105ae20f872b139904861348271034e131c10b885910b613a4241841f0e56048208ac6c30b5100260d5888b10fa1d1c004811509d6131c09b81e5083e07ac24185030f4e36b40b541eb826e131c0f2841f03ed079646388e503ca144c45c41158e8e002409b84fb022a0d0c27584c7110e107c44184830a061e9c3d487ab1b5a378c37983d510ee098c22e82c30da6375c43a809303d507de1e288c483d7166c43c83330c861fc43d782ef14320c242fa81f6822b0d7c3e182690229048619b878a8203190c183400990fa2a0409b810100120482080c883098e0404330813d03d6232c08f864b05d2318c366840111e907ae137820d0d9a0e0c15081ea841b083446481e50a2622ea106c1790ffe36bc5c289fd07fd05e620b820c820309bc1af83a1090613a444489fd0586131c0bc85030f721ea46d7810082f305e420d807910fd085e0d3885480f3032403c420d92be228a09bc88100430084408407980f2037a08ac6d31be1040e44d859d11e1040644e879f111d00860d5802080930cb44474021809204dc26380210202234c20f83c7041a235a024c1ab0206085c09b802109f6122c08a81010091045626384fb0202234c36e841f052a308c281410383561ea410b8137020617ac6d7802109f6045402488d4822b2e1415e4103826e008404c88d2819b045408180cc8093063406588c10092089a106c5e70419085e09b807482d70a4c43d41378e8e040409b8121004104de010836104c637c410b83e7098e05e40e78137018e091412085c5063a0b7c31e8161075e05ac20f81b3111505ae26388f302d6236a10bc02109f6230436941018132008207cc26303c2040407c420d8196052a0bcc34315723a54221416b883606ca080c0ad02010486131836104aa045e289830080130d0c55c8e950886073c06385dd0011027e06580488133032c5be407d883e1ee2022c0dd01be00c405b40218042011404f83e7059a01f445388df11c227f444a80990b32015c3fa8749022d027e03e881f034e214a03ec045004201f440a81a71096027c1f388ac813f0b34455841f031a10bc26f851313fa2ae409088a1111a024c1f0809e80fb011427b8021056201f2044c339012e166c044407d80fa131c010804515020b3441388250b2e144c4fe8ab9102e204c049862d03ba093c34d4117822e2e4a04fc62d05e901f60228021034e01f40b584e5108d01f63a385130042011403e8747079e0b3447888bb13fa0b5444e8333022e022620f82110e962e4a03ec021008a1d1c03e8513059a131c04f841f0b2e122c4fe8089170a1fdc0b6c117042102264488089111d027e46388b901130ba413a862d05ee1f4a03ec3c1068606341b1868b13fa05e421784df1572048404f8442808b220402288af008a205403e80451156069c42580890f86) (ReplayFast.packedGroup 6 0xfc5e1888702e2132c4234171807e098c1a2888b06ea2eec1b08171091208b443f417182e221ec1d2817f883e22020b8c4dd0d12076c06583e3038a037c12f80ff02e228944a4412d801621e2090cdd507a901f603e8bba810f01fc13280e1010e02dc01e83da80fb0c4403e41158ae6108433e83b90c01033e17187b881830ec443d407d8196111203bc4eb07e621fa02bc8e111c6095c461405584c63cba01fc03f1126048451c8057018201dc01f8a39001601f402a887f0612289a060c03f0242246a03ec07f02161f1424f8123030204bc17e4077947200fc6d4891e80ab13a4467403f80aa01f444b8a39053600fc43f810b0f0601dc3e28397014204b201fc0550016223c44e8bc70fee1e5451c8121112a131c27d841b0912140c01f84eb0c7a227c4f382ba80fb01540908895098e002c4478a3909f612046d4889d018600fc448863d0c8605fc44f407782161254217819f0f8a060c0c0830f014201dc060405580aa048451c8057821612543c187c5007a0284067812d050901560908a390216015414d8057033e1f1418683110126002c47388b70e2e0bb45c281f7013a22a41298c1711c9015e51c810b0f8a024c0cf8311061a0a6c02a84c700ae002c27d807d090222241bc803e80fb13a445d81f70902070403e8c171171015609088dd0536048400581cf00aa28d445a88e1022a229a0e7c29b14720484005810b146a22d44708481018600fc461863d033e1f14095812f0886073c122417f86ce0aea02bca390242002c02b810b1b52067c3e28a35061a0c4404981d703de23740fb817e83df07bc0fb8c1706a2089c45741ef916a238c3218481007d075e47a88e7117601841268c17115905fe60b88a880af28e4546812109f636a436c85bf0562015c3f68dad02fe23cc0f788e482ff05fc23e849f03ad05fe2cc8d970a02363a02bc05702fd0ac615888e0853736a451c412197ce28e206dcef70242036a13ec79f119104ae095827c826736b44af86ab02660212148c4890711097e25884bd1415094603f823587260f6a103c49504a1007e10a801e82db22cc0d4884c82af0b94325829a827711fc0c2411985ca09d412f4115849a08d2061c48105ca05b2005ca85001613146de84c7022a18cc0618a42822b002c14082f50232081c0ab8291022a04ea148c00b098a36f4265885082af002c2628dbd09fe132c26484fb06da0ff442d824d065a055c3fe88710f2e09242c8884f10fe15cc148838e840f002c2628dbd0996132415e82070556030e17d81110ffa18e44388539055a0c5c0618dd0840f13ec10342bd89f60db415e42f580162e5413b84c51b7a132c26484fb0579081e10383a6857b081c42d400b8a26002a158c8f10562166c6c742b191e2107c47042a7893e0a0c152865108be19840fc8d98854b22fc0d4884e85070a0c46b429589d6308c141c1a910b9002e0058a38849321640c4c1a911a5050e46a81a910b5021615e88ce80172a145ca82fb067e050c443808510ea0bec1408b950042002c274811903b2061403e887f012615f444040858a260bec19f8b95028602140c48888810b0bec5ca8021001602141248888801711f423f800b1b7109261408b950232077401082fb04922164479818b06721a1c1ae82a512bd09261408b9502320924141888084930224124428385022e5401084e90232222c1f9879710fd021617d8281113a1c1c08887cd010a227c54681231136225c5ca887f09020fcc08c42179c961a5a0ebc18510fd07160488109018e02ac5bb8018828709bc6e88375062e008422f81110562050c2f04083831e10cc04141898e0e0bec54240c38312030a0bfc3cb11bd030e04281110ffa18e40bf82ad02862eda052c34b15360cca048c1e701860f94052809082b3221c0e28874826f190c48b410d8bf6240206bc3d70b01029e26d83e30529020e34584f90825019e10b882080430084441404385ea1052010ca470086020c1f5802105f60cfc033408387d6008417d833f09f60c64053826901062ab41bd40a78632029c1f5802105f60cfc27d86d3026d029e1f5802105f6029c1b18dd1049612540888db903ae035c43f85810836222401682a705062e92033c29f04de1d046e88317021a05640fc807b00ee019a086c3eb021a008218cc3eb010a0082124c84910ba2164115c35d045504de1bf83170219042606f80dd00ee02aa053c15902122ee405080a7088604b403b817e810709a41c14043948e04dc44082fb02b20cfc0418042821b1254088824880870bec27d831900861b4c086838280870cfc17d868900850c6617d83630e0e3744086c24b04d2043443f802d1112221c153c42110ea1bc402b40fd80f60482041c29f04de0dec18c81f900f601dc00c80ab0b55010e1f1815909c2020c06480c50156006407e840500f6010c0bf8187054e0c7c2354137826e291a127c355104d04de09b8b97150107660ee824f06fa015a0e2c0571111019e03381d8832307e40e2404b89ea012c1938190857b06a442a41578696055a155c4c90996216a149c87f04a310bc27a807f07b60e5c1b883e9018a104210ac21504a2093444d421591a6093c44941c1823222820aac0b105a5046610a811902aa07020c2c4c900ae1084395415585f60cfc0aa888d058a09a425b88a31ba2212c18b8363115e)))) (q (q (ReplayFast.packedGroup 6 0xb40058041172e2a6c1274041809606ac02088d48097002c0258a85102d01ae057830700b60382025c02d00962e5c032c00b1501012e016800b008228e410280b51026209c264804b00af205440d82ed03f5012e13380cd060d0106016800b0d8201d2016c00b00122042010c05d01bd002e021800b004209841164021805a010c01080db04d20d8c6e88878805b008400580ad0996010c0168269024a09c402080cf012e004409d8887110613a44408087111101061348154805b002c056802d0326012a016c021005a02b40c4848109d2002c05682810996064c021849f0106290c20f838b0286044c15282e505fa34b2016c04304da002c140809701fe04ac17e81228043222c0218057008209a400580cf012e004409d802d004222da016c04300820424005802d04d20b4c05884eb015a132c2408179100a1e54281817f110d015e02b8043008209a400580cf012e004409d888280af010c020810908be19842408269005a002c02b82d311e6232c058864b11c6107c24f8d8080af010c020810900ae0d741ad88a280af190c02180410212117c330848109d202b4134802d001601fc26587f1100220143b287950a06038405880a300f2015c032841f118603ec08c40658316231c24f81b51a21015e453841f115501060568041148e064c0b64041808200b4056805711a6229446b88d50242372a02bc1a90159010601680ad03261a44060800b0082012e1038084808302b40d484cb03261204141824903662292016c02d0086002c03f80410212043c0254041815a00b4005807f032601040e0816d05060084240895f0ffe36bc03582b3054d0106021800b00fe09b407080a3015202b40d4802d0326025c1418143114a04ec1ae8dcb135e0212016c00b008601fc0568193011a00b40c8816c805b010c005807f04da02341408097093e04ac07f82fd030d002e43f802d00860da401680db00860d8c1348dd110f21224021826906820d8c1bd82e104e204940568041001615cc1bb82711111002e05683350912010c134834106c60dec1708271021204940c5800b118e09d41ac88f10d0a18b46e58229134a1fb43f986410c9203cc23c875f0de6077c14686831c3614b41184041891202b4455857306ee22b2016c87f00ae02b402184fb00ee09840f0802d00ca0d04084819704b204d447988cb008222f2032c0a5005b010c03b805709f602241a082590086078413081350e8a0b841b0810909d602b42658489005a027c21085030f561bcc340863d0c860bcc06584f500ca11d204fc8c70166237a044c4eb00ee015c05684cb0912022421083a50a061ea46d7809f00d7064c02181a9028622fc6e5870b02da0444315806a813f02b426583a5008602b40d4809f117d02260c480ac80ef01dc445404191c615cc210848909960cd41728275011223a426e8495085e010431586830fc21f9c3ae876f0f2a0a3c28180ef032a129418d84548083137422b804108a501de03b80570086042413480ad099613ec2448171023a1b4c0cf838305f622e208ec489015a132c0218171118e02cc15088de80ef029402b80ad091201da052c0ad03260a0a03bc4cb0352234c03b88a480af21fc04c80a500862b1c02b8043158e220402180ad158e04a408484890996222c20d81c109d602cc1ae8503023a22c2094c4890382132c0c98295050605940b6850306ba04760d1802080af010c056811d0212015c0218109015a132c4458489083613ac05985031bc209f208ec1a90326235414a81650521029605681a90086132c0c984fb014a02640468295114a2334141816509120d740598503054a04cc3d340a5814a04a2046c26d011903ee08e80fa821f07e414f40fb893e043a059c41b098e12241d240ad81b6010c1a08269108e1cfc056819b0166036407d8157819e08ea09dc43506e1036e0218df91471025e169807913bd020e05884db141e020c6ff80a7012e0e6c0fe80da825b2a0444241158c5a090a041c4db010504261a082c4801707b400540cf8146078a004c145001103060218a430542050a043c41f0715010e0058874807f082407a400b808600fc5e1826f0016127c12880868097222c0c18878801700fc021896f10fe1224060888b09d6002c44480cf1101002e01f8bc301820aac021826f001621e40258109013222243cf82570fda228c1a988c4821304ac04b40c1807e010c1378bc300160d143668a9b09ba09c41ba86a10c56030423e8489010e21fa060c8790182222a061c4e90275025e05381088113122421084e9164e055a021c887011200fc5e180c3022a211c444887703b2024c04b888109f20f8c26d8083014e010a08ac08903ca00fa061c12d011200fc1318271038a0be40ac888910f61fcc3fa8599030a18b406186f30dea220c14984890229071601f8bc30112098c138812d108e056444487f70b3218b413b8881083e080c04b821101de1224091887e830b11f424f849510fe220c274818481130224443419f91e623c427d86d31402095c4634089833e02244458159024221da0cfc03f04c6022427d86d3111600fc500812d0307222412b887a81130224443417189d610841f983be8113222c0b8803f0112122443f818310ee08ac44040899786067c0c1884710ee0224440419f908e21dc2658076830701fc24f823482e3) (q (ReplayFast.packedGroup 6 0xae2498022804f009c01183d316821124408815b17c5009e24f8023802e320407a81ad18f5005e63d802316820f5c00b80f5081231e401b849d09220ae4002401780462d041eb8c7b002e28bc07a840918f21634026802b004d01360118b4107ae31ec07a840918f23e246328447190e11245f1858d009a31dc1568289010e05cc24a8c1d000a0ad4046812b014d01360118b4107ae31ec0268c79081203d2026c14500462d041eb84a1002e28bc12e402782f61282011c0f518f602841e88c790046013403480df004e01d403686e10df501d62ac8561190a049c63240279682037c070815b029e2f8c0138c1c808701d4079826f0086010407e80fb01f2002c125807b01ca0cec0ee8b93012608bc42380c7110103963a487f5170a220203dc0f310e9010e079887501e603f45cb807b00160c9426a807501f603e41378263049607740218869070e024c07281c6808716641ae85c70442180c4f88043108e1e943f68dad09da220a07ec075111103ee137888681f3098c43b40f1857e002a072c7ef1da9038e02d8a72818f0ce45df407f8b3607aa03dc33d0676217a015c0c7001605f40bb807f00f600aa06cc1ad039a3552063c00b02fa066205cc9f1110d02d602b859e81670ea41d140ab891a21fa050c3b710fd027e1d9887e80030ed4000409b8d8a0f7a04bc14702ba30da048c015023500e667a8cf90bf233da00fc215003e2292010c03903aa00840ea85f30bf2345a047c05d0595019e01b8066802b004400a8080805b00b40058baf0419019e6e180b5073900260d2884e8003019c004879d0002059a042c3dd016621fa03ec45b04fe02e203cc49d102101d65d7800a80ab023c071401b8036078402a401b80ea1d3c131836100aa0c441bd801b022d01d602a81e704c6032c5c7804480df0684224809a80ab006c1b082630196252402a4065829e2cf200dc00b0282006a02bc51b043100a606580dc8037098c005801b120e015c443402586561c7a00dc26300360394167809705c2002c02b8029004a098c1b08381003618f4032885f111218b45d6847d0a1a1b4444d406580f20094032862d05f2015c014881100ea237c037885880eb0094032862d05c2002c014801b0c7a1b44286847d175a085c266886480af098c1b0800b00ae01d403cc00b01962e3a03ac2630036039403a8745059e025a03ac025001601d417780778e9e204203ac00b04c6006c1b08381004a00a403a85eb0b7e18b40508d3d019607443c3871e80eb18b417c8811108e220443a806f81e2080a014c02506c2098c0058381003618f45cb825501f20b8401480650c5a028471d8e910fe611f43f1406580160d84131805787022222014c00b00de221a012c0e510f1006e00d800a8043344c2f78d148037376400d82f904c6032c06e80df037e098c063802100360be407282631762031c07d401b84c601f4131838304c6040c084836504aa2eec1878313062a0b5c16c823f004a0244014812d00360ba407e80d88053037405580eb046500965dd830f06820d9416b823f00520092020c0a1013d00a61b2826304aa13c406e804501161042012c26306ca00942e48028804b098c5dd834506820404072836504aa1b1c07f802500ca01dc020807900ea015c31682030c8603bc078808505ee2042084c3651055040e11c813e8203182c2df40ff80ca01dc2ce807481f70d9413940f790a6069446640b3816604c407b82ae81e7002c05882690419036e1c8864b026d033e43f841d019b21640d288d2818705ac46e40c1851622e205ac54704d502ce09880b307860eac5b040b396b20edc6a340b1814a02b624e800a814b0294054c4d300150296719800a814712ac31340a185aa22542cc88e0813f040c46f409783c2032c0b1824106ca0bf201cc1d303aa17dc2ff8d9a8013002401c408d80122542044c009035d021e0048842810b002449b40798012243a03bc00911fd01d6004892e80cf00242114065801223b202bc00911dd014e60d810b02561274050812f01fa0602025c1a510b5010e24b84ef147d01060048866805b002441a888480172214004c009035206ac0058809005a0b0418a82050082002c00481ab00ad0106016800b001206ac1b6804309f6010441288231052089403a80b506ae205c41381b710250026004800b03262a02004c04b0016019403c880900862174004805300ee019a032c08500ca00b4160830d0622305c01680b5112608141608315015e021c14388ce810f012c469802d018615f443f4065810a00b405a8065008206340b088ce80cb229403280431846012c4698893020214d2032c04311ad012e032808500ea002c025407782c2063c19380a702dd010e0218087148d010e005804300ee06ac40b40778086021c4594057850e2082025c0771089010e043800b09f6208c03a805700860c2c31e8009028a021c27d804b061a0aea02bc043010e01da021c04300160fe2021c043104e00b413b80870992010c02b8812810f0194042cb970059020e75982a30339012e16088228083012c020802d0356069c03c8b97044a22ca03cc00b150a2132020c02d01060b041868079059a012c020869109f60de4185408380f213ec005896f104501e6025802d035601e45cb887c80f3012c020800b00a62a2203bc1ab11a901d6360802c8083) (ReplayFast.packedGroup 6 0x3122035c15f028e316a02ec09d18a5015602a81ad02922fda02acbff08122fe201bc055006e03fc0a481ad1a9900de0528055089201ac02e814702ba00dc0d686b1189900de01b8d3702d2315a035cc05035a302a02ec055018a2d9405f8d6c80ab02ac6c98d7b00aa2dcc05d8d5f02b60172030c0e501e101566bd8d890812357c0558d9300aa01762248c1480ab01540a38c5e80ab02ac6c98d8908121ac46af40238046119c0508d4c809300240248d08808f0c1411b8302808b10cc07c4029806200a2016c18d06260c8c61382130d2500ae02789fd10e9007e2c0801900120084443401d9892102462140118012004410f4019800e164405280c701ca007c02a80611b8600240158047010a017404483e9003203a4073807901620fa42c88009008e103402280dd005a0074100820f00d61b52058c01f00aa00ac0308dc3014a021400380c701ca1644004804701120fa42c584b9029603440e5821a811305cc261846b01d63b22030c0a5015a018203ccbe5069a16fa038c15d1675018600f80a50146102a02ac0a5014602c430a801f00aa023c042400b8016018202ac0b1003e102c6e1401f814a007c03c405181b201440a484091af101466a581ad1ab9012e028814716f5007e07e801f0c2a021400380a5003e03843058619028a164402380e50296034402d804b009d01465bf8b8308122e02025c7c500aa0aa200fc0fd0172007a00ec02d0039007e052801f005a27f40258051029602b440880cf003b033400d801c80a3029403c80a50056032c064804b01ca148400f802d0b7215044fe80c7019e033400e840f0972116c2ed8084809702940728521003e00b42dc854503da00ac0428c51005e0324058881102a2051c697843b180d00be0048d091a9e03d404280dd01ee00c40d88d2f041605441b787350e5a022200fc0a50056021405e800901ca14842df85bd01e6034c2928545003e03ec06e814b07d200c405b8ea917ca36a410e8811017200bc5ec8c511aca05444068d2f0e2a01c43a181c919e100be0258409188e32c45ea8d0502a220340178d270e1e1c540388e010e8633bc0dc805105020acc17f404b9a8e31045e88151101a347c38a80710e86072467540499a02073467e401f810a002406580d1009202b4408804b019e27c400f8d0881b3361c06c8d6a81ff35b46c481cd1aad03de6a78d651a1233c43b48bd8809327f402440cf819e03da07ec03d1b8500ae30a8580801700ac005406d80da002a03cc0790015019e033800a8137026c00540fb9cda002a07cc2330015006e00d800a81e7142c00540ef8d3a002a076c80b00150396282800a81c31b4400540d38d9e002a066c6c90015031e283800a817b02f401681e8818b06b40dd8b6c8167126c00540af987e31140e68c5081471244005409d828e302201ec009006e00f2031c0630295003e007800d00620aa201ec03d01c101b6269849b089210dc2238a4c80a7014c036409380120382046c08d012635dc2048d82812705240e68d66811b356c6a481ad1aa101fe0fa88fc8087010c5b5407780ee2d12037c06f19f901ee68e8d2301762d42036c06d1aa101de67480bb19d9010e0218d5280df2d2c05d8d0080db0e146b3406984460532029c053081202845ad40539a92119c5b1402b923a00ac2f5805309b20db403486c10daa2184051829880d323741b6802b0bd6014c5d586d51b52204417884d9058e225c01580530692096c3bb86f504a601fa015c02b1272184448e402b805624e2029c0530a16239c3e884d9058e01a4102822501de247444b859904a6045445b40698fa21364163806900de2512034c06909b20b1c08387331022225c03688dc80df01a4279806f0e662042037cead13e202ac0de406d89b2094c11e82eb013a024c0ce80ef022901a628988b680a7091c49c402b83260afc034800900a60c1c062802a80a71b2c28989fd00ee01bc02983ad112e01b4473406f80de01de04c88a880df144c03b806f11cd01de17382ed129d01be4fe889700db0adc46e406986da13c40768061101d002603680091105018646781a510a9012e06680499bae16fa021c0bb08ce35a2004c24b001603cc02180770092099c046807b015e117c0a2804b00c20c8450e813d060630ec08f800880c301a4030404b8d8a1b2c037804a815f012403d808d04ce01dc079800b0496091c46c888900df0cc41788779113e22bc15b88e280d30bc4034877880c3069442e404980ee010c0248145009d0126289800b00ee121c079824b011a0bc44438049111613cc2858061113a223c3168ead13e21a0c3f08daf139a392444a859100dd01862898879001602344438513049603cc03b82f10092222c27980610a162222030c077090e02bc005404980c201243bc40af837a3ab44f8408d808621f2043cb6f014235c2037c205015e01ba03dc3e3001613c456f86190c261d8c069841480ef01dc005407581ea2a440178b56802f005c1ca406d8f0e002a032c06502b6051c59f406580ca2f82035c6b5065101a6197832d10bd01664c7857e809b010c161402b840a01ac6fb4027861a3e52011cb5d08122d9200bc64b0c862562000cc7b004e31e407a8017010a00ac002800101a22e1a000c01719020fbc011812702ea0002011c017190218943be8e450aaa008c63280590165))) (q (q (ReplayFast.packedGroup 5 0x37c0a586b100160c1421c809717e5001607880b30035000605980f10032001c0308009015a028c0548001000a111c21b84491c0a00f401684c30116005c00a80130037103400f401581c2005200bc5130ab602da00ac811060a10e40394013815a204405980f10032001400480df0d62017401e808100be0e7428d80a30a32052c6fe85170016004c35a804700da00e444340138daa17a401380668017146428b80cd003617a2002c0b301e2002c0708581019a006405688110012028c0468085002a3b24002804d0cc200dc00b80d50bf217f40618c32800b002c00080b301e203842c08085006202b40408013003a02dc1a0805f002a028c0688ec90036033400c80ef1022024402a815d00b20c041b9800503863a6c00f4005810a00240028213063a0b7c012844d00a20084060401d816603c400580e10b02006404680ef13fa0102005c001016603c4056800b01a200745398580803b2044027830508720162005c0b3015a204405180a9010a160407680b50046002c014864311ad000605980f10032024c00480dd00b602b403c8011007a00d4051801d0002012c0358b8b08122e32035c3f103e623f2025cca3081232ca00ec009007a024c07880190066037402d80111022012c03f840b0039012e004806b102202240f888fd07da102c0254089974210245d1406b811201ac03fc3f100fd02265cd8409173901ee182843900f501e600482d080e72044076803d17d20e7402b803700e206b43348d2a80e32fd40ad814716a60b7461c4059811210240a48d26805318f405680f1195a026c014836d060a013e289804e805302b41b68009005210f402c836f00e1016604780730ace0162014c0ad001201e404e856716f200a4734409d815a01e4047c08f05b5026e2c0863d0136036a044cd1f035a346a043c0d101f501e603c840908ce2d3a03ccb4d0142346a038c0710812119c5a44071968e028467d406b9a0e102467f40398bd600242c08305087a00e42fd85fd1a5d01960388b5080a70024182843d19e9000e02980650006029403c8ae100d501e603280a500a601e400180a115f201aa03cc06500a6000c5b1899516d2027c043806b81e20394049803d086e0fec5f4406580ca2d8c5b481ad16e1019603280bf014235da032cd830376359a02ec01d089202cc04680b3003a1124029801d089202cc019806b00ca310c0a8805d1a4101ae0598c5302a201746984065803a00cc059840918920544694805d81ae10a407180f0803b019400e8be102a6303c059805d00d630442c68c0108122fea035c1ad1801007603580b300ca051c02e807918ba163400e4079835a) (ReplayFast.packedGroup 4 0x20440028001010a03c400c8049011a002416e80af02a202e46978147180e01e406880810d2607b4017829d01210026004800d002200c40198035001e00fc42f810d0f21000e00080b301e20064056881100120384001809301ba01e401a800f00b6004401f885f034a224a001c0050006002c0438084801702cc0788061000632b4207400381e2038400280010166006405688110016000c03d89b7060a10e402980d100622de407a8d1d1a62339c5e581391a45000e05180b3015203b400580b501e232b404584b9000a000400c80ad1022002413d8013001a0044018803b00fa000c037804301ea14ec76581f10ace025447b80768027144c0788cad011617ac00c8009016e004c07a872914e6018c068800300de01d4021806900ed004e0458513016e0d1c0f680f1195a130405480ed01c2006400380090a7e07fc2bf8567012a29cc06880c902ae000c037804300ee196413c8105071a0dac1648064801703c40708005000202cc056804901320a5c0f6802a800b000405980f10032001c056881100c2002405180a9088e10dc2248e05007a2fa41ce8079005a130c0458017000a038407683050872015c69a80710cd200da002c009016603c400c80ad007a01e422384491c0a001c0548061086e0e7401684c30116005c0008811000a)) (q (ReplayFast.packedGroup 1 0x2cc0788019015a02a400280030b0201240468085001201e404080d100be02e46a78d6517b233c400581390a2627f404180f4801702cc0018581015a) (ReplayFast.packedGroup 0 0x29400080611d6200040598007014e063c02240018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25964 : (runProg 6 (evenMask 217) (s25964,get4 s25964 0) p25964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h20 h60 h64 h79 h80 h84 h99 h103 h104 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4189 u15 15) u20 20) u79 79) u84 84)
  have u81 := (R (R (R (R Z4190 u15 15) u20 20) u79 79) u84 84)
  have u33 := (R (R (R (R Z4191 u15 15) u20 20) u79 79) u84 84)
  have u97 := (R (R (R (R Z4192 u15 15) u20 20) u79 79) u84 84)
  have u72 := (R (R (R (R (R Z4768 u8 8) u15 15) u20 20) u79 79) u84 84)
  have good : Claims4 f s25964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1131,(R Z6198 u99 99),Z1131,Z1131⟩,⟨Z1969,(R Z7260 u99 99),Z1969,Z1969⟩,(R Z2861 u64 64)⟩,⟨⟨(R Z191 u84 84),(R (R (R (R Z5199 u15 15) u20 20) u79 79) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1307,(R Z6458 u99 99),Z1307,Z1307⟩,⟨(R u60 Z2248 60),Z7506,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z491,(R (R Z5323 u20 20) u84 84),Z491,Z491⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z6628 u64 64) u104 104),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u16 Z2453 16),(R (R Z7652 u99 99) u104 104),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3357⟩,⟨⟨(R Z613 u80 80),Z5992,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1656 u80 80),(R Z6923 u99 99),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7801 u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4931 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1154,(R Z6264 u104 104),Z1154,Z1154⟩,⟨Z2047,Z7310,Z2047,Z2047⟩,(R u49 Z2895 49)⟩,⟨⟨(R u72 Z275 72),(R (R Z5222 u15 15) u79 79),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1349,(R Z6498 u99 99),Z1349,Z1349⟩,⟨(R Z2293 u124 124),Z7525,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3207⟩,⟨⟨Z528,(R (R Z5373 u20 20) u84 84),Z528,Z528⟩,⟨(R u93 Z1495 93),Z6676,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),Z7692,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3424⟩,⟨⟨(R Z721 u80 80),(R Z6026 u64 64),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6996,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2762,Z7846,Z2762,Z2762⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4985,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1195,Z6376,Z1195,Z1195⟩,⟨(R u106 Z2173 106),Z7356,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u60 Z3003 60)⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R (R Z5248 u15 15) u79 79),(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨Z1383,Z6544,Z1383,Z1383⟩,⟨(R u109 Z2326 109),(R Z7541 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3293⟩,⟨⟨(R Z563 u79 79),(R (R Z5417 u20 20) u84 84),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1528 93),Z6794,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),(R Z7726 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3503⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R Z6068 u99 99),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1830,Z7091,Z1830,Z1830⟩,Z2785,Z3799⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5076 u20 20) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u72 Z1230 72),(R Z6420 u104 104),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2197,Z7390,Z2197,Z2197⟩,(R Z3048 u124 124)⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),(R (R Z5283 u15 15) u79 79),(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨Z1413,(R Z6584 u99 99),Z1413,Z1413⟩,⟨(R u109 Z2363 109),Z7559,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3318⟩,⟨⟨Z579,Z5774,Z579,Z579⟩,⟨(R u93 Z1581 93),(R Z6850 u99 99),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2591 49),Z7761,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3572⟩,⟨⟨(R u93 Z1070 93),Z6116,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,Z7183,Z1871,Z1871⟩,(R u103 Z2829 103),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4904 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1137,Z6208,Z1137,Z1137⟩,⟨Z1975,(R Z7267 u104 104),Z1975,Z1975⟩,Z2867⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z5206 u15 15) u20 20) u79 79) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1323,Z6466,Z1323,Z1323⟩,⟨(R u60 Z2259 60),Z7510,(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z497,(R (R Z5340 u20 20) u84 84),Z497,Z497⟩,⟨(R u29 Z1474 29),Z6644,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7661 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3375⟩,⟨⟨Z618,(R Z6000 u104 104),Z618,Z618⟩,⟨(R (R Z1733 u33 33) u42 42),Z6948,(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,⟨(R u113 Z2708 113),(R Z7806 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4936 u15 15) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,Z6288,Z1167,Z1167⟩,⟨(R (R Z2054 u8 8) u39 39),Z7314,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,Z2942⟩,⟨⟨(R u72 Z285 72),(R (R Z5229 u15 15) u79 79),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1355,Z6508,Z1355,Z1355⟩,⟨(R u109 Z2314 109),Z7529,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z537 u15 15),(R (R Z5380 u20 20) u84 84),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u93 Z1499 93),Z6684,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2524 49),(R Z7700 u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3456⟩,⟨⟨(R u16 Z793 16),Z6038,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1818,Z7029,Z1818,Z1818⟩,Z2772,Z3759⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5058 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1199,Z6384,Z1199,Z1199⟩,⟨(R u106 Z2177 106),(R Z7365 u99 99),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u60 Z3008 60)⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z5256 u15 15) u79 79),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1392,Z6552,Z1392,Z1392⟩,⟨(R u45 Z2332 45),(R (R Z7545 u64 64) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3300⟩,⟨⟨Z567,Z5469,Z567,Z567⟩,⟨(R u93 Z1532 93),(R Z6820 u99 99),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2557 113),(R Z7736 u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3531⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6078,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1835,(R Z7119 u99 99),Z1835,Z1835⟩,Z2809,Z3816⟩⟩,⟨⟨⟨Z141,(R (R Z5087 u20 20) u84 84),Z141,Z141⟩,⟨(R u72 Z1241 72),Z6430,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2209,Z7491,Z2209,Z2209⟩,(R u60 Z3054 60)⟩,⟨⟨(R u65 Z446 65),(R (R Z5302 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1423 60),(R Z6594 u99 99),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2383 45),(R Z7589 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3323⟩,⟨⟨(R u16 Z584 16),Z5954,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1594 93),(R Z6858 u104 104),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2612 113),(R (R Z7772 u99 99) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3582⟩,⟨⟨(R u93 Z1083 93),(R Z6136 u99 99),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7206 u99 99),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2835,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4921 u15 15) u20 20) u79 79) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1142,Z6216,Z1142,Z1142⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z7278,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,Z2873⟩,⟨⟨Z244,(R (R Z5210 u15 15) u79 79),Z244,Z244⟩,⟨Z1335,Z6474,Z1335,Z1335⟩,⟨(R u106 Z2269 106),(R Z7514 u104 104),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3158⟩,⟨⟨(R u106 Z501 106),(R (R Z5352 u20 20) u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u93 Z1486 93),Z6656,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),Z7671,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3385⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6008,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1737 u33 33) u42 42),Z6952,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨Z2734,Z7818,Z2734,Z2734⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4942 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1179,Z6356,Z1179,Z1179⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z7319 u64 64),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z2979⟩,⟨⟨(R u72 Z289 72),(R (R Z5235 u15 15) u79 79),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1359,Z6520,Z1359,Z1359⟩,⟨(R u109 Z2318 109),(R Z7533 u99 99),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3243⟩,⟨⟨Z547,(R (R Z5386 u20 20) u84 84),Z547,Z547⟩,⟨(R u29 Z1504 29),Z6696,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2529 49),(R Z7707 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3488⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z6052,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1822,Z7083,Z1822,Z1822⟩,Z2776,Z3763⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5062 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1210,Z6396,Z1210,Z1210⟩,⟨(R u106 Z2182 106),(R Z7371 u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3018⟩,⟨⟨(R u72 Z380 72),(R (R Z5263 u15 15) u79 79),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1396,Z6564,Z1396,Z1396⟩,⟨(R u45 Z2339 45),Z7549,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3310⟩,⟨⟨(R u16 Z571 16),Z5593,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1536 93),(R Z6831 u104 104),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2576 49),(R Z7743 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3545⟩,⟨⟨Z980,Z6086,Z980,Z980⟩,⟨Z1858,Z7131,Z1858,Z1858⟩,(R u103 Z2816 103),Z3824⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5152,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1249 u84 84),Z6440,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z2236 u99 99),Z7495,(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u60 Z3061 60)⟩,⟨⟨Z471,(R (R Z5308 u15 15) u79 79),Z471,Z471⟩,⟨(R u60 Z1432 60),(R Z6604 u104 104),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7606 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3331⟩,⟨⟨Z599,Z5974,Z599,Z599⟩,⟨(R Z1628 u64 64),Z6869,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2628,(R Z7777 u99 99),Z2628,Z2628⟩,Z3596⟩,⟨⟨Z1108,Z6178,Z1108,Z1108⟩,⟨Z1940,(R Z7239 u99 99),Z1940,Z1940⟩,Z2844,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4925 u15 15) u79 79),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1146,Z6246,Z1146,Z1146⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z7291 u64 64),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,Z2881⟩,⟨⟨(R Z268 u8 8),(R (R Z5217 u15 15) u79 79),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1345,Z6486,Z1345,Z1345⟩,⟨Z2277,Z7520,Z2277,Z2277⟩,(R Z3182 u64 64)⟩,⟨⟨(R u106 Z505 106),(R (R Z5363 u20 20) u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1490 93),Z6664,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),Z7680,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3412⟩,⟨⟨Z714,Z6016,Z714,Z714⟩,⟨(R u106 Z1755 106),Z6957,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2749,(R Z7832 u64 64),Z2749,Z2749⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4957,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1187,(R Z6366 u99 99),Z1187,Z1187⟩,⟨(R u106 Z2165 106),Z7347,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u106 Z2991 106)⟩,⟨⟨Z300,(R (R Z5243 u15 15) u79 79),Z300,Z300⟩,⟨Z1370,(R Z6534 u99 99),Z1370,Z1370⟩,⟨(R u109 Z2322 109),(R Z7537 u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3260⟩,⟨⟨(R Z559 u79 79),(R (R Z5404 u20 20) u84 84),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1508 29),(R Z6712 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2549 113),(R (R Z7711 u64 64) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3496⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6060,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1826,(R Z7087 u104 104),Z1826,Z1826⟩,Z2781,Z3774⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5069 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1225 u8 8),Z6408,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u106 Z2186 106),Z7377,(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3043⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R (R Z5268 u15 15) u79 79),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1409,(R Z6576 u99 99),Z1409,Z1409⟩,⟨(R u109 Z2359 109),Z7553,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3314⟩,⟨⟨Z575,Z5704,Z575,Z575⟩,⟨(R u29 Z1564 29),Z6842,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2587 49),Z7748,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3551⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6094,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z7146 u104 104),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,(R u103 Z2821 103),Z3829⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R (R (R Z5195 u15 15) u20 20) u79 79) u84 84),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1286 93),Z6450,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2240 u99 99),Z7502,(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z485 u42 42),(R (R Z5314 u20 20) u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1445,(R Z6612 u104 104),Z1445,Z1445⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7638,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3339⟩,⟨⟨Z606,Z5982,Z606,Z606⟩,⟨Z1650,Z6903,Z1650,Z1650⟩,⟨(R Z2675 u124 124),(R Z7784 u99 99),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3619⟩,⟨⟨Z1120,Z6188,Z1120,Z1120⟩,⟨Z1956,Z7251,Z1956,Z1956⟩,Z2852,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1133,(R Z6200 u99 99),Z1133,Z1133⟩,⟨(R Z1971 u104 104),(R Z7262 u99 99),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z2862 u64 64)⟩,⟨⟨Z194,(R (R (R (R Z5202 u15 15) u20 20) u79 79) u84 84),Z194,Z194⟩,⟨Z1315,(R Z6460 u99 99),Z1315,Z1315⟩,⟨Z2249,Z7507,Z2249,Z2249⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u106 Z492 106),(R (R Z5325 u20 20) u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6632,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R Z2456 u64 64),(R Z7653 u99 99),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3359⟩,⟨⟨(R Z614 u80 80),(R Z5994 u99 99),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1657 u80 80),(R Z6924 u104 104),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7803 u104 104),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4932 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1155,Z6268,Z1155,Z1155⟩,⟨(R Z2051 u39 39),(R Z7311 u99 99),(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u72 Z276 72),(R (R Z5223 u15 15) u79 79),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1350,(R Z6500 u99 99),Z1350,Z1350⟩,⟨(R u45 Z2297 45),Z7526,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3208⟩,⟨⟨(R Z533 u15 15),(R (R Z5376 u20 20) u84 84),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u93 Z1496 93),Z6678,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7697 u99 99) u104 104),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3425⟩,⟨⟨Z722,(R Z6028 u64 64),Z722,Z722⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z7004 u99 99),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2763,(R Z7848 u64 64),Z2763,Z2763⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4986,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1196,Z6378,Z1196,Z1196⟩,⟨(R u106 Z2174 106),Z7357,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u60 Z3005 60)⟩,⟨⟨(R u72 Z329 72),(R (R Z5249 u15 15) u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1388,Z6546,Z1388,Z1388⟩,⟨(R u109 Z2328 109),(R Z7542 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3294⟩,⟨⟨(R Z564 u79 79),Z5434,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1529 93),(R Z6798 u104 104),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2554 113),(R (R Z7733 u99 99) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3505⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R Z6070 u104 104),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1831,Z7092,Z1831,Z1831⟩,Z2786,Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5078 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u72 Z1235 72),Z6424,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2198,(R Z7397 u64 64),Z2198,Z2198⟩,(R Z3049 u124 124)⟩,⟨⟨Z406,(R (R Z5284 u15 15) u79 79),Z406,Z406⟩,⟨Z1416,(R Z6586 u99 99),Z1416,Z1416⟩,⟨(R u109 Z2364 109),Z7564,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3319⟩,⟨⟨Z580,Z5859,Z580,Z580⟩,⟨(R u93 Z1583 93),(R Z6851 u99 99),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2602 113),(R (R Z7769 u99 99) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3574⟩,⟨⟨(R u93 Z1076 93),Z6128,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7203,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u103 Z2830 103),Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4908,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1138,Z6210,Z1138,Z1138⟩,⟨(R Z1976 u104 104),(R Z7270 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2868⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z5207 u15 15) u20 20) u79 79) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,Z6468,Z1327,Z1327⟩,⟨(R u60 Z2261 60),(R Z7511 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u106 Z498 106),(R (R Z5341 u20 20) u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u29 Z1483 29),Z6648,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7662 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3380⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6002,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1734 u33 33) u42 42),Z6949,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,⟨(R u113 Z2713 113),(R Z7808 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4937 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1172,(R Z6292 u64 64),Z1172,Z1172⟩,⟨(R (R Z2055 u8 8) u39 39),Z7316,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z2946⟩,⟨⟨(R u72 Z286 72),(R (R Z5231 u15 15) u79 79),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1356,Z6512,Z1356,Z1356⟩,⟨(R u109 Z2315 109),(R Z7530 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z541,(R (R Z5381 u20 20) u84 84),Z541,Z541⟩,⟨(R u29 Z1501 29),(R Z6685 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2525 49),(R Z7702 u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3470⟩,⟨⟨(R u16 Z796 16),Z6046,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1819,Z7039,Z1819,Z1819⟩,Z2773,Z3760⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5059 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1201,Z6388,Z1201,Z1201⟩,⟨(R u106 Z2178 106),(R Z7367 u99 99),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z5257 u15 15) u79 79),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1393,Z6556,Z1393,Z1393⟩,⟨(R u45 Z2333 45),Z7546,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3304⟩,⟨⟨Z568,Z5475,Z568,Z568⟩,⟨(R u93 Z1533 93),(R Z6821 u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2558 113),(R Z7738 u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3533⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6080,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1836,(R Z7120 u104 104),Z1836,Z1836⟩,(R Z2810 u39 39),Z3818⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z5127,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1242,Z6432,Z1242,Z1242⟩,⟨Z2219,(R Z7492 u99 99),Z2219,Z2219⟩,(R u60 Z3055 60)⟩,⟨⟨(R u65 Z447 65),(R (R Z5303 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1425,(R Z6596 u99 99),Z1425,Z1425⟩,⟨(R u45 Z2385 45),Z7591,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3326⟩,⟨⟨Z585,Z5956,Z585,Z585⟩,⟨(R Z1604 u79 79),(R Z6859 u104 104),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2614 113),(R (R Z7773 u99 99) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3589⟩,⟨⟨(R Z1091 u81 81),Z6146,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1924,(R Z7207 u104 104),Z1924,Z1924⟩,Z2840,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4922 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1143,Z6224,Z1143,Z1143⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z7280,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,Z2875⟩,⟨⟨Z247,(R (R Z5211 u15 15) u79 79),Z247,Z247⟩,⟨Z1336,Z6476,Z1336,Z1336⟩,⟨(R u106 Z2270 106),Z7515,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3179 u64 64)⟩,⟨⟨Z502,(R (R Z5353 u20 20) u84 84),Z502,Z502⟩,⟨(R u93 Z1487 93),Z6658,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2491 49),Z7673,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3386⟩,⟨⟨Z671,Z6010,Z671,Z671⟩,⟨(R u106 Z1749 106),Z6953,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2736,Z7821,Z2736,Z2736⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4943 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1180,Z6360,Z1180,Z1180⟩,⟨(R u109 (R u106 Z2116 106) 109),Z7337,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u106 Z2982 106)⟩,⟨⟨Z290,(R (R Z5236 u15 15) u79 79),Z290,Z290⟩,⟨Z1360,Z6524,Z1360,Z1360⟩,⟨(R u109 Z2319 109),(R Z7534 u99 99),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3245⟩,⟨⟨Z548,(R (R Z5388 u20 20) u84 84),Z548,Z548⟩,⟨(R u29 Z1505 29),(R Z6700 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2530 49),(R Z7708 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3489⟩,⟨⟨Z883,Z6054,Z883,Z883⟩,⟨Z1823,Z7084,Z1823,Z1823⟩,Z2777,Z3765⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5064 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1216,(R Z6400 u64 64),Z1216,Z1216⟩,⟨(R u106 Z2183 106),(R Z7372 u104 104),(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3037⟩,⟨⟨(R u72 Z382 72),(R (R Z5264 u15 15) u79 79),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1406,(R Z6568 u64 64),Z1406,Z1406⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7550,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,(R Z3311 u124 124)⟩,⟨⟨(R u16 Z572 16),Z5608,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1553,Z6833,Z1553,Z1553⟩,⟨(R u49 Z2577 49),(R Z7744 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3546⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6088,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1859,(R (R Z7137 u99 99) u104 104),Z1859,Z1859⟩,Z2817,Z3825⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z5163,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1254,Z6442,Z1254,Z1254⟩,⟨(R Z2237 u99 99),Z7496,(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u60 Z3062 60)⟩,⟨⟨Z476,(R (R Z5309 u15 15) u79 79),Z476,Z476⟩,⟨(R Z1434 u20 20),(R Z6606 u104 104),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2411 109),Z7625,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3333⟩,⟨⟨Z600,Z5976,Z600,Z600⟩,⟨Z1639,Z6872,Z1639,Z1639⟩,⟨(R u60 Z2645 60),(R Z7779 u99 99),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3613⟩,⟨⟨Z1111,Z6180,Z1111,Z1111⟩,⟨Z1943,(R Z7240 u104 104),Z1943,Z1943⟩,Z2846,Z3876⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4926 u15 15) u79 79),Z35,Z35⟩,⟨Z1147,Z6256,Z1147,Z1147⟩,⟨Z2041,Z7307,Z2041,Z2041⟩,Z2884⟩,⟨⟨(R Z269 u8 8),(R (R Z5218 u15 15) u79 79),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1346,(R Z6490 u64 64),Z1346,Z1346⟩,⟨(R u106 Z2279 106),(R Z7522 u99 99),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3183⟩,⟨⟨Z506,(R (R Z5364 u20 20) u84 84),Z506,Z506⟩,⟨(R u93 Z1492 93),Z6666,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),(R Z7688 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3413⟩,⟨⟨(R Z718 u80 80),Z6020,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u106 Z1756 106),Z6972,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2750,Z7833,Z2750,Z2750⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4968,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1190,(R Z6368 u99 99),Z1190,Z1190⟩,⟨(R u106 Z2166 106),(R Z7352 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R Z2994 u124 124)⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z5245 u15 15) u79 79),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1380,(R Z6536 u99 99),Z1380,Z1380⟩,⟨(R u109 Z2323 109),(R (R Z7538 u64 64) u99 99),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3261⟩,⟨⟨(R Z560 u79 79),(R (R Z5407 u20 20) u84 84),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1509 29),(R Z6756 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2550 113),Z7712,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3498⟩,⟨⟨Z926,Z6062,Z926,Z926⟩,⟨Z1827,Z7088,Z1827,Z1827⟩,Z2782,Z3793⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5071 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z6412,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u106 Z2187 106),Z7378,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3044⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R (R Z5273 u15 15) u79 79),(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1410,(R Z6578 u99 99),Z1410,Z1410⟩,⟨(R u109 (R u106 Z2360 106) 109),Z7554,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u16 Z576 16),Z5711,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1566 29),Z6843,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2588 49),Z7754,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3563⟩,⟨⟨(R Z988 u81 81),Z6096,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1866 u99 99) u104 104),Z7152,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,Z2822,Z3830⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R (R (R Z5196 u15 15) u20 20) u79 79) u84 84),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u93 Z1287 93),Z6452,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2241 u99 99),(R Z7503 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u60 Z3072 60)⟩,⟨⟨Z486,(R (R Z5317 u20 20) u84 84),Z486,Z486⟩,⟨Z1451,(R Z6616 u104 104),Z1451,Z1451⟩,⟨Z2435,(R Z7643 u99 99),Z2435,Z2435⟩,Z3351⟩,⟨⟨Z607,Z5984,Z607,Z607⟩,⟨(R Z1653 u80 80),Z6907,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7785 u99 99),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3620⟩,⟨⟨Z1124,Z6192,Z1124,Z1124⟩,⟨Z1957,Z7252,Z1957,Z1957⟩,Z2853,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1134,(R Z6202 u104 104),Z1134,Z1134⟩,⟨(R Z1972 u104 104),(R Z7263 u99 99),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R Z2864 u64 64)⟩,⟨⟨(R u1 Z195 1),(R (R (R (R Z5203 u15 15) u20 20) u79 79) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1321,(R Z6462 u104 104),Z1321,Z1321⟩,⟨(R u60 Z2250 60),Z7508,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u106 Z495 106),(R (R Z5328 u20 20) u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1465 u84 84) u124 124),Z6634,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2467,(R Z7654 u99 99),Z2467,Z2467⟩,Z3372⟩,⟨⟨(R Z616 u80 80),(R Z5996 u99 99),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1658 u80 80),Z6946,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2681,(R Z7804 u104 104),Z2681,Z2681⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4933 u15 15) u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1158,Z6270,Z1158,Z1158⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z7312 u104 104),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u72 Z277 72),(R (R Z5224 u15 15) u79 79),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1353,(R Z6501 u104 104),Z1353,Z1353⟩,⟨(R u45 Z2303 45),Z7527,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3209⟩,⟨⟨(R Z534 u15 15),(R (R Z5377 u20 20) u84 84),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1497 93),Z6680,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2522,(R Z7698 u99 99),Z2522,Z2522⟩,Z3427⟩,⟨⟨(R u16 Z789 16),Z6034,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1789 u33 33),(R Z7010 u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2764,Z3756⟩⟩,⟨⟨⟨Z88,Z5010,Z88,Z88⟩,⟨Z1197,Z6380,Z1197,Z1197⟩,⟨(R u106 Z2175 106),(R (R Z7362 u99 99) u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u60 Z3006 60)⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z5252 u15 15) u79 79),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1389,Z6548,Z1389,Z1389⟩,⟨Z2329,(R Z7543 u104 104),Z2329,Z2329⟩,Z3298⟩,⟨⟨Z565,Z5458,Z565,Z565⟩,⟨(R u93 Z1530 93),(R Z6810 u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2555 113),(R Z7734 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3506⟩,⟨⟨Z936,(R Z6072 u104 104),Z936,Z936⟩,⟨Z1832,Z7093,Z1832,Z1832⟩,Z2787,Z3811⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5079 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1236,Z6426,Z1236,Z1236⟩,⟨Z2199,Z7489,Z2199,Z2199⟩,(R Z3050 u124 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z5299 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1417 60),(R Z6588 u99 99),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2365 109),(R Z7566 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3320⟩,⟨⟨(R u16 Z582 16),Z5907,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1590 93),(R Z6854 u99 99),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2603 113),(R (R Z7770 u99 99) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3575⟩,⟨⟨(R u93 Z1077 93),Z6132,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z7204,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u103 Z2832 103),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4911,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z6212,Z1140,Z1140⟩,⟨(R u103 Z2019 103),Z7272,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2870⟩,⟨⟨(R u65 Z232 65),(R (R Z5208 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1329,Z6470,Z1329,Z1329⟩,⟨(R u60 Z2262 60),Z7512,(R u60 Z2262 60),(R u60 Z2262 60)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z499,(R (R Z5342 u20 20) u84 84),Z499,Z499⟩,⟨(R u93 Z1484 93),(R Z6652 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7663 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3382⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6004,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1735 u33 33),(R Z6950 u99 99),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2720 113),(R Z7810 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4939 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1175,Z6352,Z1175,Z1175⟩,⟨(R Z2056 u8 8),Z7317,(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u72 Z287 72),(R (R Z5233 u15 15) u79 79),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1357,Z6514,Z1357,Z1357⟩,⟨(R u109 Z2316 109),(R (R Z7531 u99 99) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z542,(R (R Z5384 u20 20) u84 84),Z542,Z542⟩,⟨(R u29 Z1502 29),(R Z6688 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2526 49),(R Z7705 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3471⟩,⟨⟨(R u16 (R (R Z799 u8 8) u15 15) 16),Z6048,(R u16 (R (R Z799 u8 8) u15 15) 16),(R u16 (R (R Z799 u8 8) u15 15) 16)⟩,⟨Z1820,Z7054,Z1820,Z1820⟩,Z2774,Z3761⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5060 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1203,Z6390,Z1203,Z1203⟩,⟨(R u106 Z2180 106),(R Z7368 u99 99),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3012⟩,⟨⟨(R u103 Z342 103),(R (R Z5259 u15 15) u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1394,Z6558,Z1394,Z1394⟩,⟨(R u45 Z2337 45),Z7547,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3305⟩,⟨⟨Z569,Z5532,Z569,Z569⟩,⟨(R u93 Z1534 93),Z6829,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2574,(R Z7739 u99 99),Z2574,Z2574⟩,Z3534⟩,⟨⟨(R Z962 u17 17),Z6082,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1837,Z7122,Z1837,Z1837⟩,(R Z2812 u39 39),Z3821⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5146,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u72 Z1243 72),Z6434,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2222,(R Z7493 u104 104),Z2222,Z2222⟩,(R u60 Z3056 60)⟩,⟨⟨Z455,(R (R Z5305 u15 15) u79 79),Z455,Z455⟩,⟨(R u60 Z1426 60),(R (R Z6598 u64 64) u99 99),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2394 45),(R (R Z7597 u99 99) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3327⟩,⟨⟨Z593,Z5962,Z593,Z593⟩,⟨Z1606,(R Z6861 u104 104),Z1606,Z1606⟩,⟨(R u113 Z2616 113),(R (R Z7774 u99 99) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3591⟩,⟨⟨Z1095,Z6150,Z1095,Z1095⟩,⟨Z1936,Z7208,Z1936,Z1936⟩,Z2841,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4923 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1144,Z6228,Z1144,Z1144⟩,⟨(R (R u103 Z2027 103) u104 104),Z7281,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z2877⟩,⟨⟨Z256,(R (R Z5213 u15 15) u79 79),Z256,Z256⟩,⟨Z1337,Z6480,Z1337,Z1337⟩,⟨(R u106 Z2272 106),Z7516,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u106 Z503 106),(R (R Z5357 u20 20) u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1488 93),Z6660,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7674,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3388⟩,⟨⟨(R u16 Z682 16),Z6012,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1751,Z6954,Z1751,Z1751⟩,⟨Z2742,Z7825,Z2742,Z2742⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4946 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1181,Z6362,Z1181,Z1181⟩,⟨(R u109 Z2122 109),(R Z7344 u99 99),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u106 Z2989 106)⟩,⟨⟨Z293,(R (R Z5238 u15 15) u79 79),Z293,Z293⟩,⟨Z1368,Z6528,Z1368,Z1368⟩,⟨(R u109 Z2320 109),(R Z7535 u99 99),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3246⟩,⟨⟨Z554,(R (R Z5389 u20 20) u84 84),Z554,Z554⟩,⟨(R u29 Z1506 29),Z6704,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2531 49),(R Z7709 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3491⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6056,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1824,Z7085,Z1824,Z1824⟩,Z2778,Z3767⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5067 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1222 u8 8) u20 20),Z6402,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u106 Z2184 106),(R Z7374 u104 104),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3038⟩,⟨⟨(R u72 Z385 72),(R (R Z5266 u15 15) u79 79),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1407,(R (R Z6570 u99 99) u104 104),Z1407,Z1407⟩,⟨(R u109 Z2357 109),(R Z7551 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3312 u124 124)⟩,⟨⟨Z573,Z5668,Z573,Z573⟩,⟨(R u29 Z1555 29),(R Z6839 u99 99),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2578 49),(R Z7745 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3547⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6090,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1860,(R Z7139 u99 99),Z1860,Z1860⟩,Z2818,Z3826⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R (R (R Z5193 u15 15) u20 20) u79 79) u84 84),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u29 Z1255 29),Z6444,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2238,Z7497,Z2238,Z2238⟩,(R u60 Z3066 60)⟩,⟨⟨(R Z481 u42 42),(R (R Z5312 u15 15) u79 79),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1440,(R Z6608 u104 104),Z1440,Z1440⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7635 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3335⟩,⟨⟨Z601,Z5978,Z601,Z601⟩,⟨Z1643,Z6876,Z1643,Z1643⟩,⟨(R Z2651 u20 20),(R Z7780 u99 99),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3615⟩,⟨⟨Z1114,Z6184,Z1114,Z1114⟩,⟨Z1946,Z7242,Z1946,Z1946⟩,Z2847,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4927 u15 15) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,(R Z6258 u99 99),Z1148,Z1148⟩,⟨Z2042,Z7308,Z2042,Z2042⟩,(R Z2887 u104 104)⟩,⟨⟨(R Z270 u8 8),(R (R Z5220 u15 15) u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1347,(R Z6492 u64 64),Z1347,Z1347⟩,⟨(R u106 Z2281 106),(R Z7523 u104 104),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3195⟩,⟨⟨Z512,(R (R Z5367 u20 20) u84 84),Z512,Z512⟩,⟨(R u93 Z1493 93),Z6668,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),(R Z7689 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3417⟩,⟨⟨(R Z719 u80 80),Z6022,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1761 u97 97),(R Z6973 u99 99),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2754,Z7835,Z2754,Z2754⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4981,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1192,(R Z6370 u104 104),Z1192,Z1192⟩,⟨(R u106 Z2170 106),(R Z7353 u99 99),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z2999⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),(R (R Z5246 u15 15) u79 79),(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨Z1381,(R Z6538 u104 104),Z1381,Z1381⟩,⟨(R u109 Z2324 109),(R Z7539 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3263⟩,⟨⟨(R Z561 u79 79),(R (R Z5408 u20 20) u84 84),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1510 29),Z6759,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2551 113),Z7724,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3500⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6064,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1828,Z7089,Z1828,Z1828⟩,Z2783,Z3794⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5072 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z6414 u99 99),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u106 Z2188 106),Z7383,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R Z3046 u124 124)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),(R (R Z5279 u15 15) u79 79),(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1411,(R Z6580 u99 99),Z1411,Z1411⟩,⟨(R u109 (R u106 Z2361 106) 109),Z7555,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u16 Z577 16),Z5723,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1568 29),Z6846,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2589 49),Z7756,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3564⟩,⟨⟨(R u29 Z1044 29),(R Z6100 u64 64),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1867 u99 99) u104 104),Z7165,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,(R u103 Z2823 103),Z3831⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R (R (R Z5197 u15 15) u20 20) u79 79) u84 84),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1292 93),Z6454,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2242,(R Z7504 u104 104),Z2242,Z2242⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z488,(R (R Z5318 u20 20) u84 84),Z488,Z488⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6620 u104 104),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u16 Z2444 16),(R Z7644 u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3352⟩,⟨⟨Z611,Z5988,Z611,Z611⟩,⟨Z1654,Z6918,Z1654,Z1654⟩,⟨(R Z2677 u84 84),(R Z7789 u99 99),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3632⟩,⟨⟨Z1125,Z6194,Z1125,Z1125⟩,⟨Z1967,(R (R Z7257 u99 99) u104 104),Z1967,Z1967⟩,Z2856,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3886,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1135,(R Z6204 u104 104),Z1135,Z1135⟩,⟨(R Z1974 u104 104),(R Z7266 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z2866 u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z5204 u15 15) u20 20) u79 79) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1322,(R Z6464 u104 104),Z1322,Z1322⟩,⟨(R u60 Z2252 60),Z7509,(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z496,(R (R Z5335 u20 20) u84 84),Z496,Z496⟩,⟨(R u29 Z1473 29),Z6636,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2473,(R Z7655 u99 99),Z2473,Z2473⟩,Z3373⟩,⟨⟨(R Z617 u80 80),(R Z5998 u104 104),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1712,Z6947,Z1712,Z1712⟩,⟨(R u49 Z2682 49),(R Z7805 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4935 u15 15) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1161,Z6274,Z1161,Z1161⟩,⟨(R (R Z2053 u8 8) u39 39),Z7313,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u72 Z284 72),(R (R Z5226 u15 15) u79 79),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1354,(R Z6504 u104 104),Z1354,Z1354⟩,⟨(R u109 Z2313 109),Z7528,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3211⟩,⟨⟨Z536,(R (R Z5378 u20 20) u84 84),Z536,Z536⟩,⟨(R u93 Z1498 93),Z6682,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2523 49),(R Z7699 u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3452⟩,⟨⟨(R u16 Z790 16),Z6036,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z7011 u104 104),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z2769,Z3758⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z5057 u15 15) u20 20) u79 79) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1198,Z6382,Z1198,Z1198⟩,⟨(R u106 Z2176 106),(R Z7364 u99 99),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u60 Z3007 60)⟩,⟨⟨(R u72 Z332 72),(R (R Z5254 u15 15) u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1391,Z6550,Z1391,Z1391⟩,⟨(R u45 Z2331 45),(R Z7544 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3299⟩,⟨⟨(R u16 Z566 16),Z5464,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1531 93),Z6819,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2556 113),(R Z7735 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3528⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6074,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1834,(R Z7094 u64 64),Z1834,Z1834⟩,Z2796,Z3813⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z5083 u20 20) u84 84),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u72 Z1237 72),Z6428,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2207,Z7490,Z2207,Z2207⟩,Z3051⟩,⟨⟨(R u65 Z434 65),(R (R Z5301 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1420 60),(R Z6592 u99 99),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2382,(R Z7580 u104 104),Z2382,Z2382⟩,Z3321⟩,⟨⟨(R u16 Z583 16),Z5935,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1592 93),(R Z6857 u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2605 113),(R (R Z7771 u99 99) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3581⟩,⟨⟨(R u93 Z1082 93),(R Z6134 u99 99),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7205,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u103 Z2833 103),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4915,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1141,Z6214,Z1141,Z1141⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z7273,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,Z2871⟩,⟨⟨(R u65 Z233 65),(R (R Z5209 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,Z6472,Z1330,Z1330⟩,⟨(R Z2264 u42 42),(R Z7513 u99 99),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u106 Z500 106),(R (R Z5347 u20 20) u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u93 Z1485 93),Z6654,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7667,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3384⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6006,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1736 u33 33) u42 42),(R Z6951 u104 104),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨Z2731,(R (R Z7811 u64 64) u104 104),Z2731,Z2731⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4941 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1178,Z6354,Z1178,Z1178⟩,⟨(R u109 (R u106 Z2110 106) 109),Z7318,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u106 Z2978 106)⟩,⟨⟨(R u72 Z288 72),(R (R Z5234 u15 15) u79 79),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1358,Z6516,Z1358,Z1358⟩,⟨(R u109 Z2317 109),(R Z7532 u99 99),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3242⟩,⟨⟨Z546,(R (R Z5385 u20 20) u84 84),Z546,Z546⟩,⟨(R u29 Z1503 29),Z6694,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2528 49),(R Z7706 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3472⟩,⟨⟨(R u16 (R (R Z802 u8 8) u15 15) 16),Z6050,(R u16 (R (R Z802 u8 8) u15 15) 16),(R u16 (R (R Z802 u8 8) u15 15) 16)⟩,⟨Z1821,Z7082,Z1821,Z1821⟩,Z2775,Z3762⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5061 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1205,Z6392,Z1205,Z1205⟩,⟨(R u106 Z2181 106),(R Z7370 u104 104),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3015⟩,⟨⟨(R u103 Z345 103),(R (R Z5262 u15 15) u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1395,Z6560,Z1395,Z1395⟩,⟨(R u45 Z2338 45),Z7548,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3306⟩,⟨⟨(R u16 Z570 16),Z5592,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1535 93),(R Z6830 u99 99),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2575,(R Z7742 u104 104),Z2575,Z2575⟩,Z3540⟩,⟨⟨Z979,Z6084,Z979,Z979⟩,⟨Z1838,(R Z7128 u99 99),Z1838,Z1838⟩,Z2815,Z3823⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5148,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u72 Z1247 72),Z6436,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2225,Z7494,Z2225,Z2225⟩,(R u60 Z3060 60)⟩,⟨⟨Z459,(R (R Z5306 u15 15) u79 79),Z459,Z459⟩,⟨(R u60 Z1429 60),(R (R Z6600 u64 64) u99 99),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2409 109),(R Z7599 u99 99),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3328⟩,⟨⟨Z594,Z5966,Z594,Z594⟩,⟨(R u16 Z1623 16),Z6864,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2626 u99 99),(R Z7776 u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3594⟩,⟨⟨Z1107,(R Z6168 u64 64),Z1107,Z1107⟩,⟨Z1937,Z7209,Z1937,Z1937⟩,Z2843,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4924 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1145,(R Z6232 u64 64),Z1145,Z1145⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z7285,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,Z2879⟩,⟨⟨Z267,(R (R Z5216 u15 15) u79 79),Z267,Z267⟩,⟨Z1344,Z6482,Z1344,Z1344⟩,⟨Z2273,Z7517,Z2273,Z2273⟩,(R Z3181 u64 64)⟩,⟨⟨(R u106 Z504 106),(R (R Z5362 u20 20) u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1489 93),Z6662,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),Z7678,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3390⟩,⟨⟨Z696,Z6014,Z696,Z696⟩,⟨(R u106 Z1753 106),Z6955,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2748,(R Z7826 u64 64),Z2748,Z2748⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4947 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1186,Z6364,Z1186,Z1186⟩,⟨(R u106 Z2164 106),(R Z7345 u104 104),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z2990⟩,⟨⟨Z298,(R (R Z5241 u15 15) u79 79),Z298,Z298⟩,⟨Z1369,(R Z6532 u64 64),Z1369,Z1369⟩,⟨(R u109 Z2321 109),(R Z7536 u99 99),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3258⟩,⟨⟨Z558,(R (R Z5403 u20 20) u84 84),Z558,Z558⟩,⟨(R u29 Z1507 29),(R Z6708 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2532 49),(R Z7710 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3495⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6058,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1825,(R Z7086 u99 99),Z1825,Z1825⟩,Z2780,Z3773⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5068 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1224 u8 8) u20 20),Z6404,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u106 Z2185 106),(R Z7375 u104 104),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3042⟩,⟨⟨(R u72 Z391 72),(R (R Z5267 u15 15) u79 79),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1408,(R (R Z6572 u99 99) u104 104),Z1408,Z1408⟩,⟨(R u109 Z2358 109),Z7552,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3313 u124 124)⟩,⟨⟨Z574,Z5694,Z574,Z574⟩,⟨(R u29 Z1557 29),(R Z6840 u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2579 49),(R Z7746 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3550⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6092,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1864,(R Z7142 u99 99),Z1864,Z1864⟩,(R u103 Z2819 103),Z3827⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R (R (R Z5194 u15 15) u20 20) u79 79) u84 84),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u93 Z1281 93),(R Z6448 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2239 u99 99),Z7501,(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z483 u42 42),(R (R Z5313 u20 20) u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1442,(R Z6610 u104 104),Z1442,Z1442⟩,⟨(R u109 Z2420 109),Z7637,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3337⟩,⟨⟨Z605,Z5980,Z605,Z605⟩,⟨Z1645,Z6887,Z1645,Z1645⟩,⟨Z2660,(R Z7782 u99 99),Z2660,Z2660⟩,Z3617⟩,⟨⟨Z1119,Z6186,Z1119,Z1119⟩,⟨Z1948,(R Z7248 u99 99),Z1948,Z1948⟩,Z2850,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4928 u15 15) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1149,(R Z6260 u99 99),Z1149,Z1149⟩,⟨Z2044,Z7309,Z2044,Z2044⟩,(R Z2889 u104 104)⟩,⟨⟨(R Z273 u8 8),(R (R Z5221 u15 15) u79 79),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1348,Z6496,Z1348,Z1348⟩,⟨(R u106 Z2283 106),Z7524,(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3206⟩,⟨⟨Z522,(R (R Z5371 u20 20) u84 84),Z522,Z522⟩,⟨(R u93 Z1494 93),(R Z6672 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),Z7691,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3422⟩,⟨⟨(R Z720 u80 80),Z6024,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z6974 u104 104),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2757,Z7844,Z2757,Z2757⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4982,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,(R Z6372 u104 104),Z1193,Z1193⟩,⟨(R u106 Z2171 106),(R Z7354 u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u60 Z3000 60)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5247 u15 15) u79 79),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1382,(R Z6540 u104 104),Z1382,Z1382⟩,⟨(R u109 Z2325 109),(R Z7540 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3292⟩,⟨⟨Z562,(R (R Z5414 u20 20) u84 84),Z562,Z562⟩,⟨(R u93 Z1527 93),Z6774,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2552 113),Z7725,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3501⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R Z6066 u99 99),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1829,Z7090,Z1829,Z1829⟩,Z2784,Z3795⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5073 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1229,(R Z6416 u99 99),Z1229,Z1229⟩,⟨Z2189,Z7386,Z2189,Z2189⟩,(R Z3047 u124 124)⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),(R (R Z5281 u15 15) u79 79),(R (R (R u72 Z404 72) u80 80) u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨Z1412,(R Z6582 u99 99),Z1412,Z1412⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z7556 u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3317⟩,⟨⟨(R u16 Z578 16),Z5757,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1580 93),(R (R Z6848 u99 99) u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2590 49),Z7757,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3566⟩,⟨⟨(R u29 Z1057 29),Z6114,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1869 u99 99) u104 104),Z7174,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,(R u103 Z2827 103),Z3854⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R (R (R Z5198 u15 15) u20 20) u79 79) u84 84),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u93 Z1293 93),Z6456,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2247,Z7505,Z2247,Z2247⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u106 Z489 106),(R (R Z5322 u20 20) u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1462 u124 124),(R Z6624 u104 104),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u16 Z2450 16),Z7647,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3353⟩,⟨⟨(R Z612 u80 80),Z5990,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1655 u80 80),Z6922,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7797 u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3633⟩,⟨⟨Z1127,Z6196,Z1127,Z1127⟩,⟨Z1968,(R Z7259 u99 99),Z1968,Z1968⟩,Z2859,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25964 ok25964)
