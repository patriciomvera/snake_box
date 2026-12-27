import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s31591 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 108864805060676) (lf 57349)) (node (lf 7046897705) (lf 116553870327875) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 900815587817930792) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487820872) (lf 1130494775464869902) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 4899282953) (lf 3482023) (lf 4899282953) (lf 4899282953)) (node (lf 16308953267) (lf 117658348077086) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 8265006130714777223212) (lf 16309199059) (lf 16309199059)) (node (lf 7584194665) (lf 1130517868967493702) (lf 7584194665) (lf 7584194665))) (node (node (lf 29139004465157) (lf 16107724912) (lf 29139004465157) (lf 29139004465157)) (node (lf 136902151184567) (lf 117659958689846) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810643) (lf 9150593965840568942644) (lf 1810643) (lf 1810643)) (node (lf 140204444672183) (lf 7305739390291907379208) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14966579343) (lf 1116999921515298860) (lf 14966579343) (lf 14966579343)) (node (lf 1663171) (lf 9297969746852769595420) (lf 1663171) (lf 1663171)) (node (lf 1843409) (lf 1008923970718318670) (lf 1843409) (lf 1843409)) (node (lf 3195139) (lf 101164599672846) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3457359) (lf 9076870055333542608976) (lf 1335435)) (node (lf 59926403915789) (lf 1135023662652096579) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 963870381587218472) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664621449416) (lf 1130511268542185492) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 3020136461) (lf 3391869) (lf 3020136461) (lf 3020136461)) (node (lf 134702591025317) (lf 15033172008) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482325) (lf 819750794927980590) (lf 16443482325) (lf 16443482325)) (node (lf 9224480056519836713138) (lf 138004279427176) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087519248516) (lf 918841536836894748) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2056383) (lf 112163608428616) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 9371954895824997842998) (lf 6510321741) (lf 6510321741)) (node (lf 66528440393833) (lf 8560226073697495678984) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1351843) (lf 107214463942708) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 9372080982320913285148) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 9298276029010826690656) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 7674728322658879438870) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 1135039055815114819) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 1117002666804314152) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574799) (lf 1130504672680280102) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 918828892453707908) (lf 13087522846) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730989123407855638) (lf 136350985551916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038151) (lf 1135002771931119662) (lf 14967038151) (lf 14967038151)) (node (lf 139104933028069) (lf 16846323828) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 819742003734659206) (lf 878307491057238046) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389107741) (lf 139651667968076) (lf 8389107741) (lf 8389107741)) (node (lf 16980353229) (lf 9371909865326282195008) (lf 16980353229) (lf 16980353229)) (node (lf 16712114361) (lf 7305739392490930634764) (lf 16712114361) (lf 16712114361))) (node (node (lf 1368103) (lf 918839882200670272) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 9150368773764572102686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 1130494775062216712) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 114360215797796) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3309923) (lf 4764852231) (lf 4764852231)) (node (lf 368681) (lf 117658213859356) (lf 368681) (lf 368681)) (node (lf 7583965261) (lf 1080981565829988392) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735727) (lf 1130538758749208632) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5435940877) (lf 13423370312) (lf 5435940877) (lf 5435940877)) (node (lf 9076653869361651826838) (lf 100067638165556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711852233) (lf 8265006135112823734324) (lf 16711852233) (lf 16711852233)) (node (lf 69827109511255) (lf 8559964864919107715080) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10478164998020038606860) (lf 107215269134376) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 138552827412566) (lf 12819292335) (lf 12819292335)) (node (lf 17114603743) (lf 9298276015816687157320) (lf 17114603743) (lf 17114603743)) (node (lf 16980590836) (lf 6125057700878335901710) (lf 16980590836) (lf 16980590836))) (node (node (lf 31338833174565) (lf 109964249645128) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035271) (lf 9298122870339612098590) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 698136016963354636) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 7674728341350577111096) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548871) (lf 3293509) (lf 13154222148) (lf 548871)) (node (lf 3154485291) (lf 131954482479182) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 1116988373152940072) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 1044920335231418382) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 109960357789828) (lf 3309941) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339638464533) (lf 138549069316126) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 1080958476085739564) (lf 16309182611) (lf 16309182611)) (node (lf 132507124957392) (lf 13288824902) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 83418980840616371454885892) (lf 16912449603) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136351858475188) (lf 138550679928886) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827027) (lf 7379562420672666271798) (lf 1827027) (lf 1827027)) (node (lf 140204310421719) (lf 8781478916191355863048) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15100797085) (lf 864786790463569966) (lf 15100797085) (lf 15100797085)) (node (lf 55531042086981) (lf 9150449837458353291292) (lf 55531042086981) (lf 55531042086981)) (node (lf 942187) (lf 1144052852273938510) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 8781587005880947834894) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3391829) (lf 15570141288) (lf 1089541)) (node (lf 11611226252) (lf 1080981565829988419) (lf 11611226252) (lf 11611226252)) (node (lf 121509793800333) (lf 1144014369366392872) (lf 121509793800333) (lf 121509793800333)) (node (lf 1126030764498567338) (lf 16845537300) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 95118293049483) (lf 3506557) (lf 95118293049483) (lf 95118293049483)) (node (lf 1098979476296319124) (lf 17046683688) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 134704470204565) (lf 864786791201767470) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 1130538761970434152) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10256632915856606773254) (lf 1080971123422527516) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056363) (lf 123158724870216) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 9150503900445091135552) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543863466164280) (lf 127552476479496) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 29140078370853) (lf 963877534721294388) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 86866653413406) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 137999849668635) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 8560226081394077073430) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260750) (lf 1144052856904466556) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523156041) (lf 963882476215304232) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438324271) (lf 1130531060959739942) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5301985295) (lf 11544059948) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 100067235512366) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577650839) (lf 8855401021365870575662) (lf 16577650839) (lf 16577650839)) (node (lf 136905641205941) (lf 7674476113383164837896) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 963870386419851398) (lf 107212987547678) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592287) (lf 16107044942) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 9372081002112122585152) (lf 1826911) (lf 1826911)) (node (lf 1024123) (lf 9076626823570268815372) (lf 1024123) (lf 1024123))) (node (node (lf 88859811120682653817520134) (lf 954868679756505152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 9371756724247253647390) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 1130511267736879112) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 9002839861568947552294) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3228009) (lf 9597689991) (lf 9597689991)) (node (lf 925741) (lf 138548935098396) (lf 925741) (lf 925741)) (node (lf 101553901350691461298487368) (lf 1144037459110920232) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1080995317913796782) (lf 936856485035114564) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 106505) (lf 639043) (lf 106505) (lf 106505)) (node (lf 31339772813353) (lf 12080234548) (lf 31339772813353) (lf 31339772813353)) (node (lf 136354475983060) (lf 7822320306140008218676) (lf 136354475983060) (lf 136354475983060)) (node (lf 69826975260727) (lf 8560027915313891016712) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14832345229) (lf 112163272884264) (lf 14832345229) (lf 14832345229)) (node (lf 17114325167) (lf 138553498501216) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 1117004865827618892) (lf 17114587295) (lf 17114587295)) (node (lf 2089087) (lf 6789149494732342476814) (lf 2089087) (lf 2089087))) (node (node (lf 2751782921) (lf 1135017065582231619) (lf 2751782921) (lf 2751782921)) (node (lf 128106595147913) (lf 9372080983420424912926) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 1130504670935449612) (lf 15638257831) (lf 15638257831)) (node (lf 3424565) (lf 8781541992974418231352) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 127556637229126) (lf 1138821)) (node (lf 11745452171) (lf 138551552344142) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 864790088797028392) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 1130537656418992142) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1006739467) (lf 3277175) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 12080021544) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158293) (lf 9371900847131911159852) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507124957392) (lf 1130531063778312272) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 99516339626117) (lf 17047249022) (lf 99516339626117) (lf 99516339626117)) (node (lf 499739) (lf 12885540928) (lf 499739) (lf 499739)) (node (lf 1728715) (lf 7896071254737473241142) (lf 1728715) (lf 1728715)) (node (lf 140204310192311) (lf 7305793433487435923464) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15033680028) (lf 1008901980485607470) (lf 15033680028) (lf 15033680028)) (node (lf 97926681115941660810297348) (lf 9150503880653881835548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 9150666041026793046100) (lf 1925349) (lf 1925349)) (node (lf 3482023) (lf 130851414065166) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 15972810860) (lf 1409392645)) (node (lf 3154436111) (lf 1135024766928781398) (lf 3154436111) (lf 3154436111)) (node (lf 990904631520952460) (lf 1116998268757737512) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727060930637) (lf 137998776500246) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112710479093893) (lf 3408255) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772698647) (lf 105564659515436) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 9150449847353957941294) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329169461) (lf 138005084799084) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10256777044239291965446) (lf 1135014318951071772) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362575917) (lf 139651399532616) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 1116998268757852224) (lf 8389369885) (lf 8389369885)) (node (lf 136905775554793) (lf 135249057988616) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99517413499013) (lf 878307492667850806) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 774706002561171486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 1130480481410842632) (lf 7047258149) (lf 7047258149)) (node (lf 3277079) (lf 130851950936086) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362461229) (lf 95667980976156) (lf 4362461229) (lf 4362461229)) (node (lf 53331750412361) (lf 1144026463994478632) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438094895) (lf 1130538757541249062) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 783713206178758790) (lf 13087653934) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669479) (lf 11677581358) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101255893) (lf 7379517383576880857140) (lf 15101255893) (lf 15101255893)) (node (lf 134705544077493) (lf 6789041405042750504968) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 221195) (lf 963877533244899358) (lf 221195) (lf 221195)) (node (lf 8523341879) (lf 123159530176596) (lf 8523341879) (lf 8523341879)) (node (lf 6510338079) (lf 1117002666804363336) (lf 6510338079) (lf 6510338079)) (node (lf 2056435) (lf 114358605185036) (lf 2056435) (lf 2056435))) (node (node (lf 127005338427527) (lf 1008911876090257472) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874309) (lf 864777995108745246) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 1130517864806744072) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 8781541983078813581350) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3195245) (lf 10134610055) (lf 10134610055)) (node (lf 11216124835161132335144) (lf 95668115193886) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 132506252353737) (lf 7084333445201925619756) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 1130534361507938372) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 14362001475) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136297) (lf 136351522422836) (lf 66524279136297) (lf 66524279136297)) (node (lf 778333) (lf 9298077846437966217268) (lf 778333) (lf 778333)) (node (lf 113039213253971786519593014) (lf 6789149491433807593480) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 10551960965571011592206) (lf 136352529055784) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953567416) (lf 139654083887216) (lf 12953567416) (lf 12953567416)) (node (lf 193520556818524) (lf 9371900864724097204300) (lf 193520556818524) (lf 193520556818524)) (node (lf 115457101795695841518534718) (lf 8781397854696597929998) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57727112241161) (lf 112155421147203) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490495625) (lf 963864884028997672) (lf 13490495625) (lf 13490495625)) (node (lf 16577781959) (lf 1130517865075179532) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 8781587028970692018232) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 8781695128555888640080) (lf 1204359)) (node (lf 7315234859) (lf 963886881576763476) (lf 7315234859) (lf 7315234859)) (node (lf 59928551661581) (lf 1135006070465789992) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664621465828) (lf 16845488142) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 99517816152213) (lf 13690830888) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544200348022960848916) (lf 7084360467899201519662) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16443662515) (lf 13959299099) (lf 16443662515) (lf 16443662515))) (node (node (lf 810733704834072708) (lf 878297595318222876) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1007679) (lf 131954281152576) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 9150485880549023481910) (lf 1663131) (lf 1663131)) (node (lf 9150697582724241866934) (lf 107761266884616) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 303139) (lf 1144021519413788718) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 1134992876326469660) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 9372081013107238862932) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 134150351650836) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943849737030778894) (lf 1144037461594194016) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028331806735) (lf 109956397858856) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623630630988) (lf 16845553686) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 918820095354028164) (lf 3539327) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424633258007) (lf 116559775957036) (lf 65424633258007) (lf 65424633258007)) (node (lf 12618104422856248672278) (lf 918829986730311726) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641320661) (lf 1130538762373087342) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 100615985488007) (lf 878297595452440606) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074909) (lf 123158993305676) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 9150539929242110165056) (lf 15101304989) (lf 15101304989)) (node (lf 136905775456441) (lf 82472767504396) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1026919682631049378) (lf 954863182198366262) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1035945575462789314) (lf 7379481342685233922078) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564549) (lf 1130485978969063432) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 828752498637864996) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (node (lf 532527) (lf 109961632350236) (lf 532527) (lf 532527)) (node (lf 7583965263) (lf 138546787237928) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735787) (lf 1130531062167699512) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 95668115988614) (lf 13087719478) (lf 95668115988614) (lf 95668115988614)) (node (lf 7010591510958326464662) (lf 131953073193006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950551) (lf 7379562419573154644020) (lf 16711950551) (lf 16711950551)) (node (lf 9150688575524852891828) (lf 81372987424776) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1269899) (lf 1134993975838007326) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 139652204838996) (lf 12953575607) (lf 12953575607)) (node (lf 8523604047) (lf 8855401035659521736776) (lf 8523604047) (lf 8523604047)) (node (lf 14020088513050675347516) (lf 6789068429939049660430) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1035923583015338118) (lf 1135014321366990912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614661) (lf 1116979577060179998) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927751) (lf 1130534357481406472) (lf 7449927751) (lf 7449927751)) (node (lf 3162407) (lf 114360350015526) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3211631) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 109961766567966) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 7896026213243641315372) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 13154607172) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 109963377180726) (lf 66524816023593) (lf 66524816023593)) (node (lf 778315) (lf 8265096207105371308084) (lf 778315) (lf 778315)) (node (lf 136905775538391) (lf 747672312182259720) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10671546511) (lf 878307491996762156) (lf 10671546511) (lf 10671546511)) (node (lf 614467) (lf 810733698323644444) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 9298276018015710412876) (lf 1843423) (lf 1843423)) (node (lf 1148555360443547838) (lf 7674674275065304383502) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 31338833158153) (lf 1080976073842098252) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035209) (lf 1135001672419213352) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 10403020812) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 134152767569976) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 8560226106682844512324) (lf 286725)) (node (lf 7046766601) (lf 116561319460942) (lf 7046766601) (lf 7046766601)) (node (lf 15772262603) (lf 95662746484776) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487820840) (lf 1130504671069667342) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9740205152082650513412) (lf 3178869) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308920467) (lf 123155906297886) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 8855301941074556616748) (lf 14295916691) (lf 14295916691)) (node (lf 7584194641) (lf 1044943975603830854) (lf 7584194641) (lf 7584194641))) (node (node (lf 46732801187861) (lf 16643981347) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184565) (lf 123157516910646) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810635) (lf 9298167918430513791028) (lf 1810635) (lf 1810635)) (node (lf 136905775440087) (lf 7674674271766769500168) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 122606218043535) (lf 1135014320024813612) (lf 122606218043535) (lf 122606218043535)) (node (lf 1728707) (lf 7084369465202851627036) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 1144031961552699470) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 7674737325460087685134) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3178833) (lf 130855843250256) (lf 1597579)) (node (lf 95119232770189) (lf 1135023667417153620) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1008906378532012072) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 1044920335634071572) (lf 7449976939) (lf 7449976939))) (node (node (lf 5167620109) (lf 3416479) (lf 5167620109) (lf 5167620109)) (node (lf 134702322458773) (lf 16107044904) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416773) (lf 7896026214343152943150) (lf 16443416773) (lf 16443416773)) (node (lf 2007157) (lf 1130534363923857512) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 107212853329948) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 13422411848) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 9150666024534118629430) (lf 8389402717) (lf 8389402717)) (node (lf 66528440393785) (lf 8781587002582412951560) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1368227) (lf 954862082686738484) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 774706000279437342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 9372063005305799114848) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 8560172038198548529174) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3473755) (lf 13221568645) (lf 13221568645)) (node (lf 855780147877691534) (lf 1135039060579942512) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929432590) (lf 1135017065582231592) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574767) (lf 1130511269750145062) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171471) (lf 1335336) (lf 1171471) (lf 1171471)) (node (lf 93696104703966975552176150) (lf 138550008840236) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14967038103) (lf 1144009971320078382) (lf 14967038103) (lf 14967038103)) (node (lf 139104933028053) (lf 16846340214) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 963857191810515078) (lf 900806791725080606) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564735) (lf 14227767374) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 9298239982621621616704) (lf 14832738461) (lf 14832738461)) (node (lf 16712016057) (lf 7674674273965792755724) (lf 16712016057) (lf 16712016057))) (node (node (lf 30239724216359) (lf 918841539252813888) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 9297942726354516951070) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 828747552714588168) (lf 15638241445) (lf 15638241445)) (node (lf 3408159) (lf 127554355527716) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3342691) (lf 2617434119) (lf 2617434119)) (node (lf 7583670313) (lf 123155772080156) (lf 7583670313) (lf 7583670313)) (node (lf 6510223433) (lf 1117010363385823272) (lf 6510223433) (lf 6510223433)) (node (lf 140203773485231) (lf 16845832248) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 122889) (lf 13690830915) (lf 122889) (lf 122889)) (node (lf 9076653868811560468630) (lf 105565196386356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950537) (lf 9150449850652492824628) (lf 16711950537) (lf 16711950537)) (node (lf 69827109511223) (lf 82472499068936) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663780156267462668) (lf 109962102112296) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292319) (lf 139652339056726) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 9372062992111659581512) (lf 15101321375) (lf 15101321375)) (node (lf 139105000128732) (lf 7305649321597894688782) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 22542605918217) (lf 954873077803057219) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 9371909846634584522782) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 1130481581190922252) (lf 16040927463) (lf 16040927463)) (node (lf 3359023) (lf 107764488110136) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548883) (lf 3342661) (lf 134153572876356) (lf 548883)) (node (lf 11745468587) (lf 136347495546947) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 1135002771930857512) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404873) (lf 1130531059349127182) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 109960357789828) (lf 3162487) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325255864357) (lf 139648580960286) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929188018558074372242) (lf 1116987273641574444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175186152) (lf 13288562758) (lf 16175186152) (lf 16175186152))) (node (node (lf 99516339626131) (lf 16913031292) (lf 99516339626131) (lf 99516339626131)) (node (lf 136352328261814) (lf 139650191573046) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827019) (lf 7527136373262611120182) (lf 1827019) (lf 1827019)) (node (lf 140204310421687) (lf 9002839845076273135624) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15101075615) (lf 107214061289518) (lf 15101075615) (lf 15101075615)) (node (lf 46734412128261) (lf 9150485866255372320796) (lf 46734412128261) (lf 46734412128261)) (node (lf 942147) (lf 8265105231896812109908) (lf 942147) (lf 942147)) (node (lf 3350935) (lf 9002947934765865107470) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 130857453863016) (lf 1409359877)) (node (lf 95119165653132) (lf 1117010363385823299) (lf 95119165653132) (lf 95119165653132)) (node (lf 990906280989769924) (lf 105558351282216) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68727060930667) (lf 1130494776001740822) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112710479093899) (lf 3539325) (lf 112710479093899) (lf 112710479093899)) (node (lf 1098977826827436180) (lf 95669054717996) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002017000365523092) (lf 7822284274044454305838) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867061) (lf 15570526312) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10256777031044682629126) (lf 1116978477548462108) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056347) (lf 131954818023496) (lf 2056347) (lf 2056347)) (node (lf 6241820701) (lf 9371864829330008408128) (lf 6241820701) (lf 6241820701)) (node (lf 1693419988264583224) (lf 9127690248) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 88255274378863047984037892) (lf 1116991674574110772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 1080950779504033822) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315726437) (lf 138005084799003) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 9076734915458884042774) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664227982) (lf 86871887822876) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412365) (lf 1080976068271767592) (lf 53331750412365) (lf 53331750412365)) (node (lf 61030076637231) (lf 137999850242086) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 43433863667727) (lf 11543273516) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015777091751) (lf 105564793733166) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164759) (lf 8855446057362144362542) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641074869) (lf 76974940848136) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 237595) (lf 954849988058832926) (lf 237595) (lf 237595)) (node (lf 8523358271) (lf 16643981390) (lf 8523358271) (lf 8523358271)) (node (lf 6510338135) (lf 918844280381472840) (lf 6510338135) (lf 6510338135)) (node (lf 1040507) (lf 101164465455116) (lf 1040507) (lf 1040507))) (node (node (lf 88859811120685952352403462) (lf 954870336271843392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 7527091324072197799966) (lf 57729796874311) (lf 57729796874311)) (node (lf 1099005867796758692) (lf 891797947497889800) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3522847) (lf 101166210285606) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3260777) (lf 10134560903) (lf 10134560903)) (node (lf 532521) (lf 139648446742556) (lf 532521) (lf 532521)) (node (lf 123709085556937) (lf 1117024657037197352) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788374702) (lf 1044942876092203076) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 663565) (lf 1597518) (lf 663565) (lf 663565)) (node (lf 66524279136309) (lf 116560312827956) (lf 66524279136309) (lf 66524279136309)) (node (lf 136353804878024) (lf 9150485879449511854132) (lf 136353804878024) (lf 136353804878024)) (node (lf 69826975162455) (lf 738665112927502344) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 990878240020267148) (lf 116561319460904) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325151) (lf 139653010145376) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 1135019264605536332) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529118) (lf 7305658328797149446158) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7046766631) (lf 1135017070347386952) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 819749693805658152) (lf 14027399365) (lf 14027399365)) (node (lf 16577847527) (lf 882790748511567884) (lf 16577847527) (lf 16577847527)) (node (lf 3359031) (lf 9076689898154307928120) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 130855172161606) (lf 1204357)) (node (lf 15772016811) (lf 139646433083459) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 900818886352863272) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 1130538755930636302) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9597722763) (lf 3309943) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740197) (lf 12214255656) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327672045637) (lf 8855401020266358947884) (lf 64327672045637) (lf 64327672045637)) (node (lf 16175136976) (lf 1130534362313244752) (lf 16175136976) (lf 16175136976))) (node (node (lf 117108525670533) (lf 878288799225069596) (lf 117108525670533) (lf 117108525670533)) (node (lf 1007677) (lf 116561118134336) (lf 1007677) (lf 1007677)) (node (lf 2056403) (lf 9150449851752004452406) (lf 2056403) (lf 2056403)) (node (lf 9372063017957968363734) (lf 7674728314962298044424) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 123158188507292) (lf 1116999921649516590) (lf 123158188507292) (lf 123158188507292)) (node (lf 117111747322053) (lf 9298077833243826683932) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 9298239993616737894484) (lf 1990885) (lf 1990885)) (node (lf 3514795) (lf 134149948997646) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 16509747308) (lf 2483134469)) (node (lf 7449468967) (lf 1144031961552699459) (lf 7449468967) (lf 7449468967)) (node (lf 990906280989720716) (lf 1135012667535654952) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68727060930605) (lf 1130534358420930582) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552835717) (lf 3441023) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508519) (lf 109962706092076) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 9298023799943902789678) (lf 65426780905495) (lf 65426780905495)) (node (lf 112434676557187077582389332) (lf 1269868) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 100615985488019) (lf 1144021518205829148) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575901) (lf 13690847308) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 1135012667535769664) (lf 15101305045) (lf 15101305045)) (node (lf 16712130805) (lf 6789041407241773760524) (lf 16712130805) (lf 16712130805))) (node (node (lf 125906229502117) (lf 918841538581725238) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 6641611579735509680158) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852630117) (lf 1130481580922486792) (lf 7852630117) (lf 7852630117)) (node (lf 3293463) (lf 8560036937906308562980) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 385069) (lf 98966515908636) (lf 385069) (lf 385069)) (node (lf 5436465225) (lf 123151745400872) (lf 5436465225) (lf 5436465225)) (node (lf 110621361578709332567834702) (lf 16845684774) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 86871016292486) (lf 12080144436) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802102669463) (lf 116559910174766) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150857) (lf 819754093462863924) (lf 14430150857) (lf 14430150857)) (node (lf 9298276040563618513108) (lf 7674485120582419595272) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1286299) (lf 1080971123556745246) (lf 1286299) (lf 1286299)) (node (lf 4228243487) (lf 131955623329876) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 1135017065582280776) (lf 6376054863) (lf 6376054863)) (node (lf 2056427) (lf 9396125708) (lf 2056427) (lf 2056427))) (node (node (lf 127005875298439) (lf 1080969471201927232) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120437257) (lf 918821190637289502) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 1044920334828765192) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 108862791794726) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 98966650126366) (lf 1466419) (lf 1466419)) (node (lf 123159329734856) (lf 7895990184446622285868) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856946281) (lf 1130537660042870852) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542185) (lf 138550545711156) (lf 35737953542185) (lf 35737953542185)) (node (lf 761939) (lf 1080962874132250676) (lf 761939) (lf 761939)) (node (lf 113038991888536552793096246) (lf 7305658325498614562824) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10551960982613777399830) (lf 138551552344104) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1597507) (lf 138555109113976) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 8265105227498765598796) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204310388959) (lf 91268994875406) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3825541157) (lf 112163272900684) (lf 3825541157) (lf 3825541157)) (node (lf 128106595131529) (lf 1008900880973791272) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 1130531059214909452) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 9076734934150581715000) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 127557308317776) (lf 1335431)) (node (lf 3020201997) (lf 1008922877850550356) (lf 3020201997) (lf 3020201997)) (node (lf 100344237589254090412032012) (lf 900819985864507432) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992019110461640) (lf 747682760227078164) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573477) (lf 639016) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509879316) (lf 810743595673223214) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880275) (lf 13959913552) (lf 16577880275) (lf 16577880275))) (node (node (lf 954848892909928580) (lf 878301993364799516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558540946620442) (lf 136352327729216) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9224371956932425629850) (lf 1116992771199713334) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372063017957162926262) (lf 7674737322161552801800) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 319523) (lf 819754092724666420) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 9298113862040845713436) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 9150593984532266614870) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 91269531746326) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3539287) (lf 4630814725) (lf 4630814725)) (node (lf 96218744414351) (lf 1144037463741677664) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197523471) (lf 954873077803057192) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016382146554406048989228) (lf 747687708499165220) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828891447050372) (lf 10469531676) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424633159703) (lf 117659287601196) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134471) (lf 8855355985369596788782) (lf 14430134471) (lf 14430134471)) (node (lf 136905641320629) (lf 16846274670) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 118208171532423) (lf 878300893987373086) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107765) (lf 131955086458956) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 9298113881832055013440) (lf 14832804045) (lf 14832804045)) (node (lf 16712130745) (lf 6789140486433576091660) (lf 16712130745) (lf 16712130745))) (node (node (lf 1026915284114751620) (lf 963870381587324982) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 963880284776317062) (lf 7527055295275178770462) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564517) (lf 738675560167014408) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 9002839860469435924516) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 4764803079) (lf 4764803079)) (node (lf 7583834159) (lf 112160655638556) (lf 7583834159) (lf 7583834159)) (node (lf 5436448841) (lf 139646433083432) (lf 5436448841) (lf 5436448841)) (node (lf 132507192090799) (lf 138001058201656) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 783713206178758790) (lf 12885450816) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 136351119769646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711868617) (lf 7527136372163099492404) (lf 16711868617) (lf 16711868617)) (node (lf 9298276040562678857908) (lf 6789077433839769534472) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1286173) (lf 1135014319085289502) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 123159664394326) (lf 12953575599) (lf 12953575599)) (node (lf 6375989279) (lf 9150593976835685220424) (lf 6375989279) (lf 6375989279)) (node (lf 14020088513050675216444) (lf 7305586271203111387150) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1035927981061849222) (lf 1144021520621748288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512069) (lf 1134993975838097438) (lf 13490512069) (lf 13490512069)) (node (lf 7449927719) (lf 1130537656016338952) (lf 7449927719) (lf 7449927719)) (node (lf 3211559) (lf 127554489745446) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3244399) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 112160789856286) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 9371765739143089799212) (lf 5839167571) (lf 5839167571)) (node (lf 7584211049) (lf 13154345028) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161436819) (lf 15033983072) (lf 14161436819) (lf 14161436819)) (node (lf 11511308765289750364200) (lf 112162400469046) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 680011) (lf 9150539922645040398388) (lf 680011) (lf 680011)) (node (lf 136905775538359) (lf 8781397851398063046664) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12819095703) (lf 918841537910636588) (lf 12819095703) (lf 12819095703)) (node (lf 680003) (lf 1008892084880736284) (lf 680003) (lf 680003)) (node (lf 15101321425) (lf 1080980466318344270) (lf 15101321425) (lf 15101321425)) (node (lf 1148555359906676926) (lf 8560117990604973473806) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 57728185999397) (lf 1117004870861127756) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638012041) (lf 1144008871808172072) (lf 15638012041) (lf 15638012041)) (node (lf 66528037642313) (lf 16845471756) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408193) (lf 135252279214136) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 114362363281476) (lf 548869)) (node (lf 57728185999369) (lf 117653516173379) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980235) (lf 1008901980485435432) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 1130512367651176462) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9195012228) (lf 3195253) (lf 9195012228) (lf 9195012228)) (node (lf 8929043885775664726162) (lf 131951999451166) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 900814488709169196) (lf 16309215443) (lf 16309215443)) (node (lf 7584161873) (lf 1130531063107223622) (lf 7584161873) (lf 7584161873))) (node (node (lf 10182836931262867980292) (lf 16643981379) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105565532897460) (lf 131953610063926) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056413) (lf 9150666023434607001652) (lf 2056413) (lf 2056413)) (node (lf 136905775440055) (lf 8560117987306438590472) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8191210140077751713934) (lf 1144021519279570988) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 7822284264148849655836) (lf 1613893) (lf 1613893)) (node (lf 827459) (lf 1117024657037197390) (lf 827459) (lf 827459)) (node (lf 3260675) (lf 8560181040999756775438) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3211601) (lf 134154378182736) (lf 1597587)) (node (lf 95119165653132) (lf 1144030866671910996) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510062301381) (lf 1116992771199516712) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943819) (lf 1130531059751780372) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167751181) (lf 3441021) (lf 5167751181) (lf 5167751181)) (node (lf 828761849185206420) (lf 16643981352) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14295802005) (lf 9371765740242601426990) (lf 14295802005) (lf 14295802005)) (node (lf 68727597867123) (lf 1099005862830047336) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 47830836371475) (lf 954848888547205148) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056371) (lf 116561655005256) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 9150485886046581620800) (lf 6510321693) (lf 6510321693)) (node (lf 66528440295481) (lf 114358336749576) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1400995) (lf 954870335466537012) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 783713199668396062) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1597603) (lf 9298276037806919712880) (lf 1597603) (lf 1597603)) (node (lf 3522833) (lf 107762206408726) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260774) (lf 1135043458626453624) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644899552838074382) (lf 1144024264971190312) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856700463) (lf 1130512369261789222) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3154370575) (lf 548904) (lf 3154370575) (lf 3154370575)) (node (lf 93696104730989123407757334) (lf 139649520484396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577650887) (lf 9298113871936450363438) (lf 16577650887) (lf 16577650887)) (node (lf 139104933028021) (lf 5239505895649074839560) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 963870386419851410) (lf 900827138461597726) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362592311) (lf 14362001486) (lf 4362592311) (lf 4362592311)) (node (lf 16980353181) (lf 9298276011418640646208) (lf 16980353181) (lf 16980353181)) (node (lf 1121531563521933496) (lf 8560117989505461846028) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88858040197222780681601030) (lf 105558351306816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 9371729702649489375262) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 1130504670667014152) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 7674674288259443916838) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3178857) (lf 4764917767) (lf 4764917767)) (node (lf 532525) (lf 131951865233436) (lf 532525) (lf 532525)) (node (lf 7583965257) (lf 1117015860944044072) (lf 7583965257) (lf 7583965257)) (node (lf 140203773452463) (lf 891820488761327684) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435940873) (lf 13691805772) (lf 5435940873) (lf 5435940873)) (node (lf 1515577) (lf 109963242962996) (lf 1515577) (lf 1515577)) (node (lf 1117015867253227720) (lf 9298023803242437673012) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 66528440148023) (lf 7231862342004387381256) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10537312397) (lf 109964249595944) (lf 10537312397) (lf 10537312397)) (node (lf 17114325175) (lf 131956428636256) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 963882476215320652) (lf 17114587351) (lf 17114587351)) (node (lf 16980590812) (lf 8781388847497343172622) (lf 16980590812) (lf 16980590812))) (node (node (lf 57727112241189) (lf 1080973874818842696) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012103) (lf 9372026940224896368670) (lf 15638012103) (lf 15638012103)) (node (lf 16577798375) (lf 1130494775330652172) (lf 16577798375) (lf 16577798375)) (node (lf 3178801) (lf 7674737348549831868472) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 8560226107782356140102) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 136352529055822) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710789) (lf 1144009971319816232) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915977) (lf 137998239629326) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13422895238) (lf 3211639) (lf 13422895238) (lf 13422895238)) (node (lf 64325255864341) (lf 11543085096) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 1135001672419491884) (lf 1744981) (lf 1744981)) (node (lf 132507124957392) (lf 16845946950) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 117108525670547) (lf 17046683683) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261812) (lf 109964048269376) (lf 136352328261812) (lf 136352328261812)) (node (lf 2056415) (lf 864791189248278582) (lf 2056415) (lf 2056415)) (node (lf 140204310323415) (lf 9076626821371245559816) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15101075613) (lf 954870335063883822) (lf 15101075613) (lf 15101075613)) (node (lf 97926681115943860034904130) (lf 7822338307344378200092) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106994141370981130044981282) (lf 9150593983432754987092) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3416479) (lf 114358739402766) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483101701) (lf 3473749) (lf 134155988795496) (lf 2483101701)) (node (lf 11611177100) (lf 1117010368419266646) (lf 11611177100) (lf 11611177100)) (node (lf 936861435992506508) (lf 1008911876090232872) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68726792478797) (lf 1130504671606538262) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552835723) (lf 3359103) (lf 112711552835723) (lf 112711552835723)) (node (lf 1098979476296204436) (lf 98967589650476) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1761367) (lf 8265006131814288850990) (lf 1761367) (lf 1761367)) (node (lf 66528305913909) (lf 16846225512) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10256777044239291965458) (lf 1116999920441557020) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1126004372394033306) (lf 136352864600136) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 8389369933) (lf 954868679756595264) (lf 8389369933) (lf 8389369933)) (node (lf 1693419988264484920) (lf 130851011411976) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 88255274414891845003001860) (lf 1116999922052169780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768226848834) (lf 1134993975837786142) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852597349) (lf 2056219) (lf 7852597349) (lf 7852597349)) (node (lf 3162391) (lf 114359276273686) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 10469310492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 1117004865827602472) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438291535) (lf 1130534359494672422) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 96217938911371) (lf 13087637548) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802505339063) (lf 109962840309806) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 9372062977818008420398) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 6051171642093026263048) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 253979) (lf 954870333990141982) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 16912449614) (lf 4228309039) (lf 4228309039)) (node (lf 6510338127) (lf 9371864833728054919240) (lf 6510338127) (lf 6510338127)) (node (lf 2072827) (lf 107761535320076) (lf 2072827) (lf 2072827))) (node (node (lf 100617059360903) (lf 963875879145463872) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 9150404802561591132190) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 1130512367248523272) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 7305793449980110340134) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 11208302727) (lf 11208302727)) (node (lf 925737) (lf 10603528222) (lf 925737) (lf 925737)) (node (lf 132505178579145) (lf 1144046255204073512) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788341934) (lf 1130531062973005892) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 663561) (lf 14227767363) (lf 663561) (lf 663561)) (node (lf 35737953558569) (lf 123157382692916) (lf 35737953558569) (lf 35737953558569)) (node (lf 136354475983048) (lf 9298059832039456702516) (lf 136354475983048) (lf 136354475983048)) (node (lf 69826975162423) (lf 8781388844198808289288) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1302559) (lf 123158389325864) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 136355548954736) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 1144026463994495052) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902398014) (lf 7674593210272011567118) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 31338833174537) (lf 1144024264971190339) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035269) (lf 864785690750451752) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 1130511268005314572) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 108863999754296) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 135253218738246) (lf 1597573)) (node (lf 8633859947400709554314) (lf 139651063988302) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 954862082686615592) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803273) (lf 10403037198) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476770955) (lf 3342711) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740181) (lf 12885426216) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 9150548925446248644652) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 1130537660848177232) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136348821) (lf 107212853018652) (lf 117110136348821) (lf 117110136348821)) (node (lf 516147) (lf 117660629778496) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 9298023804341949300790) (lf 1728667) (lf 1728667)) (node (lf 9372063017957968363702) (lf 8560172030501967134728) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15033958558) (lf 1135002771931029550) (lf 15033958558) (lf 15033958558)) (node (lf 125907840344261) (lf 9371864809538799108124) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 9372026969911710318676) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 9002839851673342902292) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 135256305746036) (lf 4630618117)) (node (lf 7449468943) (lf 1135030259721961539) (lf 7449468943) (lf 7449468943)) (node (lf 61028331806791) (lf 1144019866924613672) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722466349) (lf 1130537656955863062) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552966797) (lf 3473791) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508503) (lf 112161729380396) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672326) (lf 9371810776238875213870) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 112434676557187077582389300) (lf 2056300) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 118208171532435) (lf 878296495940796446) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389140541) (lf 116561923440716) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 1144019866924728384) (lf 15101305037) (lf 15101305037)) (node (lf 136905775554745) (lf 7674485122781442850828) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 125906229436549) (lf 100060793167926) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 6715398556030482104350) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 698139315229851656) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 747687705345048612) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 7583686701) (lf 100066027552796) (lf 7583686701) (lf 7583686701)) (node (lf 62128917192783) (lf 131948912164904) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567834670) (lf 1130511270958104632) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 95667109314694) (lf 13087703092) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968418967) (lf 117659421818926) (lf 135801968418967) (lf 135801968418967)) (node (lf 16711868629) (lf 7822239241346715402292) (lf 16711868629) (lf 16711868629)) (node (lf 9298276040563618513076) (lf 8559928836122088685576) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1302683) (lf 1116979577060089886) (lf 1302683) (lf 1302683)) (node (lf 8523341871) (lf 136353669906516) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 1144024264971239496) (lf 8523604055) (lf 8523604055)) (node (lf 2072701) (lf 134149814779916) (lf 2072701) (lf 2072701))) (node (node (lf 819750800901554310) (lf 1116998268757762112) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 963857187447881758) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 1130531058946473992) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 8560226090190170095654) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 100066161770526) (lf 3691421747) (lf 3691421747)) (node (lf 131956429430988) (lf 7379508371979579588652) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856946257) (lf 1130538759554515012) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013707411) (lf 15033172003) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023605) (lf 139650057355316) (lf 66524816023605) (lf 66524816023605)) (node (lf 761931) (lf 1116991671688085556) (lf 761931) (lf 761931)) (node (lf 113039213249465437307715638) (lf 7674593206973476683784) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 10551960982613777399822) (lf 139646432772131) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 139654620758136) (lf 565315) (lf 565315)) (node (lf 193520556818512) (lf 9298122895628379537484) (lf 193520556818512) (lf 193520556818512)) (node (lf 1148555360443678942) (lf 7231952417295469838350) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 2751766537) (lf 954875284275494988) (lf 2751766537) (lf 2751766537)) (node (lf 15638077641) (lf 1080958476085461032) (lf 15638077641) (lf 15638077641)) (node (lf 15503777959) (lf 137998105411596) (lf 15503777959) (lf 15503777959)) (node (lf 3506491) (lf 114361557975096) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3490125) (lf 1071971067906326608) (lf 1597575)) (node (lf 7315234853) (lf 1080980471888609364) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939109294114947084) (lf 918834384642424872) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020816129425608) (lf 1130494775867523092) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573461) (lf 14227767336) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916741) (lf 9297969756748374245422) (lf 14295916741) (lf 14295916741)) (node (lf 16577880243) (lf 13959651408) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087519248530) (lf 878307490923020316) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564851) (lf 138551351017536) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 8265105215404137693238) (lf 1810525) (lf 1810525)) (node (lf 9372058511608756486326) (lf 8560181037701221892104) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 352291) (lf 864790088998453300) (lf 352291) (lf 352291)) (node (lf 117111747289221) (lf 9371900838335818137628) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 9298167937122211463254) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 7674674279463350894614) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 9463472261) (lf 9463472261)) (node (lf 131403384971431) (lf 1117024657037197347) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465414) (lf 963880277192015912) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 1130494776941264932) (lf 1957999) (lf 1957999))) (node (node (lf 918828892453707914) (lf 13087506460) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93694038668630720082395158) (lf 123156845821996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16577650899) (lf 1080959575597367342) (lf 16577650899) (lf 16577650899)) (node (lf 139104664576181) (lf 1130538762775740532) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782210711) (lf 878301993499017246) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 136353133035596) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 9371900858127027437632) (lf 16980353237) (lf 16980353237)) (node (lf 16712114409) (lf 6789149493632830849036) (lf 16712114409) (lf 16712114409))) (node (node (lf 1026919682161262724) (lf 1144021519950659638) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035937878814244998) (lf 783713201815928862) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6778560549) (lf 1130493675550572552) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 101166076067876) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543626759) (lf 3228003) (lf 1543626759) (lf 1543626759)) (node (lf 925743) (lf 10469621788) (lf 925743) (lf 925743)) (node (lf 62128917192781) (lf 1008922871206674472) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 1130534360702631992) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1006739465) (lf 13087801408) (lf 1006739465) (lf 1006739465)) (node (lf 9076653869361651925142) (lf 138550143057966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101239497) (lf 864790089736650804) (lf 15101239497) (lf 15101239497)) (node (lf 2023543) (lf 7231799291609604079624) (lf 2023543) (lf 2023543))) (node (node (lf 10478164980977407000588) (lf 1144001175226966046) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 131955757547606) (lf 12953575583) (lf 12953575583)) (node (lf 8523603999) (lf 9150666034429723279432) (lf 8523603999) (lf 8523603999)) (node (lf 14020088513050138345532) (lf 7674521152677973508110) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8486322024707295297670) (lf 918844288233209928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 1144001175227056158) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798663) (lf 1130538755527983112) (lf 7986798663) (lf 7986798663)) (node (lf 3260711) (lf 135251071254566) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308936883) (lf 10603839518) (lf 16308936883) (lf 16308936883)) (node (lf 7718215763) (lf 864785691690139692) (lf 7718215763) (lf 7718215763)) (node (lf 7584211025) (lf 16845930564) (lf 7584211025) (lf 7584211025))) (node (node (lf 7748434236364146507923) (lf 16107044899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 12214452278) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 9371900851529957670964) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204444672231) (lf 91268592222216) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14966579351) (lf 107213927071788) (lf 14966579351) (lf 14966579351)) (node (lf 1614019) (lf 8264952078723155656732) (lf 1614019) (lf 1614019)) (node (lf 1843421) (lf 1135023662652096590) (lf 1843421) (lf 1843421)) (node (lf 9408965512754617893054) (lf 8781478919489890746382) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727112224777) (lf 1135019269370642508) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 819750793317302312) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 675618017685717006) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 7674737355146901635140) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 127556503011396) (lf 155655)) (node (lf 1400875) (lf 117660831105102) (lf 1400875) (lf 1400875)) (node (lf 1053954476615417994) (lf 1080959575597105192) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 108807751456828358694338600) (lf 1130517865209397262) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 109960357789828) (lf 3277173) (lf 109960357789828) (lf 109960357789828)) (node (lf 1482805) (lf 136350046027806) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 9371846803936382615596) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074449) (lf 1130534361642156102) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182981059645083369476) (lf 16644595832) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1116998273120780468) (lf 136351656640566) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810587) (lf 9372080995515052818484) (lf 1810587) (lf 1810587)) (node (lf 136905775308983) (lf 828737105475076104) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12953313437) (lf 810743593928343587) (lf 12953313437) (lf 12953313437)) (node (lf 46734412161093) (lf 8265006121918684200988) (lf 46734412161093) (lf 46734412161093)) (node (lf 843843) (lf 1135043453861691470) (lf 843843) (lf 843843)) (node (lf 3293443) (lf 108861181181966) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 135253889826896) (lf 7158066364012550996100)) (node (lf 11611226276) (lf 1008923970718318659) (lf 11611226276) (lf 11611226276)) (node (lf 114912724033677) (lf 1135007169977434152) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 137998642282516) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217805837) (lf 3473789) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098979476296319140) (lf 16912449576) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16443416725) (lf 7527136368864564609070) (lf 16443416725) (lf 16443416725)) (node (lf 68727329415253) (lf 1130537662458789992) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 47832447049751) (lf 954870333855924252) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400987) (lf 117661166649416) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 918839882334961728) (lf 6241820749) (lf 6241820749)) (node (lf 66528306077753) (lf 8781695088973470040072) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1466531) (lf 963869282075697204) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 900806791724859422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 137998775836694) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 108861718052886) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 11074117765) (lf 11074117765)) (node (lf 1071952929991475342) (lf 1144050657881211000) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 954875276826345512) (lf 1712209) (lf 1712209)) (node (lf 69826438324303) (lf 1044926383417786406) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5301854223) (lf 1597480) (lf 5301854223) (lf 5301854223)) (node (lf 101717107957927) (lf 98967723868206) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430036119) (lf 8265105211006091182126) (lf 14430036119) (lf 14430036119)) (node (lf 136905641205973) (lf 6789032397843495747592) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 963870385950048390) (lf 918841536971112478) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592303) (lf 15033172046) (lf 4362592303) (lf 4362592303)) (node (lf 9298167940976408625308) (lf 9372062987713613070400) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2056315) (lf 8781478918390379118604) (lf 2056315) (lf 2056315))) (node (node (lf 88859811084653856798556166) (lf 107215269249088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 810734799580200990) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 882790748243132424) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 8560118003799113007142) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 4765048839) (lf 4765048839)) (node (lf 7583834157) (lf 136349911810076) (lf 7583834157) (lf 7583834157)) (node (lf 7584096337) (lf 1135030259721961512) (lf 7584096337) (lf 7584096337)) (node (lf 1144046262788374758) (lf 1130512371275055172) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 663567) (lf 639011) (lf 663567) (lf 663567)) (node (lf 35737953558581) (lf 112162266251316) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159665344712) (lf 9371810779537410097204) (lf 123159665344712) (lf 123159665344712)) (node (lf 69826975260759) (lf 7305649318299359805448) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14832345237) (lf 112155286634531) (lf 14832345237) (lf 14832345237)) (node (lf 12819226783) (lf 136354475212896) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 1080976068271784012) (lf 14967038111) (lf 14967038111)) (node (lf 139105000128732) (lf 90169483231246) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 3825541159) (lf 1117002671837872200) (lf 3825541159) (lf 3825541159)) (node (lf 13490512009) (lf 9372062969021915398174) (lf 13490512009) (lf 13490512009)) (node (lf 15638257863) (lf 828747552983023628) (lf 15638257863) (lf 15638257863)) (node (lf 3195187) (lf 8560181064089500958776) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 114362497499206) (lf 1106053)) (node (lf 15772000427) (lf 138546787237955) (lf 15772000427) (lf 15772000427)) (node (lf 42336231399437) (lf 819754091852234792) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803301) (lf 1130534357884059662) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13422895236) (lf 3252619) (lf 13422895236) (lf 13422895236)) (node (lf 64324987297813) (lf 11677319208) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 9298113870836938735660) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175186128) (lf 1044949473161969744) (lf 16175186128) (lf 16175186128))) (node (node (lf 117110136283283) (lf 17046683715) (lf 117110136283283) (lf 117110136283283)) (node (lf 516157) (lf 112163071557696) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 7822284278442500816950) (lf 1826971) (lf 1826971)) (node (lf 140204310323383) (lf 101164197019656) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12886196380) (lf 963865983540813870) (lf 12886196380) (lf 12886196380)) (node (lf 97926681079912863791333380) (lf 7896125283639350624284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 9298167936022699835476) (lf 1892581) (lf 1892581)) (node (lf 3449251) (lf 127552879132686) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 135255500439656) (lf 4630585349)) (node (lf 1433647) (lf 1135024762163740739) (lf 1433647) (lf 1433647)) (node (lf 990906280989769868) (lf 1080969471201902632) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68726792478765) (lf 1130531059885998102) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95118293049477) (lf 3383707) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 100067101294636) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 8855301942174068244526) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329300533) (lf 138004682096748) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10256777044238822162438) (lf 1134992876326379548) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575925) (lf 138551887888456) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 1080969471202017344) (lf 6241755165) (lf 6241755165)) (node (lf 1693419988130267192) (lf 134149546344456) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 88255274414894044026257412) (lf 1144021519816441908) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217785703672605851654) (lf 1144001175226744862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 698134917183275016) (lf 7047258181) (lf 7047258181)) (node (lf 3211543) (lf 127553416003606) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 3154485289) (lf 94568469331996) (lf 3154485289) (lf 3154485289)) (node (lf 5436465229) (lf 1135019264605519912) (lf 5436465229) (lf 5436465229)) (node (lf 69826438291503) (lf 1130537658029604902) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 96217938911367) (lf 11677491246) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107859607) (lf 112161863598126) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 7084369478396991160372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664330421) (lf 6124958618387998687240) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 221203) (lf 963857187447791646) (lf 221203) (lf 221203)) (node (lf 4228309023) (lf 17046683726) (lf 4228309023) (lf 4228309023)) (node (lf 8523620447) (lf 1080973869248528456) (lf 8523620447) (lf 8523620447)) (node (lf 2089211) (lf 936825695555420172) (lf 2089211) (lf 2089211))) (node (node (lf 127005875364007) (lf 963877535526600768) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 9297978755151535980574) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 936833943771676680) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 7674737338654227218470) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 13355786375) (lf 13355786375)) (node (lf 925761) (lf 94568603549726) (lf 925761) (lf 925761)) (node (lf 132506252353741) (lf 1144050653250650152) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144045712696983726) (lf 138001863508036) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1225023080049508360) (lf 14228676692) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 66524816023607) (lf 131953475846196) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354475966664) (lf 8855355988668131672116) (lf 136354475966664) (lf 136354475966664)) (node (lf 69826975031351) (lf 90169080578056) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551816850382935736334) (lf 131954482479144) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 138554572243056) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 9298113888429124780108) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544365527102) (lf 8560036925811680657422) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57728185999399) (lf 1144024269602144328) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638012101) (lf 94563234840616) (lf 15638012101) (lf 15638012101)) (node (lf 16040911015) (lf 936833944040112140) (lf 16040911015) (lf 16040911015)) (node (lf 3211577) (lf 8560226100085774745656) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 1044949470007853136) (lf 1138823)) (node (lf 1417261) (lf 963886874261880899) (lf 1417261) (lf 1417261)) (node (lf 59929625468997) (lf 1116991671687872552) (lf 59929625468997) (lf 59929625468997)) (node (lf 9150666052579048063176) (lf 9530466318) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025331) (lf 13422362664) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544308438262509879364) (lf 9371909854331165917228) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577896691) (lf 1130538760359821392) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283269) (lf 878296495806578716) (lf 117110136283269) (lf 117110136283269)) (node (lf 516123) (lf 123158187999296) (lf 516123) (lf 516123)) (node (lf 2056395) (lf 9371810780636921724982) (lf 2056395) (lf 2056395)) (node (lf 9372063017957968232630) (lf 8781532959386884407304) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 15033958556) (lf 1135014320159031342) (lf 15033958556) (lf 15033958556)) (node (lf 112713432342661) (lf 1116978477548552220) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 9372062998708729348180) (lf 1925351) (lf 1925351)) (node (lf 3383707) (lf 114359142055956) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 3473751) (lf 2483200005) (lf 2483200005)) (node (lf 61026049777679) (lf 1135030264486920288) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523106831) (lf 918844280247222312) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792233005) (lf 1130538756467507222) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 774704907278172292) (lf 3506559) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 30239992635415) (lf 11543363628) (lf 30239992635415) (lf 30239992635415)) (node (lf 12617996332616565440534) (lf 900815588220796974) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 112434528969722038816768052) (lf 1130537662861443182) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 118209782145171) (lf 783713201077731358) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074925) (lf 117661435084876) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 8855392024062220468288) (lf 16980386013) (lf 16980386013)) (node (lf 16712130793) (lf 78074720927756) (lf 16712130793) (lf 16712130793))) (node (node (lf 810742502000967812) (lf 107214598160438) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127008023044231) (lf 7084333437505344225310) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693605) (lf 1130484879457419272) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 91270471270436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1543577607) (lf 1543577607)) (node (lf 385065) (lf 105563585773596) (lf 385065) (lf 385065)) (node (lf 6510223439) (lf 136347495546920) (lf 6510223439) (lf 6510223439)) (node (lf 110620845065368920025317422) (lf 1130512370469748792) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95668115988618) (lf 12214362166) (lf 95668115988618) (lf 95668115988618)) (node (lf 135801968320663) (lf 123156980039726) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101255881) (lf 9150404814656219037748) (lf 15101255881) (lf 15101255881)) (node (lf 9298276040563618382004) (lf 78074452492296) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1269907) (lf 1116999920575774750) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 138552693194836) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 9298113886230101524552) (lf 6376054815) (lf 6376054815)) (node (lf 14020088513050675347548) (lf 135249326424076) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1035927981531652258) (lf 1135012667535679552) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874249) (lf 1080950779504345118) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986864231) (lf 137997836976136) (lf 7986864231) (lf 7986864231)) (node (lf 3326245) (lf 8781587019075087368230) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3162479) (lf 11208417415) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 105563719991326) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131956429430984) (lf 7084369473998944649260) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584211053) (lf 13153894427) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013723795) (lf 15033720928) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 105565330604086) (lf 66524279119913) (lf 66524279119913)) (node (lf 778323) (lf 1135006070466002996) (lf 778323) (lf 778323)) (node (lf 140204444672243) (lf 8560036922513145774088) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 86441664369572064459407374) (lf 139651063988264) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 581699) (lf 139654889193596) (lf 581699) (lf 581699)) (node (lf 193520556802128) (lf 9298239989218691383372) (lf 193520556802128) (lf 193520556802128)) (node (lf 1148555360443678910) (lf 7305739393590442262542) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 7046766629) (lf 1008918479804039244) (lf 7046766629) (lf 7046766629)) (node (lf 14027399305) (lf 1116987273641295912) (lf 14027399305) (lf 14027399305)) (node (lf 9076870068535266164902) (lf 1130537656284774412) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 127555697705016) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 13959528528) (lf 1204363)) (node (lf 7315234829) (lf 1117009268907638868) (lf 7315234829) (lf 7315234829)) (node (lf 114912724082885) (lf 100060793061416) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117024664621465800) (lf 1130504671472320532) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 14362001448) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416787) (lf 7084369475098456277038) (lf 16443416787) (lf 16443416787)) (node (lf 16309182643) (lf 16846028880) (lf 16309182643) (lf 16309182643))) (node (node (lf 954862087049461892) (lf 900827138327379996) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564843) (lf 139650862661696) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 9150593966940080570422) (lf 6510321749) (lf 6510321749)) (node (lf 2039929) (lf 108860778528776) (lf 2039929) (lf 2039929))) (node (node (lf 417827) (lf 900827139937992756) (lf 417827) (lf 417827)) (node (lf 8412670172896167502018) (lf 9298275991627431346204) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 9371954913417183887446) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 9002839852772854530070) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971407) (lf 1117024662070427760) (lf 131403384971407) (lf 131403384971407)) (node (lf 100948774286038799349235726) (lf 1008916274136809512) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574827) (lf 16845668388) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7527046286980775231620) (lf 10603749406) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407855654) (lf 131952938975276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134423) (lf 1116988373153202222) (lf 14430134423) (lf 14430134423)) (node (lf 134706483601589) (lf 16375832692) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118209782145159) (lf 864777994370547742) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107757) (lf 138552156323916) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 9150548936441364922432) (lf 14832803997) (lf 14832803997)) (node (lf 136905641238713) (lf 7231952416195958210572) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8412526040113556504708) (lf 900827140743299136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 8855220868584682405918) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 747682759421771784) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 8781541981979301953572) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3260771) (lf 2617368583) (lf 2617368583)) (node (lf 4362444841) (lf 116558702215196) (lf 4362444841) (lf 4362444841)) (node (lf 6510223437) (lf 1135023662652096552) (lf 6510223437) (lf 6510223437)) (node (lf 132507192058031) (lf 1130537659237564472) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 122893) (lf 13422362691) (lf 122893) (lf 122893)) (node (lf 9076626847213796245654) (lf 139649654702126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950549) (lf 7822284277342989189172) (lf 16711950549) (lf 16711950549)) (node (lf 69827109511283) (lf 7674521149379438624776) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10478164998020038606868) (lf 1144021518340046878) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114341567) (lf 136353804124246) (lf 17114341567) (lf 17114341567)) (node (lf 15101321431) (lf 9372026963314640552008) (lf 15101321431) (lf 15101321431)) (node (lf 114852565098911132447113276) (lf 82472901722126) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2751782949) (lf 109956397858883) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 8265105202209998159902) (lf 14027399367) (lf 14027399367)) (node (lf 7986798631) (lf 16845438984) (lf 7986798631) (lf 7986798631)) (node (lf 3309863) (lf 7305793459875714990136) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 116558836432926) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 7822284272944942678060) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695761) (lf 936857584546742342) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 16107044931) (lf 1220629) (lf 1220629)) (node (lf 136901614297269) (lf 116560447045686) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827037) (lf 8265105214304626065460) (lf 1827037) (lf 1827037)) (node (lf 140204444672215) (lf 7231952413996934955016) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12819095695) (lf 1080971124496269356) (lf 12819095695) (lf 12819095695)) (node (lf 1630403) (lf 8855247889082935050268) (lf 1630403) (lf 1630403)) (node (lf 15101305041) (lf 1144030862041055310) (lf 15101305041) (lf 15101305041)) (node (lf 3187075) (lf 9076626824669780443150) (lf 3187075) (lf 3187075))) (node (node (lf 3825541129) (lf 1144026468625399884) (lf 3825541129) (lf 3825541129)) (node (lf 1663051) (lf 864786790262095912) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 1130485979371716622) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522881) (lf 8560181070686570725444) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p31591 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x465637b85a6912b1fdc44a4809913a216c2c641db8346076a3c4c7891011222e44d888aa327170430e487f9026195c424887ea323066c02c912d8bbe44b28c7c3dd0c2d463616881daa3170dd40178390a2ff0df48bf51898f6e1f0a8c3c213065946160cd85df057607228bfc04d22fd460e0cd85e1039146062f490e2a2ff0fbc1d2517d902645cc0e3517b801e00742e284a3074945e60b2800f0032129408d5177900a203a8bac7170e3217ac879517390921f7a8b7c81322de18028b8c50b0855130e2ce866e897f130c25f851aa2df2124436516d8c0e0ebc8878864a2d708cc0e350a380f6428a8b4c5c50946445a3ecc37d0fb1457e15d915ea2cf177425983b0a2cb451c02d886d01061e7e424879e85c317c403783be85bf0b7c18e82e0a2c716fc39e861c8e7f16fc39f861ca20f0664883515f8336457a8b0c4c7077d457e2ea806303911cd634b87350e310ee61bf83b8a2bb04bc3ee915b90fa1ec28acc3fb0119455e03a83bca11301ec8445155898a0ee20a4c50509fe0d943bc4145829200640a251538e02437a36dc2f30db545460d08047036d453e17482f315ed1b6e57882f915c51b5e36d85930dad453623585350865452e35586ad1a7545268a48b49089e2cea8a4c46108b22cca8a3c5d30c0d06fe2e481bea28b024c05b51438d2e1b52166c5c50da90b2616682c9065945061b082d89f13116406486451f1121be3fb886ea27f0454154471b812602ea38bc7170b321c6a0eec5f303b944f61ad909c916722cc3f6c8990fd944ee37286e1161544e6113822d041a02e289bc093017144d624086a0910b227444251338126034a898c295023144be0d2820d004d44b615981c88037006c2d3512b8bc20ebe1bb83aea2530ddc03383b0910f21f4443512784f20cb2892c04d0235448e0d185ef0b4d03e607c84bf09151f3e3e7889d0f3544863368864901b443c4114799901a226c3cc50d98032436288fc3d70796373288ec20b0485446e3548c14a233125c452882b913220aa88bc37d07e2010c1d251158b4e1d4434d851aa2270fbc30b48a18bc618623c6c8a10f1a21342b84897914a1cac3c7c78f112d1d5e2918756871f0dd41c743ad86ee0eb2888c7cd221f226c406510d8566306a0d5c19903551d663a48758a21701ac043510986ea16bc1e8838ea20f0a242d8803703591d8e3678762a20b1004290841a818315a41b5877a817b02f400880c0a2071d3c2b287110ef144060a68353019605d287fc61521fb11b434950fb86be1d3c37b8778a1f31d2c370876aa1ef0cfc31b875ca1eb214c42a87fc8ecb1d3c29b8764a1e71584878c74f06be1dea877c4b921db42043e241218a821d9208ec11d00260482047c1a10082171c15081bc811b023c007808c8f0701341d04781801a1e0c3c050eb8c4a101a1e0c079078143a63a786f70ef2142435050e78ae61dbc872c8ad10950f061bf84cd0be20f02871c1a3059e076a870c5b1035542ee1bf90baa1bf0d943bb50dd898a0efa86dc5e903b5436600f80d2a1af065429c818ea1ab14ec21750d384f20b6a868c04d023d433e86187ee8efb1d3c3be43bb86fe0eea866c47f0a35432e86486069113082c11247a9913a1ea243bc89b10ed1e263c48888a193430c43350c78b92013c1d150c590922022861c89d0f9d430634b8718a17f0b9c54843bb898e0f7c1dd50bd8bce42d285dc4c707be0efa85cc0f5065922d602582a3023d1f5e0bc88b48f171e2c3eb409d82b2027285bc37f077542d61bf83bca15717b42fa8244a1470dfc85547c1a1461f02859c63d049142c621f90af8f221f1a3cbc7970f811d5e3a48756916b034c00f8140904322d441050ad8e9e07742f785f30ef942ae2fa83bca15317cc0ed50a783460772852ca770312295a40fc81f214722bc42550a182260434013509f8d3a1c6284ec20b0491426e1bf83c0a133062c0c68a4aa12f420c2b9509586fe17d41e0509388fe12aa848c8af103d1eae43e87aa90e7223c439508f8d2e1b4a846c53721171d343b24805913a2012844c5f503b5421e4258831915e20c2842c7b710991e463c888208f2f1e5c4258572a107411c426483990aa20e2840c78f106941fe545907d963e061c535507b901221243ea47e98fd222643dc47778e9e1dda83cc805113a219a83bc15502b2034a83ac6ab06761d6a839c7e911322292838c20b048918862c787148c3f187c2c78620a0df16642ce8666a0db163c2c88666a0d71e4c4545069813e417a833c5eb0e29413e19e904ea0cb22b444f50638e961564320876aa0b70ce482d5061834a069c196505f841608a282ec4050a351d9e3a687668fff1d243ff505b8e9214c4355875aa0b321641b750578ff61ede45187b6a0ab0e041c1851aa0a702cc828c1b10455413e29886330eb9413613c904b84160cb2824c14b0a62057a42cd0470ff51ffe298875a8fb317141d2466d91361f62335c66b0b2e19b206cc0c72081035e06b801701b11e563ca87fe8eff1dfc42c858c916b220445a47e3915e1f8a823c8a3114141063a59040a08b1fe4821c8af0f8141062ad814d0c820d5c3b78175207f22dc3e4c8550f9122b645788ac8f7b22b445787f88f271e4c3de503d88aa40ee2a68572a073052c292833302bd40de0a68551069205ca2bbc403085515d62bb84f10ae9) (ReplayFast.packedGroup 6 0x18742f1868ea48f0ac45495245871e41e430240338066086c0d551c980c60ac48e452438b8e06f28a3c03b078e06b48649146a48309e41b082dca47f163c85a523d8b1e06ea91dc04100da48ba91cc5c3037548de86188670c0948d603385e122d5444e88983b0a46701040435231808208b2917c5e90b8648b60ed81d9037a41340dd522b8b9206f2914c31f0451489e2e481ba877b01bc1de522580820212911c069010d48062ea9200886717540f881c6885b10b428184329f7f17840338233086a3efa90ec2410bde429a882c241220944262e9886710ca20148879109089e0eba860c5f305ae43027b3d21d1ecd48861ac8370a43f15c43f3884ca43b039c7e0521b84f20a9290cc2130b4d45b62e985af22d9485e83688a0a42b123401c8390a4271044884521186ca0cb2907c15b241b15ac0c8520ba0de1c72904c06b0109481e29b8766a2df16ac33f916ea40b16ac33f8600a40717b484d52018b5e1a1430288650cda459a8ffc165023947f629a842aa3f7043c07e51f98b5a1c9c30351f78b720e428fac4a507491ce62f287390c3947ce13d80fca37301b404447318bca1cc48dc51f1a2ee0ec23c0c0910f011f664328600895312a43ec51eb80de42da8e7c56903094706202809ca37f1cf425551b183d6460a8cec097084643aa8bfd1650b5e00e44338805072145f62e983aea2cf017c11885d5038d45962d78604a26345cc8c14fbfa22644aa7b2c3a309553d8e7b28f6308723efa7b2c437086a3d92889c8150fc2071a882c5ef03b100363d5800ca1f317d41df50f7879e4592870c5ab238142b62ea91cea14b17648be507587de45fa3ebc0710fad413e0d190ac915f0df48f548a38cee46fa44ec067233922461bb91669103019c8d846db86da1b6a43ec0f52261218e0cc90e090c31d2487b47638e9a1d8a42fc55521f12176225910490ab17048894853a13242920afc14b02bd05be0a6816e82eb05340ba475f8e921d7a0d7c199035d06b60cc81ac82c3052c0b041638296058a0aec14b02b90e361ba838c82ef05340bb4173829a05ca0b8c14d02e1072e0cd81ca838b066c0e243b186ee0ec20e3c19b038d1dc63a587708edb1d2c3b6476b8e961daa424c749209d20063a490748eb71d243ad43b386ee0eca3aec7490eb91dbe3a5876e8f9720043e547bf90021efa3d2c8010f491fce42a87f2903b215442947f790aa20723d0c7f70f411e1e42487869027212440947b390921eca40dc88110351e8e44087a28fcf228c3f3478591461e1240cc8a310311fd645787f48fd722bc3f5484790fa224213bc89d04ed1636431858c908b21842c6484390be1632420c85d0b1913f642384fc907f210427e483d908613f23fac83d09f91fce42284fc8fcf20fc27e431b8fea0c6a3c2c7f3063509de3f38276801b1e1400647878f0e00328dbc5ed0771018603091b6a3df01ac8d4518380ce460a8abc37f22ad06fe0d081bea26b1d4489a40f9870603e2895c067225543ae1c090ea82431d3409051018ab64402883c1fb220d1e0e1be8782877701e41dd50bb80f242ea07ec15701f91a863a886a0842b069410a47758e9e1dd23bcc74f0ef11dee3a7877a83b3068c0ec41d78346075a203c381080d05ae0a9816a837b06840de41b9834206e20ddc1a1037507560d181d487430df41d043a786fa0e9a314c7530c511d863a68760877f0dfc1df4285834e0a12245c383091506de0d081b6830b05540c247ff86821ffa1d1c37d07450e7e1be839ea15301dc85444cd8be213328c0c0772301440e1b2910281831d3c06050c786fa431a8f6c5410ecd47ae21383a2a39b0c8c18f82da839317540cd91cd039147a603790b4a3cf046400f80b6a3cb01bc8f1c5ed21690b861f3837f098a0b828f0c16d032941361b0904ca3bf01b48c647e18fee1f828e0c201238147761b38194a3b70b1c19651d984b22b6a8ebc08523ab004406a51d3a24218128e8c04307e2442a41ac4fd106a12e28e7c1ef0e4a44b48e6d1210c0d42a60d182d72151430639990c0a31b068c8c651558be24552414c8a31051472e017808287230dd41c851bd8e8246f28e4c19b039145f60cd91b7046e45f20eec07703460b5c0ee508983464222015c02b010545ae0cd916aa38f12942754899896a13f441ac83511322102844c2cf2111471603a909aa38716bc2e7867b0c0946362f9918ca12b01ec84a486f90de1e828e0c6810c0945863f0858d0fee218a43cc07922c113361bf8079099a0efa42dc6570b1a21e444e885aa1cf153c8734871913a21c2447c5b9092a1ada43dc88f10f546fe10f85b50832468a8aec05b01e20aec259915d230546f625184ea8fe317043f851bb82f2050a8bfc043010d1fc6252917e8f6322bc3f8831a8f3b1ec443e879ca31f179c8c751b98d2e1c4a8dbc5d908760eba8dac59d0cd146ce24a8c14a3630ac48c143e9807e021a1dec37f0bce0fa41de51af8346422244ac6f3112a1f8286dc1a321b546b601f8084874b0df41d251ab8b2219a28d4c03d0109226e01e80868f5b226c3d651a789920b4c0a251a5852a0cb2896c19b2259468e311863aa34305940c751618bce0dfc1f29160a33f05e4069519d86ee0aec8b3918322e745cc409519b80ae020a8ccc4290846146a8c7c5c1231d465e2648146a1bb0dfc2f283e521b9)) (q (ReplayFast.packedGroup 6 0x15c49c1d0e50ed94e063628760a5930914124809325914ace95982a6a6ff0cd4958537d8a6205829bdc56b03294de60518160a39f0da43308776a32b1bf48ca431586d615a406087790cba4652162c36b239d0b0e1628315058519563118654906f154c23d8837096d4dde01685b121ed10ce02c84329edf01b483a4ed58bca1cdc30e4ecf9d9e080c0f48f6e9d9f3b3c0f58ed49d9b3b3c0ef8ecc9813302412c8c30a6df055c0ac936e9ccb0f3c1ea8e64a6eb17443908606a6c30a3c0d651d3900a3a3a60ac495051e305283dd17b2169071e8e981c683930ac40e44e7f8b7a41ea734d3611cfe0f1c734507b807641ea852c06721494dce0399132a6e303b47e0401b803a006a83dc38f20f606aa9b7c1a1008e009a747c5af071d223e84b875c8f131e244474e6b9d1e39ac741536d8bd619a29adc5c526b54dae193815302b202e405e8047044d0ebe1e483aea6d314640a9850702b202f405b804908554d9e2ae8174a6a716ac0f88604a6a314c41a0875ca08b41141b7525180f64942723c15302aa063a6fcc1e90406391a6f0c7bf11561d726e7c2b117f9003600681069b5f37846e78df91b5d373e6f0815302aa03ac07493511b9d4a6634392989bc341dc03493531bc14d9656a8257153d4d8e33d89e4a0ef4d4c83b536187960f447324de19bc23a6a83bce9b20ee37869b080e71bc14d860758e9a9cd70f14735535f82a605540c9535b87d64d6a9aec15302aa06426e5c2ff0551371e6e583c71b8d4d6e251839ea6b3016c1d8535783f2020a9aac3ef0e8618729a9c15302aa4d462c081909bf303a46fc487590ea43141c7534f8aa24c929a6c4c505b938ee1a4836e9bd738ec20a84111bd538ee6f784191cd136ee6dd81df03ea36fa6ddce3b03d236ea3b1c53d0ec54d2e0538160a693148c82c875ca68f1d4c312851aa68b04d409d8026a687133c23f84eea6830844124533f86fa0e04215533d8a42107299dc6bd0d9a169a99cc54f254643942b84837887e1e4441b53378a4a4c82951c35125454cd62929321210a15c2999c4570a9a4cc62929321265f42142b9532d818e115c0ba932b8f8215d23d2c7a510ad4ca62e284a9074a4c9e058816aa64b05d4991c7c10ae14c8619e80a102c14c7e23b842ca007400c79083c920194c761e283d31e014c6e1e983d11e514c668028f1907ae401a98bc53f0d871b0c3b352e5915a4b9298ad2630a3513ee2a2908a881713ec2058498a6271bfc125c5650ef1091e125831f048d2186290909710c13466330930e99a3346467582ef19a1346617a82e71a3147368e68244a6231584987c3690ef54c3682392ac9aaf1aac3568d56a5b709d496d530b8be6075a984c52310014c1e24380fc82ef15741ab86ef02ed4c1603981d4a6070d5c2ae876ea603159487852cd81fe4b3297fc33d253e1ac43df88ab0ebd4bf6296875c89171a6c24552fb8d3a4a1297cc6e1112e1ffa0bbc1270ee240fc0bb50b3818642ca97bc7010ef14bd645692a4a5e7147c2b652a38a9e4a8a3afc6370a5a1d7a978c52d10c141ce3589072a5df19848a9441d88021072976c6c50ecd45060e69140a59f155496752eb86961db2968c55925a14ba619d86b10eb54a762ab83570dc24a7495652e784160da412452e58ab60d5c96852e38c861dba970c27905514b7e2ae92a4a5bb14442175073867641cc3ad52db869e155c09386e502ee0b0496cc7ed0f894b5e2f781d6a5ab19841b4824500e60922969c8ad0edd20be3df882ea5a319043b752cf8dc21db2966c6a305510afe0e182bea597100422052c980e6009a674c6a90d5633a2963d0af0881482e2f5920aa58b0d5c3b692c3a07e05d2960c5f107714afe2ac8401256d4af6328876ea0e741cc14852bb91624ae68238800a56f1dbc4108440a56b0aac959c323044d058e04f8162a56314a4354875aa55f156495252ad8d521ffa955d0650eb51fce3f988b6a55320ac24b449f893e146a953c6ef0ed94a961a892a38dc61db2950c2750f614a5694a841aa53f0cdc29380a70206058a94ed0650ed94a6e83692998bc6186a94bc5e903ad4a5640d87ba907320e445b47f78fee22a20dcc5c703714a4e203851a914f229c40d841ca523129c36b41b7809606da947c1230dba0b72946c3010c3d4a2e3c8843ea51301e485b479981061e641d840338b7a00ca867d2570516433a943c5e1038d4a1607a8284a43b01cc90e51bb80e246ea941c36b0ad21de2940c5610ef149fe03a91e2a3ef12548fb527d8f2220f293dc3cf152d49e62e483eb115d44160399104a4ef0a1c0d651b58b3246d293ac047037549ce2e188a0a2ef45dc89544c18b92130234cc699050949c62e4804f245949be0ec904d03b5438e03b90e2a4db012c2e382a3037949ae5a4844b16c949a641984b4a4cf01241d051f587b647d2932c5c9009e0e9a931c09721d549863138214a46f16c42e7867b246e00ca92fc0f3053e047a260c04f074912ee26084bb0a350f661ec88aea4bb0a7c08c519f80e2467a8b5c58109cd0fb62e083ed115d12a602684a8915f012445745db8bb645aa92dc29f0379495e1459256a4b316f41c743e18bce0f8292bc5bb0359495613c82dca19f433c17d43e187c2455a929c5e70e860f9430e52518bea0762927c06d2351493634283cb0c09492e1fb808ca493) (ReplayFast.packedGroup 6 0x2dee9f991228b472dec634450f82aa082c3a79405209a49bc9f2807705890086a46820b20e2090c287819102a625b49ba865f0cb6168c00d80d30042008ca314a39878e3c6a4b6d48f154123de1ab945a8a1f52340aa907116d20dc418182fd030e23dc4b6850f147125b60aa907112da523e1368b6492db25b463448f782aa41c4a4788fb11ee518a2d1c5a10b46518aa47c76920de41b458188a116f6419c5b38b650dc617f48174c239dfa07ac7944b7b98462deca1888b0a87709e416c496d8e9e082c4b6943b147706cc1134a39947628e4a3153cb80d64f2aa19c3410a6250caa46caa104ae2b5aa45cddf2913038c70c5487913e22b495354858f6e4df2a25d44b1df94e7e29f939ea907398c75682051bbd52061968517013951fe2f9807303b151d6a3a8ad681bb03747a5547d8bca1c52068c01101a150de2ab8357254e049ca1b547b86a65172a3cc355259d51de14c832ca8eb03245a354739f963bf40fc8fb6a3af01a48eb5453a8a62c5aa38c03d044941468288084a8df06c4113545b8416090c83880c30c7a516c9b3546d8bd20912a35c1b3256551a696b930b0eed519e03592090026051aa32c249048617bc03681daa0a346a48285463a6ea196c32f935527e71d449f95461802e02e2a2fc03f0559517632193dd28b740fc981543b86d250eaa2cc7012505515e9f880b5053e0892a2ac3672095514e1358aa0a8a302bc112544f86ce1984a0293eca89b04f416e53bb8a7e4eea20ac52d082a1d723ecc77f0fb1512e77781e51e5150f613c942b209a1d44a1e544996060bb455041dd8ad20dac0ee544786460aaaa22c3350eb5510e388877ca8831b149ca543f8542089aa1ec279209a0d843a9939a81bb0374787543b8cca198c9f943158182196418a5439a3124de2a02c3690cca09149d9c5f3277907760ee940527794af6199937898cb18f436e93bc98a7156495e4c2398ca308c9578c5291734ecc45c5437a07e05ca947d391251e05caa1ac4c10a02144421841a7834e4fda859d30321664d9aa19c75d20d64df2a18c7b720d24df2a17c31d054950b63a9820f065950ae0d986c9054d4f762ae93dca71b4e349d953f1816a4fc2a14c453075610faa13c207044d50961a98174a847055c13d904aa84314c41a0941902bd4ffe06793fea83f3f647d682b11fe9507638882dc8fef4bc43fb9406a64f044499353b1818a0d4c9d8541b80e60352a0cd06b0ffd505e0d89136a82b1a8c3ad531582d202d498a5413a7de1f0aa08c6d305514fd60858111004d43a61b282790c2a43a48a9870127ea440c32c865d25060b6c16e801b224600940a1540f96ce0bbc581540d8a764f1aa05c39308595026351913ea80f14b431b841ca72f0c8c9cb504f822a065a0eec1dd209e01cc16251ab8b1e46aaa02d21d209e01dc0c2540384de2d9290cc323064e4862a00c323054d4ffe0668026a7fb09f435047898f1247da9fdc2a70552012c0dd50e984fa1aec87453f988620fac217522d841641c4124905f044e068c049807326d606c4916904b0b364fde13d8026a7eb1b243a253f3a096418413e85a69bc30cfc2988de127394fc62a1816aa7df1edc9ce53b78e1e4eda5f9c26b04ca2fca9f6c24527ca09229f5c403080a08529f4c5070a324da42175219a0c2486419653e7808e48e29f2c07303b54f8e30a8690a7c3006c2d3802301a94f7e13e832ca7bb03140ba53db824e05ba1ccc3990da2172a9ecc5930b1e1c629ccd39905554f5e1969061041e169a9eac1b304594f4e04283fc8a1f1d3c1b48661041641c496a822705264634825850f0ef94f4690482c4a79f007c0a34c0584d6096460253cd8d36169a9e5c06905894f2605a8196a78f0e4c21553c5818e156c0ba53c3a5064db406053c1844e4efe149832ca77b15a41b5877ca77704540b553b98cca169a9dbc70b0b4d1076052844f08394ed61a29058a7671e541b753b18aae05d29d7d043069205d29d6c7b726f14eae05a8228a75302d482f53a786c60cb29d2c1272747155c0b953a18a2210aa9cfc115016a05aa97ec63125f94e76298932090932124298906b26414e6e2d386fb039e0b6a9ccc32304554e5e14c822a8e0b1a9c40446fb8df61c142d3537583664d861058226a6ab196c32f85a6a2130f1488450e78e96439a9a9c5d526a5102e27a840aa6930cd49a4532d8a9a4cb28a3c5bd228d49362e9924ca4030f44900516d878e45b26e5c6cb1b950e7e2e2839ea5c70d549714e6b8b5a4dd22ddc5bb26c139a67348e6a875f016c1d7533d88964cf2732c5c126a9371e7328dc6a58b1574962523783ee48da13bc19f04ed4d2e19e934aa72315749c852a786a24a9a9bec34126f9496601d9258a50f019c94352e98a524ba28fbc03923ed1d7e19f875ea183132486051f5809a47d28b3c1eb22cd45561bf9154912301944485227809e489a9cac5450ecd43e603d90f8837f013c0df53938a4211742b9534b8a5e4d2a089c11302d5372e13c81151b954e461ab876ca59b0d0429887b7208e057c96687fea54f155495353298ac20d943bc439f873e150c994538f8a564c829c6c55d208622b40b982b50ed94de62979378a717153c2b853898a9614942b850ef8cc20302048d0ef02e50036048803100194e1e2a8874b0ae6439c425863d208644f40618174a70b))) (q (q (ReplayFast.packedGroup 6 0x5c9e746b98d72538236cc5a10b2a1b626c7c1552aca0612148c6ad0521340e19682c7048533e62e386d48f9f1f3c6c78d028f9f1aac67c41ab81061f3c0d540d180d20344043556585aa0cb2aadc36b28b24c4c0a342d585aa556a06ec0dd1f01544e0089512aac7004400780d2aac306f400c859305094f3682a93cd0a35557e86c82848d831b043b0555da7fe4db2160c34f05d209d4160555b81ee556634e8284aaaf0bac7fc554584ea0d3c16048b38ab20324aa2412d86a21bbc09688b3057d555629e908aaaa7477404241138a7e02bc089555183ca3c82aa7c35102594f761aa93dca51f42bca9141b986c24a3a0dbc1b922a206fc0db94cc99f31aa467c554d84ea0a42aa5c04b0449552619a875ca22b17c488a554784120cdc3c255458ca2548aaa1c04702d554961ac9524a87350e49e2553d88064db2363c53b086254f421745cb8d8e172a148c339052253caaa0d18927611a6634c953f803e006406a553d872611daa9dc53b0a36108c2554d8f8d5a363a950c34d25414bf61a092fcaa731a7c2438284a9fb0d6ca7e54c186965302a9bc4890d4154d6a9780eb01da3b2aa99cf8d2a63038c792552f9ea203a4792552d8ea20a0c196551f803e02e2859d043115a42caa87c559168d1dc6a87907082630cbca8f412d8aaa1dc2003c131000e04b2a95d4f320d64ba2434c8690c7554a6114820f0cdd549e1ae830906e1549618083708d8714f436155238802113c220429182060a42a90c0d50309547e1a5951d85ea0dbaa8dc6970e2954663608766a8870d94a2155178bce169aa8ac6450881544e00780d4a9230d8ca4851e7808a479a146c341051912062418481050954461968099847e0262a87c63d0dba1daaa86c1cd0485542e105905f2a13089ca83c0472a0b170c0de55038502540635c9134a9ff16fc255528fa08622b49478323216553f6105943111621f0c8595065a0b6419496754fb8b8608b2a05c46d281553e63df88ab20b5172e1cd85caa9ef11dc7e052f5a5ea416aa7ac5e927c941268248fbd051e1ffaa79c3390a56040c0af50738a62040c83954f1868a0dba859c35721654bf69f9906b25f94e961a793a4a9df1aaca0c54ed8d525062a75c58f0da953a644f8800a57714c495d92dea9cf18f49f652d983fa3fda915c04f24550a363db904720920a343ff42c1824e155c16092d902e553960108aec8fd316fc36a42918fd20a42a71c01300320212a70c6c70b4d368e11482271b3f011c9214d21808e01141524d1d9b3e34746904d9fa9c2368c3728d9ea9c31b8c3778d9aa5a30d2c96853b98cc64ee2a6fc8ad25d553762d881aca9b7003c08d54d98552012c15354d78bd6091aa6ac017001e02eaa69c7171ff553460118015016d533e2ae835702e54d9e1ab9366a99b14ec21885110955503ea078b16a893512458b54cb8a120612a64c21101564702a63c59d0b2e1c62010c021296752cc550413982724502616c2611859531608881b5836a0ab2a61cabd04ca2c5aa60c8b90edd52fe0d281a3048952f60e6914100e2091aa5dc5650ef9529e9dd8115294d0af696c82bca5874c0c1ab855d25854dce124937304894e6e15294a503751dc63778770a30f09e436486bb2735347e3a99186857322b468f874b069e053482188ad26ce0ae406187b1040e0922099c1390266009aa5cd26100ee090aa5bc34f27890ae61a8855d27220ae40b952f5913e156497a53df8ea24f7aa5ac045008e0ab2a59c2611579498612482430bde076a866c53b2199026604c9260a96346a401e8017016d1a96352877ea7974f2c04353278a864c9aa57d1ad235205aa310c6970c421b4aa0ec36b027a5072a56c839096952ae243851aa9531b2c89f54a7a94a49d4152528f8aba0d5c82188ad251d4bde1b292f6a94b0a942e382a8a94709e489f53a784f24e9aa50c7c90635527e1b8835d0321527609e943a828301c40a0549b80d20212a4cc5670309525e42c87fea89b09e4a26549588224962a49c53b085552462b3813d030912e6372847b024e12e2a0cd419273951d63da946186aa410c9ee54578ad2415282bd05706dd024623d85570121332e8d4803d28c100860108ccb09f6065aa1fd441032d4ade2ac92b690d321cc4345051841641448eec06900da090a656c1db04850a6e191829b044d30166028c2d04ae32b2665c02128ae332c105943e99972a84665945705fa008409086cd09f61d84a1f86bd05420694106820f045a44e401e8015001e169c0ea91dd0bc60354a3a8ecea3bb1a2c8ee868ea87f50fc3b0548f86b60dc2a28c1b128a151c62cd859f0ccd51be0d89470a8c70d7c1b85457a8ae0d741b8545b8ace04ec0c254578042514e27d81908d9b1b343b0415d81460572665c25704da332a8eec60b08e50086010948d06b647729f9c34126f148b60ff820303d23f1a68fc63d26052dee37092c494770d04824450f890a1be435d93fc83a30fe40464021a8a65234105802106e2143c0a994571476163c2f781d10bd2414455093f3245928ee17e820b03b64fb400e8d1f14762dea68fc7532781168e79481f71ddd143e0c88187291a00841b8850f05fa0c0c0d1820b16d2347c2f781d10bd244f4828859b041651bc9ff85a328464fce6ef82031d59347e0aa820b21c64f940c2850d2781347668f86e11a39) (ReplayFast.packedGroup 6 0x328465281cb0c8e1b9c8b04bfd9c5e0f540d08e590e0a0f0c1e892331b821d443a9837f0b4e17b428685050a2e0cac88a8ddd1ba20c8419283bb1b720b8c15d8dd91b820ca4190824503d62ff272cce2f07aa0f0c2c6c5c70b1e16bc1ba8321064a455c91f805300f201ec0378db91b82375c6ed8db30baa44c46ec8623046e16346ee8e1d05b258722c6c19b0d2a0aec2c687e1039538be0a88e2f1baa0f0cabf41518342170c0a84e2f87a60f0c19483211d22396470e8ea9077638bcb1491af1c920aec8988ea3048a07a45fec23317f958a670e8321064a491e85182e29cb30f0c1dd8e5906420c94717934d1c920b640f69246ac3b1d443a785f12c394d368d7934d21f156ae02b8e368e0b1d4c3a8837f2b5518e643887050c71589e26496268c5b18b40018808ac4f1d443a785f305ae1c72b12c7510e9e497e2f987129ca3012c92f4de587aa33e47278e1d1ca239ac43388052c3e12346f24e1d8ea21d3c39d96209bcb47dc70e829f023a05940748de4ac470f1c8fb52798ea21d3493c56218be21314389561f8b5e0f548c551678cf6180a2edd1670bb63a4c740927f1c0d34961948d24aa2f16ac2d68eb099f31d443a682a10e8233e293cc2a119f144c63a9832906421d3c2f6927f048619ba692d27904510f662e480e91be60f640768e909a131d443a787130e2a12b4157913099b31b847614cd199a2342466c82eb1a4944c689888a28f0f132438941518ea61d441bf9516829f053c0a88da903361e1aab8c74d0e3e1c8472f84a32ae1472e20c838e9d7b01648564e3787aa472a0e4c05906fe1d4c3a8874f034258242d385a90b8e587cb10961d1c6e3af439381c8ac431d443a79620ac3f1d443a7961f2c435874754561f8ea21d3c1ea8e752c3b131438e561b879e0f5473356198b5619cc30156179d1a585673e83c91bbd584e25386d2ac231234273560f9cc61c947615289898e4a22457c8af045158363a9874f2c19395e72b80671c8158362f6866eac1717ac33756098ea61d440d0837d0b92169ab03ce851cda0f246ea56058b5e16b4739560383d6019c0e3405f80be07ac11881c6ac0301b491955ff8606523aafec45d0c62223a942c2992509071e2ea81c6abaf0d2c29195d6abf7190c87355f988ce0314afa55f7867e18cc44755f58aa2148cab655f3818e115cab755f18a6e4bb2af7c2ef29e157b61af8778abd700bc2da8390abd30fdc44d410581e200e408241ab843a07d40d54d9f8542367aa39d04b285a19a20f0d47303da078477755e7880610baaf2c3c3011944a61f9808c914717848944875883200d443a88a2abc700ec0d755e185da2a8aaefc06f0115577629d8430917322e497555a78a9e569aaedcfc1204a0a2c7fa54db8032536aaecc5310ada420c3ff5189947646240b955d7866a4e2c916884d10ae411c3ca94450e460dba44bc897288957561b48776aba70db4aba55d18bce0ee2ae7c357259d5736197951cab97032c96355c98672057aae3c355245912e62ab84b882bb14bc0ae50e985fe43a29bbc1fd26ed48060f59200a7b70d3c9ed4c5386aa314a2ddc0370b7554de1419536ab8b0c9c114538786ae4e1a964d4bf2591223e291888eab874fd40d382aaab830d4464f50578666415aa96c1572a5956fe545933914e951ae2df946aa5a7153c9698570877f131c1df55bd86960d1c1a28ca4ab770a9c25482a4ab730cfc3ad55b78a46149449855b58a9e15445d75057a0ae0582acbc5c12b2d2f8e2a785510a962f8aad9c5c5074d55ae062956aa0d741ac97855b18f6e4df404f822906464b32a12c0c5284956be07180df01ce3b22762c0ed01d63b121dfc079077d56b600b800f016d56ae2fa85a6ab530d5c8734fd583fa078c7ea43a18a42147c623404d809a0e82ad3d3830ae54b4e969884aab4b15c484384b6ab47153c97555a183be07d477a41a583420692a0bc227282e08a2acfc3fd06fa0e542d35265a4ca0ff2acec34b21cd566ea5a9136ab330c8c13c93eca3f7120c8fd513584fa44d29d3c155274d565e02483a4834b06941135595aad22a527a7d4b50e351e763ce812a8437087410d8f4e9643117c2318b20ab274fec2cc86d2ab2316fc2e182a6ab1f17041d24d3f8dc61bbc69f558da1061d6a5c6c5250a42147c5c6404d809e01329c2d33b0ecd48b62a79384983b3144626933918393bc6916958d03d60804778558da45a3bdc0f38f04ab17069c15482a703424fd2ac4c5430855561e39390f6ab0b09e41b282d8a3f709ec8fd5583828a03f25c9c5230a4a14845c951358d7e44d2250c1170109127e250849e9737148c292851f173537ae6f58eb2ab03154484b557f80de48ca991c551264605ca908c74f04f24842abec54b0ae155ee5498aa505de2a529ccc17901f90136024804d273155e691b8fc0aaef170c2df9139045a089c0229446aaeb15ac0cb543b8b861ce29fbc07100e650ea6bcc5230a4235e2638d56518e1418683093f7065931c6638957384ae094c5f64c7198e209845ff55718b32163c3695059a6fe0cd482c556f8aa20d24ab6c5730f8205d2822d04502e955ae1a9934e869b251c49a92f112b50afe1a682be9adf148c290851f1add4c962a88349264950461548697294a5042ab4c25904d62a3aab3c81d0ae9559612c8265155553862a584b4a79f)) (q (ReplayFast.packedGroup 6 0x38944b7858f249634240f48dd48d4b39b42dc8d251c92019c2f0819b06ee14143a6874f0a2603fc24a91f70956200c336910f17fa228c89585eb095a3a8c38b82af039619443258d970d4a3662359c73b1a4a1acc7294d258ea21d3c2f982d10e291ace67c873b07b21d3c3598d25114612b438b82af1aba46c2692cd25101d35763ed8d25900a28f25fec7510e9e1c4c38a84ad05a2228c72446b38e7607441ec896f053e163c18482d124961acc6ea8bfd1c911ace6ef8e5303e234222fbcc4318761ac4609407f80820a7ca71811e80c317dc030807f0ce217740e8837707b233e41fb8e7d1a4a37546ed85af0e4218044338865100a443cb1188911b6e36e44b78e51091a1aca692c07f1cfa0744756805b0bba16bc6e8886d0f3e080c71b45f780c201fc73e8cf90ce217740e883d90bee31ac04585af1a4a12347288d5f1bb63744432910f1ab9374633883d9040618126aec5dd1ab9357e24685af0ce2177439084950c0221948878db71abb4d64256916a9a4b022c0e886710bee31ac67c85dd06ee0f6428285130d6625bc2558b248d6716bc1ec858f21c618b46ed8eb11c9e462c83c93528c5b16bc34a87210c02219c40288852c3e0e441c686b30c5a375a2fbcead0a1a0f6436e85130752133c2ee85af0bee18044338865100a443c4488d250b025844b0f4d25811a36e2030c08b1cfa01fc0e880610b5e19c42ee83d91cc61c94692860110ca443c4488d5d290501860308e6298d331142388c6880c30f642ee867122ca219488788910b5e34946ae8d5f00c238e470c8ddf26b212b48dd801f233d35766358d5c9abf3aec71c8e5318d64414a454d5d81e638aa692c067215931ae02083f7221501fe03f81d107b21d4c3a78ead1d7639f42d78eb50d0219ac333822f0bde580c729478983e2394a2fbc6dd1ab233e4b07407f811619ec0e8807f0b1e022c1ec85f71a4a33e43c48d5d18d60fdca414d258bba07441ec8d592c0a3574635860107ee219c69294828bef074403f858f0116177436e83d90e3e17dcb0287450c02219c692c80512de28f67608e7d2c4638a24b7c04b24b517de38f83a903a201fc04586dd0c7a17dc2ee83d924da33e473e8e290b5e00e4300886710ca2014887838f112238e403b8eb5083237ecaf4948321ee377a079c04107ee46e2045c1d11d5901fe0e887530ea2068407985a700fe022c75647898dba583a045ccf903a20f643c483f726c501fe0d087510ea6169c00a81bd00360744045807f07b219ec4f283f71bbd01fe0e88d5900fe19ec4b78a3f03e20bfc3ecc1db1ca501fe0e8807f0f13520c33d896e8117356400a81bd050e0f647368ea70d2a1e24712829f011637543ec8ea081170fdc04547d980fe19dca41896e81e703cc33b81d10cf63a82079c1d10b8e35642d485dd07b21f647508e6f1d6218044338865100a443cb11889100c2389c7188e0d01e601c48dd9225095a4d646eb47d98c4607442e38d590b5217741bb83d91a4a1f6426d8b2a8fb31d346ae8a3d1b4a134c6c88ead1d821a9c3ec4d599d5a1c847604d258b8e16a40e883d91d5a188c2ee83770e9e1804432910f10ee224403088fd0efe1a5471a8e1100e234943738d5f0caa31b41fb822f1bb607640f88e4e9a4b35649ac83f71bb507461fa81d097fb07a468448af83da46420e8c1d1115e170c94c83d90ea60ca43a8832103422ff44b285a70bd209142ed8e5297fb2ff42f48ca583d2394a5fec5c307b21d4c3a881a111c2169a457c5c325323aea2edc233180107460e88dde87b30f0caf283d9218e2ff21ecd5e507b20f0c2ed84c12c2d220e28b85050855176eaf283d92c2e220c3f885da9107176c2e183c31106187c30e85e3115e32941f6868e994b57945fec3d92c2d22be28b850510e2489c21848838bb614142898883245646fa441c3250d961d0c1544871865208a22edc5db2bca0f64b038dd51d0a0f342e48e9090d3586c6e683c71b91176e1ec95e50bb621a46e683c70b923722434c3d92bca176c1ea83cf0b92399a2edd11f1ba20f3c74045c99a4a489a1ecc3c307b255fc45743d997fa05442e48e6d02a20f622e4cbfd07860f5c65285c90406176a2e4c71f10d2489cb0485c90e4a1c84ab892791a4a3a522e4c50d06fe068428287530a2e0cac2e49115244e349474b48698e3e1d443a788692c4239d2434c71f0e4a1c8472a92791ce5176e1bf87530a2e0cac2868505034239f491385c92456582486384c1042e1c1488a82870b9a17b4204848d10d2176c7498eb909463adc34a86b7110619b48af83bb1c65176eb0485cd22ce01648638409244e085c433886510e219b42ed8e2f8c4619cc31d45db8752176c286837f034214143a985170656172488a903322be0eec71848699c963934311867310d25862652cbfd078639f426084a32a2d328e1598c24915f05446ea88af0b56375a457c1a117fa37242e487051b8258242f68dd90a1a0dfc28287530a2e0cac88a8ddd078605446ea8ca3115e3742651c3c309821234b0485cd24560a1c33c84a31bb61c8434a86b7110a219c0f58602915f489c2e48329115d2ff61bf87530652145c3a8832b0a1a0c84282874f064a06841ba8e2f0b5e0f5472c8705222a169c2e685ed17fa014c03c807500de0edc6dc82e3049a36cc6e08ddd1bb20aec11b819b1946) (ReplayFast.packedGroup 6 0x8bc338807f0f120f646f2805980b2071a0e4c08f1d3e3ad42d583df07120f7c2fc83d906420c9472e8205049a42ec9a682d91c66393460d82b5039109362fa85f11c9a3af475c4089808218f41ec83290a1a0c84b00922301123914702824d00d608dc65b8185018e2ee2047ce9f0716022c74f838b0b9e3ad433985ab07b2023c6e482030c0a219433683ad00fe390a1d6c2330865023e74f838b0b9e3ad433985ab07b221d41d683af1b62367c6ed840d100a219c8e18601011e1c7c3908d251bb910361ec91f71b6e25bc1ef858c875f0f6410191c310ce20141ec802f1d1e10242c083df08e50eb61d783d90bf2520c8e1886510ee219c4028e9f0716173c75a86730c460ca419095eb07590ebe1ec85f92906470c43288771d3e0e2c2e78eb50ce6188c1948321075e0eb61f186550cae0f7c1d643e3845e08cc9288dc0875f0f648e1886510ee219c40283751d3e0e2c2e78eb50ce6188c2d5802b0e8e1d3c0178e8f081a105c07183af12ea31b432a86530efe31a411782330a9a10fc23e92511b5249f21d7c3d91d3e0e2c1ef8329064230e41d6c63d0ca2428c1228c00871700ac7464389a14644c2047c1eb04063704045c3e32afd01fe1ef90a28057022c03f87530ea20684015808f0b86178c00d85a7002a48e4194822901ce38648828ca52352377a0e8c75306520c843a786670cd617bc121408f805601fc04780e71c16441472481e900c23752047c02b00fe074407385d307b238340a785ef040608046d98e0323be023c8718e131c2237fc390916f1121074603f910503a2080c0308dc083a307ac03f414f9c1607ac700402b80563aea030c069244900ae0158e7d110610d4030838903a23a8433c8d670056220c73e83a900c210d41c483d903a23a8433c8d4f07fa104c6fa924f029d0e2601588831cfa018434640f386aa148c9164061886a17641ec87530ea21d3c0d085c301e6169c00d89e1142a27cc20883890ce21854506838b03b208bc03083ad095a1b84b12903280c328342088015037a0f643a8874d101e2044402887b0cae160c1d78eb124da1b4c90a8060875f10443a68a1107b247dc35480612316280c2508dd687170ca41908e4b048a08cc4c543898cfa2822079c4350bd203cc0e8814f86520c84122814e83a3104433a8d66829f392c33e8233197903ce2f485c307b21d4c194875106420684338860b01e610447258245046632da079cd671a9627cc30585a680ff39f4015888306ee0f643a987510e9a1d3c0d0807f00723ad42da80f30b86022c2088c37189e25a44b38c51071e169c40185cd0c1a178c2f2860b189a312c33a862b1d721b7c3bf40f39d6a01fc01c80ff0056220c1ec85050e9a144c07985c70956053c2e981d11d2a125462f8c470c6245fa0e8d21320f20e220a7ce911d4e104424a8c4681e73ad42da807f007200ac441837707b21d4c3a8874d0e9e0684079814f1d221044627896912ce31441c78c4b0c56169c40186750b9a19b4751877f224617ac7248ea90dd2460a0a7c0f31d6a00ac441808b082219fc62540f380561a4a03fc08b1c5249b403f848d0056220c1ec80f3029e0744208838d100a219c75683898ba619fc8b241d1a4da03cc0a7848d07b23a84926886710ca20148878391071a0004227917c829f16bc2dc8ea681e7053c07983d907f62a5a0a7c5c307b21d4c3a8874f0342104461b896918a2138426985a7189a31242f28cd880ff01fc045c02b1d3d00d601a91ca80ff38a4045841100fe03cc2e183d90ea61d440d0814f0b4e17a42f18e4b1f7e3aba0a7c3fb12c903ce0768dd680ff10441ec807f01e630ec1c4838b011a49b472d8ea11d62561c6eb40f3882201fc025802b07520ff407994e3023503ce209926d00960214029806902ca37a46fb8df31bc61c9c21b916c80ff49b401583a907b21d3414f8eb10bee01fc1fe408b8056220c54c40618822389a015c08b00561a9403083d901e60fdc0e88ddf1cc616b42e991f910ce21944368805221e053c76141d181e60fdc35281d12905053e73e805b0f3e0ddc3a395ab075e00bc6d39627029d03ce04586a503a2398c07981ef1a12520a079c08b00561a9473187271b5a39f42c085ad0ba61a8c03083d90e8e1d343a783250c0e310c6228c3f10ce219443685232b8e48b4402910f0f3e30041a88357147a0ebc60d8ba70096377c09c80868057022c01585af1cf900ae352806107b21d1c3d0886710ca21b4402866d221e1e7c0158e5f1b5639cc10083af1bb631ac71a888101e6393a1d7c5d3005e462cad59359075e0e3c23d85530802149c41a402b80c20f640d085c724da1acc5fe8e751c4235741fb8dc900b600aa6aed10f0cda1d4c3a8874f12ca31142d385f30bd6390c738912b0ca24a1a5fed26d0b8e0f643a8874d17fa1b4c24683912c3e00e49258db697fb1ccc76147a18ba61a941ec87510e9a3b042e3926d0d66181c38f86d3091a39f47318e2900720e44401880b0cda1e845fe8ddf18d638e44408d0981e6394a5fec05b1c6d1ace93685c70ba61a9403083d90ea21d341008e611caa387c39980390da612341c88803221e1acc86096251c5a12b403283b08d67174c1d483d906421d3c1928e571c820ec40f884ad1b8a1c5c63582d88d4b33e476080611d8633e40e883d90e7634943598e490d4a)))) (q (q (q (ReplayFast.packedGroup 6 0x28643898cd883971e841be8e7d000638fc01d85b906fe3a343a783250b36009400e85a1070612ac0e58287054e04542fb83c309a601843898803100e202c761910f110e1e2c34a8891035a1adc71c8d59028e0b3c1fd864b9ca6078c6ef45f78e9a20d42fb41cb8396192c2698835133d192e3a789af135a166c2d0871319b226a20e5c0031c7e06641be8e7d0b720dfc746874f0b3e166c1b98025003a16841458e6310ca0f0c26980610e26200c8628ec30cda443c2ee86951122211471c8147059e0abc7298067039644ac117864b0cde3aea432c74d106a27ac35589e68f431e8427088e1106b0dfc746837d003a0054043961490231c7c0018e3f064a0a1c153874307d23ab46ef81fd228d1e860018e3f064a166c00e8785134a0a9c17f87431d5a25ac0ed878983ca394a3c2c0031c7e009400a8287051e047c714477f87020e0c75f8ec10a351d1ea9190910f691b7e22b8a088d67150c05a84308d4b213482392e88cab117c2b9465386060dc231cd0e50ad9171e4ee89e507020e0c4f586311d663ad428d45378a6e1d341c083830b8d18b6316843b086a3db2316cfd7086e3dc2315c1530a720e32300c9ff25e226122fbc9eb0596247a2e3c1550b8d17562ea89f90c6e25fa2eac6310c6625ea2e4c35b2239171e2b1851a8b6f559c45445b58aca146a2d5c14f122d1696330895b2202265a1c5c53501710b2e165838b0b1b10cc1bf8381070610342bc857d078a3a24746851a88670df42bc857d1cfa39e482a438b85960dfc2d2838b07a60f1478f83c30b190e2e2d2838b086623ea2bfc3d5147110ce1be8575109a1edc2bf84328b4b0e2c1be900506fe0df480082cb07860df41e6858d1e310e2e1c588fa875b41ac9a5438b888e0eb41c582cb078611ca2c6c01d002a021a1c5c8ef0a760e2c2c4c84d0ae9160e0ce819f0f0912461a995f8875b23ac22388fb0aea21348238341256254ac0ad83ad11aa241caff8196875b2344298844711f615d442687b71476411c3ff849110961d240a5854d0fea10049be809f06824ac445690430b4a167c2cd8595070216841be910118a6239421884ff27c2009400e8907118224441b5955b03090b2e16583ad11f515ee24787f4875b0eb4206c5810af215f474d8e9f20a90e46063936685970eb4298840d0af6239416588e106fa21343db9047072228ec9be87ff01fe027c35194cd085a11b450e826d12d515ee165857b109a15fe3db904726fa10649a8457b875a14c4206441781464a52165c3ad06fa0b2c802440d882e15ca1ecc6a92bb10b2e1be83ad059623ec47083f70aea3c6442687b701d24df2165c3d90afe0b2a1ecc37d20090eb647083ad07b2103427188fa881b103447783d909ba23ea206c7550b2a168424686d3120e0df4354900a87b30f642bd84470b55087e10f897a875b23841d684470b0616342c48531081a21342d5c37d0f6e10ca206c571081a15342698a028b1b111c26e847d13e9162650d89f70a764cfa2c1c3ad072215ee426857b0a6223ec20b8570881b10342b8457b888e11f447244a186960dba23ec535267d113648088e5089a23aa219d37d013e10b447244178a9a23aa206c54d0a96281a1f1c8e507b3112c47543af875e27cc22e8a08875f112c22a89f8875b104c208943287231edc8238a3b092a1ffa1c6c74f0ac241521c5c37d07061edc8238a3b0ffe03fc35184aa85970df473c8e7d0af641520d5c5b70355093616591da83a301b41f4415180ae05420e4c5b10c0905460169356829f0cfc31985230eb900d62da803481171c9c867408983e63fba03fc3c522ee5252030c03b0721017e0748dfa80572e2c6ad8d631ac2153caec400380563a7c2e480028057000c015804f87e20232015c0ed1bae03b46ef807f000658241ec808b005617bc03081d10ce2013c7028e851c8a16ac02f404f8056000c03096090bd617bc03f83d9009e10dc7008e13029e22748e88dfe809f000cb04802b0bd617bc027806124120c841948243064a0b8c04480e71c0237fc15d8e128113328412b8c1e80570ca403f8447064200ac346808900c209240e38cbd04ae3152044c08b1d0e000c1f8957f011101fe00180ed2c1217341ec81510bc617a4341912900fd071e21b84351c1d01fe6e68dd91b82188c21a823310fe44aa015c67f0cea3a8a001c00301da01fa001c02b0006054474640038056000c6e6807f0056399c7428041038e3914900949b1c09071e0369224811f10e470240038006022c6eb40038116023c1bf807f088e220c1ec87530ea206846ea8dd91b9216ac33f85ed06ea10442d385c71bb60724126920510ce2194402888b24260e3400180010c7216241c58dc103d6071c117960c871717b48d7807b055e426c25684c50de63772126cdd50baa17446e08ddd00f64634a4186931895072639087271bba38746e2408f80fe022c6e4841106ea37542e785ab0cea18f41bf844711060f6419483210e9a0c9428983e310ea1a3465d8db1189635dc0478245008e520c03a9089231a4b2467c80fd1bba376c14f862d0d6233ba045c0410115023e625863d06520c841249251197608d40a7408b80de021203fc38b00fe0544756407f9cfa3a7c03f802b1d1a022c6ef407f8716023c74f8eb50b56072403f8eba80b307c402c407f8ea61d3c2f6866f0cce) (ReplayFast.packedGroup 6 0x32b248ad4710e9e167c2cd801d004624540a9862b13ee0d7c334820b13e628244d4837101a6340c93049f3a8e21d3c0a9862b11f6259c4f9853f20aa15944f384ec93e751c431588fb12ce167c2cd86690e9e054c274856513e5265e4cb895a9413150c23a4a0391aa11d24fbd471122a18ac0ca89150b3e166c33494710ad2054c3a789f387064c5482f49e78b3616541bf801d002a0df44f3491593e627dc136891493e7167c2cd866913e627dc0908a02940f4f041b84a03859609b44b949f78b3e166c49482cb148619a409089f38416005401180b9045102fe0018226814f029c05f49eba6364c624f3c61927a521a6434960686e70dcc49849e594920b2c49949e1918256a448849b793b2567452449a58a9e15444af434d909621344569047069a4c0c3008a489343000c1948226932f28c49d88996928f23049818910922722042a790e70ae60c3c1ab884d12264eb44a3498d8bc2019c889496781b615ac1bf801d002a0df44b3836b13524c4c4c686c30a8211d416993d309cd26364b3898d030e124a4c6c8dd04de26323fbc90b11ca23ac3fb88cc931b036c4804981859622f24b3c8eb0ad6230406381950046007406988c1004a0d7c98981432a4a23cc46c81271ebd253606d86df88ce1b7a493c34f1233049c0484907859624a2477c9190596265a432c5250a3e249a401c3cf1e250b4e39b928281b7036c169836d12cd169620084b1243d03862b7881b10a1036e4d284fb134a054c16980db0a862194070852312b628441a4932c81c3269406d81530a8621943a788d50aca1acc07082d32be60b4c132893481b723944b282d3134a054c3a7880301b614fc82a85490aca038422585730b4a212c4c090430cc226322d2c44b0e9e054c82a854905a616942b940e185a623bc4d240db85a626940a9874f01b641542b280e111df28445068949140e0d244d0957c81c31d3c4d2815301b641542b2854905a6112c200857301c21696425894d13c2410c2d240e1948a287c4ab8a2d0e92053423d921e81b713fc48f801d0046346406d85950b421b4c16989a502d223bc5088a0d1406262c35483471eaa26847c980e10ae523be27f891f1a32269422588ef0ae61f044c6480392ca0b4c4d2815306da219487780c10a7e18f44db854d089610042b9884b109a42448238441120e200c9bf80c9132d26de5068a1114064dfc454881d08be15d24d0c335109a215c823879526fe511440095ef06de280c35189a1136e0b94a51483586d220d24f0c15310ca112c2a682d30ae6212c821894d12b655bc88080c3132e4b9c4c1825f12e525362a6844b0ae62134823837d07064dfca2288010d4657cc4a6893b022a12aa4c0c44b0a9a29144ab956f0ae6030c065884d1326411c97892e7130123be29f844b0a9a0b4c2b9884d208e242c9bf88ee939743d41b746d98ec2555436c49ad889615ca4d4c15510c924b649682cb14892696ae982d29247248c1658a10933f0dac989498d941a255c880899292ff0c0ca31408983ee02224bdc79110a215ba4bac84b12d7410c9d24969a5722132169c2d312d625a24b8c35311a125ae00e802301a625ac463825711a125ae33091cf048e4634a314969a6f60b4e46e801d004643bc94180d5058a0b4ca3149678ad60654012801d004615a4877836b2ab654824b2c5230a4227f248fc54d0aa22522470c0c92a4523560a9854320a9222e22b8922910f14ec255488385fa518a440c5250a42248243fd42f06e121de0ba93c510eb03144c548658e9e515a42cc541267d20bea79882f09351ace1c0837d0d6521161429510906b1984124481390b238ea408c2fd24410b4e012801d05a6465a405c54125d9201e3a681530a8a4152401c98d04b2272a2c4d00508323d42209c27905fa0aa205fc921126200541be8023017e245c9788637115240247a9881d082615d2053c2cb13fa00541be8023017e260c053934b1e9a3d4c3db84110b111f6622588608f431854349478991ca1e1605388cc8d6f42142ba45f788ae28420ccc19920aa1d9c2dcc153092722f41b9c2cb1215072e51182cb124d06661be8e7d00061d343a783250b36009400a85a10396123424a87851c52046c08f82a703320dcc38984e91d86124c3548a490dc228c2249c74f0b42166c3898ec306fe3a34012801d145a12cc71c818902850dce0018e3f06fe3a341be8e7d0b36007438f82ff0e863ab40ed8789228d06660e5848d004a00541be8e7d092a38a408f837f1d1a00740cc84db102106662568003064a072c2468025002a0df473e84951c52047c15387850b720dfc746874d0b3600741c185f70786124c52286a70d6e133c76185dd0f42066440788a30fb106661be8e7d000638fc01d819906e6430c40481af0c5e3ad23d0c5dd055e0b3c3798e531126204c45146b7800638fc6928e5303be25c2249c4d700060c942468025002a0df473e84951c52047c15384930e9a1d3c2cd85a10d5228dc52486b70dba1c5417e89d90f170d2c91646b78e9a000c19282a71c7e0dfc1c184cf1d8635648c083fb1ca6377c0f189728bef1d3441a89eb0d52279a0e5c37d1cfa16e400183250f42072c3c289a5054e17dc35b83c310691ade256837d1cfa000c71f837f1d1a166c1c180611006443c4518e531a4a438c26745f7943e1d3c512859b0b42)) (q (ReplayFast.packedGroup 6 0xe44629893887c70f8c2b9458d8822023c47d89650d6656da29cc54f0ca911f6208808f002a13ec09087610db244e4150949e889b0bf492a443388663ee40ff8eea886707cc0fa8f068823233413088c6840b149445e41fb840a07ec777440d83e607dc0ef8fc6871b43949794381a12e20021bfc35f0eed0df639e83fc86e7153c1c6434d83e63f0205bc023003a0354012837f201e408c05b8f8c84c70d5432880c9256d071e3c6875c811f15f4047419987960f5c788408fa11a1604012818b031a0074011857901a616e482a8923011e071c749843b1c0d023e012837f1d0e023c74040b7887621d44a44087ab423f02012c0b711f6098c0c68025070202dc47d82630a72054c1b99055069a1d542ca837f0b420df40cc8e7d1d1a3a7c1e2840d137d00961c080b711f6098c29c815306e641540128471010e26fa1c0c0b711f6098c0c4838106e60d343aa80b711f6098c29c862b0b2a16842c689ef0332103626e84e30da50e061a5834d06e602dc47d82630a7218f42c0858d081a10cc0cc86a30822227c45683812606135c4a24411866a1d64a2284110a5211f44ee84dd13e90dce05b857911f5021e012837f003a00541be8687010e21a21a6c44d121506660cc877e84c7098c226859f069a0dca2c4c1f503be07dc77b434d8b5602dc47d801506fa008c2be8579017216246f590550f0a0df41a68df5082237b22d5c44d016e23ec00a80230b3e15f42bc80b90b1224c41be89171bd618dc0528df520a9167e05b858111f5162600e907710e24152257c0030449113605b908d11f50e06981876f0aaa25421b9c921059627f21a6c5811bde37c42be857920a902de05b844c843f4a3c9e240b786e6167c1c08e9f0ad64d7405b801500460d340c380b9095e407c7a8837d0b12087a257c35b0b2a0054105948f044a4efc0de434d804a0d6c1c0859f1d3e15ac9ae84af0a9e02dc06d863d003a008c48980d309f62594a47857313e6412c1a6444d91ba167c25780b70c7a1134472459f816e0f8a2a4c45f08c62772272d613054912be01280db12210e0601280db095e0e041c6c54d14290e0601280db016e12bc1c689db0702152434384470c7a139442688570f6e411c3ca859f0b560d241a3834512be26644de8155017f082c05f904c8b57276c2cd801d0b56054c27d89b7066a1d6c1b786a305ca4acc001897724de08040f38fda8b57279449993810666291c1b782f912ed167e4ff8601130a29249a584fb126513962238572895f02dc2a484470c7a56a42a7874b071a02dc2a484470c7a567487385731386250418b8351109621344d888ad21221dac4e38401088210f43f380c3095e52444e7438d870202dc0128549088e036c31e88111222153c8738573061e0d5c1a8884d127a26cc3db818726f2246a1c0c0b7004a152422380db070213941b6859f148e26bc36c8a4905962004ac0838c8b3f13941c080b70a92111c31e90e706ae167c4ab81870db224b22cfc447016e15242a78573109a411c31e90e706ae13942cf84fb030e256c400893a8b3f18f405b84470a92439c2a78573109622b43b5885f0dba0d44489838386fe0e0c46c88f30ace04f426744e5816e009422380db0c7a13922a4c96509f62202272c4e511b915067e181eb1f6d14de31e959c8703009422380b701b618f41c084e591ca2444226c5212b390e060128447016e036c31e838112ca242c46e89110a9e18e44a3818713010e364ed8933030e257a1c5c35121cd0e0601280db0b3e166c33788dd0ec20d6c3a0837086e7009406d859f0b3619ba05bc2630d6602dc01284fb01b618f41b9818713c2148c4854373804a13ec06d863d06e60e044c2826513b50e0629190e7069625e4130896086e7260c13289d884c7048424940a79e32029c78f4143843a39fa05bc38106fa111c42c95890bee0b2c4454025816e23eca38894d004902de012844708fa1134012c91528e2005401180250c56423405b838c804b00940a181948397072c131902f0e463fda131c7210e4e3fea0e5cff9206a1c948164143804a2454a38874f0ad2098c47d81cb11aa201c0a18475203d072e2ba884d208e26a40e5854106e6241c16585aa839726a428e81ca84c751c44d48915002a008c315853707160e320e5c575109a1edc0e58263122e0ccc3c4816084c7098c9a5826713f1098e1338928839724744bc934b1385029e1e38f28804b029c012891528e2072c846947111f6259c48a8025014e072c09084ef08ea279a0e5d4d1071a23ec4b38865039615d4496884d0f6e411c13182cb0d5256e448b438d8e9e15842be838106fa415421881431d65098e4c1938f1261050e2ea8a43130618d44fe40a7aaaa050c012891528e2166c2ca837f06fa534413180a711f614cc26f84dd0b8e0e3430b85811cd1098e1c0837d2bb9050ea3885690ac20644012d4710e9e18ac47d8967004a050c46a856513ce18ac47d896709ca18ac47d896702a61d3c29f90550aca13b20a1c91509f61fda012d4710c561d3c50194710ee615a42b2854909fe167c2cd86690c5623ec4b3815306be24543a78025003a008c1b880d309d2050c4f9832d047a0b8c1be8383061204543b184ab0d46098c291856d1096213482190470eb656e4187897d278a24d2131ca431306098c4b949f382a6166c00e83231a06) (ReplayFast.packedGroup 6 0x1704b0a408b9cc61c7c04585f71d861c8c2728ec081171c7c73180030ea21d343a783251d5a1c9cb078ec10e2a18842c783c680f708c46ef82891d5a01ec0d181511d1a1c140018e3f1cc600b40fc82af01163b042e28e7d07aa3ad42fa83bf1c72015c0d5428980f6054474685f500f20c8419290dd077e0b720a8c01500f6068c1188e63000638fc3a983290ea20c940a88ead0bd2169c2df85c12b223b04b0a8eb5044e0a2c10e8c7482a3398c0018e3f0462377c0fc802d06420c941e785b105ae38e416e81510f36430c14481ac85af000c71f82311bbe01ec16b960f26ed01ee1578e63000638fc1188ddf03f200b4190874f064a394c16d82d9099a3a348c187db2186495c7608289099206b439885b11d5901e673180031c7e08c46ef81f9005a0c843a7832505c20abc2f9807b1ca60b6409f80791d1a460c3ed90c324ae3b04398828929ba3ab203dc2e11cc6000c71f82311bbe07e43a987510a1a0c84039807b00ee074c0e68e19030a3a3400d86011d5a0f3c60080c5174d180673180031c7e08c46ef81f9064a16fc2e095911d8258541458c128be70c8419282db00ee0b72170ce63000638fc1188ddf03f2143428982e100f601dc7468e390be63b0c26782b5096630822f9c07b1d1a377c0018e3f0ea21d3c2f987150e6e1c7c9bb8eac85c30b8476186010c2f5874746460185c23b0c7298e63000638fc1188ddf03f21d4c3a785e10c021f7c94391c9045e38e40388e19046e582c75d46019ca617841708ec31cc6000c71f82311bbe07e401687510e9e43143008ec124ae1f343369287239238e403884c91c321c7411b85eb1d7518063a6874f0e6618848bd85f7091a39f4b0f8eac85c3394c0298e63000638fc1188ddf03f200b489687db2186495c760860100f23a3417085a08c03398c0018e3f0462377c0fc802d1ca6014c89687db2186495c76087df0f3e38e40a882e11d1a01d4a4445b9818e3282170d17b2c2908c673180031c7e0ca4190832503e60b84034806d00d638641218e531c720b641188dce85c3000c71f8e6303e60c9417085d50b721cf41538a908b73398c17085d50b72000c71f81f30a0a1d34192851309ca3b0415386011ede0fa460c8c170956446a300c75106421d3c19282db05b217943c344e580061d443a6832509c917560018e3f0ea21d34143828b1d821cf43f445b985c2000c71f8e6303e60c841b887510e9a0c942dc85d509cb16fc27287e88bab398c0018325054e17522fbc7510e9e51f22eacc0f18220bbc60b45b985c2000c71f8e6303e6141419285130e7a3b0415383e920ea38a473e84ab23650b8673185d505120b821e3d143094e0a92144c0031c7e1d34143828b05123b04714873325210b8675685d505c23a342e980031c7e16c473181f30b7245a473e803b078e06b4861886721c23ad22dccead0baa0b8474685d31cc63b0439385b88bab3ab476185d12c1e398c2dcc0031c7e16c40f985b92186219c30185c78d023ad22dcc0031c7e441c1f48e288b57163c38945a186420c9436e82db221907460018e3f03ea077c6ef81d11ca5167e6ab8ce919d9147622b903a88fb00541b0820b04f24134a1181592b8a348401393f72a1910461af94ba87c70c8c15243af8e6e187a1c1ca95154a0bd4548437f802a4dbc83b437388ce353a165c0ff207109de629903f2201081613b87b081b70cccaf74015802a237413588c6816f14949c590f50045023e2338574804b15843ba40238666128200ec3650ef5005604788fb0596005405b801d12ce04845228523040900761658411004a00740118382816f023c47d82cb002a036c1d7837306fe11f423a80b686ff036c208808f11f628fc4ab8a4713f60d5ca2e8521270e264a1b9c08f11f60b2c00a896713f6148410242cb804a0dfc488801507c6061c1658121125a11f41b942cb81b624a4165812114850f8e04788fb0a9e036c2088025120223949c9884b115a424497188d1227a030c47586412a450dce04788fb08ce56dc4f2854911dd005600a8373030e023c47d85230a3a054c06d8411004a007401186df01a644f41f1874f20aa15942ba884b208613ec4cb43e3804a1044011801d002a061c1c1c0d3227a16821b9c015030e081606d8411011e23ec012801d00461b7c069891f227a08144a9825d127108162b9884b208625c443b40158706005447583e3011e23ec102808f11f60dcc06d86df0ae6212c456906312210e0e012859f06ff15a48784015804a1b741bf80150706168606d85a0889b0d6422645a192022444460947b11a10e0e36e8025277a244437183828b370bf486945958a9e4b8a1c1c0250dba4ef448886e107050f8e06d8900802b1b74208802506b644f410583e30b3e10442cd8595003a00540ed8179089a06f4113459f811e06422c6c4670a930d54afd43e386b641c206dc01d0b360f8ca92847d214e0054042858d01b63bc446340db88220f8c2c6808f293e061c47d80db134a13ec35989650c2a15242cf85728b1b007400a80850b360f8ca92847d214e165418181bd118e1d0c249d44b0b12080c7e1447d88225494012859b06b6082c9f643e388fa124c23e858d011e23ec06d84110d66061c4d283e30b3f212c82188ad0822009400e802301a644f42cf8a15133244044af459f8b3e25249ee898a8b3f))) (q (q (ReplayFast.packedGroup 6 0xd841058153065a09fc82f80a9015e009a3acc6610ef91d1ead78ec51da603a479a473f88ce115c644473188ce115c5a447278ad61c9c9358b3a8e4f115422e8b328e4b02d40c8471381724982382d43110991bee425851c8dbf0924a5f82cc8173005c00780b88db314bc05190568d731d1c9bc44438aa6114c1d584428d67118c2ba46658dfa1994aea462ba5d2420c97946218722185e3e0851c8c0f469418446018a960fb22fbc01f003200522f9c70d0e12068a2edc551284917662a7851f0f1a4ba22eac5612bd9171ea6f87b48b8b15943ba45bba08644022d8d5cb2201169e35582f5112d16862958103105d13961e58469101a45f2266c701265112a603a90b6892b57d4187888e87db147c2b8400d947600349be43e188f6152c25b4083810621bc73543c78e3248443894015802a562a1dfc0152b850eee00a93d6876300549c241a7802a069a1c4c0152ab90c8600a9060862b00549fa42e1802a1ae2099c01502650b6e00a918685af00549dc42cd802a4ffa159c01524310a9e00a8314851f0054a1e428b802a4eda144c015259108c600a9194844300549aa421d802a1bea0f2c0152689074600a933a8393005485041c7802a44ba0d5c0152245068e00a85a6804f00540134151a16a022e2cb8406805b015c078879d005901ee2b286ff0ee901e625290d080c3148c2a7922d0ae20c3cac6405f8a46153c0e3402d805a466a01dc795006f0b9ca784033806e3ab403c874300be00ec0e88033000638fc282851303be394c2f480610e7e12ac275405f807600dc7568079000638fc73285e903be394a01dc0371d5a01e43a1803b000638fc194874f044e3ad410e8bfa807700ec01b8ead00663a3403c805f0bca068a02fc03b006e3ab40198e8d0a1a144c03d84cf02a247446ef83cd1d3e0fb402f407b80f200cc74680371d5a00ec03d8ec301160c841928c630dc6308417185e9034739940a8408b80f600dc75680331d1a01e48c08e5318c61b8c8c187db218600ec01b8ead00663a340458151a2b25852045c0790006054471f407b806e3ab4256808b00f63b0a0a8d1bd238e3b042dd8e2881171d443a785e50e2501ee0198e8d00760eac3708c56807700dc75680790e9e01ec25687430076394cb128c4519b2310201dc015006e3ab40458ebb0bc601ec25680331d1a01e40018e3f0ea61d443a6874f12c6310c622873f0b4e3b042d485c11cfa00ec3ed9183055e1bbc38e8ec2811718f40e08329064209142ed407b806e3ab40198e8d00f230f403d8ebb0bb2022c40a87e100c248d472940618a1a144c030408b91460ec47298065230238e203dc015187a00dc75680331d1a01e40018e3f0ea61d44286874d0a26178c4b18c430e7e169c76085a90b8239f401d880f1146394c030d181099e1cdc692403b8076201486180610d6206b201bc08d1bbe00dc0198e8d079e174c0018e3f00f6171c0e4407b800638fc01688672186218c10e8eb4806f000c0fb8e3e8067000c71f8033006e3ab40f2807a806f00cc0e88e2901163b0c03c80031c7e0c84282874f064a144c2f3873f1d820aac1478e651cfa12ac24a8cfd10f21d0c67d86e3248e3352019c079006600dc75685c124a500de019808b1d8601e40018e3f0bf216c42e88151034638a401b90c310ce06ac74f83d71bbe45a46ac86850c0506ae03c8033000638fc2d881a31c5200dc86188670fa221cc0458ec307123aec1108427035637ea110c5d10bf24d6c6ac96191d6906ae0018e3f0b62102475a82211c5d068e01991f50b1e068c6fd915701be38620d1c033094a1e0c0a884271d3e0f5c6ef806f113505460018e3f0b6200cc0458ec300f2145c2828151035638e40d180371c5212943c1842f22f2226c0b28ddf023a00b493b41a38f9a430c336886722be39ac7298ec1034617143824037800638fc01b87510e9a06b42dd82871d821d0416641ab8066022c7618079000638fc1df84c70b1e46f48fa8ec11c5239ac86485ba82a3111c0458ec30ba2000c71f82311bbe0eec71c80570b0200b43a6874f01062cbc5988b290f361e7c2a790c310da218cafb81c88067022c7618e7d006605446ef828903563ab414583bb1c710a2ead585d1000638fc2de803b0e9a1e6c3cf8805218621b403081ad1cd6181c24682871d821c7c36b428982a2377c0768e9e82a300cc0a88ead046301bc0018e3f23ca226c75d92371bf500ce73e808b1d86000c71f8329064208c475683d51bbe01bc8f2889b1bf647a42fa8e53048a00cc3e680df0cda38648af80d702f238e2118ce7d02a2377c1e98e9f03570f84a4441518bce39f40018e3f0a0a0c94289806f07d2458c71482ab1d8212ac60a408b9c3a01e203dd0a31ca501e61188ddf00f6022c03c8ead02a2185c00193771c7d05460018e3f00f23ab403d808b0462377c0a890a326ee3a320a8c0791d8605443a28ead1cc6000c71f82311bbe07e472988af0b421f6c1ea90c31cfa441c2548e2882a301e4756807b011608c46ef80031c7e4ddc74691af0116398c0018e3f1bbe07e46518e5280f301ec03c8ec30e6e17da03cc07b00f2398c0018e3f0462377c0fc802d02a21cf476092570f9a19b445790db1ca5054600a8e630baa01ec045823100061d4c3a8832509ca0a9c6758cd713560acc15a8e531c7217a41df85a71d1a) (ReplayFast.packedGroup 6 0x26c620b845b13620d2c45f899911d126ce4ac8999141d26c64ae8a13135f0d244cc49ab86ea0dec97486b1223126a64828839121126961c888e89333031c4b84937868e0d2449b4997a2aa4a0a4c9c4f324d125f632e8024882f264c20b897c9327253422d88de9317010caef4985929a237a3f9c74b06f60de42aa87f3254d260e0658970929b253484689088d5b1ab42d0498186f60ddc2aa86e1295a4b3a4a6c4dd09c625344768839120925f60c488ba92f314c42958a2092ef14c41ba837b092e1aa4482494d91b6062c4a64973920a14c41ba837b255a1aa488c494d929a22fa20bc37506f24af4297841692e30ddc1bc855b216205d24b3c37706f2113c21f495f866a38ea4adc26f11fd20f6945883c907718c49a8483986ea0dec354852922324dfa3e5c37b06ee049c25b883b0f964e9225ac4b51072573a4a6c14d09c6135c26e88f1120a23b42ab908d121220fe294883e91cb1aa42948496907f0dd41bd83790e921aa4954883e9187230c06480c517ad230e65e80c7177d0b660b2954b023d05f6111888e812b0d8c13c81530a7e04549dd8189030e05f44a6895f18e247eca1680af0152009c16c807303a60614286809485b30d8c13c8c71285a1d8c16c82e311ca256c4ab88c3012b4e9c04a86d10d7e068a4add21105161b4404a48e598e21d8c38788e512af00844388bff185624b461a48e584f21794461886511ca15024a6c279022a4eec29f836302a6347c4ab88c3274e025415286d10d7e0a840d181cf129a00f44ad82e302f2091c2f1849292b71794249494d8a7e04549dd827902a60d8c68f895711864e9c04a86bf0da2068c0e7894d23f60b8c16694d692af05f40c38a9482fb4eec08a853f06c609bc13582652ad205f40bc895712b60b3c0998243048e02bc04a8bf50da21afc110417daad2099413589671b9605f49dd811504f2054c8fd8971059a011c05782ab17de1a8c4899083100d25c61b18185058a14348268bfb2bae2fda461c7510006230c15581df03ee1b447298ead0bd2068a4b3c18900412596166818492c724b4565494d92b604ca152d3bb022a529c11182a4812b02541b182790556011c11192270266253425591fb0b2214240138215019e06124b0c16d12a7056c83f417da7761d8c4a9817d23f6258405780a9004e0d8c12c826b1816082c166950c92c3254c3b1826b04ca2fe24a8c457169905f61b1817912ae0b3c9dd895b026609e408a80470556257c121832902a6347c4a8817d080e127a4afd3bb12b604cc057818718e1256e4ab82cf02f24eec0c38363015202541218c7092af4eec13c94a71a4202a40994951a64e25424a9c763030e2c724a8c0ab0265253613c9275055525269f884068db7082c13f822720be011c01343cf879e401c1e49010879f0f541e7900087071b6c1c14947818e4cac0b84945925a13d41314941925224f684288629277082c6d1493984164b5441a9133045124d6296853889e70de41bd87e6896b13cc27886e1096924ce17782eb15c524c657882e716351f3e3e78d011b1a1ac46d0411b808a547c08d40938482024ca0d492d86aa115c32890e69253148429c487795ca29640818b24835b07dc86581f7035906960d288768eef06943bb45f3834a17ca3b9c1a50ee511f60d2847c877f06941df43b1834a0ec2491c1a52b3d0e260d28388924306949e64315834a0c52170c1a505c104ce0d2813285b7069416d42d7834a0b5a166c1a505990a9e0d282a6851f0694147428b834a0a2a118c1a5046108860d28220843b069410e41e5834a07920e8c1a503a107260d281c8834706940d14027834a009a031c0632309228e20088a2923f07d477e491d83d23bba48dcecd03d207d47b044518a4615342288380922f4c644f5901b07aa3c9248ac49d09d507860f08fcb1f7a078c78749138a461472488c4672bed242e95595ce920f070c7b94775a5ae4c2c3ba41d98362069a0d0c1a1004e08440e3923d03b1240613f930691f7025c21090ea91e70e8c1d28425884a107c24e851a91df0a8492148eb8026003c0a348e584460b2246ec22d245610b2044c0891f810b6e17f82da8f1b14ec3c648d982aa51522bfc3d10afd2356001922e8eb30da43ac45f7802617da2cdc3590b3523462de95e285670c7c15948cd800648ea464c0031c79231e0018dbc9187000c71f48c186c2340a45ec15326290b6e1b082da915f0c74acc48a38aa650a2147c2ff051d225eb049270911f000c9df42b386520aca43bc56510ed222e14086a09103148454c812110e121e65468269154521de2f9877890eb115c2338c5490e3148c553486f86be4c4a436c9cb0ae116ee2dd884a90d31d3419642338466439a433c369065921960ef81f71fb51e1e2a7932e834b06943c3486386724de242cc363293920beaa0939c902b0b9c409c335276a1d6a407c33505ea204c400480da10655f2403c52328891fdea4b836e8fd3411c98447e18a4615c23efc73b25051f4623786928f9b1324276479fa16a4d0a11ac54502d505de32880cb02ed08ce11a82331ee51e76337868e8f3712748cc478d88da4f1a3c4c3d124891e1e461826111910a3682387b706760a34824478588e24f8a3c1c5232af91dfe2b08d188c5318a43bd84ff211518a618f908b0a0618a23bbc28b21bd171638685c48ee7)) (q (ReplayFast.packedGroup 6 0x9d417582908b4f1964314407ba77a11fc2b4807b058912663888758862f159c0f28184815702ac188c0b1004d002645d800911320c44291837b06f21d2c2a7921f062e4b4c31e8571109642443f988bf030e236c12c8265119e232c1b393a9213a23a447180c312cd11161ba837b0a3e12621f0c65d0b89023e2b2847f06d607949de818500f7133c269927e8013002445d807b011e0c4648484fb11750b7617a88d2811f023c47840e18a9a1f62047c90f11320b7444c808f07c222fc29180e1100222a440e818712262712070c445030e1d2429185650e9e054c1bd8379133a272423f81152776271404f854d0a3a487c070884d0622270482394152a75111641e882b114a4ac4188883f0a9a061c4e243e193aa061c4aa408f811e2412094c36b0e225132047c899011e04a417282ef11ae1c441b283e124aa234a1f0c13d117d04a641c88370a9a04a43fe881d0aea118c50084d313bd04a619a85652bde0dbc1a187790e2226d2047c5230b16161c2c286ab0b4e0bd440088130dea09bc45288a9108e1e3c40e886b0e5e15d413584630c0901ee45d8009056213ec487808f07c201ec513886f13a101ee3a4852300f627343f9882c80f7148c3a4837b06ee0de42b286ff10de04a44e98d1900f64a0c4e289890c7a24fc2a680cb029a49f4222412990de148c3a4837b06f204a43d9893e825321bc37f8523277a18f409489c487c328bc43789d6811f0ac44498a35145e1bfc4628a4108ce023c425909107c225649de863d1066283a1f0c2b1146a05b41f048c58dfe15941588a3506ee0de468c807b2506283c4ca89370c7a25642a680cb088a42bc0ba4899856223e2094c54d08aa04a2449c89905ba23144a7826f112628a246fc54d1409231637f928306da0ac40ca48998562289c2b2896d1a3209644c84893a1de09644c7483386ee0de42a6843c8fe70dec1bc87b3829a154490f452b890e04d408591f289fb131474542dd8aa20b7225bc54d087d0f861a48a0f08ae26ca16ec14d06f20dec3a485230fce21343f0400991760ac447c80090a460b72004c2b111f20ddc1bd80090dba0f82004c2b111f20ddc1bd800907c35384840884f2af9002600482dd89f62422094c37706f225ec21e40098012235c15888f90a960dec1bb84fd096e049c15a88bf030e20dc46d400985ba1d2415888f90a960dec1bc82af07c2237c3a482b111f2162c005800906f6161c1bc816d0252061c3d98571243e236c449884d062220dc37890470e461d6a27ec2b109fa23e21f0c2b10a5623e216ec749056223e42a5837506f60ddc3f986ef120a235c46288ed1356234c17f82dd02460f8441988290932125c07f86a325c10b7613c82b111f20b741b18899117d231615888f90fe624142a58dcb11a6239446d883705e6231244cc37b06f22262472c2b111f21d242a5837b06f2061c46fc8bf1133053490f468986f60de42b8868910960c4c18887f4906f148c19a8688901b148c4068800904f0dd41bd83791cf639dc90f468986f60de443683170632487a070c37506f2148422f80e08a570ddc1bd854b2b4913f6840884f0ae112d63a0876681c3038420d445b86f60ddca7090870c010ac6344818d117620dc158852b02962264344845b06ea0dec1bc874b09fa1fd43df882729e6126424b80ff0d4623c44698413096920de41b890e913320dc22d88990aba155c5194899906e1a240c5845b129e15544ae48378d12063441b47f38fe60c5c4c044b58e96052c44c86ef11ad0ac615888db096a06344878837831620dc45f489986f60ddc4c948378eca242422d88f10e9205342ea86dd06f60ddc2ab88bb0a62264a25ac2b111b612d441b482d830e253a25ac689096a241447686c3129a062c416853113d225641ab8942905b052c45f874b06f60de42ae87e712e112d6344882d031622fc1bb814b096a1fca416c45b11e11fce3a5837b06ee0de42aa86e11131116e3f988e309a2116c476452786ea0de4051852f0835116e34484d9211a149c22d882d031a237c4bb88e491bf24bc41e892a88b7116c344837506f2206c20d80a3106f063445d445b929a237c3f9845b11c51fce268894d106e278c3f9845314011fce26888370d1204840c5818d129624940a689790fe6280241bc4d9106e25cc090890891cb14ac1ba837b092e1a8c9038908906f20dc45d483d86ea0dec4724837831a1a223f9c37b06ee0de44cc80c70ab60c6441e46898562236a20bc40303450ac64a688df11d20ac438f841708a61fca20bc8e908a6105c2688581129a0ddc80783b90bda179c34444178562105c47181210e3e20da3f9c8ff0bf616043f94837935223b23f9c37506ee403c802918f2035112687684b68563105c471895b08de112448284df130624244a684df0312237c26c815511da23c445d852902960ac4487952b04ca1fcc46988cb11ae0a3c12c88ce8563136447884df11da158c4a6837706f213349418d19132e23a40ee88d70e76233c2298fcf019220dc1588fe4930706241bd95f1240e1a8c47688d30b4222ea224c8e9130a114c22449718f8625c24a1c9b308a6283a224c9af117d105e13788ff082e250c2b08d19126e261445f88e90892233a4bec3b9258225f2224c4491305250e20b894d1362250a4b8c9a5117d250e4f6894313be0d2c063844f12e1) (q (ReplayFast.packedGroup 6 0x210e8f6936120be011c3679242908308c4aea483f815e009a41ec6c101824a0c37b82d690730b14a648132906f14942908b8e80770cbc01d48339a8234fc6884831a0de0a12391c531257a1b643df8723115651123d0c7a1192d20b64168bf104d23182416c26d04c2324a413c827199209a4639482784ba094c64948098b6600323f9d3f3210a24d21c6c45f07191f6619c81608cab176c821884b0aa2148432a47cb817244ca3e0c81d0a39003600691a28f67456c00341ef8aa207ba3d7c9690a391ea628e87c1296d1e8664a86e318f1185ea4287c287f3185c2ed41ef8a9a2f520f6cf731f0207bc0f683f91dad07be7c08f7303de3e3a3cbd47527e518be2a887970bb5087e31e80c70ab6087a1bccb610c5e0de232bc65710f61e82379c559298108ae0a980b527e20cb4942822a89e71bcc42384f28c7718ec006c8730f410016002800c8f4300144204759800a2022279c00510850de61bb8b1509e60de40c6877f031629845b18a81168a0e443e187b726fa4e7404f905f157513ce58a837709e62b543d0818b1502031423780d70eb11e8656a818d14c22cdc3d0834106a650e45a244f389e62b523d0c18b15011e0610586f10d1e1a4c113865f0b8618723accf8d0d2645640768ed68e5f3acc37fc6811d551bee06386b88de357fc105905f2a121a4a36fc4710f411b3e1b3815504164dd482f93df134202cc11094230dbd1ad60758f368d1302d4a05437786ee193658a862f84d62a7a2fbc27f059910f6326876b0bba10f2085c20b06ce05549ba93df28a2088412486df0216508c13d85132731162e993827905fe4b8409c85f7062a0b34a644587816a08b21bbc37716b51616459882118a5116e2a68b4486ef4d945b0837708b62d1499989130e0a2aea293d4cd09fb0e4c27643c7a7be0f1a279c25d16b9125e1ae8652890350b46c7953f0509116e0c38a60888b0cecafe441588ae25121bbc37703290f06002833f06ae148c2b990e71096213482188ad208e0e449c895b90eba1a542eb85b30c5e216a005c2fd00150dde5ad837706f32d741368a9e86ef0ddc9ae837916c2148c540855116c61d3ca3191cf168a115c1e08b010f2e52da1e0ca9f0592082c1308aba86f32d841bc8a8086f7212c48943798a462b542ed90430df62d121bbc19126ba0ddc1bc8d9d004233fc19d8bdf06f6331c105835b275235cc29690b3113e1d6c40092e90d46366c6c595250a7e417c4d0822702ca0cb4915848109550dee1bd8bde86f30ddc0c8837904160d6c9d483c1150242cc4258935122635921e0d3a906b6082c5f08d752166212c494437b84ee36021bccb6115022b54a30884b12262d121bbcabb04c22a7a07bc65108964afa065c4012202032c32892c680ef03dc03b4147a562420c1f6407780ee051a1bac44b0ca2567216ec4552bed0ac69b9905e820f0d4c22a80cb2be9002e13c92cd0015040619a92a50f7a57ba06dc0050d56017482d9421115203c40808793025e4df43c087ae80171f0c4589391299e1b74091844c801317c41e0400588b6001444c8a0b0a9a0dd2002c0db00122264292814b06f60de40028107243d001606d800b000a0ac400488990a4a15342798a0f138a0d0441c8a010b1626d4af782ef068a1fec3fe881320ae1edc823881d0d46027c51d857501fe111c20a89f1299a43541cd839d08061014165c5f3011d036e44c84450b0e036c00488990a4a15c4344884d05ca0bbc16e87b711ae0b2c97043758016001400488990a4a052c1bd837706f2487c06092831d1617ac27e83c081b70ac446d86a300122264292837b06ea149c2b8884d1052125c1bc814b243e0c4c42b87950632002c002837701b654742c280c125063a2c88185eb0781162e00580050e2204f403d8a008b0b26e4367899a88b7002c002899f0b160ac444c86f10dfe1b7435a85851392116c4e646b5913226e422d89ba8b0b002419986b50dfe1b742c58585113253c4173872f08b6268c9c08a208e5f1ad45179381134d1bfe94180048de3516400244f389e622622c5c58b0d8624222c5c58b0d6b00243a488990a4a052c1bd837911e2152c90f458b933e00122c3c2b111b5161600287fd103a267c44c8009271223c2279c54b11bd001600288be85630ac44848009113214940a5874911d21534279884d1225149e44c84458a9a23a2158d555113200241588445024215d4471884d1032149a158c00b00122264292814b05620dec1bb8379243e209c74583db09de21bc2734445824222642a6845f13e1001600488990a4a00143f981078e922422002d5550009002e37f890e800b001444c855102da1bfc004852502b60ac41bb87f3104e3a2c1ed819309de21bc4874005800a1cbc3618904800b002444c85250fe60c4c2a88571109a1edc0af8829109620c439787550dfe162c1bd858706ee11143e594e10de222343d48885000a53cc476400580122264292858b06ea002c002837b0b0a041c35a8496888b11149c08a2a8e5f1c7c39782b109d11cbe00488990a4a1fcc29e83750ece128c73d46ff80122264292837b06f21d2c0a5854f243d1be630886928783426c1e0807505891bd63a2860f1116068a170c2e10e8a183ca8181a2888b285c4d38899001253cc08187b9105611122e2c7030df2068a242c2fd291d0bae24293fc8523) (ReplayFast.packedGroup 6 0x34ac69a851d0802207c25b417b83ca05ea38ac8e90832507c68b423780960274030856b032a51042b3852b02221dc40b6815b046e35bc309d56911ad140e0e38375844a000ca3b417b8a9e4e0c4764151863e06cc112409d80c215ac0ca804b0a5604f409d817b02f203d430984ef02a20dd40b58503013a06c438a880303622222401c29d11d2106469a8cb501923e3238ac3f707d60142309c56b032a03d40bc859d89b615ac2398b210b2f3e3429cc0df1ea1145e801857f10063ff21bac52b027605ec0bc80f502a604440e3809d0a2e4e5c196436f846e0a766b788d70a7223e20f2c34b03c908de474907e83cb0d54ae0409d827607940e3809c82a3054c11a8111272a071c14e886881eb02a41ba40618ad60654025852b0ace054c23f853f0226025426a93bb01520794013877109a600cc030851a81bb148c2908b3e80c315ac93184731642101c8118fad0b3a165c38a9343204e01d48518f8d1fb208dc15d8ac88097056c2b5819502da012c1b780dd20fe4fc405a88e906ce018407a815086df03749f880b5009615ac0ca856702260dbc086870309aa134c3b886d50aea213482388e90c251b5623184571aa9184e6738d4726123522306d2e916b113ce30686130345037602584fb01ba18aa20cc45708be35b20a8c20b02a6054206ec8bf09f615ac0ca856702a611fc29f811309a600cc28d80dd02ca02a4203859d0b221b547b240dd82a611fc2b581950ace14fc26980330a362c842398113117e012c0ad8f5102d60434252900501ba04f4a48877109e6026c80781c900d23c9480f83c90832353206ec4d3164215d442b87950ad606542b3816d060e03743b8907f2b7a2dd4ae68af481bb05e426380dc917f13ec02584d50c551dc61b389648c57232c2a68b4e879f054c09a813b02f605e40f282d5038e02a4a40438d9fc63c3c1e48fec814f0f3c0534151895e0cb2030c20b05b24fc2025c04b02a24fc4030856b016a06541c6905f023d0e362b392290309047e442953f0719012e2b5819502a201849f88135023e012c2c343438a46147c48740618ad6054409093f1016a150c0ca856702a611fc089810d0e06135426980330a3610140e487710dba1314315834306960d540c282cd196232cc64c86ab00c118ae2a7862b0eda148c45b881d0aea118c22b8d528ee3159c26780750e0f061418f93aa8e0704ec0bc81e5094f071c8e0436fa3da129c9f8415182a2148429184fb167d05461b781130ad606540a8817903ca02a438140dd8ad603742698b208e0715ac38140dd89a6442c252847301ba3c94802900f07923342381c4d3221611cc3a3462b88fe159c26786dd245905461b784d50ad606542b38151030a0d9c1a194910a9e18ac4698573109622b4492892d19624ce464f462b8a9e15c44258857115a1e5448f892d15b6573456341518ad606540bf836f08fe153c2b384fb02a213cc26788d50dba18ac2b895c7109a32cc823880109aa32c2279c53f08fe054c03a80d50136146c269803282a3044c29f847f0ace054c10580cf019a0b340e4952d01fa0c9413f87710b2e13540a9853f08fe0c9428d8715099e134c0a8436f86de121e28f852116690dd605781e486df13ec1b7871f0ad60654256837506ce082c243813d02761f5c9304487895a0dbc38f84fb06ea15ac0ca836711da212c4568567030a121c057905e86eb23b44269047109622b42a788c511c60d2cad188bf06ea1dbc2eb82af066a1d7440382590b66188c34a898709e5121e2b5819502fe153c166820b090e1b74383870329ce1daa243c4870ace23c626784db11b523b6494851d1665236e851927f20e1235649a84ce8ee3159c066892b05990e368ea811e86df0dbc27d838d0ad60654a488363027a235442588ad0a9e235c1058771220a417c0b280af12020a223b8c30d0ee20b7a1c6c307071a23b447848c5918a18ac20a89091a5922fe45f88da926b1b743c5492f803e24ae243929286df153c27d838306de1ff440e857086df0d2c135836f065e0cd460c48ff88ae23fa492cd312546343248fc91f19ea00dc68d491f869657349518cd2806f0cbc01b490f9afa1054662483f815220fa484d2e91a65241613f8868919735bc5bb8b4115ea2d6422f88ca918b35bc6598c991956231465348ff88be2cca47ccd6f16124ce45b945398a46153c46f8539109609644568ac9254a2b6a1c6c30719c61b5c1c648f19a8a35bc99c8d1491db0a1c3aa85d90dae0e3469c48e984b22b7a46dc259158d22fe6b788e511b62cfc45f8afa91c735bc47188e584b22b4a471c8db11bf2ccc4968ace91b714e44268259208e4ba456e48d792c62c4246ac929161d234e22b845f1a4d0dd667b8c9d06ea33c2467c45708be35a2465c6a50ae5231697490830a7122fe17386b110250afe17882be88234b5c9858410849b2684126462b99b632642c28cdc871b0e3468b88bf19cd0e362a7838d1a16343c6678d1508be18aa1c6c54f117e4a8c66d838d19bd22fe8a595569177247c7db48938ad6224c1bc8899a11614f4274489386f24e044209364911b0b2484f488b8ad621ec0c848858032003c08f487b89f60de2439d2a3160121ae110868e90b7031c2ad83910c824a3a03bc0770485210649d87608c5319843148d1909fe5464420484791aa091a360c6c10461)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50b48a192fb09a63d9207ac36b058a0c5c07a820d045101e6003836b009604a40a9874f0aca11fc29f851b022602d49f893a9080a502c08681c9011e0c5c9e5807900ea1c44ab48307035e01860308af6835f0e3458641518aca1d3c0a9815101824a0c9a383cf125e0e24162412982a6001c3a7856508fe14fc28d81130ad64e7c82793bb032a02a41b5894909a61644a1683a3053612aa08fd36d0ef5024e03081ae809715ac0ca81290096024c08f41af960e0bd45704093800e01841728565035e2c1ca218711292204f404941af85ea2ba457581cb15e505a635586a915d5047e003804b025209bc08f816904d643bc60441698dae34146d28d910d62075a08fc0072206047a049d41d05be0c8c0498228823f04a40258169000e0c1c941826f0ad61b7408f88ff0aea213c3c7872b0e5a16b412c90ef03ba13bc2628fcb0786580c7f6411fa7e24ea408f84c9058905a6003856b22060c1c0a8847511fe3fd20a8d2830e12440c1b5874f02a2082c115404b82d2001c0258129035e042c8ec82ef16122bfc57e81cb866a15340a341af85ca001c025836b0e9e054c2b580c125061c243869473064608ac23a81af119e1324162921d283e09bc69141af85de05ee1378b0480970dac2b294430e22524409e9105009505a6094826f02f6001c2b2874f02a6030494186590be606bc9ea926302d212f428d41af800e4a0c06086590be606cc2c3417b800e0dac3a7815301824a0c88187090e1a51cc191822b02f6072a094c007025206bc030910315ed06be0038129035e1b5c0ebd103060e3fe20d7c1af19c635143588d38835f452c67286a919bd04a600381af05ca04a458d8af705e22a520d7c1af11a615d4427878f1096424400381cb0216075c58e8b11161e2c4c565854d01921aa4a918c650e55075e0858cb104ae30c20e5c0070ad611d4881830b1fe906be29580070aca02d499387030ee205ae565816784ae2a520a8c36b0e9e030494191030e124db4107822a82130d2c425938d10ad04160a9832d285a082c33740af8a9e1112030c9331261012e13c82e2806b129c013401ba752035a003c007009615ac05a81950a564c9c381856700361c1a018c0e70a71006e02580070ad60654295817f00c215ac0ca804b0a56001c993817f016a4fc40a98503000e048403980690ad60654025852b000e4c9c0bf80350ace02d43818771273e4fc42a1815300620a8c0d98299053e50b427780af00364fe428884cf0dba17947788104815f0bac36e81051de20fbc05741058ad621c44ab878b155102be1fa842c813b15ac27740358ad606542b38007016a012c29593270e064e7c9f885430a1e00d40c2831f02a2470418a809d076a0edc1d2801b080610c204ec00727e2012c05a80350ad606542b3852b264e1c0c0c2831f23820c543b89491044a0a8c14f84db011a01f498581d70bd21d1201ac04b000e15ac0ca852b02fe00d4030d32727e202d40a980750a0500d62b58195009614ac003932702fe159c05a870300624e7c9f880b502a606cc14c942d0b8a133c26d94348063161c003c0070ad60654025852b006202bc2b3809d0ee201840ad803509f6059a032c3a118ae4ce460f4035806a00c40b4908a806b15ac0ca804b0a5600c405480af004e01cc034817f0186018400384ef0ace02743b88165013e05b40a984ad020a15d442588510fd61e8c0778065000605f41118859006a0cb4084829b053a0fd436e88e90396351a032c56b078601941fa849312ae302412c8c0d2bae302a032cfad1f2e3f04043802c800f15ac0ca804b0a5600c40578567013a1dc40b2816900c205b40ad84ad25da136c9338473164201340618006809b3e340469530806302742b58195009614ac2b380310ee206c4116403180c201340328235020a05ac28285010ad602740ca804b0a56159c0a9815b095a13bc2ba884b0fd6059c0bf9513006211d41ef83f5099e1b74084820f2c161a2a084c56b274e0cb414e88e904e6351c68b8cb5057e255a018c235020a05ac2828f970ad604147d680f11ea215d44269047109613bc143815302b6085c0188fc1006a071c034952e806b4e9c447829d260a1c52018c0311d3a3a641e18d6f035e40142de88d10fa61f543d590c502120e3c8fb8035091e103c3ab87f50a9e15346c4416782da52441b7406580c215ac02681950ace0274025852b02221dc40b380ff02a601940bf81e506ea04142ba884d105235bc1918329041e08340e3840700e6146c23c84bd05c60a744748d3d1a8e3524354849a835f0e9c0d7858f0b2219bc81141af87860e9c1f783db07e216a480d900f1e4a06bc2e7911126b107969ca88b5045901962b581950ace0274025852b02221dc402680612922061418f8065053a23a41128d3d1a8e34d46a48cb505461aa40648f9282f7115c22f8d6682573e34811900f214a3f62082c45708be234c46784192bae35aa032c56b032a159c04e8185063e012c2958061272a22d4112404d813a01842b58195009614ac2b384ad288208dc26d859d009a019402680c302da056c003c56b08e62c847cb80071f5901963b881b1011a0142003cd6f000e184c598404d873e0132003c0f1164215ac2398287200a07947fa81050f4e1eb4003812b055e0ad4032817a83cb1d0c046891682f735bc0bd88e90832) (ReplayFast.packedGroup 6 0x178ca944065800e006402680d72a260ad40c3913700ca20441149139041e06f42c7866e80cb15ac0038019009a035ca898187226e0d7420c82b506e2159ca9f80c30c7a549c2618105088e08a489c81c7054201d43b084cf08fe2e4c2ba884b2122019418782c704ae2b42187cb9311be2d02032cc1d058e019462d42c78a9a4b2a15ac18702aa440c12595270cb244e40d987aa827f3f648078fad2036409c0f5889c815f17841d9404d800e01342f180af1022440c337820f01a102be02685e30032001c0578687027e19bc2c8861d07f6165a0d2c9a1140d04fe1af94630cb20694a7d85c30b7e0c2495a81652aed02be38a824a809b013404683f7015e440c082c6930cd5013605791030cd6001c2b5847906b20dc434984731342037c026813f076a01f42f782c7020902be38a8019000e092c057808d07ee1a4a057c56b061e0644003835d003215ac187949f06120ad438a824b25ae268434993c108e6134c5c680af09310c3e15a800725ae061c27d830f0b2d0ad600380190e2a092c2b5874f0aca0d7ca3187790cb2069418486cd03661a4c116847311f60ad43d685650322151c0c284cb0b691eb625e88bc849719ac3a7835f06e2092c184820f27811eae1af81a48987419c2f584c28f4f08d46bc85138c5e144a3d2cafd16964a8c5a746b5841e089a2cbd53301da039c76b403180621ad42cb424b8cd64db4125478b839a1b6c1bf832c8bef17dc196472d8b92417c0e6804c835f082c0d74715a6d636ba386c1cd0b911c260648ba88e0f1904568470384da095c56c467b949a2a6455192fd154d16d63a785b48ce7293455392ad153918ae22b8a9a8c2713fc8b840fd864603f40e345c5a35a489415645bd8aca510a2ddd1ef246248222ced25128fe4d0a2c3ccc326723282289ccbf0c42144a2bdcbbd046a2ed49578bc48a7f115c2318c388a732a9c5548a4d0fe62a62071cf7901c63c0a289cbe70c5e3332287c5750f4a03ba282c01b032108de2ed8235046e4c245ed841517d104fe09f804c8a072a2c27bc41514f912deadf8234873f29449be8adc8713297452d88b314d504de53880c715a10136a488191107e059409b89008033001c2b5886f009a0e2410595ff06b6523ca92819102aa159c1cf873b096e44f42e4801909b7061432f90e2896f1f5c47841afa0be06bc1134389809a001c2b5949f07121d043b04389809a001c2b5949f09aa001c43783030711129e5858af52a9a2d621d0c4a7018a0e82253cbdd01922f1200fc01f002654fc18b40d1aa1208a2049c09303fe034224dcb5316de2bbca958a64844b48941124499951e2aa44968a9a891f1fcc5b743a790ea0e9a23cd491032110660bc8190874f56d443883a70ae618bc4258c07181a4b94601440f881e405c33d901c881f19dc3409018880f055c85c404d89f6136c02643db951618bc56f430f888e0374187423386aa08ca187c30f1d9e088c5688a710c422b7a111c0c5019229f2057c4930446037a026c007030e15ac05795ff0ca6035c18f93ab08e62c8402640af811a001c0578371063e4eac590856b08e6061ca4780d72a6502be26a8007015e21bc1c493a90ad611cc3a1869287130e2412b83cf95a62b1c56f85d915b90e265488a9d1552176455340df81be3b5c0748f3681bf038c06f8eca81a3079c77a401986b644f42e4801920de41b468f81aa80330d6c1059261227a006441840af800e15ac05795ff0712061c05a84db08ee07240684389815e001caff886f030e0e221d3cbaf174a15245d5430f951e18bc53640af815e02d482f80af27e202d400381870ad6035c26a8885074d02be0a9800710de15ac057820b06b6061ca92872708ea0c3c74f8113065a554c792953501c64dcc7c6906f2abd0dce8ee91a8815f001c437856b06e61c9c23a866b01ae408c0578f8c81a354d401880d11f190ede7ec81e91e490e9e26d83e908ee1d1a187cd6f0e4e001c1ad820b10de0e8c31e830f0aa215cc42590b30c550c3e6b7830f15150e8e1ad820b05610e7e289953906590c3e2a790e707160c3c5828bcb2bfa2f3a057c8c3073e02bc2a880c71982326c2228cb8873f032406283a287130e7c1c443a1818e330a057cbc517862ecc5df80af17750e7e39383a104ba0e7a1d1c64317b90e8631785230a4209746bb439f97ae10545f24399a85a068a1c4cad915be29c4568885b159d0dce0c3800686df03240628bd886272c4406c8a7685d716ec81e41e585d607945e842eb818e03245db42e38aca34620d8c20b20be089ca0b868b017206c44234109866a042215fc50127410ad60d9861107310a8e27b83ec853b1534200844b087d0576292814b0a9a4de4051840102ba0c4c2bd885c85232bf41488b42853716dc95642998c7a548a139c565093108de5e38bc9128a2eca11acbd917ce25145e0422b8a4a147c5c241e5818a32a201ac0b30069075e6838d9929e62e820e5c4c10459072622b846306e506be023913682a302cc46e4129a03619cc80f40f582ae52aa003c0072ae900d601a80ad004d026e3a7820b10cd024e78181e91f89012e2a8956c800f15ac0ca804b133e001a047c25904de2b6203cc25915b1012e27d856b00960652030c09300c1012e003856500960dac09481530e9e11fc29f851b0226054403c80f50136023c20387110b22)) (q (ReplayFast.packedGroup 6 0x43c4425863d0af503de2c380f70685161e1298ab68af742441634547a5e22ada29fca8925e229ba29cc8ad0f4906d636881170369144e55f92f116dd143e3188635158514165268941152113e65268a9d02062a421c4c60b0d210a4622f8290855f29749a58ab6852313ec00c82910a42136c2a78573109a1edc15785210a9e15cc42687b710964244456801918a62adc990838889b70d0c56f44cb969e2b7c8808a8a8637422c2a2920c856f0adc18d4291800e422c2a2856506be1de487885eb2aaa440c437856b0996112c22e926b14ba2d2c0e8829115d1132e003856506be1de436e908b0a8a43c431e886f0aea212c426884f21221edc3c780190ec2518c35182e50e562d2c16380c9055d03de1aa80f6898743bc49c44b78a4226b21edc46707b50b1e22582c685bb153416e438386da0e0a152c32305490d661ac912689374e0442044998032224a24ac069235111e62d7878888330ccc3fb43db8aa212521e7c523079d07462d381d0879f0cd443641d183a21d821ddd2f115610ed668a92f118ed0ece43092f10c6e13e445343a7961e2c744308ab083db2aac56881ed15b909365288add10762b62003c0072aca09321a1c25315890abe555934b14a1093656580192ae508ce57b86e3163507b62a68860838b082c3c5413daac2498203dc13d0e2201ea06ad36b2b8901c6020803f07c651ba00fc6b50cd10066003856b0032007c06a807103da14144d0905f015a0d6c10581550d9e033c19686db2a4d01c6003801f0e2a523c105801907420c241268019000e007ca4780d50e2a08cc105856b07420c241578343018619c4117836d042e08a44d0950b013e44cc164869300a601d4038844708e60f0c28781c504e3080c0f48fda838b09c43f2866d221e07147e98fdd11223e6a1d0c35b06e7082c0d24343a91e0d6c105872d0612092e4d093c08467001c00f80d5291e159c0c381af046508de10181f51f8508ce1ad913d09b6172206ac01f041615ac06a823327560642119c0070032007c06a82370466092a11ac20b049908ce22382351022061c09084d3046609b424d424b8ad6001c00c801f01aa07b411a815506b600d410595350e6202cc74f85f6846f15ac0038019003e03540f6823502f2159c0aa948f06b6082c46d847703924d0c74f82c8846b0554a47835b0416069418441eda91e0d6c89e85c90bde438c4d0949904164d740c888c10c0e4fc206ac4ad003e082c003835b0ad611d4393803500fe03540f683c3045e54d49b99133220a01d41db8fd9131a403a0f6c007003e15ac23a872706b600d403f88db0032187c0a1cf25201e406c095c20324f50356003801f06b600d403f8187035d00d610591dd006901fe2b5804d88ea165a01ac20b06e60892018c6590f55007e003801f00fe035c2b58007009a007c03f80d5006a11b40184035809a15ac0038019003e01fc06a812b088e04840c88543295e01b40a1837106be0d641d384d303da08dc01a4143803e001c2b58019009a01fc9ae812102860c248818703074d050e408824b0e064c041d3412b8ad600c6392803081ab023400f407fa3ae0d742b385bb030900d609585130469007e00f80d7003e01342b5872501bd007e02681210032001c0aa835d030e0dc41a1801f006a0354236868f0d2644140a183b708ae0f941f7842d00fe05f4a8341438c5608ca06ac00706ba01342b580190686007c01a81792a2626841b881870ace05542ce8143013a11fc866840501aa01d49a183a10d1e1a4c1db85eb2876115c732807e874314ec1d04143800e0d74026856b00320d0c00f803502f2544c4d08371030e159c0aa8121081214fc2ba884d208e0dbc23f853b219a101406a80752686050c1d0c41f084208b4477925d0955050e34786931e4a54bc807919d287640141e4814286df19cc552407f81da3bf478f8f2b1dde01fc78c4143a03e3f040a190048687001c1ae804d030e159c0908019003e00d40bc83430e621c0c11943438ad6187c2ce84770392406c1db8aa3061f1a0480f40358ace061406f813b006908de1a183a0846729345538aa50536134c54e41d5872e0ff2095c3a10a9e08cc2b9884b115a4a8c2dc857a809b07540268237011a0f0c095924b0d1d08de00c8007046e2044026930103aa23fc06b856b0322165c23984fb0f4e134c6b784b70c5e161c31083da846f0c3c1e181d5009a04ac11b924b07f61a4211bc56b03aa0644003804d061e13ec06b93010032165c22384d3046d04ae06b856b08ea1c9c2cb80311f1a46a4461806f00da09b4095430f811a07542b58473056b035c2cb42378aea0f3c425884d2086411c11b41d583aa0c3c003835d06e2061c38a804d056a0ed41b78007009a061c98083b2876b544c345950522710ad60038187011a15ac590847305690756187800706ba0dc40c38715009a4c0400c94912a4e0754046836f0765075600380190e2a01342b5859703aa11ca1b7c74d0ec21a2c36686bd052e182c1dd41d5a6020d741b894912a4e159c0c2813b03aa165c06f817d06de1d8c1d9c53904ae2b7c5678a510fe62b721b7cb8d09320fd4249430f800e061c2b584750e4e0ad48eb8ccb00610ad62cb952f2a2644da0e3d0231ea255e480d410586de32fc0638bc080cb07ec794404d8032001c02680d72a26061c89b82b500ca) (ReplayFast.packedGroup 6 0x2ce4105835b150624e45b583570aba2d1c9e280c70f8e1e44a9182b18c7a0ac23b0c20b06b6422c3b08507034a368a098cb3900f22c5c0988c050f162c0ca61849b09862da45b594e50a5a00dc40a86b10ff22d4445692a709aa2d6a3c5cc0502622c5c59c807925de2dac0ca834b02aa2a845f980a9051e298c57682f30db104c66028b1716ce01e459c802115da0bd40ca90ef16d60d2c09886d90ff2298c456878b16061b8ca8792ea8f1702a45f94707907e417a03cc07912d9190e32187068f13099455f4787959609dc5884777818e2d223b5c7670ec6368a3a6c4a901711cb61378a948d7b09bc589467b84160d844824633870e2c4a230ca571626040c57140b98bda428c1234079a11a25b403c8461017219ec59d8ab50c66378435e467b80f202e433d84608e570eb45354703831a062c3818a70814b02940518a4e8cf719ec55f83ad031a299233dc631031a02f47a980a525fa293a05cc4610cf602e4392c18b14f51af60c68a5a8173063459d8a5b01722d04a7e947b159d02e60b68b3b01720974567467b8cf61af4230471583660c2235ec18d14ca4fcc3da90430d7a062c54246bd8d7a2dc4a7e93dd15b11af60b680b90d7a2b62388c18b15151c0e5288adb27e6133443787b5159225ac56a46b584ba294233dc18d04da19ea05cc18d291e0354105835b0e9e1754164822901721f2c930446188c22ddc5b78b3f03162a2442d8b4c88c32dbc230868784d22b0a230cb3f08c21a1c12e8adc8d33062c5444687a1e618f42ea874f167e523c105818b01aa0b245a68a8916121004a5b855b018e4b1a03cc6990d6a500c35a80790d0d001607880048e031aac17a84188d7b44045a4407980f209bc59d421f82a6026a03cc74f04de099455f821f160a0d942668b6d0d7a2a1403c8155031241345328aef29f24af235ec265157e14b44078aef04f21c54825808e843f087c542834503121af4532421f868a023c988821f16911ad658c826d15291a1e34386b48db703645a646878db61a1c0ad8701162e214c06c8b108e0309bc36d46878db61a5c1378687161d1b6e58c86cd84d62a8a35ed5e10db11ad658f826f16e11a665b7869784de2c72343d2fd14ad19ce5b0866d96ee50dc584459da506167438c46358a4655221d8c5a70762163c31a465f88ae251a31bc6cd051518d632e87768c57084401345f7a50615a43a6835d02aa51649c086c1107a083ca1687610d32363a2ced2830d2e1d82170c70122a643a417f86590cba0b84273459ba24a0ab2282c7c9116e553a25bc36b00ee0b1225ac3c7042b026410a93cf058910fe9b686690bde166a21ec007111510762f583c6841b082c25788d8838b09e41b1815510d20834a16841c8153082c1b1815320be089c4d080a9038a0cb412180cf0db5107617f86c52856536410e813324a90e9e69f86e11a250cae9538bb528f22f32157c54b0a9a360a139c28f0656167206dd05b113e410ca6780db26cd07b63f4884c800f0064003815d956a098454c405b956a4cc452d400788be016c132805b0ad6001c23a801903da14840ae854d096e213440c8273030e2c6431a841c84e702f40528f5082bb016c2b5800708ea00640f68b11014a061c05e8f5080b715ac0038475003207b455f805b030e09bc558405b817a293c0518f50800f001c171805b04ca09cc02dc01903da057402d8b11096a4ccc1d384fb14ad016e00381ed0032016c0ae816d030e0abc2a684b71096213445687b7269641fc52a92a314ce57fc130850482bb2ac455b818702b9016e02d826504e70064077c26b1519016e0f694910186001c1398019095a17dc58f8b11096a2ac449480a50802212c4268851115a424440c87a3087e10f442e80ef079200bc02d82610f3117de0f6800704e600640c382af0a9a12dc42687b702ba4d2c2ddc261149905762a684b7109a20643db884b149e2b144a093f302ba2ab4561876315710abe2908b4f0f0e0aba25ac54d0a9e34d222ec26714dd07b625a80070ad616ec171801914de07b4a298a8883db2a14052845d03d916ee25a8a8b0a9e0064537845f2662292c2dd84fb151112d62fb84b50ad6514c290845f0aa215cc42690470032144c88182690aa215cc425904300322abca5b8ab68c0f218455345f7800e0b8c25a45bf95824d2c5334545957e4d2c53244b5a6f6001c2b5835b0a8a57fca9284b5003215442df80190aa2148400385f708be15cc430884b15e62c2419b82b88bef2b0c5568aaf12520cec15c884a8a8b15aca2985448bc3098454d4545803215442a285bf96ee2b142ddc45f10c1151600c80070aa214842a2845f10c218845a6454586ae14845618ac108be24a4ad3884b109a1b8c8238aaf100206e417e8aac896b0644a478545096916e643781948713197c1c44003800607122dbc2ff2481167617f847c8b2342cca7442b78a9e18e43b54239856e08e2065cab7019629ba1d9c2531585001e00383b3159d15ee0c38a7a8897119c2db814e87670064003825315690a6619f8146800f117c003429188962b420f6c521076503de12a8b6e800f0a44003801903d9001e00380f7030e00642bd854d096e212c82190912202140c2b290f101920a622bdc5210c5e094c5d840f780320a44003920d0ace03dc0648ab7068729741d68b4c81ef161c07b854d096e))) (q (q (ReplayFast.packedGroup 6 0x14942b8884d208e4b4c3a5814b0682017c3ad8583101115262928b4f0e6215245a4458788ce1adc99b45858b6618ea165c39d07360b2a2abd2a7159115569a58aba8aa71c7c3d086e518f514f62f1866e82934e040a4445b8a96116a297c595169114b622b8cf28a0b2ba420a8af489b7148c2928b80899715ac25ec76309d112e629285211721129e9c58b4e88fb323499b8b9888e31bbcad3444f8a3a207c22144318ad650fa20dc25915b90d162a78345066a148c9a494f1102653042d987f90ffa188c456881d2b46147434a86ed0cad0e1e387870b082d0af68a88386838709d40e193a5024e0af220bc42d21aa0e6c20b43e18f9e3fe21d8c58f20da4fb20e8c53d0ed505260a480c103a219742ce40b9817242d21c3c1bf08610d0e25c90ed27b507461f081d08293169c1d8863702910bbe1b4908b09fe4c3c3bc86630d81093e17a9044833f11ec356419d833a067c3d84137844604da11cc6ab0676242a119ca4b024e29520d7c6ef160d058e07f816282df15542ac8b4482bb0cec1a08a5282631b8c58040bf8ef61de48da85eb26da1c6425e934681474fb4304868a80f301e409880a3017e062c0ae818d291e05bc105835b035d05be06a820b20be1f2c4d088c082bb05745678257153105760c5908d02de08cc0c6815c8467062c8468233047242645458a7114fa0d04879886f044618f42a9837884670634a92818b211a093c17793f30f6a410c14084cb276221bc1bc416f831642340c6816f02bb05741ab824f0f5a0d043cb823282df062c0b7833d94e2095c5364239a11a1a620b7d08d049e0bbc846833d06821d240a6816d27e61ed43c990430fc6132c1409101276243cca318659018a0d4c57e83790c7a05bc3d582390e2a509a19ec34102da4fcc3da9043099643cc881863d06f2155c9d886fb15a10bbe5288a6b14ba1f9487984010ab61f52127cadd04ae2a9a0aeca710b0a29f205fc0a3026201e40c6815d05de423405f8ab514b62cfc9ce87b520862ccc1c88724817f0bbc05f95ff031a0cf4527824f155a0d5c19c9439156d0cf605f818d211a0bbcaff836d06864d2c3dd881b067a062c544940714f90cf619e835728722d3457492ff09be2d0a1a1ca6914ba501c40b90430722214a177c0bf031a1dfc5a08ac50e5606343bf8a6b2bfe1b0c9039525291e1a8c17284a682bb0574051813100f202fc0c6877f05de2b045278ac50a5e423456193f30f6a1efc45688ab031620045378aad25be204455742ef814604c41b682ef211a0d0c429818b075a2a221a1c18d211a0d5c2dd833d28720d0a177c0a3026201e405f818d0efe42343954273965e02045534233a8722b42065ca8f04c22aaa05fc0bf156a094c56740bf817e032c119824f831629ba119c0cb04a6062c53840cb8aba05b4065825304c22a3a065caab156e113c06540bf846609cc0c6824f014a02fc10e937d0f6a410c14091010b0d0a0656894b7159108ce1198273831629bc1298a708467063412780bf043a136c0c680a526fa1ed4821910306f2155c1198aab22022ada119c18d014a4df43df88ab0ebe20440c680a526fa1ed482194250465093e3b284da84671c0c3558ac6843b0ecc56e41b194ce1b84530410196e61b845b040bf949e29441278a4c814704c403c87a3211a1e1c3bf820b02022c3c58e8b1f01aa02fc0d88a7703120d9c52b93f30f6a22b40518af7043a18f483882490d1618249f2421daa9e11f2051c18914ae028c588844f0802423458e852d27e61eec40d841b043a11c4586838709be2c4a10ec7f70d1e1a4c32d82210c2a08741408b0d2a0218ca0d8c77f02022c7c1ab855d161e035405f8b11018e4f143e387912a4618f43c28b0d114611f205fc77f163e423458e8b1b017e29dc0c48a5716224fcc2ac87b50f7e22b445589a1254a416c57b904d15c502fe8468b1d0efe2c7c58d852d017e08cc96280c7162102fe10583610b2202fc57141018f4e082c08080d5107a0d2c282827305de06241b385c726ea4f7c11081b08e4709ac54b45c785da1c8a139d08d100609cc2e387730fd609ac548952b1053137c54e47eb949a0bcc529477386961c8e36c87228a0b040441e8505108250dc23e4505907a05b41b088f7039a063c4d0877288fb136432642ed88fa0bb485f447d95260bcc57043838a0a4e92080c0d5107620f441888290202035441d883d10620d2c2e387230db20b941c189a108f91c8e1358a4c8b8f02a4177c26b14d904061a587eb0312171c08082ef0ab21b6452e45c786962bf452a8559257a1c8c2e347eb8fd629d2418c55d106221040808828908309ac549483184160d8485987f91062257a41ec77f04d62aa241dd08d100520c605f83828fd70d2c08082ef0aaa41643f5864c905309ac552480384d62a9a3fbc60f0d251e1eab4816a8aa7154c35c46b18f0e2c7a2d0c6b10b411fae2688a7e8fd30bb458347e5889e29723eac63d0b611f4e55382ed16111eb6528827714b90a2e14593288f4f09ac54c47a381de1e66558826115291cae3958b768f17558c91140ef84ca03ba3a6c74d07711c4e48c8ab8826301e459c8131296652341ad820b0ec22da43c590ef16d61e645b381872a4a06be82f81af0e251e665a3802115da14b4400889f115222b43c992af27e62c0c0548a628f1701e409894b3291a) (ReplayFast.packedGroup 6 0x51c05f82230656212c24b424d849a29fa24bc54b092e132c3f0866c89971e0c544432ba08622b42ed832b1515125e25684ca844705241af80bf028e03cc18d80d728d2088c2ed9043109615d43c1895088ab15ac2744413860652a418e837088232bdca1b8b1e87db18f41c143d996322ac44888b1c879f2beca1b8b40849b2bfca1b8b58832720dc5af8b6326722c0205fc0f3111602fc1ec41258a4615442b8884d208e053c5a440bf8292051c07980bf01e6051c0928007024255ac2918358824b001c090856b0aca43c431e8031079e1544a1287c70f2255ac27a8215024902fe05f80d7003215ac0c984d3039211dc0628f8c832710441f640bf8ec602fc2a8956b09ea147c0c9824d0c8a11542d8424da8f635fa05fc0070ad60644126854326ba1594437835f017d104629183530922230c9a743ed86a6154406281752086212c1f68d9304aa323a1ecc149028e03cc1ec410194de2a2453f810115150f6628180d722061044111ca6d0446241c53a43cf8a761b441cd9093022a06421cfca7d05ba2a221bbc14f175900161a08551269e4c8c2b8908500090cd619a8d7c86b32d3413b8b76866b09dc6cc42fb8a46149453442198a46147c5ab42058cb21fdc0d141939af609dc6ca415f88ce18ba092c5230a3e35f202ec349066a15440a685230e9218041e793231096213412f8127024a411c17d88070c6a1fbc35382190409001602e800502bd051e5638193028e03cc538897f15be4e04170cadd0a460a6e3108ad085032aac16e8ad0832703cc2b5819301e6051c565944115ba148c53895f315a105c688182e0828f03cc0a48a71029a15440a3843d159e14842b8884b2086424406b813715a2385c0b885a50539051e2b5819115b629c42b58147155600649cf84e8828f048456e8551067e051c56981150a4615442b8884b109a410c82395b90d46104c140424d82a61d3c1ac85bc82c7148c28f8cc482934dec079c0f3158e14b41ae80f30292194c56c846702c6001c5678ad50a42152c2b6884d208e061c265824c82c72b6456d84670ad604840c38add14a20a6c4248ad31556006424c854b0aea576442686a30f6e0e7c2888a3a82930ddc079852d158e15a4878865d2506061c2b5814915a22b74528854d08ae148c1a0849715b60f642c3891315a60064a31884d05fa1cd43db937902c62b3a1bbc0f30a5a2b1c1ae8377000e2b3c56f818714a21fcc56e856b0ec6194c274437782422b742b581210b660ddc2a584970a462b6c56f818714a216749c49339109a2b2417e95b08b67061c00c858682030cfc080459d94a24cd4555458794a22aac9998ad08a5b03cc282d5691595112e2cc94ea887f1a7c14240f38a5a03ccab4844b0a0a12642b48ae3087e0974577443f94a614942a590f10c7a2ba4064851d10964244470821508862b9c1ff8ae5024243fc3c6843e89031d3c0aa93c3041e1202296d56901e614145568a530a4f4ccc574451181fe027c2934505830e2b8a27ec4670a59112e07985048883213430043c7834e4e6a0b3c53b0f6e411c51d937d0ffe03fc04f86a3085e14440b341b183622b0c534858716dd06c60d883c708821aa414d94190e7d110655c884916a50f1e527844b14c906c65b68ac11092299a0b3c53b09fa12aa0b1c7b70682058c27640f381e64a0c0b381b1003203042f584970b3a518c17e87190d3605540c381490c7a15a43a783c701e6059c0c38497036200642ce814901ba12642a58571109a1edc12b8a99149a4fcc55343c78932152c21f853b0a360ffc12b8871078e2a6a21fcb9b0ae2095c1b7c84d208e0dba1e3c215103e147210ac457019211020d8c1b1000e125c1b5815501824a0c2f583c70c4e204410a41b18ad204840c384970e9e05540609283087e0d649b687310c4a531c86683b30b8e06c414d8253157110fe24b92830182204432c843f0b764a0c06086590be615a41b5874f02aa16cc1b845c784a62b022ddc497250603044088659087e17cc25a809c8b6714ec866847f0da20e6c9f591a5095512d623686f8887f17ac1b5815509690d6621f862706b115162a28b3a8b4f299499a8abe8b3b0dac0aa80c125064db42f5820f078d059eab481668b2b34bc699891118f916465f68c2f122230ca2c1c3a710650ed6425884d115a411c95383b51a15151e2a38b328a5f314c29741018a9e051a079c1012ad203ca2a4c17923f503ce0b6907f0a9203cc2a781870242001c52d8a610a42117c24b8a670c7251e22a4c0f3163e153c3b18b131622147c62984570c7103ce0798b1f082a2c42079c49720fa03cc00c81870363094c52740f3830e29a40d880f282c714ec3c68393281614440b184aa891f4a9c57b447d9562053c58c4101820210540e2c25715510406ab4847d000e14945998b4f168a117c1aa81012b4e1b849c08b4a8203071400383790ce20d54003852525a6571c324864f0dce123c58e84970201123e2a785250ae221343db933527e6160a0e2c3550a9e001c292858d16762d74247845f2662569c55f86ef0dc22c140e28b6c891f123c59d447daad215240908b4f08120d54338852525a6571c324864f0b2212642a785250ae2213482387b702b64cd423e83410eb61a542c145918a4a0d54969864f0c92571c37086e70a9e19c499a85831a66125c6c345838a9e)) (q (ReplayFast.packedGroup 6 0x56cc020808506f901ae0d58007050e052401f845b0ad611d40678727005601ac24a922500e20c5c7e086a30d8a03742b9821b109a2ad45618abf208e143c3ab406b835615ac23a806b296a54d2042d0ab238901ae0d58007050e052401f845b0ad611d4393802b0d8a1aec06e85731096213484890470082021439e806a810b523ca28819680d70274035840f092d01ae061863d04820b1c7788a988083082c109823b013213cc778840f154500fe1e181ab0e4e001c143814906ce15ac03f803f27a202140ed91dd00d601b423a83230426450412386672416178c09f403f850e05241b38041007e0f8c90d946480ff01fc0d5c287029215ac101822309ce00ac87f81aa847f15ac27341bb8a024b720d5c1bb050e0524060802b0e9e202c1018187264e08fc0159283050e052439b899f0e9e01dc19488d9035508fe1b38155019a033c11f832086534a0c16293d1215209c20d5c1ab06f1080e015828702920d9c2b58653032d06ee015856b050e05241b381bb040609e41b381550b16347c16d420385fe0ca20fbc73d055906ee015836f0e8600ac405836f06060dd41438149044621ec9d481ab264e0d9c0aa81bb293608dc138823b111d06ee1b78375071e0a1c0a494c9044621ec993802b0606202c0dd83bf040606ac11b920900de3d9c39d81f7078d080e0d5924b046d06ee015880b06de0c0c143814906ea088c43d932706ce05542b58293244e06ec68f85930b1e104c27382030c2606140ed94671245080e1fb83df0cce091c87181ab078e080c7988f1f09663b8a1e3d02f202212cc7d741ab8a9606aa1cbc26517e90e3e3a0802a846f08dc2d1427184e2308a1bac56b00560dbc181819686df0a1c0a4836702aa0dbc1c7820b016a0dd49f8438f86de0a1c0a482230056202c1c44315819a033c18a83c68713061c43d854b01de0f620d5c1ab0b210c96191832486e70c8ca6c40b7963a2ddc3e980b686df0a1c0a483670ad60ca61b88196864b56449fd4317a44a517a0dacaaf254e2b120d7c48f163d06ae1328a8c813b151c5a6408ba27606bc5ba402b805612b42b583290356027418b8329030e0a1c0a4810b21de00ac25681550e2e09349dd913529aa0dbc066818127761c6c18594a71e9e06d41928221093e022c457436f86ce0c2c1529260862f0ca401584ad0ad60c5c0d5c09509d104e613c813903550c5e04e8287029243bc01584ad0ad61c5c18b4329850e052404e90ef00560d9c0aa856b032e204419488ff06e602f425687170a96016c2ba80a5109a3d5c3db913b0b7d0ca6015828702920274877856b032e20442568717050e05242b58317849a44d427682cb88da12d443542978c56498214ac06d010906ae18a939a815715ac276409d813a061c0d58179050e0524067802b0a9612b42b584550ec64eec04a91fb06160b3441f80ab008e1c9c23a8fc107b23fd40f9826f154507261378af6835702740c3802b050e05241b3856b03560b140c2824d209e025418582a524c24774026828702920c2c1529261001e092483687630a964e7c0e481bb088e0ab4351857510962134456904707b21e944038b7725a22dba126c4ad08a9076e84a8511048d06ae01584ad0ad60a1c0a4809d030e13a41b38155209e02541858051054a529468f8243035609220e4c50b095a15aca0684ec83272dcc5b695fd16790276aba828702920d9c1b88155013a064a0d8c6e10aa5064e015854b0a5621e204ec20b049501de1918279096d0156993819680a30c8c03b402b850e0524126802b21de01440c3881106f204840c94051849a0a1c0a4802b06ce05542b58567000e015429d948f10220274067817909a647ec04682cd022e0e7484986d10d7e0a5c15082211a3e01440d181b10d2242f439c934283630d9c0aa8421093e1a2c194946c813b14ec2b3836702aa5264269813b011a49841948211219a0c5c08b839d21261b4435f82a104420144123842123021a4202ac56b09de00ac1438149049a43bc0c38007024220440d8809d019e01541c481db0d260fec22b83b706dd027604e8006836309340158287029220441b3856b293204ec9308211062e13bc0038397013a10b401e8596813b11b404e405582422e6c28984a6805715ac0158007097a0de2015c499105a1264126828702920d9c0aa856b030e048429c8055019a06c429d84d303920234015874f26024a0c1658663047e17cc196949f0da20a54849402b850e0524269861f0a7615ac80d817923f60b3408b839d2126245c351802b152e17f459542cb88fe055429d85b508060b2a02ac5390ace1024143814906ce05542b594990a5a134c019808d0c3e07248668f2520363e342028055062e00a41ce87cd098e029c8029027201e16bc1c785dd23e114b61268121030e14b20d8c1870361159612093b327c914e6090824d030e15ac29684d308ed14b624c81b086df0dbc2ba41aba7be06aa295c26d0b4d144e29c884a8a23090c837906d0bda0aca126c287029215ac3268007032e088e1b3852b264e0b34a64831681ef03dc5614149829202fc0a380f3044625fc2b5824d0321104e2c9858f0e3909362099525049a18044259043115a176c53a92a71515140e82193a51609132e3988572873f2a141cf8a6e844705244088222892f144c59d432b95124b34525422381e6) (q (ReplayFast.packedGroup 6 0x1c00a8be30ae221343db884b115a0a1c0a4806d00d650dc1ab93232722048c36e85b714aa02dc9a581b48203001c05b85210ae248b4425808b115a21cc5af40bd81760054126843c81770a1c0a480bd2bfe02ea05ec56b002a02f40ca408381062b0a05ec041050e0524080810f017904062b5801502020652002c2fb16ee2c7c4868a6b06920012080c10b017a1d8c080811184f20bf408894a705f5044617e8279050e05242a88571109621340dc904716ee2b14adc92cd0d4644fc53541018ec601340808523265a2d32080c04d02024cb45a7410b8ad6010405e8763002a0a1c0a48a8702162a2c0ca810f8cc20b8c878888328c6142c8e7868b0f1a4f6439c410b802a29bc544833f0a46153c99c80bb0ae229d4426827905fa411c19594090eb502f622a8041050e052417180150ad606540908015017a154408582190201042e5ba8b77158a0a645ac41018aa215c442588ad20860d5ca67939102461b74226932d0f4902f60808a86817715ac00a8194809b0d5c02640b7800e0f3c59b409988222c5204acafb155e4bc458440858a7e29ea03bc349069e2bda036c007166e1554530406b94f6292c9a58a6e80ab152c0f7404d869e2c2a020c56b002a06540c884fb102201041368261157d010600a88750aea212c4269043208e01042a8804d02ea0d3c5828beb029e309a026c0c717de049462c404197560ddc5d1403f8dc230a2015c8650a8100560158041050e052401f80552bfe055410586cb06ce15ac02680cd019e0054447819702260efa00ac0cf019a065c0898014809b57fc0aa828f04160d9c2b58197021651940264055850e052401580412bfe00fc2b5939f032d0106015806b05fe00fc042876300820a1c0a495ff21de0152035c03f00560a1c0a495ff0ad60254015828702920214aff8041000e19342a5803f0ec60374877856b11fe065c035857300ee0ed202ac0070c9a152c06e88ff00d901060158099007e14ec1438149010a57fc36581550ad6010402a82cd23f6120c08784e1030612ac3a18033073623cc34940418056026401f853b050e052404295ff0d960d9c2b58041030a065c8278509277612ac3a184270d2501061438149005600fc2b586cb010a57fc04c82ff0082135490484e10e9a0d9ca5c8743032e0454a2392270d16029c11e80a384e22a5a020c53b073a045c849804081330a1c0a4803f005615acaff8099012b02540cb40998a761b2c1b38197022a4c9c1528315055a52e491394cb095502262a782ae810b022404c80070e4e03741bc854b0ae6213482380a3010a0272051c0990112001c1c44077807e4eeca6a800706f2152c06e802b0d960a1c0a4836729523d3ca5a801500ee4d0429b806a813300fc143814904064c9c04c854905990266015803f09c202342b584770b2d02263b1803e810b03742b9884d10321edc02d8545014a143c99e407f817a016c0528f5080d72b145a0886116ed015e55f8b492666299201fc057050e0524015803f21de06ac1b388ff00d60bfc828807e80d700fc05b8057050e05241b385c500d6477202bc1ab00560a1c0a4803f2bfe43bc2b5805705fe23fc03f810b032d01fe0038287029257fc3268139010a037405d807e810b0a1c0a495ff0861015e0d5800700560a1c0a4803f2bfe0d9c2b5805711fe02dc08880a30132021409c80890c2a139a09cca8d04ca2a52044c0070112499411f4099864a0262051c28702920444015856b08e6028c30a80988223033c066810b2b36037e44481d90419028e1438149005657fc1b381552aea0c5408893df25c2531411080a28177152c2b9884b115a097c0d740998416026434540b78356001c0158287029257fc326854b21de055435186c501ba15cc425884d115a411c05d807f051e042c0d78807016e29a205dc0070c9a152c06e8573109a411cadc808384ca2c7203fca8d00e309ac558405780ae165a035c37300e1015e0d5800700560a1c0a4803f2bfe19341b3844700ae01ac03882490c7a4e0406e844700560a1c0a495ff21de15ac23986150e8a1b742ba82b7109a2d045bb8b4f032e2064a03810b158901c60d5800700560a1c0a495ff0c9a152c877856b041608440cb939502720374036c573109622b40da81af04be181c54c406b800e00ac14381492bfe19342238057296a037a02bc54b00560a1c0a495ff21de0d9c35186c90d8a1aec06e82210ae60924425884d10ae082c10988ad208e1e5416d81b5035e201c1988b770fa6128201fc1ab000e15ac27381ab000e00ac01f830305fe1c9c14381490ad60f0c02b847500d6033ca4d922500523f04036871f0e761d0c813901b204a17442d681ac80db00ac3a0803e80d7519c23a83c306ce519416281850426076c27f8197295e01b4123906f241613cc09f40578356001c015803f06061c9c143814906ce05542b5807f019a033c23a874100ae01ac44783bf032d01ae2b58475041602eca9a405785fe23ac035888f010a1d0c01483c307fa012402b8241038d01ae01483c304761d0c02bc73b1e4a409c80d9025076e3eb402b808280830d9c00788eb24c2061419184ff032e0444aa182aa807f06ac003856b09ce06ac393800700560a1c0a483670ad600fc06680cf08ea116c035949b034e010400a9137041a21e402d80a51e8607fc76440418d76) (ReplayFast.packedGroup 6 0x3de14380cb01560d7c07b920f28b217dc08440f781960484aaa80ab049a001c24c88268197032c00c80f701e60a1c2b480ab06be041c08794592bda43ec2b48480821f03cc12e8220820f02ac15240f7819602ac906801906f2152c07b814715b22b742338223044204b405a810f15a503de065920d00320de42a581490156041c29180f70922119c5398381025a11145438a7f14f602d4087c56b01ae04dc36382a3083e3e3207bc52301ed041e055825d16dd03deab58a848197032c0c380ab01ee041c56c8a5110922aaa083c0cb01e603dc12e800502ba02ac55f8a65029608243a480ab28324cdc35587b516da4a8411d40f781561a1c5b740cb819621bc00280ab073e095407b81070412148c19f81172a4a043c57482eb15dd041e55f8107156d095656c828115b9045e5a282eb16b9043e07b874906a6045c12a8b048197043c055856b03220b1c08780cb10f5043e00282d881971cc411082e30c5e148c07b40ab821e061c055886f09f621ec06584c32a4a051406b81371ebe0cf4148c22b024e410c57e837b1611032e05580cb239e1ceca4740cb821e13ec002818705b2043c0c380ab10de13ec06595250157043c27d810f000a061c14884c3003221ec16c80d7026e088415e80ab1f1a11b406e862f05c72a1c4068a8885230a440028aad04c22a42148c10f05220b8c43d82db101a2b041308aa485b72b0c1308aa68523043c002818705220b660a38af314e62ba429183f88523043c0c38291058f440c1638a7115ba2b4456485230f510b1e1d982c72612171a163c89f1152410c40e85db122629f2148c87b01ae04dc11082bd1f1a02ac23680dd0c5e0a4215ec45712a220345a5410f821e48343ef9462821f15ac0878121000e2262087d20d21de03cc08782b785f629a453387af14b9059e534880d14cd043e87780f3018218f4087849902ce171c56d41678a4a03cc10e86ab2612506445487c1156d043e292856b095a152c110810f16e62d2c0ba84550a3a03242278b3d109a2cb42368166821f152c19c8525021e2034abe8b57169a212c064844f21221ae4597820d167e0e4c1ff846d29250abe281884a835754941ad820b20be14ec37880b3084e26846d1832d035621f425542ada64253cc64842a595b2095c55142a389c24c7a084c0c1250615a40aa874f2786189c6c7953f021109565648255155d0a6697b850b057a1384a7b4117829a045a0e1c0c7018a32fa065c0d700aa0de409b80cb052250943e181450386094c55741c386a6053413a8127038637f4aa38a8c8523094c537419f96da067c5a941c385d2070a0bbca6b14962954528817714b908ae9d28afd22022b220e1c35303850816102868e843308ac2a58b0f14ae2c7c5718b1308c208640a5874b08f60a420fcc1f91a8e1b9468b42918f6a1ee43db87f510562134205856e851f11ec2d0400980124a0a12fc6b114ed093e4068b6c84972d2c4068b4c84932bd4123cb77101a2dd211fc0dd15ce2d0459f8239167908f60968b1c847751645824223959e2b642228adc84432b5456e880d15b5084e5658213006e5164564421b8fee0a9a10ccb1314ae4a7c5584213800e116c1098291159d08563708b4a84272b741c08ada842315441a4824e822309d4088420d8a9a0852101c7690b0507ee1b091cc83f312b41d341ef8ab616c20edc565260907660038b36838f23fc03c41b9890e01e20d6c1570cf5037606e807882930a1c0a440bf850e02fa0d5c0fb087d069e2ae83c0827b0c8c09e41a185b204720c1c54b0cbd05d622f932f27e505c66428621190d036e95d80da829f18f41444131826234da09fc551122218bc1e041258a9e049209cc45717a504c66a1812d8d4a1802092c34b10d9040669d810118fd045622f8114822f09d4a5093a4822b24f42b9411185d204b2087d4f30f6e213415186ac82174a9c3de8036821346d442241019a6e0b7469640e188ce361205ec26b04ca2fba025c457018e012a032c0bd00ca3c3a05ec0bd25b23ef205ec1f903f63f0a05dd5910c3901762918525173d010610081ff1e4100565af813116c5001600a856b032a001414381490416523c1ad804101aa092a020c005050e052400a856b27520642002c0bb00820174002876301ba001c143814908b6198400a857101c2212c426885704f2220c82190470f2a021405e810112be201c81b932505ca1a8c09180c3106a52f4ac291fb28020dcc0d0410187762c3a05ec763010501ae59f8ac3269629a2002c0150176017405e87630202372c08480dd050e0524aff848d00d60012084ca7b151229bc1d68a4a820302ec02e80bd0ec60374003801517c601ac2b88a8b16c625d458540bd8176001c00a8be300ba15ac05e810101ba15c44269047010a04440ca41018ec6017205ec0bb000e00545f1805d0ec603742b8884b109a410c8238085012a01349d2810116c5017602080bb002a0a1c0a4856b090e017405e862902e20386003845b0ae2212c4269043208e021404e8095274a001c59b8b6101c22aea04ccafb14aa4d2c557405d8176001c00a8287029202f438f95ff01322a2c58f8b63158a2d6402e938116ed026605e80bb090e01ae14381492bfe02ec003801517c615c4425884d115a411c0359441010a0d5c991939102461b742db8099012a0424339406b8176))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc3b6805f0eb61bac37386230d5e195a00dc0a700b61544004801b017e12642ed90431096015c27080f704ee2d34291862f08c6094c0b840f780121b542b9852316ed015e2ed87c3208e029c02b827700122d2c574930906b1015e0048b7715ea4c245ba401b80b6006c02b84e10bb6410c42586b304a62aca02bc005014e176c3e488b700ae573c578805704ee092a02bc00500120922028c009048d006e25680a700124dec0289525028a195406280b700360a447af405180b6052425680a700a2176c32a90430f92212c45b86b300ae09dcae780f70d12354207bc009047d015e02d80510ad6015c34484ec814f483405380f706ae4cb456840f78032029e32a80a702420762053c05b014e176c3e488b70caa4c5ca3c81211679029e090805680b7016c05380f702c60a6a07bc05b014e052407b81090a4655aa084c009066903de2ed87c3208e105407b92e915d103de0048358814f002456f800906a6176c821884b014e36644898d7e814f002428f804b169d028e00485250a3e2e7202dc12109f6015c02d806b828e2b3c4a08a5080b706e4ab5405780122d0432a8ade80a3014402b84f714e1015e028805580122a2a028c05115b2015406c805115a1015600c805180a2176c3e488b70a5d01460048b710bb61f1c3c880c50aa2057c23384f52a2a00245a7401995be00260358019001243bc0794019800a0024577826f00aa2b8c004c05b00aa015c0358109133e193402884fb054e43bc20d812d0a46152c3078009050e239408681b70b950026035805709f6014400c84990a9603dc089810921de0a9ca2c80090c1e077420d8523021a13841cd93cb014e028a086d0ef00aa071c2b988570f2a0964109410980a2041e13786cc81ef1264035805101ee04b408390ef11c9041e03584990a9603dc096810900a20a1c5a9825b020e2b4a084cb35088a2d4a07bc06b09f6014407b90ef083503de27d805104de2dba070c45f0271014602b806b133e01ac2b4805500a2038468c8b1881c301540b5405181c20154326854b00d613ec065810900a203dc4888ab081ef13ec07b405186d615a49f8821f02260434166877110720142084c05509f619342a586710212165422b80f72bee2ac2084c05500ae01ac27d864d0a96032c33880e10ad602d423380f70a4615cc42590910d8e0ffc20182a3073608c49de863d1622083456540f780aa2c72070c0550c9a01ac27d80e1026243bc0b540e180d613ec02a854b050e19c406580e101ee041e1b5874f27e2082c080c407034103de11e810081c30154070812d04ba32aa070c05504ba32ca065cb0f088a2c72055c0070c9a152c25c8b89022a34a204ac7b70881020e5c188631a15015e02b805a80ff09bc3c4405789f6015c02d807f06760a1c02a80190932152c406812d16362d540358083032643bc12c8220810715a4089805516364fc4086825915b64a0c10f82d50ee101fe02b807f15ba082c5b98055163a0cbc1378b6f106a030c10890ef151101fe02b8055163a2dcc1a395cd0ffa207424c82bd0ae901760a6854b018e012c0c18401053a0c6425887e680af0174035807f1582015c56d8b4b05ba43bc5b6405780aa015a03fc05d0a46016c40686ab10f601fc40a910304ca2aba03fc05d261222a440e805512262c42035c05526f5017602a808280b70154aba405784a22c6a02ac0cb00ae006402a806b00b657fc02e406b85de017202dc055030e016a02ec1550136082ca02874f25062234a474055800a0c6c055805500ae032c105805b15e62bbc5398ae9018e0f6c31893ab15cd016e065805500ae02ac27e801906f2152c26d8573109a2bcca188b7f04da2de202bc0ab00aa0014556826915dd0156055856b00aa015c09084fb2aaa1c9c23a800708b611542fb807e80af01542b48287019602ac1af874f00ba21bc0c394590cca57b422d873105f615cc39b884d0f6e015c1058d8f04524f9401a809f04e21f64526405781960174437805508b602ac398818705f615cc42687b7018215a487d82d706f215ac02d80570d0e04b44888ab9149e0e6c9be809f0545017602a8187012a12642a580cb0156038402e806b0ae621345b9943114cd038606580ab101a2dbc2338575109a1edc17d816720d21f6204ac0550156061c17d82b7012a03845a593331581038682d86ab1152506440e8abf207a2ada04acac326662d32035c45701c1015618d920d050e032c055835f0ad6015404a8019043e452403586652a4a11d40a280351f5a3c942cb953521b24f948e281652ab20edc7ec900f1f2e4574813406b812a12642a58055015601ac07b833b101a064a07bc26d154d025602a80ab01ba001c8a483790a9615cc425884d2086411c04293a5012a549407b4055a41a032c9d4920d0a8602ac07b886f00aa0e7c39881070d0e148cafb8ab72a4a012c1a78aae820f02ac398886f06f20a1c2b58b6f157e2d24551812d122606a45a98299055d03de05580f7020e119c0848551073d042629195f70ae607b4560410781561a1c07bcb6f150a2db42918551261222a440e84ca80d7093c5b7405b972602ac8a4800706f2152c2b9884d0f6e0a1c035805b00ae0574afe40578156015a065c0cb01e6041a065c0cb09f603dc05586b514c9041e055856b020e452423a80d7026e3e32083c1210195) (ReplayFast.packedGroup 6 0x14403f880100120de426a80828013002499b81b480a3153c2928571109622b45849335254e126456140478036001c02d804706f213542a7805d0a4601aa023c05b0076006c02e85230a9e15c442588ad0032015200dc00700b6011c00d403b80b6001c00c804b00be1494028830100da153c2b8884d0f6e411c3ec95c9013e03fc01d807f0ffe02943519335156a53340df828c8077153c00680190ad6250499a8b3f00762b0a036c00700b6017c023c05100da01fc02384d506f101fe00684990e0a4e22028c525001a01fc028854f0ae221343db90470fb2200404f905f01074cd4560405180a212640048b7529de2b1203fc525001a01b42a78571109a1edc3ec809f0142417c561406d80122dda02fc04b2a4a017c291801b0a9e01ae2b8884d208e200400c8a6680bf016c02ec01914d100ee4d0803a80b7555400340478012152c99a8ac48077015c0c840078032001c5cd800d0076153c2b8884d0f6e011c3ec94f3013e03dc9ce905f1571011e00c80070076011c52f405782aa0d84105905f065a02cc056827f059a1c34013404780322e6c2a78571109a1edc2ec80f68077001c00d803b008e1efc45580090c1a2dda02ad2a714a900ee004803a800f0484003404b803255d2023c4990032028c00482ac8037006400d403b80b62d62003c019000e2e3401d83790a9615c442687b7008e001c1bc801901ee04b452f89411669011e00c800903ae04b402f403b80322e3401d8047065e049417980190fd6250454c4047807600645c6854f0ae2212c456884d0f6e012c953800d008e020c3b08098808f00645c6803b0a9e15c442687b70096212c4568007001215ac02382192a4a13a2023c00d06c2006410581ad0ec2417c24d93610156011c0a7885e8097006424c806c8077015400cc005003200ec571826b152100ee27d800500322bcc291805d030e29cc1ab804b15d10066035867100ba003400c805700fe148c04493a90076115c006822f15fa239c17383448077153c2b9826510ae00ec557408980ba015c00c800710f6042c420407f89f6254402b801909f62c2401b95670ff9015e006801900ae01fc9d484570bc22ada03fc45f001202dc2bd8b0e80af01fc19d852300d613ec02e854f0ae62134823930925d2015c24c8379011202740c3810c813b2c6c26a8b128113148c2a78573109619c43a5800d045e05341ab804b033a069c55b4057909622b403f8523003201ac338805d001a08bc00492a7035e061c53a83570096015a03fc4fb163a254427d8019030e2a24006835b161201742a7807f15860cdc15c884b0ae60984440407f80ba0d4427d800d09324ea437780dd2b4d006600c80ef0032017403f80892a4a061c04e845714fa0224a92805d003201fc0c3809d08ae2d2c02e9309113e410c0739366813b148c2a78573109a411c9848ac1120604fc543408980321e6203fc01909f60b6a00cc00d06c213ec02e854f04164ea405480dd038e15cc425884d2166411c00c8a89261229dca928a8680d701740358089013a05ec085849900fd0226079873109f62dbc0448abf11fa01742a780cb07b103ce044806b00ba153c23380f30a462444557838b0c822ada079c05d09f6153c04483d9030e0212044c06b09f6017400284990112119c0798af315c2148c1a8847081131264035805d16322c14a1b808881e7126427d805d001a119c9d4854f01ba15cc42588ad254e2c242228afa813b00141378aee80d7041c398805d0a9e13ec03583d9013a2dbc47e8abf0197148c09f8088813b01742a784fb00d60f640c3839f01b22adc4888b4c810b1b6c544406b80d6041c27d80dd00ba153c8a48573109a411c0658497010a11f458e4085819613ec06e805d0a9e45242b9884d208e021406e854f229215cc426904701b20272065d14909f6037402e8005001a032c571938701e5032e006820b09f6037402e854f229215cc4258361019642cc0c38a851512111453d40cb81962c62042c18701090436537826114d9042655f8261154503ce0c38a728113061c542405d801a002402e80f32752042202ec00900ba2a2c4b0800916821484003808908be15cc42b879500ba2a2c0028af5001a00dc58580a90213099456240f38012254c02ec00900ba038656280bf84c22aa202ec05d00d74ea4006405d8012001c43d8b410a42154422f8573109621348488521001201745a7401986960034105836101c20ac4873400d801a0064079806b15a22b5400380bf030e29440908add2a562b4c2698acd08a2135456d406b801a00640798009095a152c05f810915be2944568852508ae01ac2b981211096088445695250aad042600c8187017f00342824095a17a1a32006c095003203cc05f841514ba14944a08b33024204241298ab7093210542c68b49166604845a688e70a9e085c87f800d0d662c8a084cb4d04962d2c24c86ab28322ada07bca6929e62d5a006c33b06aa212c42688ad208e1dbc3b6875b0eba193c32486e70d5e003205fc019030e025420a80a784b22c4204ac0090389017e0048755000e0de42a585231ae205d45ce405b812a53ca02ac0550012001c5358b410112045202ac0090a4a14845ca401b801229aa00cc01914e2006427b805500334834053801b05c2006c00c405786761d2c2a8814d10962134456819d208e)) (q (ReplayFast.packedGroup 6 0x2c05d856708da055408c81d509ae134c211842900fe1d5400683090dae00140e28e5f097e03d43b840bb8ace0d9c01e9209092a0612025c04b0176062c18540bba1de012c0bc800d060d012e02580bb0316066205dc0bb029d012eaf2804a80c33d240758ff28097012c03081e31e1e3fd41e68fec83c7033c1e1927f0129071e0748f0301d63b1a074c0ed01d23d0a0c0cff302f703b47864179830e02e2025c46f00fe1d5403080cf078643bc0c0817b0ace00cc0aa8179001a012c44d83e9219a107ca66844b2a361e7a0c0c3c302aa00cc78780e9001a3d2c02581810842109c86690b7071906d67e481e31e15018603081b503160f0c27641b5833201841e1808d061600ec23784ec833355ec0cc87e91635066617c82f115ed06460da931d1dfe0f347ef414d81ce03ac79940bb830e43bc05cc14d01390186030830b0612062c006406186ce5264a5c820b00c211bca47804680c30d9ca4c94b904160c8c1e1808d027602e40cc818b0176018401d40bb8242070408c80bb09a206420e0d2272b7506661e1808d001a071401d419382920e92092c12502f7001ca69411987fa06640054099893a0afa00dc6a90035002e3918b0d0132062c0058a7901322b940bd8b310eca175436e8193165a04644378af906f20b0454b4193813229e40058ae5042e29640c994f3164a05ec5988765165e4df404f81c11656175436e821320b622943c781c7152d07062ea876500b61dfc237946309be04dc268838705ca2cb41bc92db15f105ee10b8a59032653cc592805b0132048459784d106f204fc26f8b2c801705740bd8a79165e002c10b8a5903264df404f8b25271e2acc91486528017085c52c8193165e28ec07f809903822be413c82fd001650442ea8b3083832cb410b8a59165e2c9459194b7261a1f0a0bdc811042e29640c9817b01fe28ec3b18b2e82f729e457c834f013205ec10f876306f24e943e488b709be2cc49678b2c82f72be404c8a7912fe13443b28379274a049c3e287ed0baa1b742b0874f0a6645d435f827d0d360aac15484ab28760b94863922705861f440468211038205ec8cc42118baa43cc2f5835f0e9e1afc13e82ab055250ec3e895c528e5064e04c818b14f21ed482182110f6a410c0c98ae504322c9c8818af9296e2c8a10cd3a510222be20c9c7b52086064c10c822102da026459393a515f2133410842218132062c53c42198132064c5968219165e1d9459887b5115a062c53c95cf164d08663df88ab042e416c52c4211843229e20c9c09909b20a1c10f8217023a02641088b2d211a1b5c0c9421f89a2026210ccb3107222c8a10bc099031a1c8c586421395ca1aac597411982320262108c18d10ed083605280f30206042a104c4c12b7507b63429028829b032c0a681ed016d080e1ff826283db0294371835100be15643b688b1208e416c03f40db827e036a077c075240501fe0ae80a280f301fc077833300f101fe197833900fd07763fb886a808f014402340d5a06619dc06a41b183621e820ecd0ab2169075e2c985aa838f17f417b8728838b03cc04482f7013906fe46481e9118d06e645d81df123902a605481968327167c7cc4129832604a433a8679205106de44d9230836b3f847f283c91e0506ce5b88ad9169209dc54241af872a45320d6cfc11faa554477a41a987ce47aa0d3c2ed229e2b8a0d0c3ef0c3d06660d085170afe066201fc6e5007d068628b81a107a60f1478e41a19e2a0f347ff4193a06240ac33f90228323163cac9411f8ac20c7c105820f023e4a020c1c3b9258217b4012415f869622e20abc20303f2350208ccb31099a2cb206ac6832041034e34e917480e72dbc5a48b05150a299430b94b680b30d6c1b8832702ae0d6c06980d52b8a089c05984951b3e0dfc144807300ea0164aff81b3053e367c08c842702be1a4c0bdceb304e205d637f8aa282bf178c73241198a32141c215811907ea4a6208cceb302be1464283842b0a2a221c9ae846f0a0e1d9c5538a9d154a2a8c35486811d490166ae280b3064e089c0ab81530a2a08bca85922b037a04640b188870b5213e47598e1b1c4636d43408dc700b1034e0ac815501a6054cad68dae82e311ac02d41639b76058c007837e82d741dc1bf8167864e089c9b441639b7654140afcdf91ba607ac6df415d8242016a0a7c107013a0bd40a6c00d01e505262e08692828f10b402d413f8a6208e209ccfb303d23ba2098c3f300860e92002c0050f9d04b600284e4824b0014a074117800a512208ac0051809044e0028a82821f001455e410d800a2b5a085c00516a1041e0028b1681e7001457640ef800a3382071c00511e903760028b5a8197001458140b7800a2daa055c00516c902960028a62814700145b4409d800a2d9a04cc005165102260028aa081070014633407f800a2e1a03cc00516f901b60028c5c80d70014234405f800a2d1a02ec7510ea6068a02dc00500f1015e1b4928080ab170c30c4051800a2fca025c0050dae0f82023c005185a320201dc0e301ce03b47684021800a25b200dd4870eb5003600280208013053419d874904ea52849ed40079a3a00160028009001a001c2938aac801b002403f8007009600343b08af28033268402b4009800e00645294007800e016c01d801b0a9e011c29285711096213445687b7208e) (ReplayFast.packedGroup 6 0x44003826b00b600f452b84df0efe1b3c2688b1b163e2b8c32682f70d564be2009c00704c201c2008c00704d6423458e40078022001c8468aa68023001c3c3804700da020c10581d0800f0224414878700b6022401e8a95154a1dfc1328aa9151a0d2c0c486cf149a1c045484005800e00140b88011022a011c0ca8197019e009c0098706804f011c0cb8011022a065406680cf02fe082c013802d02ca12bc203402d808e065c014d3f100b5004608a8047041600349af819506ce01d4930850d065a003c09a8226800f00a408a80470416001c0168194800f001c0148044800f00a408b8047022a0044a4d8007038d004610581170022003cab1822501bd00a60028029006602cc01f91a909c6018201fc005009600cc034800509c602cc3268029033200fa059c4d7000900ce00284d7000a00cc025c4e3061500f601e826b04da2c62019c029000a00cc271864d033202ca014c00509c60c2c014803303323fd201ec72d154500a601e800503b2082c1b49465293651bc182812d09ba00a47fa403d83b2001426e80e723ae00f405d84e3061606640258f78807b4f4401e923081cf15840478775000a13742cb80d704360c2c02580932b2900fe38b803f1efe039c7f940b38e2e00fc7f9406183320c2c3268717007e0182025c199061600a4019403f807e09ac0fc4045808a016a019c247006501169e48046806703b4787402980b610240758447000a0fec1f883e700663d1479f8f41029a1a142e9804b293601a49128f4700523cec8eb8241081a11e201cca9d04d62c4a019c3e707e20fec0738495007a46a47ba8f771ef60a5402982230ba61a142d78f691eb207ac01c910903890016002805a800f00341824005800a0454023820b2756065a002c247011a14d40028239011e082c003861f00660c2c2c0823f2756071c059818f02aa158c02282cd0232108c8cc80f5122901d61b394b90309001e2c080050472023c1058247011a08fc9d5818f02aa03341b380cf008a037c0598075000e03140ed82d30c9a3bc454d81b500d63f92003c20b0762001a03ac20b060a05f4113400780ea001a06fc1c701be0c1203ad29b29ea41c2003c11909be0e92002c7a3011a11bc2cb8535048e09241828151038e02d400287d1031e086c26f87370e7a563c10981dd2a6e0b32002c247011a11bc1248305038e02d40a889a10b2e001c0c78563000a092c781824d1e01001e03a8006849b370c0c081791e0a3bfc3cd958e84970204aca424988de1f4434785e304921874185946a849311bc347863d09b21934124826b2ad22a4c3bf86cf15520e0c5364249952a2bdc12b8acb0efe1b3c58f838314ed091e08b812d0332091c02d8a9515ee09b412b826116322b2c558846f09b21dfc367868f0c9a2c7c1f68a76848f0664096811704de099412c826b151e2a8c02d8a8d15261dfc26c86cf15521934a1b8a6c847f1d1c0478239041600b40c780b500b500b61b3802d030a51942b1800d022e0c1401d41e581022aa454d8a4d14da016c1c881210f86521413940bb817609ac0f2423d8516196400e41d984721dfc638408f811e076211dc35520c908e611c826b04da09846414239847209a41378bec84730e5c617403f807e30943778c6e80df01bc8d4423188da016a117c06305762252111c16529b5088600783a48367156c23d812700d611249ed408b8ed2190c0d940158116005210fca9d153e2a945548a6d154e4a745264219824e08cc5848ac9105e2aba104d37d1499070e13d859a82c30514533805b160e11bc1a7812702c217543bf81c301ae2d2c36e8f5d036a024426e8b5482c3016c0908b730a620d0458393a50f861edc0b0812708de1c5c04580eb1f55046e1818653063a518caff800d031a138c26f857d0b020824109811a842f023408c411b863a48a4349811b0e7a0aa2109c7d10aee18243ce421180d63e1a106d2c105bd078e20e877a83b30764058825d17fd07660588c2e838b0f0c302400b8bfe002a0dec3d500150206040800a836b114c00541b188ca002a0d3c3d3001506461e8800a83070f3400541818796002a0bdc3c9001505e61e2800a82af0f5c005413d8bf6002a000c3cb0001006e294801a80130d3c004413b818a060a02ac5e900a904c62e0813080070d840014135863a04f202ec05d124104b617681a7152904963b2837881d302d408f8228818b13644cf85b8817702ec3848ba4817703140638c028173110c00540b184d609b412b8cae812b0644005406b8756002a025cf3f1e86012c0748ec6809710d433e83c51bce01ac000882510463d14402910f24b244ac79d88cd1e790006035812d104a00048e9404586ce42ac0ec874d22ae516a003d1e30129001600280450096002c23680070efe062c0c4830b033252c438b818102ae09ac13281b117ed001e00280450096002c236800d038a0c248778717024a001c0c38ff3296205ea022d3a90416513c38b80b9041600b405988430d9e012c00585630ee2137416586d72a6d00b61b387d7297100160bc804b001600b4058804509a6135c03f800d0eaa0c2436b8005038a08347ca402d801618443058367005a1f5c09d8135052d00b600580bb0ace12b41b3816d030a4f9426b84d300fe00343aa830923fe1b5c00281c5037a3c2c7dd8f951f3e06d401641798096))) (q (q (ReplayFast.packedGroup 6 0x43fc0a8958e80ef549403a8073005a0d5c02d80150242011c1bc804d02de062c0c680770466049c1c89413155d01de03b8a5f14aa031c36f81b280ef05cc3e187b723124e7455c8103155901d6039802d06ae016c00a8121008e0de40b7818b08de063408d95ff0606204410c822b02ee46243e180ff0f6e21fc9be84e30982027c216407389be011a038c05b0242062c5b983910f861edc0c684df09c603dc038881115e501360168015008e2d1402d8121169a062c53e818d14ba11bc347863d07062bf4a928811169604fc5744015803e09a4023818b031a005400f826d1519011e023804b821e0984044404780fe003402580dd016e03cc010805f009a061c052805b00e6032c1a892a720ca22c404e90ff008e50c40864073830e029402d95250032027411d810c809b044c063943716f6032ca92809c808f1944064954f104202e2022c64b037d00f62ac834b0ff21fec45687b7208e4bac3b786e9006b175c32387ff26a24e742c2401f807a02ac0c6801f002a042200fc18b0155007634181ec802b005402d818f06be43cc2ea85eb003a007c26e84d7024a00d4a9e846b0ac21d3c29a851b23fa122c34d839501f60e6201ac05b09ae137423585d50dba0d7c3b480090a320dc48fe83ef0e5e2994026819f05fa2bba00fc0150ed2002a00ec0150ed2002c0c7948f002a17543b4800900b6048423584d7003a01642e482d12b8a027c0b380550e5e01ca00ec20b0baa1d3c04d82c901a500564d0805b008a11ac00f84e309ba135c00a818f006a3acc74d80591c2a1a0c00e4035831e0d6c10581a5031e523c184818f291e0d6c02d8121046a00d4a858271043d005602284d709ba138c00f820b00b6054c9f8818d002a0d848268100802b00b400a80470099011602280c3003e00b43c58075074618f412092c314da4a6c1384075808a1e2c02d818f016a1604a9a4045805a011403b801d00ea021203bc077208202161368a6c808b007c016805b024229f45a68b49008a0634041c26f162101de046801d1546020476b407580b60484016801f010a01140c6804784de0c4a022c18f29fa036452e401f805a022c33580d7026e3e4200ec7771509002e016856100b614d4004800b003a4ca431e801f031e0114023877f28c608f406b813705a21f440a4808d287610ac48d83ff151e29b454d81b503dd011e02d8009005a15840059103008a007c0c7801d06ca46dc08f83711022089c946922b042d011602d802d0012002c00f818f26520d943a7846f023e0dc4408928d05920b440468eb302c605d200fd3290e161c3c88180b50b02105c275400b80b6002c0c793f1016a007c21684a50395007e02d802d08de03a2005c02d06be0dc4016800b0ac201140468775056a023401690f30baa17ac1af800900b611bc30f80d7026e007c08f8ecf111e2a94551813d1c1101160048308801700b402d812100120da43bf805704164ea40c7948f20be089c04f943b00e61cbc0be8308801300b4022800900b6002c02384cd2752031409280570dba1dfc090818f291e57fc82f82e5013e01cc1368a9314da55145484047808e0634005877f047101c65848a89169a2d5c06381b2808f160400580570dba1cdc02d84e302761dfc09084cd018a137c39d8733009a011c1b6812500c2023408c922703860702030c06900c2214c53f8a89051e29ca030c34f024e0182034ca5515fe2c241478ae080c34e8c04887c31572297c9f78b56808f011c58a8af714ee249c589404d960a2a145ae892716a5011e22e807704ce2aec3898aae8017031409284cd028a138c06b81370276002c0c680471eb601ac0538ad0808f011c1088a7c808f016c0938af715fa09bc0da806b160a11bc7c1400b831e031409284cd008e016c271813b026e035c2ea8033075e01345428a7d14da01ac0058f84809b049c582825d1591011e02d84e3027604dc06b80c5024a13340a28f5b00d6063c0198a9b04da2d22019c5d50dfa158487d804680130114016804d021e00cc087805b0242028c1b480c501ba044c03080210cca194ca92805f0cc203cc06580c727da081c004406184ca041a026c02d009701342618020808b00b4022836b02aa03143a7805b0096082c03084e30182015c8db873700d2033c066807500e206dc9e54075a0a60c82038c045044e48ac036c581023101a602584cd058a0114105836b29710186016804b21de0082025c04b009b043412b80888097016c025818b011d011602d8045009a043a022c04500b60136025818b0471012e1b592810dfa1bdc023c46f0409011601090ef0067094c086402d80662a2c0168006806702fc562802d163e05b402d8033275223a2019c18f005b03840168b4f00662a2c2ad8adf00b602dc0908b77031a29aca1287c30f6e4df404f8229041e0114237868f0a7a1f42022cb7104ba2b7a01fc13d203500ce0c580b6805b016c05b812116ee0634535905f2862027c3e1937d0f7e22ac3ff802d0e2201349e28b4e805b016c0908b772a4a12145ba86ab15e9009e21a84371ef9004e1b0820b23b9001e00880070f0e016c01e8013152a0994546818910861b3c5268aa72a562a42009c0110f0e00f402d800704d60984558818910861b3c52b8b1d2a562b8a008c0470f0e02a40024007800e09ac083800704d62c4c3c380130312) (ReplayFast.packedGroup 6 0x405481381831e61017e0d8801e80931744301912100c5010e00d901a801b006c006874300be01e40448049008601a480d8f25037a0334802406980e603340344073834e064479440699e32055c8034049801a017c00d8743011a032a006c01b00f2017c02495d1001a0382024c00d00be012408c9289001a012402f809101be01e4326811921f201cc050806914da049c1068a9280e7037c003818e80d3017c03c800d0092046487c8ef0809301e40d4805f001a085a021c079035100f67d681911f5d003602d803d001a006c071805f0112064c02180ca807b0034044803d222e006c004801f0ed241b4094403d801a006c071805f0195003600d805f0112130403c85f90e7a04c43f8808b007a0034004801f00f6190457481b12bb500f606f807901ce1934050805f0112563c02487f10982022c09887370e7a00f400d80e302ba0024074812d00d21bbc03940e98c1210bc0dd84030de9039e3f880df031e4fc43d140e380f2022402f80cc819303247d340df80f2002a06ec0590742542a062c0dd018a3f940ab8fe6818b04ac0c18fee8123031404881bd02ae3e8206dc0df006601fcae8807f0036036c070c08d0045037e00d80db00fe023401981190952165a06dc01b01b501c602e807081b7016c06d803300fe023405d80cb21f209c400e8aa28197050c06580df03063ca206fc181019503767818f0103023c1206dc07f0112170430e85e30d1e187a069c1ff03e63b92067c6831e49027e390809e819b42dc1dc858f0441032e80881571e3d027e34a809e81933e940bc8fac818b3b7c76e81911dc1004600881f503be3be202bc03702b24172006c0570019030e11e800c818347f400640bf8516003205dc7d1001902e60d7800c816f047c0064025804a0032059d281001902be3bf800c8157175400640a9a6520032053d175001902968a6800c81471d94006409da1e6003204cc55f0019022626f800c80ff1374006407989b20032036c4d70019017e271800c80bb158400640518ac60032026c18b0019012e237800c808f11ac006403d8afa003201bc5350019007600e830f203500d62bc800c8067134400640298052003400c81892342417a010c06d0019006e2c0800c8033063400640119dd607a47da400d8042016c00d811302aa0064065807f002200cc0c3835d014a017c025800d01e609d401a837101120b94839810b0356095c0864035816e4bd404e4033820e014401086710036044c00c807f002202dc08380cb00b61024071804d001a0294079805f007a00da00dc05b00361da40048121013a028c00680f30676017c06380330132041a019c00d00361da4004804728c6440c184401ba3c202dc0ae80a300b6038c00680f30036027406d80a500be09dc08693a90095006e00680f3008e0574051801b113e4ba426a810a8037410c00d402380ee017200dc39100bd0066008801b0066055402589a10016016c05b847f0ace14ec00c805f09a6146c08681b50405006e016810702ba00341a5874b00360084338814f014e029403c814b00461b643fc87fb033a1edc82380a30832017c2ac86f3006a057a053c0a700b5006e01984d5003500ce00680a9014a01fc019810a8153061c00680f3020e01fc08581952a56016c05280a784ca013408740358d2a00d2026c187020e4ea402640a1830e001a02bc5e30c3e186c94d873700ad027e2ef822e80cf019c0574057804a015c8d5409985ea38ec40787f909e24eba048cfa9034e3e8a045c74303ed01ee8118f2d2056060cae8901280ef01dc0bc81831e3101de78f81a7200101d68db92c10ef901ce7f98f0d03063faa038c1e30ef10186826823880bb4014792817b201d00460088020806754ac07940118ed2002400d800d006601eca938010809b0964086403380361da4004805b002215a487884ef096a00c200dc00b002100560518015003e062c3bf841b16390056051818b0d2d002e02380150036002c3bf818b0679002e00a805b008e006c0c5877f026e00cc0928121001601345b9400b80b6011c00a801b006614d409285d50ac211bc0c6800b00ba13ac030823d11060e1c1cd91e70fa20264a7f4061802a006c023805b024a002c02e897d03161dfc06b8137024211bc0c68145045608643e18f5b1eba1edc03580eb26fa297202ec05b0a6a11bc9f485d50dba43cc32e86590efe0d7c2b08121031606341b684b509ba08f40d1805d00c24fac9ef400b80b6062c3bf80d7026e00cc2ea835f0ac21da4237818d28c61f4400591a722b212d41f28747047a51a403e809f061208ac0b5817d0f86246c3db8208809b016c3bf85610ed2087400584b509ba08f45ab83431611006e02d812106f201c4016801b2b9e22dc3e483910099006e038802d00b60054090804703162a240c68a4b06822a04370871f009a11bc0398a7310221c5c53a9027003606d426e8a7e80e7416c44f88ad10be18f43474071809a00b402d80150242011c0c5846f031a0de40388a4b150e01cc53780a10d261854ae8806b036a02340f28f1a80e7016c0c5846f0d1e5494378811b0c7a29b453a8a71022229ca038c05b002a04840238379009a00b40c5846f031a01c40398a6702c220441c887c30f6e4e749be8ac1013e1f4411681512a0901ce023801500b611bc29a807300ea01dc3e886f10426)) (q (ReplayFast.packedGroup 6 0x12431f8758802317e406585f10bea17b42cc8f251e5a3bf479881910cf23c640078f2f0b5a1c84024803b218e124a007c58f0b320034251815d0da500160088f29001a000402d8005008a008478f800f214642f4ae891551dfa014c25680331e620aec03187dd22b604bc21680f104463b62010c0111e520034000805b000a3c941d4919300ed001679285990bd2178c2f385e5000a3bf47968f1f00d20aec21a84b300410046000802f2036008c3f88f9700b6003c807804f204e00442cc85e9007645747ec4011801e003442a802b013200cc00884ce809f170476a403d8d524092011c00d0002008c2f3803d214657448aa91571fb212b48138f8d0576016c02280630fba031c3d94045800a164c30e403d801a00c430f402f80e6017a000c00100363eb2000c0011f4a00bc01e80451f4e060c8948ee2808b00f401780011f4a003e85e95d1001e00ccac7403d805e00047d28faf02ae0604771898b1f4d00be00080451f4900060178001070a111c0d380c9077a3b8a017c02f01da3b8a017c3fb000300f40178000807b03ac79c402f8d0a3eba000c447007a3ebc1c2805b081201b40008ee3023200bc0728f5f01de3ec42e78479212a013a000c05b08123ebc223803d07ce3e9c0008437092a3d7a027c1f11f3501161f88ee307d603b47d640418036085a015c05b012201ac0184021a30645cc03340138a2a1a82008d59703750016009802b0022008400d800500f600ea002c0050082063c02793f1244d0016006803b008a00141ca896f009f004c0088236808b00443494041802202ec0aa803b072a004c008802b03aa0034002830b061a0d8c0208237244e25bc0be888f017e06ec07e81d304e1010602880db002603e41678133008a015a01dc011002600ac065401d83320c2c062401181b60034009802b008200440258031009e0074026803b2b1e464cab185e90bc60224043403b802600ac008804b009e008a00ec011009e012c0068013005600742f1919300450076008804f001a00748c985e90062012c0208013036a021a00ec011009e023c04c8031009601040068013005600ec15f801d06160b448c084ce8077021c01d8183034e07a47e6403b80763b9c0ef8ef2807710d40bc8f16803b025403280d303e63f040bc8ee68023003430f80470342015401d8005061601840089217003e007416880d4803b003400e4011801a187c0238055000a0c2c020801300de021c008801e80df0b440544061801a187c02a800506161b74054800d0c3e011c020806100de07d47e0406f803e003430f806d00aa1934016845904290186006861f00aa00141868047034200ec18580131bbe018202ac00d00f6187a020c00d00de187c02a81a1008201b4759800d0016007600e80b080df036c009802b0096013c260802280830034009806f0082007a037c5c3001a012c924804f80960fbc04540418b8619c433b86830c3e015445080471e4607a47eb403b8a320302008c683002100760238013000a0c341858361008a09e4825802b023210b49f381b8800b00740028047002600ac058804f0076073c0e6816b00de0102027c047002600ac02785ef039a05ac020804f00df0154032c1f526e1010608c889700c900ee1b08ef103c207ec12285c30bca0aca00ec013008e00ec00f804100de46ac450801c80df00ec0238013000a010400f806f0152485c00e406f8076011c009802b008201b402785ef003e497c331892300aa033c2194041803e01bc33e8093008201541a6406f83e608040f38eed1e4e015477d403b802600ac0238f031e0200ec78484350cfa09ac697403b809e441401d404f9de249cc0f040138026013c026806f0161013e027806f811a01bc05d409182420de2037c06f2252022a027c04f00260274048408f801a023a04ec0190161022e3058611011502267b181df0c5a3dac21c8fd0809f01b40464013809e0234036800b011a01bc21691a905960014009823880df011c046402b805601bc06180a5013a011c06683e7011103360369094814b0f7405240c380560f9487e802a80df01bc01580c321fa0274023806d212a0222045c0370115030e1f2802a8113022400f40bf806e579c0d1409d805602741f3806d212a09c204ec047006e179c1ee85c3011715dc0d1402b805655fc04590a304e100ae04590a30055023e06d84ea8117179c04785c30115023e006861c81170ef485181b8811306b42c48685027101ce0da803080c30184047403180e600b405f808901161c7c025807b013a02ac275803122aa052407040bf811202f6019800a81132c4405e80af011102f6016807380e6025c045805b14ba29f405e80331686063c0908b4d255a54ac44f8ae9115a204496f8afc817b024404bc05b00322c4412c8ad1275202f2048c00b031d022e0068b4a81130964568404b8096016a00bc01721d501f621c8f7680f310d421d8f7880bb0174039c04d000d017602e80790c22030c006806d00e6002c0cc407380ba01e430880c300da0514006823100e601ec1858f9d07f603b476d407b80da002a039c06d00f2022400583ef00f6048c057807900ba184406192970c1608c402d8037018215dc1fd83e52342063c04b81a300fa01cc1884089815e035a03dc07904620fbc0a3407984621a4a039c59309120a0c05f958280d3) (q (ReplayFast.packedGroup 5 0x1164813400f800a009a005c0050071001e007802b00210006000808500210006002802500010016009800a8003008c008801d0042001c0008a570156002c2648004800f0044137800100f6295a000c0130002001c0ae805b0022006413780470f4600a405a80b9003d00060068009002621ec017802300020d94008801700b50006009887b003205b40a28001024e07240084013802201b4009401f8012003435e8b1d0d52008c22c80c702da035c5658f8b1f12007c369402f804600b406c8010801f0034007402b801206c409e8042804f020c00840238046025c52e402582b605b40c740238022056c0b6818f00f6004e004800d0036003c0d8803e801300240268021001a2c6a001c36b02aa4a0c00180710992004a010c26f00210026008826f0011000e00180b6803f000c8da40118006007a004c003003e004400c802106260022010c01100322c6a008c18f002200345434011801a2d2c008801d81b200b2008c00d0146004400e8459018e006c7c69563228a01ec3c59534803b361c5cb8849191500460018035015643c42f5835f0e9e003405b805b006e004406b81052a7a19a48da8e150a3650b407d837101560d7c3a782c9034a0a12008c0ab291e00442e491df0036165a008c003291e02dc055874f21b2016404d82c90d3a05040098010802f000c01a874f00fe04f430f807500d606d40208e83084a4032009c06d0009004600680a6801f000c30f4007801a13aa001c04b001e02bc003835b00b6005c05d905f0416523c378878101ba02b4121822701a20b2c036800305420a4c00887170025005e003800b00da00c40da8017000e002c036808d00963c9200bc00700b6002c036800d0242005c00c80810039005e05e8007800e005a00eca8d154a2a9c52694ed1539005e0c7805b001e4ea43d1400f801e01343c3400f8042003cab4825e801f008472390d701ae1d3c02e800d011e440c0079155097600948f180170042017406b800d011e440c007915501660c7c0c793ab18e1003e0cc830b00ba0234025801d001e025432e91928043002c036808d0096035c09b80051dae3e3426381831f0d0046a83817d27cd003e018800f1fca01e47f8400f804e01f47f44005811a006c00080050bf2032c00780211e4a064478c85f90196003400884eb098212b42628f31214642d42498efd22f6027c7974021800206f40ab900522aa409c010907b204900860ab81bd200a00442608fc103fa003427584ad2146027c7ec401180660ee2007c0050bf2032c00085cd0bda17d42f88025002206f40ab900520463f64813800f033607c48128063005a16b434a87210fb6) (ReplayFast.packedGroup 2 0x16c00d8001001a001400481210016005400880130142001c03f8003023a1b5c0b48f9904de1182005c00d000a00240088121000e01b403f800f03ae423c005826f16222c7422c803c802700143d1400f80020024002800f000e01b432686e1250600b2007c00f0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31591 : (runProg 6 (evenMask 217) (s31591,get4 s31591 0) p31591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h80 h84 h88 h94 h103 h108 h118 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31591 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R (R Z7740 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u24 Z1007 24),(R Z4623 u103 103),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u45 Z1873 45),(R Z5330 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2649,Z6120,Z2649,Z2649⟩⟩,⟨⟨(R u8 Z160 8),Z3830,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u93 Z1293 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z5459,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u24 Z2853 24),Z6572,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z476,(R (R Z4108 u12 12) u76 76),Z476,Z476⟩,⟨Z1446,(R (R Z4996 u12 12) u76 76),Z1446,Z1446⟩,⟨(R u109 Z2314 109),Z5644,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3032,Z6830,Z3032,Z3032⟩⟩,⟨⟨(R u80 Z759 80),Z4360,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5125,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z5823 u103 103),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3319,(R (R Z7127 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,Z7813,(R u65 Z29 65)⟩,⟨Z1114,Z4667,Z1114,Z1114⟩,⟨Z1954,(R Z5357 u84 84),Z1954,Z1954⟩,⟨(R Z2680 u84 84),Z6196,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u8 Z261 8),Z3874,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1348,(R (R (R Z4947 u12 12) u76 76) u84 84),Z1348,Z1348⟩,⟨(R u108 Z2174 108),(R Z5524 u103 103),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2942,(R Z6656 u118 118),Z2942,Z2942⟩⟩,⟨⟨(R Z511 u76 76),Z4156,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z5012 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z5701,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3054,Z6857,Z3054,Z3054⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4440 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1760,Z5192,Z1760,Z1760⟩,⟨(R u113 Z2518 113),Z5866,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3359,Z7354,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,Z4715,Z1193,Z1193⟩,⟨Z2001,(R Z5379 u84 84),Z2001,Z2001⟩,⟨Z2795,Z6408,Z2795,Z2795⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4056 u12 12) u76 76),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1383,(R (R Z4963 u12 12) u76 76),Z1383,Z1383⟩,⟨(R u108 Z2220 108),(R Z5564 u103 103),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2983,(R (R Z6708 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R Z559 u76 76),Z4212,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1510 29),(R (R Z5028 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2363 109),Z5742,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u108 Z3094 108),Z6983,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z936,Z4519,Z936,Z936⟩,⟨(R Z1817 u103 103),Z5232,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),Z5980,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3460,(R (R Z7545 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z4915 u12 12) u76 76),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u8 Z2046 8),(R Z5404 u84 84),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2822,Z6528,Z2822,Z2822⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4084 u12 12) u76 76),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1411,(R (R Z4979 u12 12) u76 76),Z1411,Z1411⟩,⟨(R u108 Z2282 108),Z5603,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3005,Z6773,Z3005,Z3005⟩⟩,⟨⟨(R Z695 u16 16),(R Z4272 u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2411 109),Z5786,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R (R Z3206 u94 94) u118 118) u128 128),Z7082,(R (R (R Z3206 u94 94) u118 118) u128 128),(R (R (R Z3206 u94 94) u118 118) u128 128)⟩⟩,⟨⟨Z991,(R Z4560 u103 103),Z991,Z991⟩,⟨Z1850,Z5301,Z1850,Z1850⟩,⟨(R u49 Z2591 49),Z6030,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3506,Z7689,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3639,(R (R (R Z7762 u64 64) u118 118) u128 128),(R u1 Z11 1)⟩,⟨(R u29 Z1044 29),(R Z4636 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,(R Z5337 u84 84),Z1924,Z1924⟩,⟨Z2659,Z6146,Z2659,Z2659⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3848,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1321,(R (R Z4935 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u109 Z2128 109),(R Z5484 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2887 u118 118) u128 128),(R (R Z6598 u64 64) u128 128),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨Z484,(R (R Z4115 u12 12) u76 76),Z484,Z484⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5000 u12 12) u76 76),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2318 109),Z5653,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3037,Z6835,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z807 80),Z4379,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1729,Z5145,Z1729,Z1729⟩,⟨(R u49 Z2499 49),(R Z5837 u103 103),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3326,Z7148,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R (R (R Z7836 u64 64) u118 118) u128 128),Z35⟩,⟨(R (R (R Z1145 u88 88) u94 94) u118 118),Z4679,(R (R (R Z1145 u88 88) u94 94) u118 118),(R (R (R Z1145 u88 88) u94 94) u118 118)⟩,⟨Z1968,(R Z5362 u84 84),Z1968,Z1968⟩,⟨(R Z2731 u118 118),(R (R Z6232 u64 64) u128 128),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z281,Z3878,Z281,Z281⟩,⟨(R Z1356 u94 94),(R (R (R Z4951 u12 12) u76 76) u84 84),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2182,(R Z5534 u103 103),Z2182,Z2182⟩,⟨Z2958,Z6668,Z2958,Z2958⟩⟩,⟨⟨(R Z533 u12 12),Z4176,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1497 93),(R (R Z5016 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),Z5722,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3074 u64 64),(R (R Z6873 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z894,Z4448,Z894,Z894⟩,⟨Z1765,(R (R Z5200 u84 84) u103 103),Z1765,Z1765⟩,⟨Z2522,Z5902,Z2522,Z2522⟩,⟨Z3413,Z7371,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1198 u88 88),Z4732,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2031,(R Z5384 u84 84),Z2031,Z2031⟩,⟨Z2802,Z6428,Z2802,Z2802⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4062 u12 12) u76 76),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1390,(R (R Z4967 u12 12) u76 76),Z1390,Z1390⟩,⟨(R u108 Z2225 108),Z5573,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2987,Z6723,Z2987,Z2987⟩⟩,⟨⟨(R Z563 u76 76),(R Z4224 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1556 29),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2382,Z5752,Z2382,Z2382⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6990,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z960,Z4527,Z960,Z960⟩,⟨Z1822,Z5246,Z1822,Z1822⟩,⟨(R u113 Z2558 113),Z5992,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3465,Z7585,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z4919 u12 12) u76 76),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2051,(R Z5411 u84 84),Z2051,Z2051⟩,⟨(R Z2836 u103 103),Z6538,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1415,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1415,Z1415⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5610,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3012,Z6800,Z3012,Z3012⟩⟩,⟨⟨(R u80 Z712 80),(R Z4280 u84 84),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1594 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2424 109),(R Z5793 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3211,Z7096,Z3211,Z3211⟩⟩,⟨⟨(R u24 Z995 24),Z4583,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1854,Z5312,Z1854,Z1854⟩,⟨(R u113 Z2605 113),Z6060,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3566,Z7701,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R (R Z7786 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),(R Z4644 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,(R Z5341 u84 84),Z1936,Z1936⟩,⟨Z2666,Z6160,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z195 1),Z3855,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1330,(R (R (R Z4939 u12 12) u76 76) u84 84),Z1330,Z1330⟩,⟨Z2146,Z5493,Z2146,Z2146⟩,⟨(R (R Z2891 u88 88) u128 128),Z6608,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z502,(R (R Z4120 u12 12) u76 76),Z502,Z502⟩,⟨(R u29 Z1471 29),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2322 109),Z5657,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3044,Z6839,Z3044,Z3044⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4403,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1736,Z5162,Z1736,Z1736⟩,⟨(R u113 Z2507 113),Z5847,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3335,(R (R Z7169 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R (R (R Z7845 u64 64) u118 118) u128 128),(R u1 Z40 1)⟩,⟨(R u24 Z1154 24),Z4688,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1975 u118 118),(R Z5370 u84 84),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2748,(R Z6276 u118 118),Z2748,Z2748⟩⟩,⟨⟨Z291,Z3882,Z291,Z291⟩,⟨Z1368,(R (R Z4955 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2204,Z5539,Z2204,Z2204⟩,⟨Z2965,(R Z6680 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R Z537 u12 12),Z4184,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1502 29),(R (R Z5020 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),(R Z5729 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3080,(R (R Z6883 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z926,Z4472,Z926,Z926⟩,⟨Z1789,(R Z5214 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2526 49),Z5956,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3427,(R (R Z7394 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,⟨(R u24 Z1203 24),(R (R Z4907 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2035,(R Z5389 u84 84),Z2035,Z2035⟩,⟨Z2807,Z6444,Z2807,Z2807⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4068 u12 12) u76 76),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1395,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1395,Z1395⟩,⟨(R u108 Z2269 108),Z5588,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2992,Z6737,Z2992,Z2992⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4232,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1566 29),(R (R Z5037 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2386 45),(R Z5765 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7015 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z981,Z4535,Z981,Z981⟩,⟨Z1830,(R Z5260 u103 103),Z1830,Z1830⟩,⟨(R u49 Z2577 49),Z6000,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3491,Z7601,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3811,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1223 24),(R (R Z4923 u12 12) u76 76),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2073,Z5420,Z2073,Z2073⟩,⟨Z2840,Z6556,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4099 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1422,(R (R Z4988 u12 12) u76 76),Z1422,Z1422⟩,⟨(R u45 Z2297 45),Z5623,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3021,Z6807,Z3021,Z3021⟩⟩,⟨⟨(R Z746 u16 16),(R Z4304 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R Z5053 u12 12) u76 76),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5801,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3237,Z7103,Z3237,Z3237⟩⟩,⟨⟨Z999,(R Z4591 u103 103),Z999,Z999⟩,⟨(R u108 Z1859 108),(R Z5321 u84 84),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2615 113),Z6072,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3589,Z7708,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,Z7804,(R u65 Z25 65)⟩,⟨(R u24 Z1099 24),Z4652,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1943,(R Z5350 u84 84),Z1943,Z1943⟩,⟨(R Z2676 u84 84),(R (R Z6168 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,(R (R (R Z4943 u12 12) u76 76) u84 84),Z1341,Z1341⟩,⟨(R Z2158 u44 44),Z5510,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2928 113),(R (R Z6625 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4136,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1476 29),(R (R Z5008 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),Z5669,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3049,(R (R Z6847 u64 64) u128 128),Z3049,Z3049⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4420,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1752,(R Z5170 u103 103),Z1752,Z1752⟩,⟨(R u113 Z2512 113),Z5852,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3351,(R (R Z7291 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1174,Z4706,Z1174,Z1174⟩,⟨Z1987,(R (R Z5374 u84 84) u103 103),Z1987,Z1987⟩,⟨Z2755,(R (R Z6292 u64 64) u128 128),Z2755,Z2755⟩⟩,⟨⟨(R Z295 u72 72),Z3886,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1376,(R (R Z4959 u12 12) u76 76),Z1376,Z1376⟩,⟨(R Z2212 u44 44),(R Z5551 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2975,Z6696,Z2975,Z2975⟩⟩,⟨⟨Z555,Z4200,Z555,Z555⟩,⟨(R u29 Z1506 29),(R (R Z5024 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),Z5735,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3087,(R (R Z6931 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R Z931 u84 84),Z4487,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1812 u103 103),Z5225,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2530 49),Z5968,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3454,(R Z7517 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R (R Z4911 u12 12) u76 76),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u8 Z2040 8),(R (R Z5395 u84 84) u103 103),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2815,Z6512,Z2815,Z2815⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4076 u12 12) u76 76),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1407,(R (R Z4975 u12 12) u76 76),Z1407,Z1407⟩,⟨(R u108 Z2274 108),Z5598,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2996,(R (R Z6763 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4247,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2396 45),Z5775,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3180 u64 64),Z7042,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z985 u84 84),Z4548,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1845,(R Z5289 u103 103),Z1845,Z1845⟩,⟨(R u49 Z2587 49),Z6016,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3498,(R (R Z7611 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3820,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),(R (R Z4927 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,Z5448,Z2083,Z2083⟩,⟨Z2846,(R (R Z6566 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4103 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1431,(R (R Z4992 u12 12) u76 76),Z1431,Z1431⟩,⟨(R u45 Z2303 45),Z5633,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3028,(R Z6813 u118 118),Z3028,Z3028⟩⟩,⟨⟨(R u80 Z755 80),Z4328,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5075 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5814,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R Z3260 u128 128),Z7120,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1003,Z4608,Z1003,Z1003⟩,⟨Z1863,(R Z5325 u84 84),Z1863,Z1863⟩,⟨Z2628,(R (R Z6098 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3614,(R (R Z7731 u64 64) u128 128),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,Z7742,(R u1 Z6 1)⟩,⟨(R u24 Z1008 24),(R Z4624 u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 Z1905 109),(R (R Z5332 u84 84) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2650,Z6128,Z2650,Z2650⟩⟩,⟨⟨(R Z165 u12 12),Z3842,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1299 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),Z5460,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u24 Z2856 24),Z6578,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z478,(R (R Z4109 u12 12) u76 76),Z478,Z478⟩,⟨Z1452,(R (R Z4997 u12 12) u76 76),Z1452,Z1452⟩,⟨(R u109 Z2315 109),Z5645,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3033,Z6831,Z3033,Z3033⟩⟩,⟨⟨Z768,Z4364,Z768,Z768⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5127,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2491 49),(R Z5827 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3320,Z7137,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,(R (R Z7814 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1127,Z4668,Z1127,Z1127⟩,⟨Z1957,(R Z5358 u84 84),Z1957,Z1957⟩,⟨(R u49 Z2682 49),Z6210,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3875,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1353,(R (R (R Z4948 u12 12) u76 76) u84 84),Z1353,Z1353⟩,⟨(R u108 Z2176 108),Z5526,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2946,Z6660,Z2946,Z2946⟩⟩,⟨⟨Z512,(R Z4160 u103 103),Z512,Z512⟩,⟨(R u93 Z1493 93),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z5702,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3056,Z6859,Z3056,Z3056⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4443,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1761,(R Z5193 u84 84),Z1761,Z1761⟩,⟨(R u113 Z2519 113),Z5867,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3395,Z7356,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1195 u88 88),Z4716,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2002,(R Z5380 u84 84),Z2002,Z2002⟩,⟨Z2796,Z6412,Z2796,Z2796⟩⟩,⟨⟨Z300,(R (R (R Z4058 u12 12) u76 76) u84 84),Z300,Z300⟩,⟨Z1384,(R (R Z4964 u12 12) u76 76),Z1384,Z1384⟩,⟨(R u108 Z2222 108),(R Z5565 u103 103),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2984,(R (R Z6712 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R Z560 u76 76),Z4215,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1553,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1553,Z1553⟩,⟨(R u109 Z2364 109),Z5748,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u108 Z3098 108),Z6984,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z941,Z4520,Z941,Z941⟩,⟨Z1818,Z5233,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z5986,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3462,(R (R Z7556 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1214 24),(R (R Z4916 u12 12) u76 76),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u8 Z2048 8),(R Z5405 u84 84),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2828,(R (R Z6532 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z4087 u12 12) u76 76),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1412,(R (R Z4980 u12 12) u76 76),Z1412,Z1412⟩,⟨(R u108 Z2285 108),Z5605,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3006,(R (R Z6778 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨Z696,(R Z4274 u84 84),Z696,Z696⟩,⟨(R u93 Z1591 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2412 109),Z5787,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7086,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z992,Z4563,Z992,Z992⟩,⟨Z1851,Z5302,Z1851,Z1851⟩,⟨(R u113 Z2602 113),Z6032,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3536,(R (R Z7696 u64 64) u128 128),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,(R (R Z7767 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u93 Z1070 93),(R Z4639 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1925,(R Z5338 u84 84),Z1925,Z1925⟩,⟨Z2660,Z6148,Z2660,Z2660⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3850,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1322,(R (R Z4936 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2133,(R Z5485 u103 103),Z2133,Z2133⟩,⟨(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R Z6599 u64 64) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z491,(R (R Z4116 u12 12) u76 76),Z491,Z491⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5001 u12 12) u76 76),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2319 109),Z5654,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3038,Z6836,Z3038,Z3038⟩⟩,⟨⟨(R u80 Z813 80),(R Z4392 u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1730,Z5154,Z1730,Z1730⟩,⟨(R u49 Z2502 49),Z5838,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3328,Z7149,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R (R Z7839 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R (R Z1146 u94 94) u118 118),Z4683,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨(R Z1971 u118 118),(R (R Z5365 u84 84) u103 103),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2736,Z6244,Z2736,Z2736⟩⟩,⟨⟨Z282,Z3879,Z282,Z282⟩,⟨(R Z1358 u94 94),(R (R Z4952 u12 12) u76 76),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2187,Z5535,Z2187,Z2187⟩,⟨Z2959,(R (R Z6670 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R Z534 u12 12),Z4179,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1498 93),(R (R Z5017 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),Z5724,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R (R Z6877 u64 64) u118 118) u128 128),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z906,Z4458,Z906,Z906⟩,⟨Z1770,(R Z5204 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2523 49),Z5942,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3417,Z7375,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1199 u88 88),(R (R Z4904 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2032,(R Z5386 u84 84),Z2032,Z2032⟩,⟨Z2803,(R Z6432 u118 118),Z2803,Z2803⟩⟩,⟨⟨Z320,(R (R Z4063 u12 12) u76 76),Z320,Z320⟩,⟨Z1391,(R (R Z4968 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2231,Z5577,Z2231,Z2231⟩,⟨Z2988,(R (R Z6730 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4227,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1557 29),(R (R (R Z5033 u12 12) u76 76) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2383 45),(R Z5753 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6991 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z962,Z4528,Z962,Z962⟩,⟨Z1824,Z5249,Z1824,Z1824⟩,⟨(R Z2574 u118 118),Z5994,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3467,(R (R Z7587 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3797,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z4920 u12 12) u76 76),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2067,(R Z5412 u84 84),Z2067,Z2067⟩,⟨(R Z2837 u103 103),Z6546,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1417,(R (R Z4984 u12 12) u76 76),Z1417,Z1417⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5614,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3016,(R Z6801 u118 118),Z3016,Z3016⟩⟩,⟨⟨(R Z722 u94 94),(R Z4288 u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u93 Z1595 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2435,(R Z5794 u103 103),Z2435,Z2435⟩,⟨(R Z3232 u64 64),Z7098,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u24 Z996 24),Z4584,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u108 Z1855 108),(R Z5315 u84 84),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2612 113),Z6062,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3572,Z7703,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R (R Z7793 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),(R Z4647 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,(R Z5342 u84 84),Z1937,Z1937⟩,⟨Z2668,Z6164,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z221 65),Z3856,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1335,(R (R (R Z4940 u12 12) u76 76) u84 84),Z1335,Z1335⟩,⟨Z2153,Z5495,Z2153,Z2153⟩,⟨(R (R (R Z2892 u88 88) u118 118) u128 128),Z6616,(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z503,Z4124,Z503,Z503⟩,⟨(R u29 Z1472 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2323 109),Z5660,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3046,Z6840,Z3046,Z3046⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4412,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1749,Z5163,Z1749,Z1749⟩,⟨(R u113 Z2508 113),Z5848,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3337,(R (R Z7171 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R (R (R Z7848 u64 64) u118 118) u128 128),(R u1 Z41 1)⟩,⟨(R u24 Z1155 24),Z4691,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1976 u118 118),(R Z5371 u84 84),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2749,Z6280,Z2749,Z2749⟩⟩,⟨⟨Z292,Z3883,Z292,Z292⟩,⟨Z1369,(R (R Z4956 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2209,Z5540,Z2209,Z2209⟩,⟨Z2967,(R (R (R Z6686 u64 64) u118 118) u128 128),Z2967,Z2967⟩⟩,⟨⟨Z550,Z4188,Z550,Z550⟩,⟨(R u29 Z1503 29),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),(R Z5730 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u108 Z3081 108),Z6890,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z927,Z4480,Z927,Z927⟩,⟨Z1791,Z5222,Z1791,Z1791⟩,⟨(R u49 Z2527 49),Z5960,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3428,Z7495,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R Z4908 u12 12) u76 76),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u8 Z2037 8),(R (R Z5392 u84 84) u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2808,(R (R Z6448 u64 64) u128 128),Z2808,Z2808⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4071 u12 12) u76 76),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1396,(R (R Z4972 u12 12) u76 76),Z1396,Z1396⟩,⟨(R u108 Z2270 108),(R Z5590 u103 103),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2993,Z6740,Z2993,Z2993⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4240,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1567 29),(R (R Z5038 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2393 45),(R Z5766 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7030 u64 64) u118 118) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z982,Z4539,Z982,Z982⟩,⟨Z1831,(R Z5277 u103 103),Z1831,Z1831⟩,⟨(R u49 Z2578 49),Z6006,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3493,(R (R Z7604 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,(R (R Z4924 u12 12) u76 76),Z1254,Z1254⟩,⟨(R (R Z2078 u72 72) u103 103),Z5425,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2841,Z6560,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4100 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1424,(R (R Z4989 u12 12) u76 76),Z1424,Z1424⟩,⟨(R u45 Z2298 45),(R Z5628 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3023,Z6809,Z3023,Z3023⟩⟩,⟨⟨(R Z747 u16 16),(R Z4308 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1659,(R (R Z5054 u12 12) u76 76),Z1659,Z1659⟩,⟨(R (R Z2459 u16 16) u64 64),Z5802,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3254,(R (R Z7106 u64 64) u128 128),Z3254,Z3254⟩⟩,⟨⟨(R u24 Z1000 24),(R Z4592 u103 103),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1860,(R Z5322 u84 84),Z1860,Z1860⟩,⟨(R u113 Z2616 113),Z6080,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3591,Z7710,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R (R Z7807 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u24 Z1107 24),Z4656,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1946,(R Z5353 u84 84),Z1946,Z1946⟩,⟨(R Z2677 u84 84),Z6182,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1342,(R (R (R (R Z4944 u12 12) u76 76) u84 84) u103 103),Z1342,Z1342⟩,⟨(R Z2159 u44 44),(R Z5513 u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2933 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4144,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z5009 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2328 109),(R Z5684 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3050,Z6848,Z3050,Z3050⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4423,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,Z5176,Z1755,Z1755⟩,⟨(R u113 Z2513 113),Z5854,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3352,(R (R Z7331 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1186,Z4708,Z1186,Z1186⟩,⟨Z1996,(R Z5375 u84 84),Z1996,Z1996⟩,⟨Z2757,Z6350,Z2757,Z2757⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4051 u12 12) u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1380,(R (R Z4960 u12 12) u76 76),Z1380,Z1380⟩,⟨(R u108 Z2217 108),Z5555,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2976,(R (R Z6700 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z556,Z4204,Z556,Z556⟩,⟨(R u29 Z1507 29),(R (R Z5025 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2360 109),Z5736,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u108 Z3088 108),Z6948,(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩,⟨⟨(R Z932 u84 84),Z4491,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1813 u103 103),Z5226,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2531 49),Z5974,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3455,Z7519,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1210 24),(R (R Z4912 u12 12) u76 76),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u8 Z2043 8),(R (R Z5396 u84 84) u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2817,(R Z6516 u118 118),Z2817,Z2817⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4079 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1408,(R (R Z4976 u12 12) u76 76),Z1408,Z1408⟩,⟨(R u108 Z2276 108),Z5599,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2998,Z6768,Z2998,Z2998⟩⟩,⟨⟨Z671,Z4248,Z671,Z671⟩,⟨(R u93 Z1581 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2397 45),Z5780,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3181 u64 64),Z7059,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z986 u84 84),Z4552,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u108 Z1846 108),(R Z5290 u103 103),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2588 49),Z6020,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3500,(R (R Z7622 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3821,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),(R (R Z4928 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),Z5453,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u24 Z2847 24),(R (R Z6567 u64 64) u128 128),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4104 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1437 u12 12),(R (R Z4993 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2306 45),Z5635,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3029,Z6814,Z3029,Z3029⟩⟩,⟨⟨(R u80 Z756 80),Z4336,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5083 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2470 80),(R Z5819 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3261 u128 128),Z7122,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1004,Z4612,Z1004,Z1004⟩,⟨(R u108 Z1864 108),(R Z5326 u84 84),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2645,(R (R Z6100 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3615,(R (R Z7732 u64 64) u128 128),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R (R Z7747 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z1009,(R Z4627 u103 103),Z1009,Z1009⟩,⟨(R u109 Z1906 109),(R Z5335 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2651,Z6136,Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3843,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1304,(R (R Z4933 u12 12) u76 76),Z1304,Z1304⟩,⟨(R u109 Z2121 109),(R Z5465 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u24 Z2859 24),Z6580,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4111 u12 12) u76 76),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z4998 u12 12) u76 76),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2316 109),Z5647,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3034,Z6833,Z3034,Z3034⟩⟩,⟨⟨Z776,Z4368,Z776,Z776⟩,⟨Z1712,Z5141,Z1712,Z1712⟩,⟨(R u49 Z2493 49),(R Z5832 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3323,Z7139,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R (R Z7816 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4672,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1961,(R Z5360 u84 84),Z1961,Z1961⟩,⟨(R u113 Z2719 113),Z6212,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3876,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1354 u94 94),(R (R (R Z4949 u12 12) u76 76) u84 84),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2177 108),Z5531,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2947,Z6662,Z2947,Z2947⟩⟩,⟨⟨Z525,Z4163,Z525,Z525⟩,⟨(R u93 Z1495 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),Z5714,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3061,(R (R Z6862 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4444,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1762,(R Z5194 u84 84),Z1762,Z1762⟩,⟨(R u113 Z2520 113),Z5869,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3399,(R (R Z7361 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1196 u88 88),Z4724,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2003,(R Z5381 u84 84),Z2003,Z2003⟩,⟨Z2797,Z6416,Z2797,Z2797⟩⟩,⟨⟨(R u8 Z308 8),(R (R (R Z4059 u12 12) u76 76) u84 84),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1385,(R (R Z4965 u12 12) u76 76),Z1385,Z1385⟩,⟨(R u108 Z2223 108),Z5570,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2985,Z6713,Z2985,Z2985⟩⟩,⟨⟨(R Z561 u76 76),Z4216,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1554 29),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2365 109),Z5750,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3100 u128 128),Z6986,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z957,(R Z4523 u103 103),Z957,Z957⟩,⟨Z1819,Z5234,Z1819,Z1819⟩,⟨(R u113 Z2556 113),Z5988,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3463,Z7580,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z4917 u12 12) u76 76),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u8 Z2049 8),(R Z5409 u84 84),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2831,Z6534,Z2831,Z2831⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4088 u12 12) u76 76),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1413,(R (R Z4981 u12 12) u76 76),Z1413,Z1413⟩,⟨(R u108 Z2289 108),Z5606,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3009,Z6796,Z3009,Z3009⟩⟩,⟨⟨(R u80 Z708 80),(R Z4276 u84 84),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1592 93),(R (R Z5047 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2420 109),(R Z5790 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R (R Z3208 u94 94) u118 118) u128 128),Z7091,(R (R (R Z3208 u94 94) u118 118) u128 128),(R (R (R Z3208 u94 94) u118 118) u128 128)⟩⟩,⟨⟨Z993,Z4576,Z993,Z993⟩,⟨(R u108 Z1852 108),Z5309,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2603 113),Z6052,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3545,Z7697,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z7770,(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),(R Z4640 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1930,(R Z5339 u84 84),Z1930,Z1930⟩,⟨Z2662,(R Z6152 u118 118),Z2662,Z2662⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3852,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1323,(R (R (R Z4937 u12 12) u76 76) u84 84),Z1323,Z1323⟩,⟨Z2136,(R Z5486 u103 103),Z2136,Z2136⟩,⟨(R (R Z2889 u88 88) u118 118),(R (R Z6600 u64 64) u128 128),(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨Z492,(R (R Z4117 u12 12) u76 76),Z492,Z492⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5002 u12 12) u76 76),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2320 109),(R Z5655 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3042,Z6837,Z3042,Z3042⟩⟩,⟨⟨(R u80 Z819 80),Z4396,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1733,Z5158,Z1733,Z1733⟩,⟨(R u49 Z2505 49),Z5844,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3331,(R (R Z7151 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,(R (R Z7841 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R (R (R Z1147 u88 88) u94 94) u118 118),Z4684,(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R (R Z1147 u88 88) u94 94) u118 118)⟩,⟨(R Z1973 u118 118),(R Z5368 u84 84),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2742,Z6252,Z2742,Z2742⟩⟩,⟨⟨Z283,Z3880,Z283,Z283⟩,⟨(R Z1359 u94 94),(R (R Z4953 u12 12) u76 76),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2189,Z5537,Z2189,Z2189⟩,⟨Z2962,(R (R Z6672 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R Z535 u12 12),Z4180,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R (R u93 Z1499 93) u94 94),(R (R Z5018 u12 12) u76 76),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u45 Z2337 45),(R Z5725 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z6880 u64 64) u128 128),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z907,Z4460,Z907,Z907⟩,⟨Z1786,(R Z5206 u84 84),Z1786,Z1786⟩,⟨(R u49 Z2524 49),(R (R Z5950 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3422,(R (R Z7376 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1200,(R (R (R Z4905 u12 12) u76 76) u84 84),Z1200,Z1200⟩,⟨Z2033,(R Z5387 u84 84),Z2033,Z2033⟩,⟨Z2804,Z6436,Z2804,Z2804⟩⟩,⟨⟨Z340,(R (R Z4064 u12 12) u76 76),Z340,Z340⟩,⟨Z1393,(R (R Z4969 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2235,Z5585,Z2235,Z2235⟩,⟨Z2990,Z6734,Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4228,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2384 45),Z5760,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7000 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z979,Z4531,Z979,Z979⟩,⟨Z1825,Z5255,Z1825,Z1825⟩,⟨Z2575,Z5996,Z2575,Z2575⟩,⟨Z3488,Z7588,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R (R Z4921 u12 12) u76 76) u84 84),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2068,(R Z5414 u84 84),Z2068,Z2068⟩,⟨(R Z2838 u103 103),Z6548,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4095 u12 12) u76 76),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1418,(R (R Z4986 u12 12) u76 76),Z1418,Z1418⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5615,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3017,Z6802,Z3017,Z3017⟩⟩,⟨⟨Z724,(R Z4296 u84 84),Z724,Z724⟩,⟨Z1606,(R (R Z5051 u12 12) u76 76),Z1606,Z1606⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5795 u103 103),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3234 u64 64),Z7099,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z997,Z4587,Z997,Z997⟩,⟨Z1856,(R Z5316 u84 84),Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z6064,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3575,(R (R Z7704 u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R (R Z7796 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1091,(R Z4648 u103 103),Z1091,Z1091⟩,⟨Z1940,(R Z5345 u84 84),Z1940,Z1940⟩,⟨Z2671,(R (R Z6166 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z226 65),Z3857,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1336,(R (R (R Z4941 u12 12) u76 76) u84 84),Z1336,Z1336⟩,⟨Z2156,Z5496,Z2156,Z2156⟩,⟨(R u49 Z2895 49),Z6620,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z504,(R Z4128 u84 84),Z504,Z504⟩,⟨(R u29 Z1473 29),(R (R Z5006 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z5661,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3047,Z6842,Z3047,Z3047⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4415,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1750,Z5164,Z1750,Z1750⟩,⟨(R u113 Z2509 113),Z5849,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3339,Z7245,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R (R Z7852 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R u24 Z1158 24),Z4703,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1983,(R Z5372 u84 84),Z1983,Z1983⟩,⟨Z2750,Z6284,Z2750,Z2750⟩⟩,⟨⟨Z293,Z3884,Z293,Z293⟩,⟨Z1370,(R (R Z4957 u12 12) u76 76),Z1370,Z1370⟩,⟨(R Z2210 u44 44),Z5541,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2968,(R (R (R Z6688 u64 64) u118 118) u128 128),Z2968,Z2968⟩⟩,⟨⟨Z551,Z4196,Z551,Z551⟩,⟨(R u29 Z1504 29),(R (R Z5022 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),(R Z5731 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3082,Z6893,Z3082,Z3082⟩⟩,⟨⟨Z929,(R Z4483 u103 103),Z929,Z929⟩,⟨Z1800,Z5223,Z1800,Z1800⟩,⟨(R u49 Z2528 49),Z5962,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3451,(R Z7496 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1205 24),(R (R Z4909 u12 12) u76 76),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2038,(R (R Z5393 u84 84) u103 103),Z2038,Z2038⟩,⟨Z2809,Z6496,Z2809,Z2809⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4072 u12 12) u76 76),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1402,(R (R Z4973 u12 12) u76 76),Z1402,Z1402⟩,⟨(R u108 Z2271 108),Z5591,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2994,Z6742,Z2994,Z2994⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4243,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1568 29),(R (R Z5039 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2394 45),(R Z5767 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3158,(R (R Z7035 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z983 u84 84),Z4543,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1834,(R Z5286 u103 103),Z1834,Z1834⟩,⟨(R u49 Z2579 49),Z6008,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,Z7606,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),(R (R Z4925 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5433,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2843,Z6564,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4101 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1426,(R (R Z4990 u12 12) u76 76),Z1426,Z1426⟩,⟨(R u45 Z2299 45),(R Z5629 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3025,Z6810,Z3025,Z3025⟩⟩,⟨⟨(R Z748 u16 16),(R Z4309 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5055 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5805,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R Z3258 u128 128),Z7118,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u24 Z1001 24),Z4596,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u108 Z1861 108),(R Z5323 u84 84),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2617 113),(R Z6084 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3595,(R (R Z7711 u64 64) u128 128),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3677,(R Z7808 u118 118),(R u65 Z27 65)⟩,⟨(R u24 Z1108 24),Z4660,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1948,(R Z5354 u84 84),Z1948,Z1948⟩,⟨(R Z2678 u84 84),Z6184,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨Z1343,(R (R (R Z4945 u12 12) u76 76) u84 84),Z1343,Z1343⟩,⟨(R u108 Z2164 108),Z5519,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2934 113),(R (R Z6627 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z508 u76 76),Z4148,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z5010 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z5693,Z2329,Z2329⟩,⟨Z3051,Z6850,Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4427,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1756,Z5177,Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z5855,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3355,Z7345,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1187,Z4709,Z1187,Z1187⟩,⟨Z1998,(R Z5376 u84 84),Z1998,Z1998⟩,⟨Z2787,Z6352,Z2787,Z2787⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4052 u12 12) u76 76),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1381,(R (R Z4961 u12 12) u76 76),Z1381,Z1381⟩,⟨(R u108 Z2218 108),(R Z5562 u103 103),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2979,Z6704,Z2979,Z2979⟩⟩,⟨⟨Z557,Z4208,Z557,Z557⟩,⟨(R u29 Z1508 29),(R (R Z5026 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2361 109),Z5737,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u108 Z3092 108),Z6960,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R Z933 u84 84),Z4512,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1814 u103 103),(R Z5227 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2532 49),Z5976,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3456,(R (R Z7521 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3769,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2044,(R Z5398 u84 84),Z2044,Z2044⟩,⟨Z2818,Z6520,Z2818,Z2818⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4080 u12 12) u76 76),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1409,(R (R Z4977 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u108 Z2279 108),(R Z5600 u103 103),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2999,Z6769,Z2999,Z2999⟩⟩,⟨⟨(R Z693 u16 16),Z4251,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2398 45),Z5783,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3182 u64 64),Z7060,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z988,Z4556,Z988,Z988⟩,⟨Z1847,(R Z5291 u103 103),Z1847,Z1847⟩,⟨(R u49 Z2589 49),Z6024,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3503,(R (R Z7632 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,⟨(R u93 Z1287 93),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2089 45),(R Z5456 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u24 Z2850 24),(R (R Z6568 u64 64) u128 128),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z455,(R (R Z4105 u12 12) u76 76),Z455,Z455⟩,⟨Z1440,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1440,Z1440⟩,⟨(R u45 Z2312 45),Z5637,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3030,(R (R Z6817 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R u80 Z757 80),(R Z4340 u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5122,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z5821 u103 103),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3263,Z7124,Z3263,Z3263⟩⟩,⟨⟨Z1005,Z4616,Z1005,Z1005⟩,⟨Z1867,(R Z5328 u84 84),Z1867,Z1867⟩,⟨Z2646,Z6107,Z2646,Z2646⟩,⟨Z3618,Z7733,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R (R Z7758 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z1042,(R Z4628 u103 103),Z1042,Z1042⟩,⟨(R Z1920 u103 103),(R Z5336 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2652,Z6140,Z2652,Z2652⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3847,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1307,(R (R Z4934 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z5472,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2872,Z6588,Z2872,Z2872⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4112 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1462 u76 76),(R (R Z4999 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2317 109),Z5652,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3035,(R Z6834 u118 118),Z3035,Z3035⟩⟩,⟨⟨(R u80 Z806 80),Z4369,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1723,Z5143,Z1723,Z1723⟩,⟨(R u49 Z2497 49),(R Z5835 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3325,(R (R Z7144 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R (R Z7817 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R (R (R Z1143 u88 88) u94 94) u118 118),Z4675,(R (R (R Z1143 u88 88) u94 94) u118 118),(R (R (R Z1143 u88 88) u94 94) u118 118)⟩,⟨Z1963,(R Z5361 u84 84),Z1963,Z1963⟩,⟨(R u113 Z2720 113),(R Z6216 u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z267,Z3877,Z267,Z267⟩,⟨(R Z1355 u94 94),(R (R (R Z4950 u12 12) u76 76) u84 84),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2178 108),Z5533,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2952,Z6664,Z2952,Z2952⟩⟩,⟨⟨Z531,Z4164,Z531,Z531⟩,⟨(R u93 Z1496 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),(R Z5717 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3067,Z6870,Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4447,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,(R Z5198 u84 84),Z1763,Z1763⟩,⟨(R u113 Z2521 113),Z5890,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3412,(R (R Z7369 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1197 u88 88),Z4728,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2030,(R Z5383 u84 84),Z2030,Z2030⟩,⟨Z2801,Z6426,Z2801,Z2801⟩⟩,⟨⟨(R u8 Z309 8),(R (R (R Z4060 u12 12) u76 76) u84 84),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1388,(R (R Z4966 u12 12) u76 76),Z1388,Z1388⟩,⟨(R u108 Z2224 108),Z5572,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2986,Z6720,Z2986,Z2986⟩⟩,⟨⟨(R Z562 u76 76),Z4220,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1555 29),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2381,Z5751,Z2381,Z2381⟩,⟨Z3105,Z6988,Z3105,Z3105⟩⟩,⟨⟨Z959,(R Z4524 u103 103),Z959,Z959⟩,⟨Z1821,(R Z5239 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2557 113),Z5990,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3464,Z7582,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1216 24),(R (R Z4918 u12 12) u76 76),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u8 Z2050 8),(R Z5410 u84 84),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2834 u103 103),Z6536,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R (R Z4089 u12 12) u76 76) u103 103),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1414,(R (R Z4982 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5607,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3011,Z6797,Z3011,Z3011⟩⟩,⟨⟨(R u80 Z710 80),(R Z4277 u84 84),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1593 93),(R (R Z5048 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),(R Z5792 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3209 u94 94) u118 118),(R (R Z7094 u64 64) u128 128),(R (R Z3209 u94 94) u118 118),(R (R Z3209 u94 94) u118 118)⟩⟩,⟨⟨(R u24 Z994 24),Z4580,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u108 Z1853 108),Z5311,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2604 113),Z6058,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3555,Z7699,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R (R Z7775 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R Z4643 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1931,(R Z5340 u84 84),Z1931,Z1931⟩,⟨Z2665,Z6156,Z2665,Z2665⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3854,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1327,(R (R (R Z4938 u12 12) u76 76) u84 84),Z1327,Z1327⟩,⟨Z2145,Z5492,Z2145,Z2145⟩,⟨(R (R (R Z2890 u88 88) u118 118) u128 128),Z6606,(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R (R Z2890 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z495,(R (R Z4119 u12 12) u76 76),Z495,Z495⟩,⟨(R u29 Z1468 29),(R (R Z5003 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),Z5656,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3043,(R (R Z6838 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4399,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1735,Z5159,Z1735,Z1735⟩,⟨(R u113 Z2506 113),Z5845,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3333,(R (R Z7162 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R (R Z7842 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1148,Z4687,Z1148,Z1148⟩,⟨(R Z1974 u118 118),(R Z5369 u84 84),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2743,Z6272,Z2743,Z2743⟩⟩,⟨⟨Z290,Z3881,Z290,Z290⟩,⟨Z1360,(R (R Z4954 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2203,Z5538,Z2203,Z2203⟩,⟨Z2964,(R Z6676 u118 118),Z2964,Z2964⟩⟩,⟨⟨(R Z536 u12 12),Z4183,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1501 29),(R (R Z5019 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),(R Z5728 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z6882 u64 64) u128 128),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z908,Z4468,Z908,Z908⟩,⟨Z1788,(R Z5207 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2525 49),Z5954,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3424,(R (R Z7387 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1202 24),(R (R Z4906 u12 12) u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u8 Z2034 8),(R Z5388 u84 84),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2805,Z6440,Z2805,Z2805⟩⟩,⟨⟨Z343,(R (R Z4067 u12 12) u76 76),Z343,Z343⟩,⟨Z1394,(R (R Z4970 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2241,Z5587,Z2241,Z2241⟩,⟨Z2991,Z6735,Z2991,Z2991⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4231,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1565 29),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2385 45),(R Z5764 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7011 u118 118),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z980,Z4532,Z980,Z980⟩,⟨Z1828,Z5256,Z1828,Z1828⟩,⟨(R u49 Z2576 49),Z5998,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3489,Z7597,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R (R Z4922 u12 12) u76 76),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2070,(R Z5416 u84 84),Z2070,Z2070⟩,⟨(R Z2839 u103 103),(R Z6552 u118 118),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4096 u12 12) u76 76),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1420,(R (R Z4987 u12 12) u76 76),Z1420,Z1420⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5621,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3018,(R (R Z6805 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R Z745 u16 16),(R Z4300 u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5052 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5800,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R Z3235 u64 64),Z7101,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z998,Z4588,Z998,Z998⟩,⟨(R u108 Z1858 108),(R (R Z5319 u84 84) u103 103),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2614 113),Z6070,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3582,Z7706,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,(R Z7803 u118 118),(R u65 Z24 65)⟩,⟨Z1095,Z4651,Z1095,Z1095⟩,⟨Z1941,(R Z5349 u84 84),Z1941,Z1941⟩,⟨Z2675,(R (R Z6167 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1337,(R (R (R Z4942 u12 12) u76 76) u84 84),Z1337,Z1337⟩,⟨(R Z2157 u44 44),Z5498,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2921 113),Z6624,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z505,Z4132,Z505,Z505⟩,⟨(R u29 Z1475 29),(R (R Z5007 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2325 109),Z5662,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3048,Z6844,Z3048,Z3048⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4416,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1751,(R Z5169 u103 103),Z1751,Z1751⟩,⟨(R u113 Z2511 113),Z5851,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3341,(R (R Z7271 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1167,Z4704,Z1167,Z1167⟩,⟨Z1984,(R Z5373 u84 84),Z1984,Z1984⟩,⟨Z2754,Z6288,Z2754,Z2754⟩⟩,⟨⟨(R Z294 u72 72),Z3885,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1374,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1374,Z1374⟩,⟨(R Z2211 u44 44),(R Z5543 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2970,Z6692,Z2970,Z2970⟩⟩,⟨⟨Z554,Z4199,Z554,Z554⟩,⟨(R u29 Z1505 29),(R (R Z5023 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),Z5734,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u108 Z3086 108),(R (R Z6900 u64 64) u128 128),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4484 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1811,Z5224,Z1811,Z1811⟩,⟨(R u49 Z2529 49),Z5964,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3452,(R (R Z7500 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z4910 u12 12) u76 76),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u8 Z2039 8),(R (R Z5394 u84 84) u103 103),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2810,Z6500,Z2810,Z2810⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4075 u12 12) u76 76),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1406,(R (R Z4974 u12 12) u76 76),Z1406,Z1406⟩,⟨(R u108 Z2273 108),Z5595,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2995,(R (R Z6747 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4244,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1569 29),(R (R Z5040 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2395 45),Z5772,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3179 u64 64),(R (R Z7036 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z984 u84 84),Z4547,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1837,(R Z5288 u103 103),Z1837,Z1837⟩,⟨(R u49 Z2586 49),(R Z6012 u118 118),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3496,Z7608,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3818,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1278,(R (R Z4926 u12 12) u76 76),Z1278,Z1278⟩,⟨(R (R Z2081 u72 72) u103 103),Z5443,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u24 Z2844 24),(R (R Z6565 u64 64) u128 128),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4102 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1428,(R (R Z4991 u12 12) u76 76),Z1428,Z1428⟩,⟨(R u45 Z2302 45),(R Z5630 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3026,Z6812,Z3026,Z3026⟩⟩,⟨⟨Z750,(R Z4312 u84 84),Z750,Z750⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5056 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5812,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R Z3259 u128 128),Z7119,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u24 Z1002 24),Z4604,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u108 Z1862 108),(R Z5324 u84 84),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2626,Z6092,Z2626,Z2626⟩,⟨Z3613,(R (R Z7722 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R (R (R Z7811 u64 64) u118 118) u128 128),(R u65 Z28 65)⟩,⟨(R u24 Z1111 24),Z4664,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1951,(R (R Z5355 u84 84) u103 103),Z1951,Z1951⟩,⟨(R Z2679 u84 84),Z6192,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨Z1347,(R (R (R Z4946 u12 12) u76 76) u84 84),Z1347,Z1347⟩,⟨(R u108 Z2165 108),Z5521,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2939 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z509 u76 76),Z4152,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5011 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z5699,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3052,(R (R Z6855 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4432,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1759,Z5190,Z1759,Z1759⟩,⟨(R u113 Z2516 113),Z5856,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3357,Z7350,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1190,Z4712,Z1190,Z1190⟩,⟨Z1999,(R Z5377 u84 84),Z1999,Z1999⟩,⟨Z2789,(R (R Z6400 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z298,(R (R Z4055 u12 12) u76 76),Z298,Z298⟩,⟨Z1382,(R (R Z4962 u12 12) u76 76),Z1382,Z1382⟩,⟨(R u108 Z2219 108),(R Z5563 u103 103),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2982,(R (R Z6706 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨Z558,Z4211,Z558,Z558⟩,⟨(R u29 Z1509 29),(R (R Z5027 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2362 109),Z5740,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3093,Z6982,Z3093,Z3093⟩⟩,⟨⟨Z934,Z4516,Z934,Z934⟩,⟨Z1815,Z5231,Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z5978,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3458,Z7535,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3771,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1212 24),(R (R Z4914 u12 12) u76 76),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u8 Z2045 8),(R Z5401 u84 84),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2820,Z6524,Z2820,Z2820⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4083 u12 12) u76 76),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1410,(R (R Z4978 u12 12) u76 76),Z1410,Z1410⟩,⟨(R u108 Z2280 108),Z5601,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3000,Z6771,Z3000,Z3000⟩⟩,⟨⟨(R Z694 u16 16),Z4252,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5044 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2409 109),Z5785,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3183,(R (R Z7067 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u24 Z990 24),(R Z4559 u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u108 Z1849 108),Z5298,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2590 49),(R (R Z6028 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3505,Z7688,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,⟨(R u93 Z1292 93),(R (R Z4930 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z5457,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2852,Z6570,Z2852,Z2852⟩⟩,⟨⟨Z459,(R (R Z4107 u12 12) u76 76),Z459,Z459⟩,⟨Z1443,(R (R Z4995 u12 12) u76 76),Z1443,Z1443⟩,⟨(R u109 Z2313 109),Z5638,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3031,Z6829,Z3031,Z3031⟩⟩,⟨⟨(R u80 Z758 80),Z4356,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5123,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2476 80),(R Z5822 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3318,Z7126,Z3318,Z3318⟩⟩,⟨⟨(R u24 Z1006 24),Z4620,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1871,(R Z5329 u84 84),Z1871,Z1871⟩,⟨Z2647,Z6108,Z2647,Z2647⟩,⟨Z3619,Z7735,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31591 ok31591)
